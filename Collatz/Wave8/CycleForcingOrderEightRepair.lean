import Collatz.Wave7.CycleForcingModLockedSphere

/-! Two physical pair offsets, signed geometric height tests, and outgoing-locked arc witnesses. -/

namespace Collatz.Wave8.CycleForcingOrderEightRepair

section Block

open Collatz.Wave7.CycleForcingModLockedSphere
open Collatz.Wave5.CycleForcingLatticeAndGluing (giantK giantS)

/-- The normalized additive term from two successive maximal circuits.
The final fall enters the multiplier on the output side of the transfer. -/
def rawPair (r h f : ℕ) : ℤ :=
  3^h*(3^r-2^r) + 2^(r+f)*(3^h-2^h)

/-- The period-25 flag moves from a one-fall pair with cut displacement one
to a two-fall pair with displacement zero. Its perturbation is independent of t. -/
theorem coupled_pair_identity (t h : ℕ) :
    rawPair (t+1) h 2 = 2*rawPair t (h+1) 1 - 3^(t+h+1) := by
  simp only [rawPair, pow_add, pow_one]
  ring

private def periodFour (j : ℕ) : ℕ := if j%4 = 1 ∨ j%4 = 2 then 1 else 0
private def periodTwentyFive (j : ℕ) : ℕ := if j%25 ∈ [0,1,2,3,19] then 1 else 0

/-- The normalized physical pair offset at index j, with U and V the two
actual single-fall pair offsets and A the common power of three. -/
def coupledWeight (A U V : ℤ) (j : ℕ) :=
  2*(if periodFour j = 1 then U else V) - (periodTwentyFive j : ℤ)*A

private def blockMoment (w : ℕ → ℤ) (A B : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, j => A*blockMoment w A B n j + B^n*w (j+n)

def coupledMoment (A B U V : ℤ) := blockMoment (coupledWeight A U V) A B 100 0

def coupledNum (A B U V : ℤ) :=
  pairNum A B (2*(U-V)) (-A) + (4*V-2*U+A)*(B^2+A^2)*phi25 A B

private theorem combine_weights (A B U V : ℤ) (n j : ℕ) :
    blockMoment (coupledWeight A U V) A B n j =
      2*(U-V)*blockMoment (fun i => 2^periodFour i) A B n j -
      A*blockMoment (fun i => 2^periodTwentyFive i) A B n j +
      (4*V-2*U+A)*blockMoment (fun _ => 1) A B n j := by
  induction n with
  | zero => simp [blockMoment]
  | succ n ih =>
    have w : coupledWeight A U V (j+n) =
        2*(U-V)*2^periodFour (j+n) - A*2^periodTwentyFive (j+n) + (4*V-2*U+A) := by
      unfold coupledWeight periodFour periodTwentyFive
      split_ifs <;> norm_num at * <;> ring
    simp only [blockMoment, ih, w]
    ring

private theorem constant_moment (A B : ℤ) (n j : ℕ) :
    (B-A)*blockMoment (fun _ => 1) A B n j = B^n-A^n := by
  induction n with
  | zero => simp [blockMoment]
  | succ n ih =>
    simp only [blockMoment, pow_succ, mul_one]
    linear_combination A*ih

set_option maxRecDepth 3000 in
/-- Both the physical pair moment and the determinant lose the same degree-154
factor before the order-eight test. -/
theorem coupled_quotient {a b : ℤ} (ha : 0<a) (hab : a<b) (U V : ℤ) :
    let A := a^2
    let B := b^2
    b^200-a^200 = factor154 a b*pairDen A B ∧
    coupledMoment A B U V = factor154 a b*coupledNum A B U V ∧
    b^154 < 4*factor154 a b := by
  intro A B
  obtain ⟨hd, hp, hf⟩ := unequal_pair_quotient ha hab (2*(U-V)) (-A)
  change pairOffset A B (2*(U-V)) (-A) 0 = _ at hp
  have hBA : 0 < B-A := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide))
  have hc : blockMoment (fun _ => 1) A B 100 0 = factor154 a b*(B^2+A^2)*phi25 A B := by
    apply mul_left_cancel₀ hBA.ne'
    rw [constant_moment]
    have he : B^100-A^100 = b^200-a^200 := by simp only [A,B,← pow_mul]
    rw [he,hd]; change _*pairDen A B = _
    unfold pairDen phi25
    ring
  refine ⟨hd, ?_, hf⟩
  rw [coupledMoment, combine_weights, hc, coupledNum]
  have e : pairOffset A B (2*(U-V)) (-A) 0 =
      2*(U-V)*blockMoment (fun i => 2^periodFour i) A B 100 0 +
      (-A)*blockMoment (fun i => 2^periodTwentyFive i) A B 100 0 := by rfl
  rw [e] at hp
  linear_combination hp

/-- Integer polynomial congruence giving both signed coefficients explicitly. -/
theorem coupled_component_residue (A B U V : ℤ) :
    (B^2+A^2) ∣ coupledNum A B U V - 2*A^21*B*(U-V) := by
  let T := B^2+A^2
  let J := B^5*(B^5+A^5)*(B^8-B^6*A^2+B^4*A^4-B^2*A^6+A^8)
  have f : phi25 A B = A^20+T*J := by unfold phi25; dsimp [T,J]; ring
  have e : evenQuot A B = T+A*B := by dsimp [evenQuot,T]; ring
  refine ⟨2*(U-V)*(A^20+J*(T+A*B)) - A*form A B oddCoeffs +
    (4*V-2*U+A)*phi25 A B, ?_⟩
  unfold coupledNum pairNum
  rw [f,e]
  change _ = T*_
  dsimp [T]
  ring

/-- Decides the entire component for all U,V when the block multipliers and
two are units there. In particular either coefficient can repair the other. -/
theorem coupled_component_iff (A B U V : ℤ) (hc : IsCoprime A B)
    (ht : IsCoprime (B^2+A^2) 2) :
    B^2+A^2 ∣ coupledNum A B U V ↔ B^2+A^2 ∣ U-V := by
  let T := B^2+A^2
  have ca : IsCoprime T A := by
    simpa only [T, pow_two] using (hc.symm.pow_left (m := 2)).add_mul_right_left A
  have cb : IsCoprime T B := by
    simpa only [T, pow_two, add_comm] using (hc.pow_left (m := 2)).add_mul_right_left B
  have cu : IsCoprime T (2*A^21*B) := (ht.mul_right ca.pow_right).mul_right cb
  obtain ⟨z,hz⟩ := coupled_component_residue A B U V
  have e : coupledNum A B U V = T*z + (2*A^21*B)*(U-V) := by
    change _ = T*z at hz
    linarith only [hz]
  change T ∣ coupledNum A B U V ↔ _
  rw [e, dvd_add_right (dvd_mul_right ..), cu.dvd_mul_left_iff]

/-- Only the difference of the two physical offsets survives. After its
2- and 3-powers are removed this difference is a single short power gap. -/
theorem coupled_offset_difference (t h n : ℕ) :
    rawPair t (h+n) 1 - rawPair (t+n) h 1 =
      2^t * 3^h * (3^n-2^n) := by
  simp only [rawPair,pow_add,pow_one]
  ring



/-- No shift with two distinct admissible rise types can cancel the full
component. The strict size inequality is uniform in their separation. -/
theorem coupled_distinct_types (t h n : ℕ) (hn : 0<n) (B : ℤ) :
    let A := (3:ℤ)^(t+h+n)
    let U := rawPair (t+n) h 1
    let V := rawPair t (h+n) 1
    IsCoprime A B → IsCoprime (B^2+A^2) 2 → ¬ B^2+A^2 ∣ coupledNum A B U V := by
  intro A U V cp c2 hdiv
  have diff := coupled_offset_difference t h n
  change V-U = _ at diff
  have g : (2:ℤ)^n < 3^n := pow_lt_pow_left₀ (by decide) (by decide) hn.ne'
  have pos : 0<V-U := by rw [diff]; positivity
  have small : V-U < A := by
    rw [diff]
    calc (2:ℤ)^t*3^h*(3^n-2^n) < 2^t*3^h*3^n := by
           gcongr; exact sub_lt_self _ (by positivity)
         _ ≤ 3^t*3^h*3^n := by gcongr; norm_num
         _ = A := by simp only [A,pow_add]
  have ha : 1 ≤ A := one_le_pow₀ (by norm_num)
  have large : V-U < B^2+A^2 := lt_of_lt_of_le small (by nlinarith [sq_nonneg B, mul_nonneg (le_trans (by norm_num : (0:ℤ) ≤ 1) ha) (sub_nonneg.mpr ha)])
  have bad := (coupled_component_iff A B U V cp c2).mp hdiv
  exact large.not_ge (Int.le_of_dvd pos ((dvd_sub_comm.mp bad)))

def chartA : ℤ := (3:ℤ)^(2*giantK)
def chartB : ℤ := (2:ℤ)^(2*giantS)
def chartLow := giantK + 164701
def chartRest := giantK - 164717
def chartU := rawPair (chartLow+16) chartRest 1
def chartV := rawPair chartLow (chartRest+16) 1

/-- The greatest common divisor of the complete order-eight component and the
actual quotient numerator is exactly 17 (universal common-divisor form). -/
theorem chart_component_gcd (m : ℤ) :
    (m ∣ chartB^2+chartA^2 ∧ m ∣ coupledNum chartA chartB chartU chartV) ↔ m ∣ 17 := by
  let T := chartB^2+chartA^2
  have ht : (42981185:ℤ) ∣ T-35072717 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 42981185).mp
    simp only [T,chartA,chartB,Int.cast_sub,Int.cast_pow,Int.cast_add,Int.cast_ofNat]
    decide +kernel
  have cp : IsCoprime chartA chartB :=
    (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by decide⟩).pow
  have ca : IsCoprime T chartA := by
    simpa only [T,pow_two] using (cp.symm.pow_left (m := 2)).add_mul_right_left chartA
  have cb : IsCoprime T chartB := by
    simpa only [T,pow_two,add_comm] using (cp.pow_left (m := 2)).add_mul_right_left chartB
  have c2 : IsCoprime T 2 := cb.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 2*giantS ≠ 0))
  have c3 : IsCoprime T 3 := ca.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 2*giantK ≠ 0))
  have reduce (hm : m ∣ T) :
      m ∣ coupledNum chartA chartB chartU chartV ↔ m ∣ (42981185 : ℤ) := by
    have cm := (c2.mul_right (ca.pow_right (n:=21)) |>.mul_right cb).of_isCoprime_of_dvd_left hm
    have cd := (c2.pow_right (n:=chartLow) |>.mul_right (c3.pow_right (n:=chartRest))).of_isCoprime_of_dvd_left hm
    have hr := hm.trans (coupled_component_residue chartA chartB chartU chartV)
    have diff := coupled_offset_difference chartLow chartRest 16
    change chartV-chartU = _ at diff
    have sgn : chartU-chartV = -(2^chartLow*3^chartRest*(42981185:ℤ)) := by
      norm_num at diff
      linarith only [diff]
    have e := dvd_add_right hr (c := 2*chartA^21*chartB*(chartU-chartV))
    rw [sub_add_cancel] at e
    rw [e, cm.dvd_mul_left_iff, sgn, dvd_neg, cd.dvd_mul_left_iff]
  constructor
  · rintro ⟨hm,hn⟩
    have hM := (reduce hm).mp hn
    have hr := dvd_sub hm (hM.trans ht)
    have hr' : m ∣ (35072717:ℤ) := by rwa [show T-(T-35072717)=35072717 by abel] at hr
    have hc := dvd_sub (hr'.mul_left 873861) (hM.mul_left 713072)
    exact hc
  · intro h
    have hM := h.trans (by decide : (17:ℤ) ∣ 42981185)
    have hr := h.trans (by decide : (17:ℤ) ∣ 35072717)
    have hm : m ∣ T := (dvd_sub_left hr).mp (hM.trans ht)
    exact ⟨hm,(reduce hm).mpr hM⟩

private def chartFlag (j : ℕ) := periodTwentyFive j
private def chartType (j : ℕ) := chartLow + (if periodFour j = 1 then 16 else 0)
private def chartR (j : ℕ) := chartType j + chartFlag j
private def chartE (j : ℕ) := 1-chartFlag j

def chartCircuit (i : ℕ) : Collatz.Theory.Circuit :=
  let j := i/2
  let r := chartR j
  let f := 1+chartFlag j
  if i%2=0 then ⟨r,f⟩ else ⟨2*giantK-r, 2*(giantS-giantK)+chartE (j+1)-chartE j-f⟩

/-- The 200 circuits have positive rises and falls and no shorter circuit period. -/
theorem chart_primitive :
    (∑ i ∈ Finset.range 200, (chartCircuit i).rise) = 200*giantK ∧
    (∑ i ∈ Finset.range 200, (chartCircuit i).fall) = 200*(giantS-giantK) ∧
    (∀ i : Fin 200, 0 < (chartCircuit i.val).rise ∧ 0 < (chartCircuit i.val).fall) ∧
    (∀ h : Fin 200, 0 < h.val → ∃ i : Fin 200,
      chartCircuit i.val ≠ chartCircuit (i.val+h.val)) := by decide +kernel

/-- At every pair the offset of the actual two circuits, scaled by the current
cut displacement, is precisely the weight in the factored 100-pair moment. -/
theorem chart_pair_transfer (j : ℕ) :
    (2:ℤ)^chartE j * rawPair (chartCircuit (2*j)).rise (chartCircuit (2*j+1)).rise
      (chartCircuit (2*j)).fall = coupledWeight chartA chartU chartV j := by
  have even : (2*j)%2=0 := by omega
  have odd : (2*j+1)%2≠0 := by omega
  have je : (2*j)/2=j := by omega
  have jo : (2*j+1)/2=j := by omega
  have z4 : periodFour j = 0 ∨ periodFour j = 1 := by unfold periodFour; split_ifs <;> simp
  have z25 : periodTwentyFive j = 0 ∨ periodTwentyFive j = 1 := by unfold periodTwentyFive; split_ifs <;> simp
  simp only [chartCircuit,even,odd,je,jo,ite_true,ite_false,chartR,chartType,coupledWeight,
    chartFlag,chartE]
  have val (t h : ℕ) (ht : 2*giantK=t+h+1) :
      rawPair (t+1) (2*giantK-(t+1)) 2 = 2*rawPair t (2*giantK-t) 1-chartA := by
    rw [show 2*giantK-(t+1)=h by omega,show 2*giantK-t=h+1 by omega, chartA,ht]
    exact coupled_pair_identity t h
  have vlo := val chartLow (chartRest+15) (by decide)
  have vhi := val (chartLow+16) (chartRest-1) (by decide)
  have elo : 2*giantK-chartLow = chartRest+16 := by decide
  have ehi : 2*giantK-(chartLow+16) = chartRest := by decide
  rw [elo] at vlo
  rw [ehi] at vhi
  rcases z4 with h|h <;> rcases z25 with g|g <;>
    simp only [h,g,Nat.reduceEqDiff,↓reduceIte,Nat.add_zero,Nat.sub_self,Nat.sub_zero,
      pow_zero,pow_one,one_mul,Nat.cast_zero,Nat.cast_one,zero_mul,sub_zero,elo,ehi]
  · rfl
  · exact vlo
  · rfl
  · exact vhi


open Collatz.Theory (Circuit circuitOdds circuitSteps circuitOffset)
open Collatz.Wave5.CycleForcingLatticeAndGluing (giant_power_gap)

private def chartWord := (List.range 200).map chartCircuit

def chartRotation (i : Fin 200) := chartWord.rotate i.val

private theorem base_counts : circuitOdds chartWord = 200*giantK ∧
    circuitSteps chartWord = 200*giantS ∧ ∀ c ∈ chartWord, 6 ≤ c.rise := by decide +kernel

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
theorem chart_valley_floor (i : Fin 200) :
    (2:ℚ)^82 < (circuitOffset (chartRotation i) : ℚ) /
      (2^circuitSteps (chartRotation i)-3^circuitOdds (chartRotation i)) := by
  have perm := List.rotate_perm chartWord i.val
  change List.Perm (chartRotation i) chartWord at perm
  have hk := (perm.map Circuit.rise).sum_eq
  have hs := (perm.map (fun c => c.rise+c.fall)).sum_eq
  change circuitOdds (chartRotation i) = circuitOdds chartWord at hk
  change circuitSteps (chartRotation i) = circuitSteps chartWord at hs
  rcases e : chartRotation i with _|⟨c,cs⟩
  · have hlen := perm.length_eq
    rw [e,show chartWord.length=200 by simp [chartWord]] at hlen
    contradiction
  · rw [e] at perm hk hs
    have hr := base_counts.2.2 c (perm.mem_iff.mp List.mem_cons_self)
    exact floor_from_signature _ _ _ _ hr (hk.trans base_counts.1) (hs.trans base_counts.2.1)
      giant_power_gap.1 giant_power_gap.2


private def chartPair (j : ℕ) := [chartCircuit (2*j),chartCircuit (2*j+1)]
private def chartPrefix : ℕ → List Circuit
  | 0 => []
  | n+1 => chartPrefix n ++ chartPair n

private theorem count_pair : ∀ j : Fin 100, circuitOdds (chartPair j.val) = 2*giantK ∧
    circuitSteps (chartPair j.val)+chartE j.val = 2*giantS+chartE (j.val+1) := by decide +kernel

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
    circuitSteps (chartPrefix n) = 2*giantS*n+chartE n ∧
    (circuitOffset (chartPrefix n) : ℤ) =
      blockMoment (coupledWeight chartA chartU chartV) chartA chartB n 0 := by
  induction n with
  | zero => exact ⟨by decide,by simp [chartPrefix,circuitOffset,blockMoment]⟩
  | succ n ih =>
    obtain ⟨steps,offset⟩ := ih (by omega)
    have ⟨k,s⟩ := count_pair ⟨n,by omega⟩
    change circuitSteps (chartPair n)+chartE n = 2*giantS+chartE (n+1) at s
    change circuitOdds (chartPair n) = 2*giantK at k
    have lens (x y : List Circuit) : circuitSteps (x++y)=circuitSteps x+circuitSteps y := by
      simp [circuitSteps]
    constructor
    · rw [chartPrefix,lens,steps,Nat.mul_succ]
      omega
    · simp only [chartPrefix,cat_offset,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        k,steps,pow_add,offset,blockMoment,Nat.zero_add]
      rw [pow_mul (2:ℤ) (2*giantS) n]
      change chartA*_ + chartB^n*2^chartE n*(circuitOffset (chartPair n) : ℤ) = _
      rw [chartPair,int_pair,mul_assoc (chartB^n) (2^chartE n),chart_pair_transfer]

/-- The degree-154 certificate holds for the exact chronological offset of
the 200 physical circuits at the unshifted origin. -/
theorem chart_chronological_quotient :
    let a := (3:ℤ)^giantK
    let b := (2:ℤ)^giantS
    (circuitOffset (chartRotation 0) : ℤ) = factor154 a b * coupledNum chartA chartB chartU chartV := by
  intro a b
  have ha : 0<a := by dsimp [a]; positivity
  have hl : a<b := by dsimp only [a,b]; exact_mod_cast giant_power_gap.1
  have hp := (coupled_quotient ha hl chartU chartV).2.1
  have eA : a^2=chartA := by rw [chartA,Nat.mul_comm,pow_mul]
  have eB : b^2=chartB := by rw [chartB,Nat.mul_comm,pow_mul]
  rw [eA,eB] at hp
  rw [show chartRotation 0 = chartPrefix 100 by decide +kernel]
  exact (prefix_correct 100 (by decide)).2.trans hp

end Block

section Prefix

open Collatz.Wave7.CycleForcingModLockedSphere
open Collatz.Wave1.AdelicSpectral.RationalWords

/-- The parameter of a move is the smaller of its two shortcut positions. -/
inductive UnitEdit where
  | stay (p : ℕ)
  | right (p : ℕ)
  | left (p : ℕ)

def UnitEdit.before : UnitEdit → ℕ
  | .stay p | .right p => p
  | .left p => p+1

def UnitEdit.after : UnitEdit → ℕ
  | .stay p | .left p => p
  | .right p => p+1

/-- List all odd inputs, starting the shortcut clock at p. -/
def oddSites : List Bool → ℕ → List ℕ
  | [], _ => []
  | false :: w, p => oddSites w (p+1)
  | true :: w, p => p :: oddSites w (p+1)

def siteSum {R : Type*} [CommRing R] (v : R) : List ℕ → ℕ → R
  | [], _ => 0
  | p :: ps, h => -(2^p*v^(h+1)) + siteSum v ps (h+1)

def editSum {R : Type*} [CommRing R] (v : R) : List UnitEdit → ℕ → R
  | [], _ => 0
  | e :: es, h => (match e with
      | .stay _ => 0
      | .right p => -(2^p*v^(h+1))
      | .left p => 2^p*v^(h+1)) + editSum v es (h+1)

private theorem shifted_sites {R : Type*} [CommRing R] (v : R) (es : List UnitEdit) (h : ℕ) :
    siteSum v (es.map UnitEdit.after) h =
      siteSum v (es.map UnitEdit.before) h + editSum v es h := by
  induction es generalizing h with
  | nil => simp [siteSum, editSum]
  | cons e es ih =>
    cases e <;>
      simp only [List.map_cons, UnitEdit.after, UnitEdit.before, siteSum, editSum, ih, pow_succ] <;>
      ring

private theorem sites_affine {R : Type*} [CommRing R] (v : R) (hv : 3*v=1)
    (w : List Bool) (p h : ℕ) :
    (wordMul w : R)*siteSum v (oddSites w p) h + (wordAdd w : R)*2^p*v^h = 0 := by
  induction w generalizing p h with
  | nil => simp [wordMul, wordAdd, oddSites, siteSum]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [wordMul, wordAdd, oddSites, Int.cast_mul, Int.cast_ofNat]
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using ih (p+1) h
    | true =>
      have e := ih (p+1) (h+1)
      simp only [wordMul, wordAdd, oddSites, siteSum, Int.cast_mul,
        Int.cast_add, Int.cast_ofNat, pow_succ] at e ⊢
      linear_combination 3*e - ((wordMul w : R)+2*(wordAdd w : R))*2^p*v^h*hv

/-- An edit list in odd-rank order may include adjacent ranks. Requiring its actual
output sites to be the word's sites rules out collisions and rank inversions. -/
theorem bidirectional_dyadic_prefix (w : List Bool) (es : List UnitEdit) (x : ℤ)
    (sites : oddSites w 0 = es.map UnitEdit.after) :
    let v := (3 : ZMod (2^w.length))⁻¹
    (x : ZMod (2^w.length)) = siteSum v (es.map UnitEdit.before) 0 + editSum v es 0 ↔
      ∃ y, follows w 1 x y := by
  intro v
  have hv : 3*v=1 := ZMod.coe_mul_inv_eq_one 3 ((by decide : Nat.Coprime 3 2).pow_right _)
  have h0 := sites_affine v hv w 0 0
  simp only [pow_zero, mul_one] at h0
  rw [← shifted_sites, ← sites, ← dyadic_prefix_iff_follows]
  constructor
  · intro hx
    rwa [hx]
  · intro eqn
    have unit : IsUnit (3 : ZMod (2^w.length)) :=
      (ZMod.isUnit_iff_coprime 3 _).mpr ((by decide : Nat.Coprime 3 2).pow_right _)
    have u : IsUnit ((wordMul w : ℤ) : ZMod (2^w.length)) := by
      rw [wordMul_eq, Int.cast_pow, Int.cast_ofNat]
      exact unit.pow _
    exact u.mul_left_cancel (add_right_cancel (eqn.trans h0.symm))

end Prefix

section Height

/-- Multiplication by the slope numerator visits every grid residue once per block. -/
theorem grid_residues_bijective (k s : ℕ) (hk : 0 < k) (cop : k.Coprime s) :
    Function.Bijective (fun i : Fin k => (⟨(i.val*s)%k, Nat.mod_lt _ hk⟩ : Fin k)) := by
  apply Function.Injective.bijective_of_finite
  intro i j hij
  have he : i.val*s ≡ j.val*s [MOD k] := congrArg Fin.val hij
  have h := Nat.ModEq.cancel_right_of_coprime cop he
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h)

/-- The rational chronological weight at the undisplaced odd position, in
geometric-grid coordinates. The drift and grid factors here are exact. -/
theorem mechanical_grid_weight (j k s blocks : ℕ) (hk : 0 < k) (hb : 0 < blocks) :
    let L := (blocks:ℝ)*(s*Real.log 2-k*Real.log 3)
    (2:ℝ)^(j*s/k)/3^j = Real.exp (j/((blocks:ℝ)*k)*L) *
      Real.exp (-(Real.log 2/k))^((j*s)%k) := by
  intro L
  have divmod : (((j*s/k:ℕ):ℝ)*k+((j*s%k:ℕ):ℝ)) = j*s := by
    have h : (j*s/k)*k + (j*s)%k = j*s := by
      simpa only [Nat.mul_comm k _] using Nat.div_add_mod (j*s) k
    exact_mod_cast h
  have hexp (a : ℝ) (ha : 0 < a) (n : ℕ) :
      a^n = Real.exp ((n:ℝ)*Real.log a) := by rw [Real.exp_nat_mul, Real.exp_log ha]
  rw [hexp 2 (by norm_num), hexp 3 (by norm_num), ← Real.exp_sub, ← Real.exp_nat_mul,
    ← Real.exp_add]
  congr 1
  dsimp only [L]
  have kh : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have bh : (blocks:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  linear_combination Real.log 2 * divmod

private theorem exponential_cap {u t : ℝ} (ht : t ≤ u) (hu : u < 1) :
    Real.exp t ≤ 1/(1-u) := by
  apply (Real.exp_le_exp.mpr ht).trans
  apply (le_div_iff₀ (by linarith)).2
  have h := Real.add_one_le_exp (-u)
  rw [Real.exp_neg] at h
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
  rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at this
  linarith

/-- Directed bounds on the entire geometric grid, including its endpoint correction. -/
theorem geometric_grid_bounds (k : ℕ) (hk : 0 < k) :
    let rate := Real.log 2 / k
    let r := Real.exp (-rate)
    let G := ∑ i : Fin k, r^(i : ℕ)
    1/(2*rate) ≤ G ∧ G ≤ 1/(2*rate)+1/2 := by
  intro l r G
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : 0 < l := div_pos (Real.log_pos (by norm_num)) hk'
  have hr : 0 < r := Real.exp_pos _
  have power : r^k = 1/2 := by
    dsimp [r,l]
    rw [← Real.exp_nat_mul, show (k:ℝ)*(-(Real.log 2/k)) = -Real.log 2 by field_simp,
      Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2), one_div]
  have geom : G*(1-r) = 1/2 := by
    dsimp only [G]
    rw [Fin.sum_univ_eq_sum_range (fun i => r^i), geom_sum_mul_neg, power]
    norm_num
  have hG : 0 ≤ G := Finset.sum_nonneg (by intros; exact (pow_pos hr _).le)
  have low : 1-r ≤ l := by
    have := Real.add_one_le_exp (-l)
    dsimp only [r]
    linarith
  have high : l ≤ (1+l)*(1-r) := by
    have h := Real.add_one_le_exp l
    have h' := mul_le_mul_of_nonneg_right h hr.le
    change (l+1)*Real.exp (-l) ≤ Real.exp l*Real.exp (-l) at h'
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    change l ≤ (1+l)*(1-Real.exp (-l))
    linarith
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [geom,mul_le_mul_of_nonneg_left low hG]
  · calc
      G ≤ (1+l)/(2*l) := by
        apply (le_div_iff₀ (by positivity)).2
        have h := congrArg (fun x : ℝ => l*x) geom
        nlinarith only [mul_le_mul_of_nonneg_left high hG, geom, h]
      _ = _ := by field_simp

/-- Multiply one geometric weight by the exact factor from moving that odd input. -/
noncomputable def movedWeight {ι : Type*} [DecidableEq ι] (edits : Finset ι) (right : ι → Bool)
    (g : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ edits then (if right i then 2*g i else g i/2) else g i

private theorem moved_sum_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (edits : Finset ι)
    (right : ι → Bool) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    (∑ i, g i) - edits.card/2 ≤ ∑ i, movedWeight edits right g i ∧
      ∑ i, movedWeight edits right g i ≤ (∑ i, g i) + edits.card := by
  classical
  have bounds (i : ι) :
      g i - (if i ∈ edits then (1:ℝ)/2 else 0) ≤ movedWeight edits right g i ∧
      movedWeight edits right g i ≤ g i + (if i ∈ edits then (1:ℝ) else 0) := by
    obtain ⟨h0,h1⟩ := hg i
    by_cases he : i ∈ edits
    · cases h : right i <;> simp [movedWeight, he, h] <;> constructor <;> linarith
    · simp [movedWeight, he]
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bounds i).1)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bounds i).2)
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    div_eq_mul_inv] at lower upper
  exact ⟨by linarith, by linarith⟩

/-- Reindex each base block by the geometric-grid residue. In that order
`phase` is the original odd rank divided by the total odd count. The result
allows either direction independently at every member of the edit set. -/
theorem bidirectional_geometric_interval (k blocks budget : ℕ) (hk : 0 < k)
    (edits : Finset (Fin blocks × Fin k)) (hb : edits.card ≤ budget)
    (right : Fin blocks × Fin k → Bool) (phase : Fin blocks × Fin k → ℝ)
    (hp : ∀ i, 0 ≤ phase i ∧ phase i ≤ 1)
    (ell L u : ℝ) (he : 0 < ell) (heL : ell ≤ L) (hLu : L ≤ u) (hu : u < 1) :
    let l := Real.log 2/k
    let g := fun i : Fin blocks × Fin k => Real.exp (-l)^(i.2 : ℕ)
    let G₀ := (blocks:ℝ)*(1/(2*l))
    let X := (∑ i, Real.exp (phase i*L)*movedWeight edits right g i)/(3*(Real.exp L-1))
    (G₀-budget/2)*(1-u)/(3*u) ≤ X ∧
      X ≤ (G₀+blocks/2+budget)/(3*ell*(1-u)) := by
  intro l g G₀ X
  have hL := he.trans_le heL
  have hU := hL.trans_le hLu
  have h1u : 0 < 1-u := by linarith
  have hex : 0 < Real.exp L-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hL)
  have elo : ell ≤ Real.exp L-1 := by linarith [Real.add_one_le_exp L]
  have ehi : (Real.exp L-1)*(1-u) ≤ u := by
    have := (le_div_iff₀ h1u).mp (exponential_cap hLu hu)
    linarith
  have hg (i) : 0 ≤ g i ∧ g i ≤ 1 := by
    have hl : 0 < l := div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast hk)
    exact ⟨(pow_pos (Real.exp_pos _) _).le, pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))⟩
  have gm := geometric_grid_bounds k hk
  have grid : (∑ i, g i) = (blocks:ℝ)*(∑ i : Fin k, Real.exp (-l)^(i:ℕ)) := by
    simp [g,Fintype.sum_prod_type]
  have hbud : (edits.card:ℝ) ≤ budget := by exact_mod_cast hb
  have mb := moved_sum_bounds edits right g hg
  rw [grid] at mb
  let S := ∑ i, Real.exp (phase i*L)*movedWeight edits right g i
  have wm (i) : 0 ≤ movedWeight edits right g i := by
    have := (hg i).1
    unfold movedWeight
    split <;> first | assumption | split <;> positivity
  have tn (i) : 0 ≤ phase i*L := mul_nonneg (hp i).1 hL.le
  have tl (i) : phase i*L ≤ u := (mul_le_of_le_one_left hL.le (hp i).2).trans hLu
  have sl : ∑ i, movedWeight edits right g i ≤ S :=
    Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (wm i) (Real.one_le_exp_iff.mpr (tn i))
  have su : S*(1-u) ≤ ∑ i, movedWeight edits right g i := by
    dsimp [S]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := (le_div_iff₀ h1u).mp (exponential_cap (tl i) hu)
    simpa only [mul_one, one_mul, mul_right_comm, mul_assoc, mul_left_comm, mul_comm]
      using mul_le_mul_of_nonneg_left h (wm i)
  have sn : 0 ≤ S := (Finset.sum_nonneg (fun i _ => wm i)).trans sl
  have glo := mul_le_mul_of_nonneg_left gm.1 (Nat.cast_nonneg (α := ℝ) blocks)
  have ghi := mul_le_mul_of_nonneg_left gm.2 (Nat.cast_nonneg (α := ℝ) blocks)
  change (blocks:ℝ)*(1/(2*l)) ≤ _ at glo
  change _ ≤ (blocks:ℝ)*(1/(2*l)+1/2) at ghi
  change (G₀-budget/2)*(1-u)/(3*u) ≤ S/(3*(Real.exp L-1)) ∧
    S/(3*(Real.exp L-1)) ≤ (G₀+blocks/2+budget)/(3*ell*(1-u))
  have lower : G₀-budget/2 ≤ S := by dsimp [G₀]; linarith [mb.1]
  have upper : S*(1-u) ≤ G₀+blocks/2+budget := by dsimp [G₀]; linarith [mb.2]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ ≤ S*(1-u)*(3*(Real.exp L-1)) := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ehi sn]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have nn : 0 ≤ G₀+blocks/2+budget := (mul_nonneg sn h1u.le).trans upper
    calc
      _ ≤ (G₀+blocks/2+budget)*(3*ell) := by nlinarith only [mul_le_mul_of_nonneg_right upper he.le]
      _ ≤ _ := by gcongr

end Height

section SphereWitness

open Collatz.Wave6.CycleForcingSphereGluing (FirstBelow)

/-- Replay only through the first strict crossing. The fuel counts ordinary steps. -/
def floorTrace (F : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, x => if x < F then some (0,x) else none
  | fuel+1, x => if x < F then some (0,x) else
      (floorTrace F fuel (Collatz.step x)).map (fun (t,y) => (t+1,y))

theorem floorTrace_sound {F fuel x t y : ℕ} (h : floorTrace F fuel x = some (t,y)) :
    FirstBelow F x t ∧ Collatz.iter t x = y := by
  induction fuel generalizing x t y with
  | zero =>
    by_cases lt : x < F
    · simp only [floorTrace,lt,ite_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simpa [FirstBelow,Collatz.iter] using lt
    · simp [floorTrace,lt] at h
  | succ n ih =>
    by_cases lt : x < F
    · simp only [floorTrace,lt,ite_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simpa [FirstBelow,Collatz.iter] using lt
    · simp only [floorTrace,lt,ite_false] at h
      cases prev : floorTrace F n (Collatz.step x) with
      | none => simp [prev] at h
      | some v =>
        rcases v with ⟨a,b⟩
        obtain ⟨⟨low,prior⟩,eqn⟩ := ih prev
        simp only [prev,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨⟨low, fun i => ?_⟩,eqn⟩
        refine Fin.cases (by simpa only [Fin.val_zero,Collatz.iter] using Nat.le_of_not_gt lt) ?_ i
        exact fun j => prior j

open Collatz.Wave5.CycleForcingLatticeAndGluing (giantK giantS)
open Collatz.Wave6.CycleForcingSphereGluing (InShiftedLattice IsMask bitValue centered_mask_iff)

def sphereStart : ℕ := 3105531192521262986938876377753816871997690142942290299

private def rightRanks : List ℕ := [5,6,10,15,23,25,30,46,47,49,54,63,64,71,75,83,88,90,92]

def earlyMoves : List (ℕ × Bool) := rightRanks.map (·,true) ++ [(96,false)]

def partnerMoves : List (ℕ × Bool) := ([
  2501927774235936615627432005,2458922146476669995186439006,2550920864503054539795552010,
  2550920864503054539795552015,2458922146476669995186439023,2458922146476669995186439025,
  2458922146476669995186439030,2501927774235936615627432046,2458922146476669995186439047,
  2458922146476669995186439049,2458922146476669995186439054,2550920864503054539795552063,
  2458922146476669995186439064,2458922146476669995186439071,2550920864503054539795552075,
  2458922146476669995186439083,2458922146476669995186439088,2458922146476669995186439090,
  2550920864503054539795552092] : List ℕ).map (·,false) ++ [(2452934683968818691459312096,true)]

private def slopeSite (j : ℕ) := j*giantS/giantK

def prescribedBits (n : ℕ) (moves : List (ℕ × Bool)) : List Bool :=
  let sites := (List.range (n+1)).map fun j =>
    let p := slopeSite j
    if (j,true) ∈ moves then p+1 else if (j,false) ∈ moves then p-1 else p
  (List.range n).map fun i => sites.contains i

def shortcutInputs : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => let odd := x%2=1
              decide odd :: shortcutInputs n (if odd then (3*x+1)/2 else x/2)

/-- The bounded start passes 154 prescribed bits. The next bit disagrees, and
the ordinary orbit subsequently crosses the floor at the stated time. -/
theorem projected_integer_replay :
    let moves := earlyMoves ++ partnerMoves
    3105531192521262986938876367792943026032072394566930231 ≤ sphereStart ∧
    sphereStart ≤ 3105531192521262986938876440975910103507601931926457126 ∧
    prescribedBits 154 moves = shortcutInputs 154 sphereStart ∧
    prescribedBits 155 moves ≠ shortcutInputs 155 sphereStart ∧
    FirstBelow (2^71) sphereStart 964 ∧ Collatz.iter 964 sphereStart = 1227814342645468349300 := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
  exact floorTrace_sound (fuel := 964) (by decide +kernel)

/-- The longest outgoing word in the mixed search, together with its integer replay. -/
theorem longest_projected_replay :
    let x := 3105531192521262986938876406566349854642267375293013099
    let moves := ([3,5,10,15,17,18,22,23,25,34,35,37,39,41,42,44,47,51,52,54,56,61,64,
      68,70,71,76,78,80,82,92,97,102] : List ℕ).map (·,true) ++
      ([84,91,96,100,101] : List ℕ).map (·,false)
    3105531192521262986938876367792943026032072394566930231 ≤ x ∧
    x ≤ 3105531192521262986938876440975910103507601931926457126 ∧
    prescribedBits 163 moves = shortcutInputs 163 x ∧
    prescribedBits 164 moves ≠ shortcutInputs 164 x ∧
    FirstBelow (2^71) x 907 ∧ Collatz.iter 907 x = 1344358033266568703224 := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
  exact floorTrace_sound (fuel := 907) (by decide +kernel)

def sphereChart : List (ℕ × Bool) :=
  earlyMoves ++ partnerMoves ++ ([217,218,220,222] : List ℕ).map (·,true)

/-- Integer representative of the chronological change in the full offset. -/
def sphereWeight (m : ℕ) (j : ℕ) : ℤ :=
  let move := sphereChart[j]?.getD (0,true)
  let p := slopeSite move.1
  let q := if move.2 then p+1 else p-1
  let delta : ZMod m := (2^q-2^p)*3^(60*giantK-1-move.1)
  delta.val

/-- A single-block offset C contributes C times this factor over the 60 repeats. -/
def repeatedBlockFactor (m : ℕ) : ZMod m :=
  let a := (3 : ZMod m)^giantK
  let b := (2 : ZMod m)^giantS
  ∑ j ∈ Finset.range 60, a^(59-j)*b^j

def norm41mod : ℕ := 128066994346319291041
def norm45mod : ℕ := 19882528939260416253406291

/-- The same 40 active displacements give lattice points at both moduli.
The length-44 chart assigns minus signs to its final four coordinates. -/
def ChartPoint (n m : ℕ) : Prop :=
  let v := fun j : Fin n => 2*bitValue (decide (j.val<40))-1
  repeatedBlockFactor m = 0 ∧
    (2:ZMod m)^(60*giantS) = 3^(60*giantK) ∧
    InShiftedLattice (fun j => sphereWeight m j.val) 0 m 1 v 1 0 ∧
    (∑ j, v j^2)+1 = (n:ℤ)+1

private theorem chartPoint_of_mask (n m : ℕ) (rep : repeatedBlockFactor m = 0)
    (det : (2:ZMod m)^(60*giantS) = 3^(60*giantK))
    (mask : IsMask (fun j : Fin n => sphereWeight m j.val) 0 m (fun j => decide (j.val<40))) :
    ChartPoint n m :=
  ⟨rep,det,(centered_mask_iff _ _ _ 1 (by decide) _).mpr mask,
    Collatz.Wave6.CycleForcingSphereGluing.centered_mask_norm _⟩

theorem projected_sphere_points : ChartPoint 40 norm41mod ∧ ChartPoint 44 norm45mod := by
  constructor <;> apply chartPoint_of_mask <;> first | unfold IsMask; decide +kernel | decide +kernel

end SphereWitness

section Cuts

open Collatz.Theory Collatz.Wave7.CycleForcingModLockedSphere
open Collatz.Wave6.CycleForcingSphereGluing
open Collatz.Wave5.CycleForcingLatticeAndGluing (circuitBits)
open Collatz.Wave1.AdelicSpectral.RationalWords

/-- The larger-signature ramp, with the first eight original circuits protected.
At 200 circuits the return arc moves one fall between circuit ten and eleven. -/
def extendedArc (small left : Bool) (last : ℕ) : List Circuit := Id.run do
  let front := (lockedArc small left 0).take 8
  let n := if small then (if left then 84 else 85) else 100
  let t := n-front.length
  let k := 960323097266207036440783078900790949
  let s := 1522076097743333607781100045449522888
  let spare := n*k-circuitOdds front-8*t
  let used := fun j => spare*(5^j-2^j)*2^(t-j)/(5^t-2^t)
  let steps := if left then n*s+1 else n*s-1
  let budget := steps-n*k-(front.map Circuit.fall).sum-2*(t-2)
  return front ++ (List.range t).map fun j =>
    ⟨8+(used (j+1)-used j),
      if j+1 = t then last else if j+2 = t then budget-last
      else if !small && !left && j == 1 then 3
      else if !small && !left && j == 2 then 1 else 2⟩

private def cutPow (m a n : ℕ) : ZMod m := Nat.powMod a n m

private theorem cutPow_eq (m a n : ℕ) : cutPow m a n = (a : ZMod m)^n := by
  simp [cutPow, Nat.powMod_def, ZMod.natCast_mod]

private def cutModArc (m : ℕ) : List Circuit → ZMod m × ZMod m
  | [] => (1,0)
  | c::cs =>
    let p := cutModArc m cs
    let a := cutPow m 3 c.rise
    (a*p.1, p.1*(a-cutPow m 2 c.rise)+cutPow m 2 (c.rise+c.fall)*p.2)

private theorem cutModArc_eq (m : ℕ) (cs : List Circuit) :
    cutModArc m cs = ((3 : ZMod m)^circuitOdds cs, (circuitOffset cs : ZMod m)) := by
  induction cs with
  | nil => simp [cutModArc, circuitOdds, circuitOffset]
  | cons c cs ih =>
    have h : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    simp [cutModArc, ih, cutPow_eq, circuitOdds, circuitOffset, Nat.cast_sub h, pow_add]

private theorem cutTransfer (cs : List Circuit) (x y : ℕ)
    (h : cutPow 385 2 (circuitSteps cs)*y =
      (cutModArc 385 cs).1*x + (cutModArc 385 cs).2) : ArcClosesMod 385 cs x y := by
  simpa only [cutPow_eq, cutModArc_eq, Nat.cast_ofNat, ArcClosesMod] using h

private theorem cutIncoming (L x d : ℕ)
    (pass : (Nat.powMod 2 L (3^d)*x+1) % 3^d = 0)
    (fail : (Nat.powMod 2 L (3^(d+1))*x+1) % 3^(d+1) ≠ 0) :
    IncomingDepth L x d := by
  have residue (m : ℕ) : (2^L*x+1)%m = (Nat.powMod 2 L m*x+1)%m := by
    have h : Nat.powMod 2 L m ≡ 2^L [MOD m] := by simp [Nat.ModEq,Nat.powMod_def]
    exact ((h.mul_right x).add_right 1).symm
  exact ⟨Nat.dvd_of_mod_eq_zero ((residue _).trans pass),
    fun h => fail ((residue _).symm.trans (Nat.mod_eq_zero_of_dvd h))⟩


/-- Actual outgoing shortcut digits through the odd valley after n circuits,
full modular transfer, exact arrival depth, and first ordinary floor crossing. -/
def AnchorPass (arc : List Circuit) (n incoming x target depth tick state : ℕ) : Prop :=
  let front := arc.take n
  let last := iter (circuitTicks front) x
  follows (circuitBits front) 1 x last ∧ last % 2 = 1 ∧
    ArcClosesMod 385 arc x target ∧ IncomingDepth incoming x depth ∧
    FirstBelow (2^71) x tick ∧ iter tick x = state

private theorem anchor_of_checks (arc : List Circuit) (n incoming x target d tick state : ℕ)
    (outgoing : follows (circuitBits (arc.take n)) 1 x (iter (circuitTicks (arc.take n)) x))
    (odd : iter (circuitTicks (arc.take n)) x % 2 = 1)
    (transfer : cutPow 385 2 (circuitSteps arc)*target =
      (cutModArc 385 arc).1*x+(cutModArc 385 arc).2)
    (pass : (Nat.powMod 2 incoming (3^d)*x+1) % 3^d = 0)
    (fail : (Nat.powMod 2 incoming (3^(d+1))*x+1) % 3^(d+1) ≠ 0)
    (crossing : FirstBelow (2^71) x tick ∧ iter tick x = state) :
    AnchorPass arc n incoming x target d tick state :=
  ⟨outgoing,odd,cutTransfer _ _ _ transfer,cutIncoming _ _ _ pass fail,crossing⟩

set_option maxRecDepth 4000 in
/-- Six full circuits at both anchors in the original 169-circuit chart. -/
theorem original_six_circuit_lift :
    AnchorPass (lockedArc true true 92113393839881473105812177824)
      6 119849895098472397631433255660 8723620828374765000947513855 4361807180014921177812491519
      74 250 1447131171784941773948 ∧
    AnchorPass (lockedArc true false 119849895098472397631433255660)
      6 92113393839881473105812177824 4361807180014921177812491519 8723620828374765000947513855
      74 329 1587803245282959728078 := by
  constructor <;> apply anchor_of_checks <;>
    first | exact (follows_iff _ _ _ _ (by decide)).mpr (by decide +kernel)
          | unfold FirstBelow; decide +kernel
          | decide +kernel


private def shiftInteriorFalls (word : List Circuit) (ids : List ℕ) : List Circuit :=
  word.zipIdx.map fun (c,i) =>
    ⟨c.rise,c.fall+(if i+1 ∈ ids then 1 else 0)-(if i ∈ ids then 1 else 0)⟩

/-- Move one fall from each listed zero-based circuit to its predecessor. -/
def fallRepairArc (left : Bool) (last : ℕ) : List Circuit :=
  shiftInteriorFalls (lockedArc true left last)
    (if left then [12,14,24,26] else [14,18,20,22,24,28,30])

/-- Refine circuits seven and eight, compensating their rises immediately in nine. -/
def eightRepairArc (left : Bool) (last : ℕ) : List Circuit :=
  let w := (lockedArc true left last).zipIdx.map fun (c,i) =>
    match i with
    | 6 => if left then ⟨2,2⟩ else ⟨1,3⟩
    | 7 => if left then ⟨1,2⟩ else ⟨1,1⟩
    | 8 => if left then ⟨21,2⟩ else ⟨22,2⟩
    | _ => c
  shiftInteriorFalls w (if left then [10,12,14,16,20,22] else [10,14,16,18,20,24,26])

set_option maxRecDepth 4000 in
/-- Original signature and outgoing digits, with explicit interior fall repairs. -/
theorem flexible_six_circuit_lift :
    AnchorPass (fallRepairArc true 114508399515090426250130418054)
      6 89506909883436945550723255494 4626085667899277789457136127 2313042829259390849035590911
      76 251 2302215870589994729582 ∧
    AnchorPass (fallRepairArc false 89506909883436945550723255494)
      6 114508399515090426250130418054 2313042829259390849035590911 4626085667899277789457136127
      76 364 1920355146962209256032 := by
  constructor <;> apply anchor_of_checks <;>
    first | exact (follows_iff _ _ _ _ (by decide)).mpr (by decide +kernel)
          | unfold FirstBelow; decide +kernel
          | decide +kernel

set_option maxRecDepth 4000 in
/-- The same bounded anchors satisfy the refined eight-circuit chart at the original signature. -/
theorem flexible_eight_circuit_lift :
    AnchorPass (eightRepairArc true 114508399515090426250130418054)
      8 89506909883436945550723255494 4626085667899277789457136127 2313042829259390849035590911
      76 251 2302215870589994729582 ∧
    AnchorPass (eightRepairArc false 89506909883436945550723255494)
      8 114508399515090426250130418054 2313042829259390849035590911 4626085667899277789457136127
      76 364 1920355146962209256032 := by
  constructor <;> apply anchor_of_checks <;>
    first | exact (follows_iff _ _ _ _ (by decide)).mpr (by decide +kernel)
          | unfold FirstBelow; decide +kernel
          | decide +kernel

set_option maxRecDepth 4000 in
/-- Eight full circuits at both anchors and two exact 77-digit arrivals. -/
theorem extended_169_eight_circuit_lift :
    AnchorPass (extendedArc true true 40342452728191714688115404983838557800)
      8 34635474575718581372314753662132724446 6048267429846337391394667007 3024133712090385789528366335
      77 337 1857697487402475597499 ∧
    AnchorPass (extendedArc true false 34635474575718581372314753662132724446)
      8 40342452728191714688115404983838557800 3024133712090385789528366335 6048267429846337391394667007
      77 509 2122851031417216439939 := by
  constructor <;> apply anchor_of_checks <;>
    first | exact (follows_iff _ _ _ _ (by decide)).mpr (by decide +kernel)
          | unfold FirstBelow; decide +kernel
          | decide +kernel

set_option maxRecDepth 4000 in
/-- Eight full circuits at both anchors and two exact 76-digit arrivals. -/
theorem extended_200_eight_circuit_lift :
    AnchorPass (extendedArc false true 43286956699318147481193808252084935434)
      8 45913258092277593301181447730424988913 3520015031793667009748040703 1760007508415954226417188351
      76 280 1183779379221038887108 ∧
    AnchorPass (extendedArc false false 45913258092277593301181447730424988913)
      8 43286956699318147481193808252084935434 1760007508415954226417188351 3520015031793667009748040703
      76 472 2166832716683262094879 := by
  constructor <;> apply anchor_of_checks <;>
    first | exact (follows_iff _ _ _ _ (by decide)).mpr (by decide +kernel)
          | unfold FirstBelow; decide +kernel
          | decide +kernel

private def raisedSlopes : List Circuit → ℕ → ℕ → Bool
  | [], _, _ => true
  | c :: cs, k, f =>
    decide (12*f ≤ 7*k ∧ 0 < c.rise ∧ 0 < c.fall) &&
      raisedSlopes cs (k+c.rise) (f+c.fall)

/-- Signature and the weak rise/fall slope at every circuit entrance. -/
def RampSignature (cs : List Circuit) (n k s : ℕ) : Prop :=
  cs.length = n ∧ circuitOdds cs = n*k ∧
    circuitSteps cs = s ∧ raisedSlopes cs 0 0 = true

/-- Both halves retain the selected totals and have positive falls and rises. -/
theorem extended_arc_signatures :
    let s := 1522076097743333607781100045449522888
    let k := 960323097266207036440783078900790949
    RampSignature (extendedArc true true 40342452728191714688115404983838557800) 84 k (84*s+1) ∧
    RampSignature (extendedArc true false 34635474575718581372314753662132724446) 85 k (85*s-1) ∧
    RampSignature (extendedArc false true 43286956699318147481193808252084935434) 100 k (100*s+1) ∧
    RampSignature (extendedArc false false 45913258092277593301181447730424988913) 100 k (100*s-1) := by
  dsimp only
  unfold RampSignature
  decide +kernel


/-- The internal repairs leave both original signatures intact and satisfy
the prefix slope bound at every entrance. -/
theorem flexible_arc_signatures :
    let k := 2438425051595107335801557824
    let s := 3864812267597295609689840565
    RampSignature (fallRepairArc true 114508399515090426250130418054) 84 k (84*s+1) ∧
    RampSignature (fallRepairArc false 89506909883436945550723255494) 85 k (85*s-1) ∧
    RampSignature (eightRepairArc true 114508399515090426250130418054) 84 k (84*s+1) ∧
    RampSignature (eightRepairArc false 89506909883436945550723255494) 85 k (85*s-1) := by
  dsimp only
  unfold RampSignature
  decide +kernel

end Cuts

end Collatz.Wave8.CycleForcingOrderEightRepair

#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.coupled_pair_identity
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.coupled_quotient
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.coupled_component_residue
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.coupled_component_iff
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.coupled_offset_difference
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.coupled_distinct_types
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.chart_component_gcd
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.chart_primitive
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.chart_pair_transfer
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.chart_valley_floor
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.chart_chronological_quotient
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.bidirectional_dyadic_prefix
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.grid_residues_bijective
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.mechanical_grid_weight
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.geometric_grid_bounds
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.bidirectional_geometric_interval
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.floorTrace_sound
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.projected_integer_replay
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.longest_projected_replay
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.projected_sphere_points
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.original_six_circuit_lift
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.flexible_six_circuit_lift
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.flexible_eight_circuit_lift
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.extended_169_eight_circuit_lift
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.extended_200_eight_circuit_lift
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.extended_arc_signatures
#print axioms Collatz.Wave8.CycleForcingOrderEightRepair.flexible_arc_signatures
