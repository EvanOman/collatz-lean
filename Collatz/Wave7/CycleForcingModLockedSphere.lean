import Collatz.Wave6.CycleForcingSphereGluing
import Collatz.Theory.FourierAndRenewal

/-! Exponent locking, rational circuit repair, and a height-constrained affine decoder. -/

namespace Collatz.Wave7.CycleForcingModLockedSphere

open Collatz.Theory
open Collatz.Wave6.CycleForcingSphereGluing

open Collatz.Wave1.AdelicSpectral.RationalWords

/-- Each right-hand token chooses between the disjoint pairs 10 and 01. -/
def switchWord {n : ℕ} (bits : Fin n → Bool) : List (Bool ⊕ Fin n) → List Bool
  | [] => []
  | .inl b :: cs => b :: switchWord bits cs
  | .inr i :: cs => (!bits i) :: bits i :: switchWord bits cs

/-- Chronological dyadic inverse sum, starting with p steps and h odd inputs consumed. -/
def inverseSum {R : Type*} [CommRing R] (v : R) : List Bool → ℕ → ℕ → R
  | [], _, _ => 0
  | false :: bs, p, h => inverseSum v bs (p+1) h
  | true :: bs, p, h => -(2^p*v^(h+1)) + inverseSum v bs (p+1) (h+1)

/-- Coefficients of a movable pair starting at position p after h odd inputs.
Repeated labels sum their contributions. -/
def moveCoeff {n : ℕ} {R : Type*} [CommRing R] (v : R) (i : Fin n) :
    List (Bool ⊕ Fin n) → ℕ → ℕ → R
  | [], _, _ => 0
  | .inl false :: cs, p, h => moveCoeff v i cs (p+1) h
  | .inl true :: cs, p, h => moveCoeff v i cs (p+1) (h+1)
  | .inr j :: cs, p, h => (if j = i then -(2^p*v^(h+1)) else 0) +
      moveCoeff v i cs (p+2) (h+1)

private theorem inverse_affine {R : Type*} [CommRing R] (v : R) (hv : 3*v=1)
    (w : List Bool) (p h : ℕ) :
    (wordMul w : R)*inverseSum v w p h + (wordAdd w : R)*2^p*v^h = 0 := by
  induction w generalizing p h with
  | nil => simp [wordMul,wordAdd,inverseSum]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [wordMul,wordAdd,inverseSum,Int.cast_mul,Int.cast_ofNat]
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using ih (p+1) h
    | true =>
      have e := ih (p+1) (h+1)
      simp only [wordMul,wordAdd,inverseSum,Int.cast_mul,Int.cast_add,Int.cast_ofNat,pow_succ] at e ⊢
      linear_combination 3*e - ((wordMul w : R)+2*(wordAdd w : R))*2^p*v^h*hv

private theorem inverse_switch_sum {n : ℕ} {R : Type*} [CommRing R] (v : R)
    (bits : Fin n → Bool) (cs : List (Bool ⊕ Fin n)) (p h : ℕ) :
    inverseSum v (switchWord bits cs) p h =
      inverseSum v (switchWord (fun _ => false) cs) p h +
        ∑ i, moveCoeff v i cs p h * (if bits i then 1 else 0) := by
  induction cs generalizing p h with
  | nil => simp [switchWord,inverseSum,moveCoeff]
  | cons c cs ih =>
    rcases c with b | j
    · cases b
      · exact ih (p+1) h
      · simp only [switchWord,inverseSum,moveCoeff]; rw [ih]; ring
    · have split : (∑ i, (if j = i then -(2^p*v^(h+1)) else 0) *
          (if bits i then (1:R) else 0)) =
          -(2^p*v^(h+1))*(if bits j then 1 else 0) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij.symm]
        · simp
      cases e : bits j <;>
        simp only [switchWord, e, Bool.not_true, Bool.not_false, inverseSum, moveCoeff,
          add_mul, Finset.sum_add_distrib, split, Bool.false_eq_true, ite_false, ite_true,
          mul_one, mul_zero, Nat.add_assoc] <;>
        rw [ih] <;> ring

private theorem order_five : orderOf (2 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < 4)).2
  refine ⟨by decide, ?_⟩
  intro m hm hp
  interval_cases m <;> decide

private theorem lock_one (t r h : ℕ) :
    (∃ e : ℕ, (2 : ZMod (3^(t+1)))^e = 2^r ∧ (2 : ZMod 5)^e = 2^h) ↔
    r ≡ h [MOD 2] := by
  let n := 2*3^t
  have ord₃ : orderOf (2 : ZMod (3^(t+1))) = n := by
    simpa [syrPeriod,n] using orderOf_two_zmod_three_pow (Nat.succ_pos t)
  have fin₃ : IsOfFinOrder (2 : ZMod (3^(t+1))) :=
    orderOf_ne_zero_iff.mp (by rw [ord₃]; dsimp [n]; positivity)
  have fin₅ : IsOfFinOrder (2 : ZMod 5) := orderOf_ne_zero_iff.mp (by rw [order_five]; decide)
  have gcd : Nat.gcd n 4 = 2 := by
    change Nat.gcd (2*3^t) (2*2) = 2
    rw [Nat.gcd_mul_left, (show Nat.Coprime (3^t) 2 from
      (by decide : Nat.Coprime 3 2).pow_left t).gcd_eq_one]
  simp_rw [fin₃.pow_eq_pow_iff_modEq, fin₅.pow_eq_pow_iff_modEq, ord₃, order_five]
  constructor
  · rintro ⟨e, h₁, h₂⟩
    exact (h₁.of_dvd (show 2 ∣ n from dvd_mul_right ..)).symm.trans (h₂.of_dvd (by decide))
  · intro hpar
    rw [← gcd] at hpar
    exact ⟨_, (Nat.chineseRemainder' hpar).property⟩

/-- For any number of independently movable exponents and any joint mod-five
arc test, solvability reduces exactly to one parity check per exponent and the
arc test on the chosen mod-four phases. Exponent budgets are a further constraint. -/
theorem multi_tail_mod_five_lock {n : ℕ} (t r : Fin n → ℕ)
    (close : (Fin n → ZMod 5) → Prop) :
    (∃ e : Fin n → ℕ, (∀ i, (2 : ZMod (3^(t i+1)))^(e i) = 2^(r i)) ∧
      close (fun i => 2^(e i))) ↔
    ∃ h : Fin n → Fin 4, (∀ i, r i ≡ (h i).val [MOD 2]) ∧ close (fun i => 2^(h i).val) := by
  classical
  constructor
  · rintro ⟨e, hr, hc⟩
    let h (i : Fin n) : Fin 4 := ⟨e i % 4, Nat.mod_lt _ (by decide)⟩
    have phase (i) : (2 : ZMod 5)^(e i) = 2^(h i).val := by
      dsimp [h]
      rw [← order_five, pow_mod_orderOf]
    exact ⟨h, fun i => (lock_one _ _ _).mp ⟨e i, hr i, phase i⟩,
      (funext phase) ▸ hc⟩
  · rintro ⟨h, hr, hc⟩
    choose e ht hp using fun i => (lock_one _ _ _).mpr (hr i)
    exact ⟨e, ht, (funext hp) ▸ hc⟩

/-- The canonical prefix representative. For internal odd-bit switches, a
switch at odd index j and dyadic position p has coefficient -2^p/3^(j+1)
in the residue ring modulo 2^d. -/
def prefixRepresentative {n : ℕ} (d : ℕ) (origin : ℤ) (u : Fin n → ℤ)
    (z : Fin n → ℤ) : ℤ := (origin + ∑ i, u i*z i) % 2^d

/-- The height-window representative with the chronological switch coefficients
satisfies the actual word's dyadic affine equation. If d is the word length,
this is its full shortcut prefix congruence. -/
theorem switch_prefix_affine {n : ℕ} (d : ℕ) (cs : List (Bool ⊕ Fin n)) (b : Fin n → Bool) :
    let v := (3 : ZMod (2^d))⁻¹
    let w := switchWord b cs
    let base := inverseSum v (switchWord (fun _ => false) cs) 0 0
    let u := fun i => moveCoeff v i cs 0 0
    let r := prefixRepresentative d base.val (fun i => (u i).val) (fun i => bitValue (b i))
    (wordMul w : ZMod (2^d)) * (r : ZMod (2^d)) + (wordAdd w : ZMod (2^d)) = 0 := by
  let v := (3 : ZMod (2^d))⁻¹
  have hv : 3*v=1 := ZMod.coe_mul_inv_eq_one 3 ((by decide : Nat.Coprime 3 2).pow_right d)
  have hk := inverse_affine v hv (switchWord b cs) 0 0
  have hm (x : ℤ) : ((x % (2:ℤ)^d : ℤ) : ZMod (2^d)) = x := by
    simpa using ZMod.intCast_mod x (2^d)
  have bit (i : Fin n) : ((bitValue (b i) : ℤ) : ZMod (2^d)) = (if b i then 1 else 0) := by
    cases b i <;> simp [bitValue]
  simp only [pow_zero,mul_one,inverse_switch_sum v b cs 0 0] at hk
  dsimp only
  simpa only [prefixRepresentative,hm,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,bit] using hk

/-- At full prefix length the dyadic zero criterion is equivalent to actually
following the word, with integer start and integer end. -/
theorem dyadic_prefix_iff_follows (w : List Bool) (x : ℤ) :
    (wordMul w : ZMod (2^w.length)) * (x : ZMod (2^w.length)) +
      (wordAdd w : ZMod (2^w.length)) = 0 ↔ ∃ y : ℤ, follows w 1 x y := by
  rw [← Int.cast_mul, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp_rw [follows_iff w 1 x _ (by decide), mul_one]
  push_cast
  exact ⟨fun ⟨y,hy⟩ => ⟨y,hy.symm⟩, fun ⟨y,hy⟩ => ⟨y,hy.symm⟩⟩

/-- Inclusive window for the unique dyadic representative and a finite forward
check on the ordinary Collatz clock. -/
def prefixWindow {n : ℕ} (d ticks : ℕ) (origin L U : ℤ) (u z : Fin n → ℤ) : Prop :=
  let R := prefixRepresentative d origin u z
  L ≤ R ∧ R ≤ U ∧ ∀ j ≤ ticks, L ≤ (Collatz.iter j R.toNat : ℤ)

/-- A marker-one, residue-zero lattice point in the closed ball of squared
radius n+1 decodes uniquely, including its height and forward-floor tests.
The odd-coordinate norm bound forces the signs without a sign hypothesis. -/
theorem prefix_constrained_sphere_bijection {n : ℕ} (w u : Fin n → ℤ)
    (T M Q origin L U : ℤ) (hQ : Q ≠ 0) (d ticks : ℕ) (v : Fin n → ℤ) :
    (InShiftedLattice w T M Q v 1 0 ∧ (∑ i, v i^2) + 1 ≤ (n : ℤ)+1 ∧
      prefixWindow d ticks origin L U u (fun i => (v i+1)/2)) ↔
    ∃! b : Fin n → Bool, IsMask w T M b ∧ (∀ i, v i = 2*bitValue (b i)-1) ∧
      prefixWindow d ticks origin L U u (fun i => bitValue (b i)) := by
  classical
  have decode (b : Fin n → Bool) (hb : ∀ i, v i = 2*bitValue (b i)-1) :
      (fun i => (v i+1)/2) = (fun i => bitValue (b i)) := by
    funext i
    rw [hb i]
    omega
  constructor
  · rintro ⟨hm, hnorm, hw⟩
    have copy := hm
    obtain ⟨z, _, hz, _⟩ := copy
    have pos (i) : 0 ≤ v i^2-1 := by
      have odd := hz i
      have nz : v i ≠ 0 := by omega
      have := sq_pos_of_ne_zero nz
      omega
    have total : (∑ i, (v i^2-1)) ≤ 0 := by
      simpa [Finset.sum_sub_distrib] using (show (∑ i, v i^2) - (n:ℤ) ≤ 0 by omega)
    have signs (i) : v i = -1 ∨ v i = 1 := by
      have bound := (Finset.single_le_sum (f := fun j => v j^2-1)
        (fun j _ => pos j) (Finset.mem_univ i)).trans total
      have nz := pos i
      by_contra! h
      rcases lt_trichotomy (v i) 0 with h'|h'|h'
      · have : v i ≤ -2 := by omega
        nlinarith [mul_nonneg (show 0 ≤ -v i-2 by omega) (show 0 ≤ -v i+2 by omega)]
      · rw [h'] at nz; norm_num at nz
      · have : 2 ≤ v i := by omega
        nlinarith [mul_nonneg (show 0 ≤ v i-2 by omega) (show 0 ≤ v i+2 by omega)]
    obtain ⟨b, ⟨sol, coord⟩, unique⟩ :=
      (shifted_sphere_bijection w T M Q hQ v).mp ⟨hm,signs⟩
    exact ⟨b, ⟨sol, coord, decode b coord ▸ hw⟩, fun c hc => unique c ⟨hc.1,hc.2.1⟩⟩
  · rintro ⟨b, ⟨sol, coord, hw⟩, _⟩
    have mem := (centered_mask_iff w T M Q hQ b).mpr sol
    have norm := centered_mask_norm b
    exact ⟨(funext coord) ▸ mem, (funext coord) ▸ norm.le, (decode b coord) ▸ hw⟩


open Collatz.Wave5.CycleForcingLatticeAndGluing (giantK giantS giant_power_gap)

/-- Boundary displacement of the odd-count prefix at the odd-numbered cuts. -/
def shiftRise : ℕ := 9709293824

def pairDen (A B : ℤ) := (B-A)*(B^2+A^2)*
  (B^20+B^15*A^5+B^10*A^10+B^5*A^15+A^20)

def phi25 (A B : ℤ) := B^20+B^15*A^5+B^10*A^10+B^5*A^15+A^20

def evenQuot (A B : ℤ) := A^2+A*B+B^2

/-- Homogenized short polynomial in ascending powers of its second argument. -/
def form {R : Type*} [CommRing R] (A B : R) : List ℤ → R
  | [] => 0
  | c::cs => c*A^cs.length+B*form A B cs

def oddCoeffs : List ℤ := [2,0,0,0,-1,2,0,0,0,-1,2,0,0,0,-1,2,0,0,0,0,1]

def pairNum (A B U V : ℤ) := U*phi25 A B*evenQuot A B +
  V*(B^2+A^2)*form A B oddCoeffs

def evenTerm (k q : ℕ) : ℤ := 3^(k-q)*((3:ℤ)^(k+q)-2^(k+q))
def oddTerm (k q : ℕ) (b : ℤ) : ℤ := 2^7*b*((3:ℤ)^(k-q)-2^(k-q))

open Collatz.Wave5.CycleForcingLatticeAndGluing (giantK giantS)

/-- The protected prefixes and ratio-5/2 rise allocation of the Wave 6F twin ramps.
The two terminal falls share their half's entire remaining fall budget. -/
def lockedArc (small left : Bool) (last : ℕ) : List Circuit := Id.run do
  let front : List Circuit := match small, left with
    | true, true => [⟨9,1⟩,⟨2,1⟩,⟨2,1⟩,⟨2,2⟩,⟨1,2⟩]
    | true, false => [⟨8,2⟩,⟨8,2⟩,⟨9,2⟩,⟨9,2⟩,⟨10,2⟩]
    | false, true => [⟨10,1⟩,⟨2,1⟩,⟨2,1⟩,⟨2,1⟩,⟨1,3⟩]
    | false, false => [⟨9,2⟩,⟨9,2⟩,⟨11,2⟩,⟨11,2⟩,⟨12,2⟩]
  let n := if small then (if left then 84 else 85) else 100
  let t := n - front.length
  let spare := n*giantK - circuitOdds front - 8*t
  let used := fun j => spare*(5^j-2^j)*2^(t-j)/(5^t-2^t)
  let steps := if left then n*giantS+1 else n*giantS-1
  let budget := steps - n*giantK - (front.map Circuit.fall).sum - 2*(t-2)
  return front ++ (List.range t).map fun j =>
    ⟨8 + (used (j+1) - used j),
     if j+1 = t then last else if j+2 = t then budget-last else 2⟩

/-- The full cross-multiplied transfer in the residue ring. -/
def ArcClosesMod (m : ℕ) (cs : List Circuit) (x y : ℕ) : Prop :=
  (2 : ZMod m)^circuitSteps cs*y = 3^circuitOdds cs*x + (circuitOffset cs : ℕ)

private def fastPow (m a n : ℕ) : ZMod m := Nat.powMod a n m

private theorem fastPow_eq (m a n : ℕ) : fastPow m a n = (a : ZMod m)^n := by
  simp [fastPow, Nat.powMod_def, ZMod.natCast_mod]

private def fastArc (m : ℕ) : List Circuit → ZMod m × ZMod m
  | [] => (1,0)
  | c::cs =>
    let p := fastArc m cs
    let a := fastPow m 3 c.rise
    (a*p.1, p.1*(a-fastPow m 2 c.rise)+fastPow m 2 (c.rise+c.fall)*p.2)

private theorem fastArc_eq (m : ℕ) (cs : List Circuit) :
    fastArc m cs = ((3 : ZMod m)^circuitOdds cs, (circuitOffset cs : ZMod m)) := by
  induction cs with
  | nil => simp [fastArc, circuitOdds, circuitOffset]
  | cons c cs ih =>
    have h : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    simp [fastArc, ih, fastPow_eq, circuitOdds, circuitOffset, Nat.cast_sub h, pow_add]

private theorem certifyArc (cs : List Circuit) (x y : ℕ)
    (h : fastPow 385 2 (circuitSteps cs)*y =
      (fastArc 385 cs).1*x + (fastArc 385 cs).2) : ArcClosesMod 385 cs x y := by
  simpa only [fastPow_eq, fastArc_eq, Nat.cast_ofNat, ArcClosesMod] using h

/-- Both full transfers pass modulo 385 on each reported pair of arcs. -/
theorem locked_full_transfers :
    ArcClosesMod 385 (lockedArc true true 116304423236851285388687106120)
      185860342194386176769112575 92930171091276645642067199 ∧
    ArcClosesMod 385 (lockedArc true false 91578984097013431374331115700)
      92930171091276645642067199 185860342194386176769112575 ∧
    ArcClosesMod 385 (lockedArc false true 132973203035519997018134019240)
      706125635886882511060892671 353062817922452693049884159 ∧
    ArcClosesMod 385 (lockedArc false false 92808208508247183434644649839)
      353062817922452693049884159 706125635886882511060892671 := by
  refine ⟨certifyArc _ _ _ ?_, certifyArc _ _ _ ?_, certifyArc _ _ _ ?_,
    certifyArc _ _ _ ?_⟩ <;> decide +kernel

private theorem incoming_of_powMod (L x d : ℕ)
    (pass : (Nat.powMod 2 L (3^d)*x+1) % 3^d = 0)
    (fail : (Nat.powMod 2 L (3^(d+1))*x+1) % 3^(d+1) ≠ 0) :
    IncomingDepth L x d := by
  have residue (m : ℕ) : (2^L*x+1)%m = (Nat.powMod 2 L m*x+1)%m := by
    have h : Nat.powMod 2 L m ≡ 2^L [MOD m] := by simp [Nat.ModEq,Nat.powMod_def]
    exact ((h.mul_right x).add_right 1).symm
  exact ⟨Nat.dvd_of_mod_eq_zero ((residue _).trans pass),
    fun h => fail ((residue _).symm.trans (Nat.mod_eq_zero_of_dvd h))⟩

/-- Exact ternary arrival depths at the two independently movable cuts of the
169- and 200-circuit witnesses, in order x,y for each signature. -/
theorem locked_arrival_depths :
    IncomingDepth 91578984097013431374331115700 185860342194386176769112575 71 ∧
    IncomingDepth 116304423236851285388687106120 92930171091276645642067199 71 ∧
    IncomingDepth 92808208508247183434644649839 706125635886882511060892671 70 ∧
    IncomingDepth 132973203035519997018134019240 353062817922452693049884159 70 := by
  refine ⟨incoming_of_powMod _ _ _ ?_ ?_, incoming_of_powMod _ _ _ ?_ ?_,
    incoming_of_powMod _ _ _ ?_ ?_, incoming_of_powMod _ _ _ ?_ ?_⟩ <;> decide +kernel

/-- First ordinary floor crossings, including the four exact states. -/
theorem locked_first_floor_crossings :
    FirstBelow (2^71) 185860342194386176769112575 301 ∧
    iter 301 185860342194386176769112575 = 1802169269100605267506 ∧
    FirstBelow (2^71) 92930171091276645642067199 256 ∧
    iter 256 92930171091276645642067199 = 1873027407861520541432 ∧
    FirstBelow (2^71) 706125635886882511060892671 163 ∧
    iter 163 706125635886882511060892671 = 2277522662388728811850 ∧
    FirstBelow (2^71) 353062817922452693049884159 356 ∧
    iter 356 353062817922452693049884159 = 2084430057305798037701 := by
  unfold FirstBelow
  decide +kernel

private theorem form_cast (m : ℕ) (A B : ℤ) (cs : List ℤ) :
    ((form A B cs : ℤ) : ZMod m) = form (A : ZMod m) (B : ZMod m) cs := by
  induction cs with
  | nil => simp [form]
  | cons c cs ih => simp [form, ih]

/-- After removing the degree-154 homogeneous factor, every prime of the
remaining denominator through fifty million divides the numerator as well.
The five prime factors here are 17, 151, 11551, 12251 and 329009. -/
theorem unequal_quotient_prime_product :
    let A := ((3 : ℤ)^giantK)^2
    let b := (2 : ℤ)^giantS
    let B := b^2
    (119515648016030003 : ℤ) ∣ pairDen A B ∧
      (119515648016030003 : ℤ) ∣ pairNum A B (evenTerm giantK shiftRise)
        (oddTerm giantK shiftRise b) := by
  let m := 119515648016030003
  constructor <;> apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  · simp only [pairDen, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat]
    decide +kernel
  · simp only [pairNum, phi25, evenQuot, evenTerm, oddTerm, Int.cast_mul,
      Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, form_cast]
    decide +kernel


private def ef (j : ℕ) : ℕ := if j%4 = 1 ∨ j%4 = 2 then 1 else 0
private def ofl (j : ℕ) : ℕ := if j%25 ∈ [0,1,2,3,19] then 1 else 0

private def ew (j : ℕ) : ℤ := 2^ef j
private def ow (j : ℕ) : ℤ := 2^ofl j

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

/-- The 100-pair transfer offset at a normalized even cut. -/
def pairOffset (A B U V : ℤ) (j : ℕ) :=
  U*mom ew A B 100 j + V*mom ow A B 100 j

/-- The degree-144 factor of Wave 6 multiplied by the two additional forms of
degrees two and eight. -/
def factor154 (a b : ℤ) := Collatz.Wave6.Repair.commonFactor a b *
  ((b^2+a^2)*(b^8+b^6*a^2+b^4*a^4+b^2*a^6+a^8))

private theorem factor_den {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    b^200-a^200 = factor154 a b * pairDen (a^2) (b^2) ∧
    b^154 < 4*factor154 a b := by
  obtain ⟨hd, _, hf⟩ := Collatz.Wave6.Repair.repaired_quotient ha hab
  have hb := ha.trans hab
  let F := Collatz.Wave6.Repair.commonFactor a b
  have hF : 0 < F := by
    change b^144 < 4*F at hf
    have := pow_pos hb 144
    omega
  constructor
  · rw [hd]
    unfold factor154 Collatz.Wave6.Repair.quotientD pairDen
    ring
  · have hg : b^10 ≤ (b^2+a^2)*(b^8+b^6*a^2+b^4*a^4+b^2*a^6+a^8) := by
      rw [show b^10=b^2*b^8 by ring]
      apply mul_le_mul (by linarith [sq_nonneg a]) _ (by positivity) (by positivity)
      linarith [show 0 ≤ b^6*a^2 by positivity, show 0 ≤ b^4*a^4 by positivity,
        show 0 ≤ b^2*a^6 by positivity, show 0 ≤ a^8 by positivity]
    have h := lt_of_lt_of_le (mul_lt_mul_of_pos_right hf (pow_pos hb 10))
      (mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*F by positivity))
    calc b^154 = b^144*b^10 := by ring
         _ < _ := by simpa only [factor154, F, mul_assoc] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3600000 in
private theorem odd_short (A B : ℤ) :
    mom ow A B 25 0 = (B^4+B^3*A+B^2*A^2+B*A^3+A^4)*form A B oddCoeffs := by
  norm_num [mom, ow, ofl, oddCoeffs, form, List.mem_cons, List.length_cons]
  ring

/-- Exact cancellation before evaluating the powers of two and three.
The two coefficients may vary independently and include unequal rises. -/
theorem unequal_pair_quotient {a b : ℤ} (ha : 0 < a) (hab : a < b) (U V : ℤ) :
    b^200-a^200 = factor154 a b * pairDen (a^2) (b^2) ∧
    pairOffset (a^2) (b^2) U V 0 = factor154 a b * pairNum (a^2) (b^2) U V ∧
    b^154 < 4*factor154 a b := by
  let A := a^2
  let B := b^2
  let F := factor154 a b
  have pos : 0 < A := sq_pos_of_pos ha
  have lt : A < B := pow_lt_pow_left₀ hab ha.le (by decide)
  obtain ⟨hd,size⟩ := factor_den ha hab
  have den : B^100-A^100 = F*pairDen A B := by
    simpa only [A,B,← pow_mul] using hd
  have pe (j) : ew (j+4) = ew j := by simp [ew,ef]
  have po (j) : ow (j+25) = ow j := by simp [ow,ofl]
  have ce := mom_cross pe (fun j => by simp [ew,ef,Nat.add_mod]) A B
  have co := mom_cross po (fun j => by simp [ow,ofl,Nat.add_mod]) A B
  have se : mom ew A B 4 0 = (B+A)*evenQuot A B := by
    norm_num [mom,ew,ef,evenQuot]; ring
  rw [den,se] at ce
  rw [den,odd_short] at co
  have ne (h : ℕ) (nz : h ≠ 0) : B^h-A^h ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_left₀ lt pos.le nz)).ne'
  have e : mom ew A B 100 0 = F*(phi25 A B*evenQuot A B) := by
    apply mul_left_cancel₀ (ne 4 (by decide))
    rw [ce]
    unfold pairDen phi25; ring
  have o : mom ow A B 100 0 = F*((B^2+A^2)*form A B oddCoeffs) := by
    apply mul_left_cancel₀ (ne 25 (by decide))
    rw [co]
    unfold pairDen; ring
  refine ⟨hd, ?_, size⟩
  change U*mom ew A B 100 0+V*mom ow A B 100 0 = F*pairNum A B U V
  rw [e,o]; unfold pairNum; ring


private theorem flagBounds (j : ℕ) : 1 ≤ ew j ∧ ew j ≤ 2 ∧ 1 ≤ ow j ∧ ow j ≤ 2 := by
  unfold ew ow ef ofl
  split_ifs <;> decide

private theorem moment_lower (w : ℕ → ℤ) (hw : ∀ j, 1 ≤ w j)
    {A B : ℤ} (ha : 0 < A) (hlt : A < B) (n j : ℕ) :
    B^n-A^n ≤ (B-A)*mom w A B n j := by
  induction n with
  | zero => simp [mom]
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih ha.le
    have h₂ := mul_le_mul_of_nonneg_left (hw (j+n))
      (show 0 ≤ (B-A)*B^n by have := ha.trans hlt; positivity)
    simp only [mom,pow_succ]
    linarith only [h₁,h₂]

private theorem moment_step (w : ℕ → ℤ) (hp : ∀ j, w (j+100) = w j) (A B : ℤ) (j : ℕ) :
    B*mom w A B 100 (j+1) = A*mom w A B 100 j + (B^100-A^100)*w j := by
  have l := mom_cat w A B 100 1 j
  have r := mom_cat w A B 1 100 j
  have one (i) : mom w A B 1 i = w i := by simp [mom]
  simp only [one, pow_one, hp] at l r
  linarith only [l,r]

private theorem norm_even (a b U V : ℤ) (ha : 0 < a) (hl : a < b)
    (hclose : 2^85*(b^2-a^2) < a^2) (hu : a^2 ≤ 2*U) (hv : 0 ≤ V) (j : ℕ) :
    let A := a^2
    let B := b^2
    let D := B^100-A^100
    let Y := fun i => (pairOffset A B U V i : ℚ)/(D:ℚ)
    Y (j+100) = Y j ∧ (2:ℚ)^83 < Y j ∧
    (B:ℚ)*Y (j+1) = (A:ℚ)*Y j + U*ew j + V*ow j := by
  let A := a^2
  let B := b^2
  let D := B^100-A^100
  have ha' : 0 < A := sq_pos_of_pos ha
  have hl' : A < B := pow_lt_pow_left₀ hl ha.le (by decide)
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_left₀ hl' ha'.le (by decide))
  have hd : (0:ℚ) < (D:ℚ) := by exact_mod_cast hD
  have pe (i) : ew (i+100) = ew i := by simp [ew,ef,Nat.add_mod]
  have po (i) : ow (i+100) = ow i := by simp [ow,ofl,Nat.add_mod]
  have low := moment_lower ew (fun i => (flagBounds i).1) ha' hl' 100 j
  have low' := moment_lower ow (fun i => (flagBounds i).2.2.1) ha' hl' 100 j
  change D ≤ (B-A)*_ at low low'
  have epos := pos_of_mul_pos_right (hD.trans_le low) (sub_nonneg.mpr hl'.le)
  have opos := pos_of_mul_pos_right (hD.trans_le low') (sub_nonneg.mpr hl'.le)
  have big : 2^83*(B-A) < U := by change 2^85*(B-A) < A at hclose; change A ≤ 2*U at hu; omega
  have high : 2^83*D < pairOffset A B U V j := by
    have s := mul_lt_mul_of_pos_right big epos
    have t := mul_le_mul_of_nonneg_left low (by norm_num : (0:ℤ) ≤ 2^83)
    have v := mul_nonneg hv opos.le
    unfold pairOffset
    linarith only [s,t,v]
  dsimp only
  change _ / (D:ℚ) = _ / (D:ℚ) ∧ (2:ℚ)^83 < _/(D:ℚ) ∧
    (B:ℚ)*((pairOffset A B U V (j+1):ℚ)/D) = (A:ℚ)*((pairOffset A B U V j:ℚ)/D)+_+_
  refine ⟨?_, (lt_div_iff₀ hd).mpr (by exact_mod_cast high), ?_⟩
  · simp only [pairOffset,mom_period pe,mom_period po]
  · have rel : B*pairOffset A B U V (j+1) = A*pairOffset A B U V j + D*(U*ew j+V*ow j) := by
      unfold pairOffset D
      linear_combination U*moment_step ew pe A B j + V*moment_step ow po A B j
    have eqQ : (B:ℚ)*pairOffset A B U V (j+1) = (A:ℚ)*pairOffset A B U V j +
        (D:ℚ)*((U:ℚ)*ew j+(V:ℚ)*ow j) := by exact_mod_cast rel
    field_simp
    linarith only [eqQ]

/-- Total dyadic exponent displacement at a circuit boundary, including the
seven extra powers at odd boundaries. -/
def boundary (i : ℕ) := if i%2=0 then ef (i/2) else 7+ofl (i/2)
def repairRise (i : ℕ) := if i%2=0 then giantK+shiftRise else giantK-shiftRise
def repairSteps (i : ℕ) := giantS+boundary (i+1)-boundary i

/-- Total signature, positive extra falls, and absence of a proper rotational
period of the 200 rise/length pairs. -/
theorem unequal_signature_primitive :
    (∑ i ∈ Finset.range 200, repairRise i) = 200*giantK ∧
    (∑ i ∈ Finset.range 200, repairSteps i) = 200*giantS ∧
    (∀ i : Fin 200, 0 < repairRise i.val ∧ repairRise i.val < repairSteps i.val) ∧
    ∀ h : Fin 200, 0 < h.val → ∃ i : Fin 200,
      (repairRise i.val, repairSteps i.val) ≠
      (repairRise (i.val+h.val), repairSteps (i.val+h.val)) := by
  decide +kernel


private def evenBase (k s q j : ℕ) : ℚ :=
  let a := (3:ℤ)^k
  let b := (2:ℤ)^s
  (pairOffset (a^2) (b^2) (evenTerm k q) (oddTerm k q b) j : ℚ) /
    ((((b^2)^100-(a^2)^100 : ℤ)) : ℚ)

private def mid (k s q j : ℕ) : ℚ :=
  ((3:ℚ)^(k+q)*evenBase k s q j + ew j*(3^(k+q)-2^(k+q)))/2^s

private def normalized (i : ℕ) : ℚ :=
  if i%2 = 0 then evenBase giantK giantS shiftRise (i/2)
  else mid giantK giantS shiftRise (i/2)

def unequalValley (i : ℕ) : ℚ := normalized i / 2^boundary i

private theorem two_edges (k s q : ℕ) (qk : q ≤ k) (large : 2 ≤ k)
    (gap : (3:ℕ)^k < 2^s) (near : (2:ℕ)^90*2^s < (2^90+1)*3^k) (j : ℕ) :
    let Y := evenBase k s q
    let Z := mid k s q
    Y (j+100) = Y j ∧ Z (j+100) = Z j ∧ (2:ℚ)^83 < Y j ∧ (2:ℚ)^80 < Z j ∧
    (2:ℚ)^s*Z j = 3^(k+q)*Y j + ew j*(3^(k+q)-2^(k+q)) ∧
    (2:ℚ)^s*Y (j+1) = 3^(k-q)*Z j + (2^7*ow j)*(3^(k-q)-2^(k-q)) := by
  let a := (3:ℤ)^k
  let b := (2:ℤ)^s
  have ha : 0 < a := by dsimp [a]; positivity
  have hl : a < b := by dsimp only [a,b]; exact_mod_cast gap
  have hn : 2^90*b < (2^90+1)*a := by dsimp only [a,b]; exact_mod_cast near
  have hb := ha.trans hl
  have hclose : 2^85*(b^2-a^2) < a^2 := by
    have h := pow_lt_pow_left₀ hn (show 0 ≤ 2^90*b by positivity) (show 2 ≠ 0 by decide)
    nlinarith only [h, sq_pos_of_pos ha]
  have U : a^2 ≤ 2*evenTerm k q := by
    have w (n : ℕ) : (2:ℤ)^n ≤ 3^n := by gcongr; norm_num
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k+q by omega)
    have hc : 2*(2:ℤ)^(k+q) ≤ 3^(k+q) := by
      rw [hd,pow_add,pow_add]; nlinarith only [w d, pow_pos (by decide : (0:ℤ)<2) d]
    have e : a^2 = (3:ℤ)^(k-q)*3^(k+q) := by
      simp only [a, ← pow_mul, ← pow_add]
      congr 1; omega
    rw [e]; unfold evenTerm
    nlinarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg (by decide : (0:ℤ)≤3) (k-q))]
  have V : 0 ≤ oddTerm k q b := by
    have h : (2:ℤ)^(k-q) ≤ 3^(k-q) := by gcongr; norm_num
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  obtain ⟨period, floor, edge⟩ := norm_even a b (evenTerm k q) (oddTerm k q b) ha hl hclose U V j
  change evenBase k s q (j+100) = evenBase k s q j at period
  change (2:ℚ)^83 < evenBase k s q j at floor
  change ((b^2:ℤ):ℚ)*evenBase k s q (j+1) =
    ((a^2:ℤ):ℚ)*evenBase k s q j + ↑(evenTerm k q)*ew j + ↑(oddTerm k q b)*ow j at edge
  have expo : ((3:ℚ)^k)^2 = 3^(k-q)*3^(k+q) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have bpos : (0:ℚ) < 2^s := by positivity
  have first : (2:ℚ)^s*mid k s q j =
      3^(k+q)*evenBase k s q j + ew j*(3^(k+q)-2^(k+q)) := by
    unfold mid; field_simp
  have bound : (2:ℚ)^s < 2*3^(k+q) := by
    have h : b < 2*a := by omega
    dsimp only [a,b] at h
    have h' : (2:ℚ)^s < 2*3^k := by exact_mod_cast h
    exact h'.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 3) (Nat.le_add_right k q)) (by norm_num))
  have mz : (2:ℚ)^80 < mid k s q j := by
    unfold mid
    apply (lt_div_iff₀ bpos).mpr
    have l := mul_lt_mul_of_pos_left floor (show (0:ℚ)<3^(k+q) by positivity)
    have off : (0:ℚ) ≤ (ew j:ℚ)*(3^(k+q)-2^(k+q)) := by
      apply mul_nonneg (by exact_mod_cast (by have := (flagBounds j).1; omega : (0:ℤ) ≤ ew j))
      apply sub_nonneg.mpr; gcongr; norm_num
    linarith only [l, bound, off, show (0:ℚ)<3^(k+q) by positivity]
  refine ⟨period, ?_, floor, mz, first, ?_⟩
  · simp only [mid,period,show ew (j+100)=ew j by simp [ew,ef,Nat.add_mod]]
  · simp only [a,b,evenTerm,oddTerm,Int.cast_pow,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at edge
    rw [expo] at edge
    apply mul_left_cancel₀ bpos.ne'
    linear_combination edge - (3:ℚ)^(k-q)*first

private theorem bound_boundary (i : ℕ) : boundary i ≤ 8 := by
  unfold boundary ef ofl
  split_ifs <;> decide

/-- All cuts of the concrete primitive word: periodicity, the strict floor, and
the single-circuit affine equation with its actual unequal rise and length. -/
theorem giant_unequal_valleys (i : ℕ) :
    unequalValley (i+200) = unequalValley i ∧ (2:ℚ)^71 < unequalValley i ∧
    (2:ℚ)^(repairSteps i)*unequalValley (i+1) =
      3^(repairRise i)*unequalValley i + (3^(repairRise i)-2^(repairRise i)) := by
  have hb (j) : boundary (j+200) = boundary j := by
    simp [boundary, show (j+200)/2=j/2+100 by omega,ef,ofl,Nat.add_mod]
  have small := bound_boundary i
  have edge := two_edges giantK giantS shiftRise (by decide) (by decide)
    giant_power_gap.1 giant_power_gap.2 (i/2)
  obtain ⟨pe,po,he,ho,first,last⟩ := edge
  have bounds : normalized (i+200) = normalized i ∧ (2:ℚ)^80 < normalized i ∧
      (2:ℚ)^giantS*normalized (i+1) =
      3^(repairRise i)*normalized i + 2^(boundary i)*(3^(repairRise i)-2^(repairRise i)) := by
    by_cases h : i%2=0
    · have h' : (i+1)%2 ≠ 0 := by omega
      simp only [normalized, repairRise, boundary, h, ite_true, h', ite_false,
        show (i+200)%2=0 by omega, show (i+200)/2=i/2+100 by omega,
        show (i+1)/2=i/2 by omega]
      exact ⟨pe,(by norm_num : (2:ℚ)^80 < 2^83).trans he,
        by simpa only [ew, Int.cast_pow, Int.cast_ofNat] using first⟩
    · have h' : (i+1)%2 = 0 := by omega
      simp only [normalized, repairRise, boundary, h, ite_false, h', ite_true,
        show (i+200)%2≠0 by omega, show (i+200)/2=i/2+100 by omega,
        show (i+1)/2=i/2+1 by omega]
      exact ⟨po,ho,by simpa only [ow,Int.cast_pow,Int.cast_ofNat,pow_add] using last⟩
  have exp : repairSteps i+boundary i = giantS+boundary (i+1) := by
    have : 8 ≤ giantS := by decide
    unfold repairSteps; omega
  have powers : (2:ℚ)^(repairSteps i)*2^(boundary i) = 2^giantS*2^(boundary (i+1)) := by
    rw [← pow_add, ← pow_add, exp]
  refine ⟨by simp only [unequalValley,hb,bounds.1], ?_, ?_⟩
  · apply (lt_div_iff₀ (by positivity : (0:ℚ)<2^(boundary i))).mpr
    have h := pow_le_pow_right₀ (by decide : (1:ℚ)≤2) small
    linarith only [h,bounds.2.1]
  · unfold unequalValley
    field_simp
    linear_combination normalized (i+1)*powers + (2:ℚ)^(boundary (i+1))*bounds.2.2

private theorem base_quotient (k s q : ℕ) (hl : (3:ℤ)^k < 2^s) :
    let a := (3:ℤ)^k
    let b := (2:ℤ)^s
    evenBase k s q 0 = (pairNum (a^2) (b^2) (evenTerm k q) (oddTerm k q b) : ℚ) /
      (pairDen (a^2) (b^2) : ℚ) := by
  let a := (3:ℤ)^k
  let b := (2:ℤ)^s
  have ha : 0 < a := by dsimp [a]; positivity
  change a < b at hl
  obtain ⟨hd,hn,hs⟩ := unequal_pair_quotient ha hl (evenTerm k q) (oddTerm k q b)
  have hf : (factor154 a b : ℚ) ≠ 0 := by
    have := pow_pos (ha.trans hl) 154
    exact_mod_cast (show factor154 a b ≠ 0 by omega)
  have powers (x : ℤ) : (x^2)^100 = x^200 := by rw [← pow_mul]
  change (↑(pairOffset (a^2) (b^2) _ _ 0) : ℚ) / ↑((b^2)^100-(a^2)^100) = _
  rw [hn,powers b,powers a,hd,Int.cast_mul,Int.cast_mul,mul_div_mul_left _ _ hf]

private theorem loop_origin (k s q : ℕ) (gap : (3:ℕ)^k < 2^s) :
    let a := (3:ℤ)^k
    let b := (2:ℤ)^s
    (if 0%2 = 0 then evenBase k s q (0/2) else mid k s q (0/2)) / 2^boundary 0 =
      (pairNum (a^2) (b^2) (evenTerm k q) (oddTerm k q b) : ℚ) / (pairDen (a^2) (b^2) : ℚ) := by
  simp only [show 0%2 = 0 by decide, ite_true, show 0/2 = 0 by decide,
    show boundary 0 = 0 by decide, pow_zero, div_one]
  exact base_quotient k s q (by exact_mod_cast gap)

/-- At the initial unmarked cut the reduced-by-F transfer gives the actual
rational valley, so the modular quotient calculation applies to this loop. -/
theorem unequal_cut_quotient :
    let a := (3:ℤ)^giantK
    let b := (2:ℤ)^giantS
    unequalValley 0 = (pairNum (a^2) (b^2) (evenTerm giantK shiftRise)
      (oddTerm giantK shiftRise b) : ℚ) / (pairDen (a^2) (b^2) : ℚ) :=
  loop_origin giantK giantS shiftRise giant_power_gap.1

/-- On the order-eight denominator component every odd-block defect vanishes.
For coprime block multipliers, the even coefficient is the only obstruction. -/
theorem order_eight_component (A B U V : ℤ) (hc : IsCoprime A B) :
    B^2+A^2 ∣ pairNum A B U V ↔ B^2+A^2 ∣ U := by
  let T := B^2+A^2
  have ca : IsCoprime T A := by
    simpa only [T, pow_two] using (hc.symm.pow_left (m := 2)).add_mul_right_left A
  have cb : IsCoprime T B := by
    simpa only [T, pow_two, add_comm] using (hc.pow_left (m := 2)).add_mul_right_left B
  have co : IsCoprime T (A^20*(A*B)) := ca.pow_right.mul_right (ca.mul_right cb)
  let J := B^5*(B^5+A^5)*(B^8-B^6*A^2+B^4*A^4-B^2*A^6+A^8)
  have e : phi25 A B = A^20+T*J := by unfold phi25; dsimp [T,J]; ring
  have ee : evenQuot A B = T + A*B := by dsimp [evenQuot,T]; ring
  have eqn : pairNum A B U V = T*(U*(A^20+J*(T+A*B))+V*form A B oddCoeffs) +
      U*(A^20*(A*B)) := by unfold pairNum; rw [e,ee]; change _ + V*T*_ = _; ring
  change T ∣ pairNum A B U V ↔ T ∣ U
  rw [eqn, dvd_add_right (dvd_mul_right ..), co.dvd_mul_right_iff]

private theorem unequal_not_divides {k q : ℕ} (hq : q ≤ k) (hk : 0 < k)
    (B V : ℤ) (ab : IsCoprime (((3:ℤ)^k)^2) B) :
    ¬ pairDen (((3:ℤ)^k)^2) B ∣ pairNum (((3:ℤ)^k)^2) B (evenTerm k q) V := by
  let A := ((3 : ℤ)^k)^2
  let U := evenTerm k q
  have hx : (0:ℤ) < 3^(k-q) := by positivity
  have hn : 0 < k+q := by omega
  have high : (2:ℤ)^(k+q) < 3^(k+q) := pow_lt_pow_left₀ (by decide) (by decide) hn.ne'
  have pos : 0 < U := mul_pos hx (sub_pos.mpr high)
  have small : U < A := by
    calc U < (3:ℤ)^(k-q)*3^(k+q) :=
           mul_lt_mul_of_pos_left (sub_lt_self _ (show (0:ℤ)<2^(k+q) by positivity)) hx
         _ = A := by rw [← pow_add,show k-q+(k+q)=k*2 by omega,pow_mul]
  have ha : 0 < A := by dsimp only [A]; positivity
  have hA : 1 ≤ A := by omega
  have larger : U < B^2+A^2 := by nlinarith [sq_nonneg B, mul_nonneg (sub_nonneg.mpr hA) ha.le]
  intro div
  have hd : B^2+A^2 ∣ pairDen A B := by unfold pairDen; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have bad := (order_eight_component A B U V ab).mp (hd.trans div)
  exact (not_le_of_gt larger) (Int.le_of_dvd pos bad)

/-- The concrete unequal-rise word retains a nontrivial denominator,
irrespective of how many additional prime factors are tested. -/
theorem unequal_quotient_nonintegral :
    let A := ((3 : ℤ)^giantK)^2
    let b := (2 : ℤ)^giantS
    let B := b^2
    ¬ pairDen A B ∣ pairNum A B (evenTerm giantK shiftRise) (oddTerm giantK shiftRise b) :=
  unequal_not_divides (by decide) (by decide) _ _
    (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by decide⟩).pow.pow

/-- All 200 actual maximal circuits, in chronological order at cut zero. -/
def unequalCircuits : List Circuit := (List.range 200).map fun i =>
  ⟨repairRise i, repairSteps i - repairRise i⟩

private theorem unequal_counts : unequalCircuits.length = 200 ∧
    circuitSteps unequalCircuits = 200*giantS ∧
    circuitOdds unequalCircuits = 200*giantK := by decide +kernel

private theorem compose_edges (cs : List Circuit) (i : ℕ) (X : ℕ → ℚ)
    (edges : ∀ j c, cs[j]? = some c →
      2^(c.rise+c.fall)*X (i+j+1) = 3^c.rise*X (i+j)+(3^c.rise-2^c.rise)) :
    2^(circuitSteps cs)*X (i+cs.length) =
      3^(circuitOdds cs)*X i + (circuitOffset cs : ℚ) := by
  induction cs generalizing i with
  | nil => simp [circuitOffset,circuitOdds,circuitSteps]
  | cons c cs ih =>
    have one := edges 0 c rfl
    simp only [Nat.add_zero] at one
    have tail := ih (i+1) (by
      intro j d hd
      simpa only [show i+1+j = i+(j+1) by omega] using edges (j+1) d hd)
    have ht : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    change (2:ℚ)^((c.rise+c.fall)+circuitSteps cs)*X (i+(cs.length+1)) =
      3^(c.rise+circuitOdds cs)*X i + (↑(3^(circuitOdds cs)*(3^c.rise-2^c.rise)+
        2^(c.rise+c.fall)*circuitOffset cs) : ℚ)
    rw [show i+(cs.length+1) = i+1+cs.length by omega]
    push_cast [Nat.cast_sub ht]
    linear_combination (2:ℚ)^(c.rise+c.fall)*tail + (3:ℚ)^(circuitOdds cs)*one

private theorem raw_offset_of_ratio (k s : ℕ) (P : ℤ) (N : ℕ) (x : ℚ)
    (hl : (3:ℕ)^k < 2^s)
    (edge : (2:ℚ)^(200*s)*x = 3^(200*k)*x + N)
    (ratio : x = (P:ℚ) / (((((2:ℤ)^s)^2)^100-(((3:ℤ)^k)^2)^100 : ℤ):ℚ)) :
    (N : ℤ) = P := by
  have gap : (3:ℚ)^k < 2^s := by exact_mod_cast hl
  have pos : (0:ℚ) < ((2:ℚ)^s)^200-((3:ℚ)^k)^200 :=
    sub_pos.mpr (pow_lt_pow_left₀ gap (by positivity) (by decide))
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_ofNat,← pow_mul] at ratio
  have hx : x = (P:ℚ) / (((2:ℚ)^s)^200-((3:ℚ)^k)^200) := by
    simpa only [← pow_mul, Nat.mul_assoc] using ratio
  have val := (eq_div_iff pos.ne').mp hx
  rw [Nat.mul_comm 200 s,Nat.mul_comm 200 k,pow_mul,pow_mul] at edge
  have eqn : (N:ℚ) = P := by linear_combination -edge + val
  exact_mod_cast eqn

private theorem raw_origin (k s q : ℕ) :
    let a := (3:ℤ)^k
    let b := (2:ℤ)^s
    (if 0%2=0 then evenBase k s q (0/2) else mid k s q (0/2)) / 2^boundary 0 =
      (pairOffset (a^2) (b^2) (evenTerm k q) (oddTerm k q b) 0 : ℚ) /
        ((((b^2)^100-(a^2)^100 : ℤ)) : ℚ) := by
  simp only [show 0%2=0 by decide, ite_true, show 0/2=0 by decide,
    show boundary 0=0 by decide, pow_zero, div_one]
  rfl

private theorem unequal_full_edge :
    (2:ℚ)^(200*giantS)*unequalValley 0 =
      3^(200*giantK)*unequalValley 0 + (circuitOffset unequalCircuits : ℚ) := by
  have eqn := compose_edges unequalCircuits 0 unequalValley (by
    intro j c hj
    have lim : j < 200 := by
      have h := (List.getElem?_eq_some_iff.mp hj).1
      rwa [unequal_counts.1] at h
    have ec : unequalCircuits[j]? = some ⟨repairRise j, repairSteps j-repairRise j⟩ := by
      simp [unequalCircuits,List.getElem?_map,List.getElem?_range lim]
    have he := Option.some.inj (hj.symm.trans ec)
    subst c
    have bound := (unequal_signature_primitive.2.2.1 ⟨j,lim⟩).2
    have len : repairRise j + (repairSteps j-repairRise j) = repairSteps j := by
      change repairRise j < repairSteps j at bound
      omega
    simpa only [Nat.zero_add,len] using (giant_unequal_valleys j).2.2)
  simpa only [unequal_counts.1,Nat.zero_add,(giant_unequal_valleys 0).1,
    unequal_counts.2.1,unequal_counts.2.2] using eqn

/-- The ordinary chronological offset of the actual circuit list is precisely
the paired symbolic offset at its unmarked cut. -/
theorem unequal_chronological_offset :
    let a := (3:ℤ)^giantK
    let b := (2:ℤ)^giantS
    (circuitOffset unequalCircuits : ℤ) =
      pairOffset (a^2) (b^2) (evenTerm giantK shiftRise) (oddTerm giantK shiftRise b) 0 :=
  raw_offset_of_ratio giantK giantS _ _ (unequalValley 0) giant_power_gap.1
    unequal_full_edge (raw_origin giantK giantS shiftRise)

private theorem rise_gap_int (k s : ℕ) (h : (3:ℕ)^k < 2^s) : (3:ℤ)^k < 2^s := by
  exact_mod_cast h

/-- The degree-154 factor times all five repaired primes divides the canonical
determinant and the actual chronological offset, with the full factor intact. -/
theorem unequal_chronological_common_divisor :
    let a := (3:ℤ)^giantK
    let b := (2:ℤ)^giantS
    let common := factor154 a b * 119515648016030003
    common ∣ (2:ℤ)^(circuitSteps unequalCircuits)-3^(circuitOdds unequalCircuits) ∧
    common ∣ (circuitOffset unequalCircuits : ℤ) := by
  let a := (3:ℤ)^giantK
  let b := (2:ℤ)^giantS
  have gap : a < b := rise_gap_int _ _ giant_power_gap.1
  obtain ⟨hd,hn,_⟩ := unequal_pair_quotient (a:=a) (b:=b) (by dsimp only [a]; positivity) gap
    (evenTerm giantK shiftRise) (oddTerm giantK shiftRise b)
  have den : (2:ℤ)^(circuitSteps unequalCircuits)-3^(circuitOdds unequalCircuits) =
      b^200-a^200 := by
    rw [unequal_counts.2.1, unequal_counts.2.2,Nat.mul_comm 200 giantS,Nat.mul_comm 200 giantK,
      pow_mul,pow_mul]
  rw [den,hd,unequal_chronological_offset,hn]
  exact ⟨mul_dvd_mul_left _ unequal_quotient_prime_product.1,
    mul_dvd_mul_left _ unequal_quotient_prime_product.2⟩

end Collatz.Wave7.CycleForcingModLockedSphere

#print axioms Collatz.Wave7.CycleForcingModLockedSphere.multi_tail_mod_five_lock
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.switch_prefix_affine
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.dyadic_prefix_iff_follows
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.prefix_constrained_sphere_bijection
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.locked_full_transfers
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.locked_arrival_depths
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.locked_first_floor_crossings
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.unequal_quotient_prime_product
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.unequal_pair_quotient
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.unequal_signature_primitive
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.giant_unequal_valleys
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.unequal_cut_quotient
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.order_eight_component
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.unequal_quotient_nonintegral
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.unequal_chronological_offset
#print axioms Collatz.Wave7.CycleForcingModLockedSphere.unequal_chronological_common_divisor
