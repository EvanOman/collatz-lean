import Collatz.Theory.SmoothPartsAndSUnits
import Collatz.Wave5.UnconditionalCircuits

/-! Wave 6A. Bounds for closed paths of maximal shortcut circuits. -/
namespace Collatz.Wave6.HighCircuitExclusions

open Collatz.Theory Collatz.Wave3.TwoSidedCycles

set_option Elab.async false

/- Reuse the kernel-checked certificate machinery and its soundness proof from
Wave 5A. These declarations were file-private in that source module. -/
local elab "wave5Decl% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits n.getId.eraseMacroScopes)

/-! ## Packed shortcut descent -/
/- In each 54-bit lane the low bit selects the odd shortcut update. The
top-bit check excludes carries into neighboring lanes. A whole packet can
stop once every lane falls back into the previously covered 22-bit band. -/
section PackedDescent
open Collatz.Wave1.AdversarialBarriers
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false

private abbrev laneBase : ℕ := 2^54
private abbrev laneMask : ℕ := 18014398509481983
private abbrev safeMask : ℕ := 4503599627370495
private abbrev halfMask : ℕ := 9007199254740991
private abbrev oldMask : ℕ := 4194303

private def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + laneBase * ones n

private theorem mask_parts {w : ℕ} (hw : w < laneBase) (n : ℕ) :
    (w*ones (n+1))%laneBase = w ∧ (w*ones (n+1))/laneBase = w*ones n := by
  rw [show w*ones (n+1) = w+laneBase*(w*ones n) by rw [ones]; ring]
  change w < 18014398509481984 at hw
  norm_num [laneBase]
  omega

private def lane : ℕ → ℕ → ℕ
  | y, 0 => y%laneBase
  | y, i+1 => lane (y/laneBase) i

private theorem lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  induction i generalizing x y with
  | zero => exact Nat.and_mod_two_pow
  | succ i ih => simp only [lane,Nat.and_div_two_pow]; exact ih _ _

private theorem lane_mask {w : ℕ} (hw : w < laneBase) {i n : ℕ} (hi : i < n) :
    lane (w*ones n) i = w := by
  induction i generalizing n with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (mask_parts hw m).1
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [lane,(mask_parts hw m).2]
    exact ih (by omega)

private theorem lane_bounded {y n w : ℕ} (hw : w < laneBase) (h : y &&& (w*ones n) = y)
    {i : ℕ} (hi : i < n) : lane y i ≤ w := by
  have a := congrArg (fun z => lane z i) h
  simp only [lane_and,lane_mask hw hi] at a
  exact a ▸ Nat.and_le_right

private def jumpNumerator (units y : ℕ) : ℕ :=
  let odds := y &&& units
  y + 2*(y &&& (laneMask*odds)) + odds

private def laneStep (units y : ℕ) : ℕ :=
  (jumpNumerator units y / 2) &&& (halfMask*units)

private theorem half_low (a b : ℕ) (h : a < laneBase) :
    ((a+laneBase*b)/2%laneBase)%(2^53) = a/2 := by
  norm_num [laneBase] at h ⊢
  omega

private theorem half_high (a b : ℕ) (h : a < laneBase) :
    (a+laneBase*b)/2/laneBase = b/2 := by
  norm_num [laneBase] at h ⊢
  omega

private theorem pack_step_parts {n y : ℕ} (safe : y%laneBase ≤ safeMask) :
    laneStep (ones (n+1)) y % laneBase = shortStep (y%laneBase) ∧
    laneStep (ones (n+1)) y / laneBase = laneStep (ones n) (y/laneBase) := by
  let x := y%laneBase
  let tail := y/laneBase
  let parity := y &&& ones (n+1)
  let rest := tail &&& ones n
  have op : ones (n+1)%laneBase=1 ∧ ones (n+1)/laneBase=ones n := by
    simpa using mask_parts (w:=1) (by decide) n
  have p0 : parity % laneBase = x%2 := by
    dsimp [parity,x]; rw [Nat.and_mod_two_pow,op.1,Nat.and_one_is_mod]
  have p1 : parity / laneBase = rest := by
    dsimp [parity,rest,tail]; rw [Nat.and_div_two_pow,op.2]
  have pFull : parity = x%2 + laneBase*rest := by
    rw [←p0,←p1]; exact (Nat.mod_add_div ..).symm
  have m0 : (laneMask*parity)%laneBase = if x%2=0 then 0 else laneMask := by
    rw [pFull,Nat.mul_add,show laneMask*(laneBase*rest) = laneBase*(laneMask*rest) by ring]
    rw [Nat.add_mul_mod_self_left]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> decide
  have m1 : (laneMask*parity)/laneBase = laneMask*rest := by
    rw [pFull,Nat.mul_add,show laneMask*(laneBase*rest) = laneBase*(laneMask*rest) by ring]
    have t : laneMask*(x%2)<laneBase := by
      rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> decide
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt t,Nat.zero_add]
  let selected := y &&& (laneMask*parity)
  have s0 : selected%laneBase = if x%2=0 then 0 else x := by
    change (y &&& (laneMask*parity)) % 2^54 = _
    rw [Nat.and_mod_two_pow,m0]
    have h : y%laneBase < 2^54 := Nat.mod_lt _ (by decide)
    by_cases e : x%2=0
    · simp [e]
    · simp only [e,ite_false]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow h
  have s1 : selected/laneBase = tail &&& (laneMask*rest) := by
    change (y &&& (laneMask*parity)) / 2^54 = _
    rw [Nat.and_div_two_pow,m1]
  let low := x+2*(if x%2=0 then 0 else x)+x%2
  have split : jumpNumerator (ones (n+1)) y = low+laneBase*jumpNumerator (ones n) tail := by
    change y+2*selected+parity = _
    have hy : y = x+laneBase*tail := (Nat.mod_add_div ..).symm
    have hs : selected = (if x%2=0 then 0 else x) + laneBase*(tail &&& (laneMask*rest)) := by
      rw [←s0,←s1]; exact (Nat.mod_add_div ..).symm
    rw [hy,hs,pFull]
    change _ = x+2*(if x%2=0 then 0 else x)+x%2 + laneBase*(tail+2*(tail &&& (laneMask*rest))+rest)
    ring
  have lowlt : low < laneBase := by
    change x ≤ 4503599627370495 at safe
    change x+2*(if x%2=0 then 0 else x)+x%2 < 18014398509481984
    split <;> omega
  have lowstep : low/2 = shortStep x := by
    dsimp [low,shortStep]; split <;> omega
  have half := mask_parts (w:=halfMask) (by decide) n
  constructor
  · unfold laneStep
    rw [Nat.and_mod_two_pow,half.1,split]
    change ((_ / 2 % 2^54) &&& (2^53-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change _ = shortStep x
    exact (half_low _ _ lowlt).trans lowstep
  · unfold laneStep
    rw [Nat.and_div_two_pow,half.2,split]
    congr 1
    exact half_high _ _ lowlt

private theorem laneStep_spec {n y : ℕ} (safe : y &&& (safeMask*ones n) = y)
    {i : ℕ} (hi : i < n) : lane (laneStep (ones n) y) i = shortStep (lane y i) := by
  induction i generalizing n y with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (pack_step_parts (n:=m) (lane_bounded (by decide) safe (i:=0) (by omega))).1
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have sp := pack_step_parts (n:=m) (lane_bounded (by decide) safe (i:=0) (by omega))
    have sr := congrArg (fun z => z/laneBase) safe
    simp only [Nat.and_div_two_pow,(mask_parts (w:=safeMask) (by decide) m).2] at sr
    rw [lane, lane, sp.2]
    exact ih sr (by omega)

private def laneCheck (units : ℕ) : ℕ → ℕ → Bool
  | 0,y => y &&& (oldMask*units) == y
  | t+1,y => (y &&& (oldMask*units) == y) ||
      ((y &&& (safeMask*units) == y) && laneCheck units t (laneStep units y))

private theorem laneCheck_spec {n t y : ℕ} (p : laneCheck (ones n) t y) {i : ℕ} (hi : i < n) :
    ∃ k, shortIter k (lane y i) ≤ oldMask := by
  induction t generalizing y with
  | zero => exact ⟨0,lane_bounded (by decide) (beq_iff_eq.mp p) hi⟩
  | succ t ih =>
    simp only [laneCheck,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at p
    rcases p with done | ⟨safe,more⟩
    · exact ⟨0,lane_bounded (by decide) done hi⟩
    · obtain ⟨k,hk⟩ := ih more
      rw [laneStep_spec safe hi] at hk
      exact ⟨k+1,hk⟩

private def laneIndices : ℕ → ℕ
  | 0 => 0
  | n+1 => laneBase*(laneIndices n + ones n)

private def fastUnits (n : ℕ) := (laneBase^n-1)/laneMask
private def fastIndices (n : ℕ) := (n*laneBase^n-laneBase*fastUnits n)/laneMask

private theorem geometry (n : ℕ) : laneMask*ones n+1 = laneBase^n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones,pow_succ,←ih]
    norm_num [laneBase,laneMask]
    ring

private theorem index_geometry (n : ℕ) :
    laneMask*laneIndices n + laneBase*ones n = n*laneBase^n := by
  induction n with
  | zero => simp [ones,laneIndices]
  | succ n ih =>
    calc
      _ = laneBase*(laneMask*laneIndices n + laneBase*ones n) +
          laneBase*(laneMask*ones n+1) := by rw [ones,laneIndices]; ring
      _ = _ := by rw [ih,geometry,pow_succ]; ring

private theorem fastUnits_eq (n : ℕ) : fastUnits n = ones n := by
  rw [fastUnits,←geometry]
  simp [laneMask]

private theorem fastIndices_eq (n : ℕ) : fastIndices n = laneIndices n := by
  rw [fastIndices,fastUnits_eq,←index_geometry]
  simp [laneMask]

private def progression (n a s : ℕ) := a*ones n+s*laneIndices n

private theorem prog_succ (n a s : ℕ) :
    progression (n+1) a s = a+laneBase*progression n (a+s) s := by
  simp only [progression,ones,laneIndices]
  ring

private theorem progression_spec {i n a s : ℕ} (hi : i < n) (cap : a+s*n < laneBase) :
    lane (progression n a s) i = a+s*i := by
  induction i generalizing n a with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have ha : a<laneBase := by omega
    simp only [lane,prog_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mul_zero,Nat.add_zero]
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have ha : a<laneBase := by omega
    rw [lane,prog_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,Nat.zero_add,
      ih (by omega) (by rw [Nat.mul_succ] at cap; omega),Nat.mul_succ]
    omega

private def bandCheck (slots fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,m,b,s =>
    (decide (b < a) && decide (s ≤ m)) || (decide (b + s * slots < laneBase) &&
      laneCheck (fastUnits slots) fuel (b*fastUnits slots + s*fastIndices slots))
  | d+1,a,m,b,s =>
    (decide (b < a) && decide (s ≤ m)) ||
      (bandCheck slots fuel d a (2*m) (shortStep b) (if b%2=0 then s else 3*s) &&
       bandCheck slots fuel d (a+m) (2*m) (shortStep (b+s)) (if (b+s)%2=0 then s else 3*s))

private theorem bandCheck_sound {slots fuel h a m b s : ℕ} (ha : oldMask<a)
    (pass : bandCheck slots fuel h a m b s)
    (reach : ∀ q, ∃ j, iter j (a+m*q) = b+s*q) :
    ∀ q < slots*2^h, ∃ j, iter j (a+m*q) < a+m*q := by
  induction h generalizing a m b s with
  | zero =>
    intro q hq
    simp only [pow_zero,Nat.mul_one] at hq
    simp only [bandCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨j,hj⟩ := reach q
    rcases pass with ⟨hb,hs⟩ | ⟨cap,pack⟩
    · exact ⟨j,hj ▸ Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right _ hs)⟩
    · rw [fastUnits_eq,fastIndices_eq] at pack
      obtain ⟨t,ht⟩ := laneCheck_spec pack hq
      change shortIter t (lane (progression slots b s) q) ≤ oldMask at ht
      rw [progression_spec hq cap] at ht
      obtain ⟨u,_,_,hu⟩ := shortIter_realized t (b+s*q)
      exact ⟨j+u,by rw [(wave5Decl% Collatz.Wave5A.Descent.raw_add),hj,←hu]; omega⟩
  | succ h ih =>
    intro q hq
    simp only [bandCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
    rcases pass with ⟨hb,hs⟩ | ⟨p0,p1⟩
    · obtain ⟨i,hi⟩ := reach q
      exact ⟨i,hi ▸ Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right _ hs)⟩
    have child (d : ℕ) : ∀ k, ∃ j, iter j ((a+m*d)+(2*m)*k) =
        shortStep (b+s*d)+(if (b+s*d)%2=0 then s else 3*s)*k := by
      intro k
      obtain ⟨j,hj⟩ := reach (d+2*k)
      obtain ⟨t,_,_,ht⟩ := shortIter_realized 1 (b+s*(d+2*k))
      refine ⟨j+t, ?_⟩
      rw [show a+m*d+2*m*k=a+m*(d+2*k) by ring, (wave5Decl% Collatz.Wave5A.Descent.raw_add), hj, ← ht]
      change shortStep _ = _
      rw [show b+s*(d+2*k)=(b+s*d)+2*(s*k) by ring, (wave5Decl% Collatz.Wave5A.Descent.step_lift)]
    have bound : q/2 < slots*2^h := by rw [pow_succ,←Nat.mul_assoc] at hq; omega
    by_cases he : q%2=0
    · have same : a+(2*m)*(q/2)=a+m*q := by rw [mul_comm 2 m,mul_assoc,show 2*(q/2)=q by omega]
      simpa only [same] using ih ha p0 (by simpa using child 0) (q/2) bound
    · have same : a+m+(2*m)*(q/2)=a+m*q := by
        rw [mul_comm 2 m,mul_assoc,add_assoc,Nat.add_comm m,←Nat.mul_succ,show (2*(q/2)).succ=q by omega]
      simpa only [same] using ih (by omega) p1 (by simpa using child 1) (q/2) bound

private theorem band_join {n t h a m b s : ℕ}
    (l : bandCheck n t h a (2*m) (shortStep b) (if b%2=0 then s else 3*s))
    (r : bandCheck n t h (a+m) (2*m) (shortStep (b+s)) (if (b+s)%2=0 then s else 3*s)) :
    bandCheck n t (h+1) a m b s := by
  simp only [bandCheck,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inr ⟨l,r⟩

end PackedDescent

/-! ## Two incoming circuits -/

section Backward

set_option maxRecDepth 20000
set_option exponentiation.threshold 200000
set_option maxHeartbeats 4000000

private def backMod : ℤ := 3^15800
private def backZ : ℤ := 3^1023
private def backX : ℤ := 3^1022*2^(2*5000+1023+29)
private def backY : ℤ := 3^1022*2^5000*3^1023
private def chunk (i : ℕ) : ℤ := 2^(5000*i)

/- Continued fractions only select witnesses. Each residue and size inequality
used by the proof is checked separately below. -/
private def selectDenom : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, q => q
  | n+1, a, b, p, q =>
    if b=0 || (14500 ≤ q.log2+1 && q%2=1) then q
    else selectDenom n b (a%b) q (p+(a/b)*q)

local elab "backDenominators%" : term => do
  let m := (3:ℕ)^15800
  let xs := (List.range 36).map fun j =>
    let a := Nat.powMod 2 (5000*j) m
    if a*backX.natAbs+backY.natAbs+backZ.natAbs < m/256 then 1
    else selectDenom 40000 m a 0 1
  Lean.Meta.mkListLit (Lean.mkConst `Nat) (xs.map Lean.mkNatLit)

local elab "backInverses%" : term => do
  let m := (3:ℕ)^15800
  let inv := Nat.powMod ((m+1)/2) 5000 m
  let xs := (List.range 36).map fun i => Nat.powMod inv i m
  Lean.Meta.mkListLit (Lean.mkConst `Nat) (xs.map Lean.mkNatLit)

private def backInverses : List ℕ := backInverses%
private def backQs : List ℕ := backDenominators%
private def backQ (j : ℕ) : ℤ := backQs[j]?.getD 0
private def backR (j : ℕ) : ℤ :=
  let v := (backQ j*chunk j)%backMod
  if 2*v ≤ backMod then v else v-backMod
private def backBeta (i j : ℕ) : ℤ :=
  if i=0 then backQ j else backQ j * (backInverses[i]?.getD 0 : ℕ)
private def backError (j : ℕ) : ℤ := |backR j| * backX + |backQ j| * backY

private def backRow (i j : ℕ) : Prop :=
  backQ j%2=1 ∧ backR j ≡ backQ j*chunk j [ZMOD backMod] ∧
  backBeta i j*chunk i ≡ backQ j [ZMOD backMod] ∧
  (if i=0 then backError j+|backQ j*backZ| < backMod else
    backError j < (backBeta i j*backZ)%backMod ∧
    (backBeta i j*backZ)%backMod+backError j < backMod)

private instance (i j : ℕ) : Decidable (backRow i j) := by unfold backRow; infer_instance

private theorem backRows : ∀ i j : Fin 36, i.val+j.val < 36 → backRow i.val j.val := by
  decide +kernel

attribute [local irreducible] backQ backR

private theorem mod_outside {m t n e : ℤ} (hm : 0 < m) (he : |n| ≤ e)
    (a : e < t % m) (b : t%m+e < m) (eq : n ≡ t [ZMOD m]) : False := by
  have qr := Int.emod_add_mul_ediv n m
  rw [eq.eq] at qr
  have h := abs_le.mp he
  by_cases sign : 0 ≤ n/m
  · linarith only [qr,h.2,a,mul_nonneg hm.le sign]
  · have le := mul_le_mul_of_nonneg_left (show n/m ≤ -1 by omega) hm.le
    linarith only [qr,h.1,b,le]

private theorem back_cell {i j : ℕ} {X Y : ℤ} (size : i+j<36)
    (xb : |X| ≤ backX) (yb : |Y| ≤ backY) (xe : X%2=0) (ye : i=0 → Y%2=0)
    (eq : chunk i*(chunk j*X+Y)+backZ ≡ 0 [ZMOD backMod]) : False := by
  obtain ⟨qo,qr,bq,bound⟩ := backRows ⟨i,by omega⟩ ⟨j,by omega⟩ size
  have eq' := eq.mul_left (backBeta i j)
  have lin : backR j*X+backQ j*Y+backBeta i j*backZ ≡ 0 [ZMOD backMod] := by
    calc
      _ ≡ backQ j*(chunk j*X+Y)+backBeta i j*backZ [ZMOD backMod] := by
        calc
          _ ≡ (backQ j*chunk j)*X+backQ j*Y+backBeta i j*backZ [ZMOD backMod] :=
            ((qr.mul_right X).add_right _).add_right _
          _ = _ := by ring
      _ ≡ (backBeta i j*chunk i)*(chunk j*X+Y)+backBeta i j*backZ [ZMOD backMod] :=
        (bq.symm.mul_right _).add_right _
      _ = backBeta i j*(chunk i*(chunk j*X+Y)+backZ) := by ring
      _ ≡ 0 [ZMOD backMod] := by simpa only [mul_zero] using eq'
  have mag : |backR j*X+backQ j*Y| ≤ backError j := calc
    _ ≤ |backR j*X|+|backQ j*Y| := abs_add_le ..
    _ ≤ _ := by
      simp only [abs_mul,backError]
      exact add_le_add (mul_le_mul_of_nonneg_left xb (abs_nonneg _))
        (mul_le_mul_of_nonneg_left yb (abs_nonneg _))
  by_cases hi : i=0
  · subst i
    change backError j+|backQ j*backZ|<backMod at bound
    change backR j*X+backQ j*Y+backQ j*backZ ≡ 0 [ZMOD backMod] at lin
    have van := Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp lin)
      ((abs_add_le ..).trans_lt ((add_le_add mag le_rfl).trans_lt bound))
    have zz : backZ%2=1 := by decide +kernel
    have ox : backR j*X+backQ j*Y+backQ j*backZ ≡ 1 [ZMOD (2:ℤ)] := calc
      _ ≡ backR j*0+backQ j*0+1*1 [ZMOD (2:ℤ)] :=
        (((show X ≡ 0 [ZMOD (2:ℤ)] from xe).mul_left _).add
          ((show Y ≡ 0 [ZMOD (2:ℤ)] from ye rfl).mul_left _)).add
          ((show backQ j ≡ 1 [ZMOD (2:ℤ)] from qo).mul (show backZ ≡ 1 [ZMOD (2:ℤ)] from zz))
      _ = _ := by ring
    rw [van] at ox
    exact (by decide : ¬ (0:ℤ) ≡ 1 [ZMOD (2:ℤ)]) ox
  · rw [ite_eq_right hi] at bound
    apply mod_outside (m:=backMod) (t:=backBeta i j*backZ)
      (n:=-(backR j*X+backQ j*Y)) (by decide +kernel) (by simpa only [abs_neg] using mag) bound.1 bound.2
    exact Int.modEq_iff_dvd.mpr (by
      convert Int.modEq_zero_iff_dvd.mp lin using 1
      ring)

/-- A 29-bit terminal valley and two bounded falls rule out a penultimate rise
of 15,800 or more. The 666 quotient cells cover both fall remainders in full. -/
theorem penultimate_rise_lt {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z)
    (cap : z<2^29) (last : b.rise ≤ 1023) (falls : a.fall+b.fall < 180000) :
    a.rise < 15800 := by
  by_contra! big
  obtain ⟨d,_,af,_,fe,_⟩ := f
  obtain ⟨e,bh,_,gs,ge,_⟩ := g
  let i := a.fall/5000
  let j := b.fall/5000
  let u := a.fall%5000
  let v := b.fall%5000
  let h := b.rise
  let G : ℤ := 3^(1023-h)
  let X : ℤ := G*(2^(u+v+h)*(z:ℤ))
  let Y : ℤ := G*(2^u*((2:ℤ)^h-3^h))
  have ea : 5000*i+u=a.fall := Nat.div_add_mod ..
  have eb : 5000*j+v=b.fall := Nat.div_add_mod ..
  have eu : u < 5000 := Nat.mod_lt _ (by decide)
  have ev : v < 5000 := Nat.mod_lt _ (by decide)
  have hh : 0 < h := bh
  have hl : h ≤ 1023 := last
  have gp : 0 ≤ G := pow_nonneg (by decide) _
  have gc : G ≤ (3:ℤ)^1022 := pow_le_pow_right₀ (by decide) (by omega)
  have comb : u+v+h ≤ 2*5000+1023 := by omega
  have xb : |X| ≤ backX := by
    dsimp only [X,backX]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (3:ℤ)^1022 * (2^(2*5000+1023)*2^29) :=
        mul_le_mul gc (mul_le_mul (pow_le_pow_right₀ (by decide) comb)
          (by exact_mod_cast cap.le) (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        rw [← pow_add]
  have yb : |Y| ≤ backY := by
    have one : (2:ℤ)^h ≤ 3^h := pow_le_pow_left₀ (by decide) (by decide) _
    have wp : (3:ℤ)^h ≤ 3^1023 := pow_le_pow_right₀ (by decide) hl
    dsimp only [Y,backY]
    rw [abs_mul,abs_mul,abs_of_nonneg gp,abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^u),
      abs_of_nonpos (sub_nonpos.mpr one)]
    change G*(2^u * -(2^h-3^h)) ≤ 3^1022*2^5000*3^1023
    rw [mul_assoc (3^1022:ℤ)]
    have nonneg : 0 ≤ -((2:ℤ)^h-3^h) := by linarith only [one]
    exact mul_le_mul gc (mul_le_mul (pow_le_pow_right₀ (by decide) eu.le)
      (by linarith [show 0 ≤ (2:ℤ)^h by positivity]) nonneg (by positivity))
      (mul_nonneg (by positivity) nonneg) (by positivity)
  have xe : X%2=0 := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) (by omega : u+v+h≠0)) _) _)
  have ye (hi : i=0) : Y%2=0 := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) (by omega : u≠0)) _) _)
  apply back_cell (i:=i) (j:=j) (by omega) xb yb xe ye
  have fz : 2^a.fall*(y:ℤ)+1=3^a.rise*d := by exact_mod_cast fe
  have gz : (y:ℤ)+1=2^h*e := by exact_mod_cast gs
  have gt : 2^b.fall*(z:ℤ)+1=3^h*e := by exact_mod_cast ge
  have ga : chunk i*2^u=(2:ℤ)^a.fall := by rw [chunk,←pow_add,ea]
  have gb : chunk j*2^v=(2:ℤ)^b.fall := by rw [chunk,←pow_add,eb]
  have gz' : G*3^h=backZ := by
    change (3:ℤ)^(1023-h)*3^h=3^1023
    rw [←pow_add,Nat.sub_add_cancel hl]
  have core : (2:ℤ)^a.fall*((2^b.fall*z+1)*2^h-3^h)+3^h = 3^h*(2^a.fall*y+1) := by
    rw [gt]
    linear_combination -(2:ℤ)^a.fall*3^h*gz
  apply Int.modEq_zero_iff_dvd.mpr
  have id : chunk i*(chunk j*X+Y)+backZ=G*(3^h*(2^a.fall*y+1)) := calc
    _ = G*(2^a.fall*((2^b.fall*z+1)*2^h-3^h)+3^h) := by
      rw [←ga,←gb,←gz']
      dsimp only [X,Y]
      rw [pow_add,pow_add]
      ring
    _ = _ := by rw [core]
  rw [id,fz]
  change (3:ℤ)^15800 ∣ _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (pow_dvd_pow (3:ℤ) big) _) _) _

end Backward

/-! ## Rotation and two-log ceilings -/

open Collatz.Wave4.CycleArcStability Collatz.Theory.SmoothPartsAndSUnits

section
set_option maxRecDepth 8192

/-- The integer comparison used in rotating a path of any length. -/
theorem t6_valley_test {x N : ℕ} {cs : List Circuit} (path : CircuitPath x cs x)
    (ne : cs ≠ []) (hk : 2 ≤ circuitOdds cs) (hn : 0 < N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    N < cs.length * (circuitOdds cs)^48 := by
  obtain ⟨pos, _, high⟩ := circuit_log_gap path ne hn floor
  have low := two_log_power_bound_of_two_le (circuitSteps cs) (circuitOdds cs) hk
  change _ ≤ |logGap _ _| at low
  rw [abs_of_pos pos] at low
  have gap := (div_lt_div_iff₀ (by positivity : 0 < (circuitOdds cs : ℝ)^48)
    (by exact_mod_cast hn : (0:ℝ) < N)).mp (low.trans_lt high)
  simpa only [one_mul, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt] using gap

private theorem adjacent_power (n : ℕ) (hn : 68 ≤ n) :
    (n+2)^48 ≤ 2*(n+1)^48 := by
  have a : 69*(n+2) ≤ 70*(n+1) := by omega
  have b := Nat.pow_le_pow_left a 48
  rw [mul_pow, mul_pow] at b
  have c := Nat.mul_le_mul_right ((n+1)^48) (by decide +kernel : 70^48 ≤ 2*69^48)
  have h : 69^48*(n+2)^48 ≤ 69^48*(2*(n+1)^48) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm 2] using (b.trans c)
  exact Nat.le_of_mul_le_mul_left h (by decide)

private theorem exp_dominates {b M W : ℕ} (large : 68 ≤ b)
    (base : M*(W*(b+1))^48 < 2^b) {j : ℕ} (hj : b ≤ j) :
    M*(W*(j+1))^48 < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => exact base
  | succ j hj ih =>
    rw [mul_pow] at ih ⊢
    rw [pow_succ 2]
    calc
      _ ≤ M * (W^48 * (2*(j+1)^48)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (adjacent_power j (by omega)))
      _ = (M*(W^48*(j+1)^48))*2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem weight_at_most {W n m : ℕ} (hm : n ≤ m)
    (h : circuitChainWeight 65 41 m ≤ W*41^m) : circuitChainWeight 65 41 n ≤ W*41^n := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    apply ih
    simp only [circuitChainWeight, pow_succ] at h
    apply Nat.le_of_mul_le_mul_right (c := 41) _ (by decide)
    rw [← Nat.mul_assoc] at h
    omega

/-- If the reciprocal window is already below the T6 floor in bin b and its
slope stays below doubling, every later bin is excluded as well. -/
theorem rotation_odd_ceiling {x m W b : ℕ} {cs : List Circuit} (path : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (hw : 0 < W) (hb : 68 ≤ b)
    (weight : circuitChainWeight 65 41 m ≤ W*41^m)
    (cross : m*(W*(b+1))^48 < 2^b) : circuitOdds cs < W*b := by
  by_contra! big
  let K := circuitOdds cs
  let j := K / W
  have hj : b ≤ j := (Nat.le_div_iff_mul_le hw).mpr (by simpa [K,Nat.mul_comm] using big)
  have kj : K < W*(j+1) := by
    have := Nat.mod_lt K hw
    have := Nat.mod_add_div K W
    dsimp only [j]; rw [Nat.mul_succ]; omega
  have hk : 2 ≤ K := by
    have := Nat.le_mul_of_pos_left b hw
    dsimp only [K]; omega
  have v := rotated_valley_floor (B:=j) path hw (by decide) (by decide) (by decide +kernel)
    (weight_at_most size weight) (by simpa [j,K,Nat.mul_comm] using Nat.div_mul_le_self K W)
  have h2 : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
  have high := t6_valley_test (N:=2^j-1) path ne hk (by omega)
    (fun z hz => Nat.sub_le_of_le_add (v z hz))
  have low := (Nat.mul_le_mul size (Nat.pow_le_pow_left kj.le 48)).trans_lt (exp_dominates hb cross hj)
  change 2^j-1 < cs.length*K^48 at high
  omega

/-- Once T6 has put K inside the finite determinant range, its stronger
uniform gap gives a second rotation using only about 370 bits. -/
theorem finite_rotation_odd_ceiling {x m W b : ℕ} {cs : List Circuit}
    (path : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ m)
    (finite : circuitOdds cs ≤ 10^100) (hw : 0 < W) (hb : 0 < b)
    (weight : circuitChainWeight 65 41 m ≤ W*41^m)
    (cross : m*10^110 < 2^b) : circuitOdds cs < W*b := by
  by_contra! big
  have valley := rotated_valley_floor path hw (by decide) (by decide) (by decide +kernel)
    (weight_at_most size weight) big
  have h2 : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hn : 0 < 2^b-1 := by omega
  obtain ⟨pos, _, hi⟩ := circuit_log_gap path ne hn
    (fun z hz => Nat.sub_le_of_le_add (valley z hz))
  have lo := EffectiveIrrationality.finite_two_log_bound (S:=circuitSteps cs)
    ((List.length_pos_iff.mpr ne).trans_le path.count_bounds.1) finite
  change _ ≤ |logGap _ _| at lo
  rw [abs_of_pos pos] at lo
  have h := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<10^110)
    (by exact_mod_cast hn : (0:ℝ)<((2^b-1:ℕ):ℝ))).mp (lo.trans_lt hi)
  rw [one_mul] at h
  have hr : 2^b-1 < cs.length*10^110 := by exact_mod_cast h
  have := Nat.mul_le_mul_right (10^110) size
  omega

/-- T6 alone, then the finite determinant refinement, at five circuit counts. -/
theorem explicit_odd_ceilings {x : ℕ} {cs : List Circuit} (path : CircuitPath x cs x)
    (ne : cs ≠ []) :
    (cs.length ≤ 100 → circuitOdds cs < 669871330873843977232926 ∧ circuitOdds cs < 65649502473973674069333) ∧
    (cs.length ≤ 150 → circuitOdds cs < 9695214568440350921307664957781682 ∧ circuitOdds cs < 666356188322876523613001479501118) ∧
    (cs.length ≤ 200 → circuitOdds cs < 127675316743903628290709797563026550651081204 ∧ circuitOdds cs < 6781787879877852148945528233002688530536056) ∧
    (cs.length ≤ 300 → circuitOdds cs < 19165829563200978577935453421755054938452763426239800697579817822 ∧ circuitOdds cs < 698705551870276439043557810677102110047892925374177352655702492) ∧
    (cs.length ≤ 400 → circuitOdds cs < 2592435364247109698931054096411728673671290225773867255720470028802865838022111561918 ∧ circuitOdds cs < 72177835146830955312134923613809358722008600093934235718700442557062490849973408250) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have w : circuitChainWeight 65 41 100 ≤ 176004028080358375521*41^100 := by decide +kernel
    have t := rotation_odd_ceiling (b:=3806) path ne h (by decide) (by decide) w (by decide +kernel)
    exact ⟨t, finite_rotation_odd_ceiling (b:=373) path ne h (by omega) (by decide)
      (by decide) w (by decide +kernel)⟩
  · intro h
    have w : circuitChainWeight 65 41 150 ≤ 1786477716683315076710459730566*41^150 := by decide +kernel
    have t := rotation_odd_ceiling (b:=5427) path ne h (by decide) (by decide) w (by decide +kernel)
    exact ⟨t, finite_rotation_odd_ceiling (b:=373) path ne h (by omega) (by decide)
      (by decide) w (by decide +kernel)⟩
  · intro h
    have w : circuitChainWeight 65 41 200 ≤ 18133122673470192911619059446531252755444*41^200 := by decide +kernel
    have t := rotation_odd_ceiling (b:=7041) path ne h (by decide) (by decide) w (by decide +kernel)
    exact ⟨t, finite_rotation_odd_ceiling (b:=374) path ne h (by omega) (by decide)
      (by decide) w (by decide +kernel)⟩
  · intro h
    have w : circuitChainWeight 65 41 300 ≤ 1868196662754749837014860456355887994780462367310634632769258*41^300 := by decide +kernel
    have t := rotation_odd_ceiling (b:=10259) path ne h (by decide) (by decide) w (by decide +kernel)
    exact ⟨t, finite_rotation_odd_ceiling (b:=374) path ne h (by omega) (by decide)
      (by decide) w (by decide +kernel)⟩
  · intro h
    have w : circuitChainWeight 65 41 400 ≤ 192474227058215880832359796303491623258689600250491295249867846818833308933262422*41^400 := by decide +kernel
    have t := rotation_odd_ceiling (b:=13469) path ne h (by decide) (by decide) w (by decide +kernel)
    exact ⟨t, finite_rotation_odd_ceiling (b:=375) path ne h (by omega) (by decide)
      (by decide) w (by decide +kernel)⟩

end

/-! ## Effective circuit blocks -/

section CircuitBlocks

open Collatz.Wave4.CycleArcStability Collatz.Wave5A Collatz.Wave5AGrowth

private theorem block_delta : 1 ≤ delta ∧ delta ≤ 8/5 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [delta, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

private theorem block_height_nonneg (x : ℕ) : 0 ≤ bitHeight x :=
  div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))
    (Real.log_nonneg (by norm_num))

private theorem block_edge {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    (c.rise : ℝ) ≤ bitHeight x ∧ bitHeight y ≤ delta * bitHeight x := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · apply (le_div_iff₀ hp).2
    simpa [circuitOdds] using hercher_log_chain (CircuitPath.cons h (.nil y))
  · unfold bitHeight
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (Real.log_le_log (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) y])).trans (hercher_doubled_log h)

private theorem block_split {a b : List Circuit} {x z : ℕ} (p : CircuitPath x (a++b) z) :
    ∃ y, CircuitPath x a y ∧ CircuitPath y b z := by
  induction a generalizing x with
  | nil => exact ⟨x, .nil x, p⟩
  | cons c a ih =>
    cases p with
    | cons f tail =>
      obtain ⟨v,h,k⟩ := ih tail
      exact ⟨v,.cons f h,k⟩

private theorem short_block {t : ℝ} (ht : 0 ≤ t) {x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) : bitHeight z + t ≤ delta^cs.length * (bitHeight x + t) := by
  have hd := block_delta.1
  induction p with
  | nil => simp
  | @cons x y z c cs f _ ih =>
    have h : bitHeight y+t ≤ delta*(bitHeight x+t) := by
      nlinarith only [(block_edge f).2, mul_nonneg (sub_nonneg.mpr hd) ht]
    calc
      _ ≤ _ := ih
      _ ≤ delta^cs.length * (delta*(bitHeight x+t)) := by
        exact mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hd) _)
      _ = _ := by rw [List.length_cons, pow_succ]; ring

private theorem shifted_block_endpoint {r : ℕ} (hr : 0 < r) {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t)
    (block : ∀ {u v : ℕ} {as : List Circuit}, CircuitPath u as v → as.length = r →
      bitHeight v + t ≤ b^r * (bitHeight u + t))
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    bitHeight z + t ≤ delta^(r-1) * (bitHeight x+t) * b^cs.length := by
  have hd := block_delta.1
  have H := add_nonneg (block_height_nonneg x) ht
  by_cases h : cs.length < r
  · calc
      _ ≤ _ := short_block ht p
      _ ≤ delta^(r-1) * (bitHeight x+t) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by omega)) H
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (pow_nonneg (zero_le_one.trans hd) _) H) (one_le_pow₀ hb)
  · let a := cs.take r
    let d := cs.drop r
    have eq : a++d=cs := List.take_append_drop ..
    have alen : a.length=r := by simp [a, Nat.min_eq_left (by omega : r ≤ cs.length)]
    have dlen : d.length < cs.length := by simp [d]; omega
    obtain ⟨y,pre,post⟩ := block_split (eq ▸ p)
    have tail := shifted_block_endpoint hr hb ht block post
    have step := block pre alen
    calc
      _ ≤ _ := tail
      _ ≤ delta^(r-1) * (b^r*(bitHeight x+t)) * b^d.length := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step
          (pow_nonneg (zero_le_one.trans hd) _)) (pow_nonneg (zero_le_one.trans hb) _)
      _ = _ := by
        have len := congrArg List.length eq
        rw [List.length_append, alen] at len
        rw [← len, pow_add]
        ring
termination_by cs.length

private theorem sum_rises_le (cs : List Circuit) (M : ℝ)
    (h : ∀ c ∈ cs, (c.rise : ℝ) ≤ M) : (circuitOdds cs : ℝ) ≤ cs.length*M := by
  induction cs with
  | nil => simp [circuitOdds]
  | cons c cs ih =>
    have step := h c (by simp)
    have tail := ih (fun a ha => h a (by simp [ha]))
    change ((c.rise + circuitOdds cs : ℕ) : ℝ) ≤ ((cs.length+1 : ℕ) : ℝ)*M
    push_cast
    linarith

/-- A uniform affine estimate on every r-circuit block controls all open paths, including
the final incomplete block. The odd-step bound counts every position of the path. -/
theorem affine_block_chain {r : ℕ} (hr : 0 < r) {α C : ℝ} (ha : 1 < α) (hC : 0 ≤ C)
    (block : ∀ {u v : ℕ} {as : List Circuit}, CircuitPath u as v → as.length = r →
      bitHeight v ≤ α*bitHeight u+C)
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (hx : 0 < x) :
    let base := α ^ ((r:ℝ)⁻¹)
    let scale := delta^(r-1) * (1+C/(α-1)) * bitHeight x * base^cs.length
    bitHeight z ≤ scale ∧ (circuitOdds cs : ℝ) ≤ cs.length * scale := by
  let t := C/(α-1)
  let b := α ^ ((r:ℝ)⁻¹)
  have ha0 : 0 ≤ α := by linarith
  have ht : 0 ≤ t := div_nonneg hC (by linarith)
  have hb : 1 ≤ b := Real.one_le_rpow ha.le (by positivity)
  have beq : b^r=α := Real.rpow_inv_natCast_pow ha0 hr.ne'
  have teq : t*(α-1)=C := div_mul_cancel₀ _ (by linarith)
  have shifted {u v : ℕ} {as : List Circuit} (q : CircuitPath u as v) (h : as.length=r) :
      bitHeight v+t ≤ b^r*(bitHeight u+t) := by
    rw [beq]
    nlinarith only [block q h,teq]
  have hx' : 1 ≤ bitHeight x := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ x+1 by omega))
  have start : bitHeight x+t ≤ (1+t)*bitHeight x := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hx')]
  have upper {y : ℕ} {a : List Circuit} (q : CircuitPath x a y) (size : a.length ≤ cs.length) :
      bitHeight y ≤ delta^(r-1)*(1+t)*bitHeight x*b^cs.length := by
    calc
      _ ≤ bitHeight y+t := le_add_of_nonneg_right ht
      _ ≤ _ := shifted_block_endpoint hr hb ht shifted q
      _ ≤ delta^(r-1)*((1+t)*bitHeight x)*b^cs.length := by
        have D : 0 ≤ delta^(r-1) := pow_nonneg (zero_le_one.trans block_delta.1) _
        exact mul_le_mul (mul_le_mul_of_nonneg_left start D) (pow_le_pow_right₀ hb size)
          (pow_nonneg (zero_le_one.trans hb) _) (by positivity)
      _ = _ := by ring
  refine ⟨upper p le_rfl, sum_rises_le cs _ ?_⟩
  intro c hc
  obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp hc
  obtain ⟨y,pre,post⟩ := block_split p
  cases post with
  | cons f _ => exact (block_edge f).1.trans (upper pre (by simp))

private theorem start_factor {c : Circuit} {x y : ℕ} (f : c.Fits x y) :
    x+1 = 2^c.rise * cofactor c x := by
  obtain ⟨d, _, _, h, _, _⟩ := f
  simp [cofactor, h, Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^c.rise)]

private theorem consecutive_factors {c n : Circuit} {x y z : ℕ}
    (f : c.Fits x y) (g : n.Fits y z) :
    2^(c.fall+n.rise)*cofactor n y = 3^c.rise*cofactor c x+(2^c.fall-1) := by
  rw [pow_add, mul_assoc, ← start_factor g, (endpoint_coupling f).1]

/-- The same middle odd part occurs in both shifted-power equations. Eliminating it
gives a single positive shift between the outer cofactors. All identities are integral. -/
theorem three_circuit_cofactors {a b c : Circuit} {x y z w : ℕ}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) :
    let A := 2^(a.fall+b.rise)
    let B := 2^(b.fall+c.rise)
    let D := 2^a.fall-1
    let E := 2^b.fall-1
    A*cofactor b y = 3^a.rise*cofactor a x+D ∧
    B*cofactor c z = 3^b.rise*cofactor b y+E ∧
    (A*B)*cofactor c z = 3^(a.rise+b.rise)*cofactor a x + 3^b.rise*D + A*E := by
  dsimp only
  refine ⟨consecutive_factors f g, consecutive_factors g h, ?_⟩
  rw [mul_assoc, consecutive_factors g h, mul_add, mul_left_comm _ (3^b.rise),
    consecutive_factors f g, pow_add]
  ring

private theorem cofactor_pos_of_fit {a : Circuit} {x y : ℕ} (f : a.Fits x y) :
    0 < cofactor a x := by
  have eq := start_factor f
  by_contra! he
  rw [show cofactor a x = 0 by omega] at eq
  omega

private theorem from_shifted_factors {a b : Circuit} {x d e : ℕ}
    (ar : 0 < a.rise) (af : 0 < a.fall) (br : 0 < b.rise) (ep : 0 < e)
    (start : x+1=2^a.rise*d)
    (shift : 2^(a.fall+b.rise)*e=3^a.rise*d+(2^a.fall-1)) :
    a.Fits x (2^b.rise*e-1) := by
  have bp : 0 < 2^b.rise*e := Nat.mul_pos (by positivity) ep
  have ap : 0 < (2:ℕ)^a.fall := by positivity
  have yp : 2^b.rise*e-1+1 = 2^b.rise*e := by omega
  have eq : 2^a.fall*(2^b.rise*e-1+1)=3^a.rise*d+(2^a.fall-1) := by
    rw [yp, ← mul_assoc, ← pow_add,shift]
  rw [Nat.mul_add_one] at eq
  refine ⟨d,ar,af,start,by omega,?_⟩
  obtain ⟨k,rk⟩ := Nat.exists_eq_succ_of_ne_zero br.ne'
  rw [rk,pow_succ] at bp ⊢
  rw [show (2:ℕ)^k*2*e=2*(2^k*e) by ring] at bp ⊢
  omega

/-- The two coupled equations plus the endpoint factors characterize an actual
three-circuit trajectory in both directions. Internal valleys are recovered uniquely
as dyadic powers times the middle/final cofactors minus one. -/
theorem three_circuit_cofactors_iff {a b c : Circuit} {x w : ℕ}
    (ar : 0 < a.rise) (af : 0 < a.fall) (br : 0 < b.rise) (bf : 0 < b.fall)
    (cr : 0 < c.rise) (cf : 0 < c.fall) :
    (∃ y z, a.Fits x y ∧ b.Fits y z ∧ c.Fits z w) ↔
      ∃ d e j : ℕ, 0 < d ∧ 0 < e ∧ 0 < j ∧ x+1=2^a.rise*d ∧
        2^(a.fall+b.rise)*e=3^a.rise*d+(2^a.fall-1) ∧
        2^(b.fall+c.rise)*j=3^b.rise*e+(2^b.fall-1) ∧
        2^c.fall*w+1=3^c.rise*j ∧ w%2=1 := by
  constructor
  · rintro ⟨y,z,f,g,h⟩
    refine ⟨_,_,_,cofactor_pos_of_fit f,cofactor_pos_of_fit g,cofactor_pos_of_fit h,
      start_factor f,consecutive_factors f g,consecutive_factors g h,?_,h.choose_spec.2.2.2.2⟩
    obtain ⟨j,_,_,eq,out,_⟩ := h
    simpa [cofactor, eq, Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^c.rise)] using out
  · rintro ⟨d,e,j,_,he,hj,start,ab,bc,out,odd⟩
    have ez : 0 < 2^b.rise*e := Nat.mul_pos (by positivity) he
    have jz : 0 < 2^c.rise*j := Nat.mul_pos (by positivity) hj
    exact ⟨_,_,from_shifted_factors ar af br he start ab,
      from_shifted_factors br bf cr hj (by omega) bc, ⟨j,cr,cf,by omega,out,odd⟩⟩

/-- The outer cofactor equation alone, together with the endpoint factors,
characterizes a three-circuit path. Coprimality recovers the intermediate cofactor. -/
theorem three_circuit_outer_cofactors_iff {a b c : Circuit} {x w : ℕ}
    (ar : 0 < a.rise) (af : 0 < a.fall) (br : 0 < b.rise) (bf : 0 < b.fall)
    (cr : 0 < c.rise) (cf : 0 < c.fall) :
    (∃ y z, a.Fits x y ∧ b.Fits y z ∧ c.Fits z w) ↔
      ∃ d j : ℕ, 0 < d ∧ 0 < j ∧ x+1=2^a.rise*d ∧
        2^(a.fall+b.rise)*(2^(b.fall+c.rise)*j) =
          3^b.rise*(3^a.rise*d+(2^a.fall-1)) + 2^(a.fall+b.rise)*(2^b.fall-1) ∧
        2^c.fall*w+1=3^c.rise*j ∧ w%2=1 := by
  rw [three_circuit_cofactors_iff ar af br bf cr cf]
  constructor
  · rintro ⟨d,e,j,hd,_,hj,hx,ab,bc,hw,odd⟩
    refine ⟨d,j,hd,hj,hx,?_,hw,odd⟩
    rw [bc,mul_add,mul_left_comm _ (3^b.rise),ab]
  · rintro ⟨d,j,hd,hj,hx,mixed,hw,odd⟩
    let A : ℕ := 2^(a.fall+b.rise)
    let U := 3^a.rise*d+(2^a.fall-1)
    change A*(2^(b.fall+c.rise)*j)=3^b.rise*U+A*(2^b.fall-1) at mixed
    have cop : Nat.Coprime A (3^b.rise) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have dvd : A ∣ 3^b.rise*U := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right A (2^b.fall-1))).mpr
      exact ⟨_,mixed.symm⟩
    obtain ⟨e,hU⟩ := cop.dvd_of_dvd_mul_left dvd
    have he : 0 < e := by
      have hu : 0 < U := by dsimp [U]; positivity
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at hU
      omega
    refine ⟨d,e,j,hd,he,hj,hx,hU.symm,?_,hw,odd⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < A by dsimp [A]; positivity)
    calc
      _ = 3^b.rise*U + A*(2^b.fall-1) := mixed
      _ = _ := by rw [hU]; ring

private theorem step_dyadic_loss {c : Circuit} {x y : ℕ} (f : c.Fits x y) :
    bitHeight y + (delta-1)*cofactorBits c x + ((c.fall:ℝ)-1) ≤ delta*bitHeight x := by
  have h := (step_loss_bounds f).1
  have e := step_loss_identity f
  unfold bitHeight cofactorBits
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]
  linarith only [h,e]

private theorem paid_nonnegative {c : Circuit} {x y : ℕ} (f : c.Fits x y) :
    0 ≤ (delta-1)*cofactorBits c x := by
  have hd := cofactor_pos_of_fit f
  exact mul_nonneg (sub_nonneg.mpr block_delta.1)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (Real.log_nonneg (by norm_num)))

/-- The table pays for a contraction either on the first edge or on its successor.
Keeping this alternative lets overlapping applications exploit all three cofactors. -/
private theorem current_or_next_loss {A F L : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L) (hF : F ≤ L)
    {a b : Circuit} {x y z : ℕ} (f : a.Fits x y) (g : b.Fits y z)
    (win : bitHeight x ≤ A+F*(a.fall:ℝ) ∨
      bitHeight x ≤ L*max (cofactorBits a x) (cofactorBits b y)) :
    let s := (delta-1)/L
    bitHeight y ≤ (delta-s)*bitHeight x+(1+s*A) ∨
      bitHeight z ≤ delta*bitHeight y-s*bitHeight x := by
  let s := (delta-1)/L
  have d := block_delta
  have ss : 0 ≤ s := div_nonneg (sub_nonneg.mpr d.1) (by linarith)
  have id : s*L=delta-1 := div_mul_cancel₀ _ (by linarith)
  have ha := step_dyadic_loss f
  have hb := step_dyadic_loss g
  have uf := paid_nonnegative f
  have oneA : (1:ℝ) ≤ a.fall := by exact_mod_cast f.choose_spec.2.1
  have oneB : (1:ℝ) ≤ b.fall := by exact_mod_cast g.choose_spec.2.1
  change bitHeight y ≤ (delta-s)*bitHeight x+(1+s*A) ∨ _
  rcases win with gap | cof
  · left
    have bound : s*F ≤ 1 := (mul_le_mul_of_nonneg_left hF ss).trans (by rw [id]; linarith [d.2])
    nlinarith only [mul_le_mul_of_nonneg_left gap ss,ha,uf,
      mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) a.fall)]
  · have cost := mul_le_mul_of_nonneg_left cof ss
    rw [← mul_assoc,id] at cost
    rcases le_total (cofactorBits a x) (cofactorBits b y) with hh | hh
    · right
      change bitHeight z ≤ delta*bitHeight y-s*bitHeight x
      rw [max_eq_right hh] at cost
      linarith only [cost,hb,oneB]
    · left
      rw [max_eq_left hh] at cost
      nlinarith only [cost,ha,oneA,mul_nonneg ss hA]

/-- Overlap two moving-shift estimates with arbitrary constants. Keeping the identity
of the paying cofactor improves the exponent obtained from disjoint pairs. -/
theorem three_circuit_of_separation_windows {A F L : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L) (hF : F ≤ L)
    {a b c : Circuit} {x y z w : ℕ} (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w)
    (win₁ : bitHeight x ≤ A+F*(a.fall:ℝ) ∨
      bitHeight x ≤ L*max (cofactorBits a x) (cofactorBits b y))
    (win₂ : bitHeight y ≤ A+F*(b.fall:ℝ) ∨
      bitHeight y ≤ L*max (cofactorBits b y) (cofactorBits c z)) :
    let s := (delta-1)/L
    bitHeight w ≤ delta^2*(delta-s)*bitHeight x+delta^2*(1+s*A) := by
  let s := (delta-1)/L
  let C := 1+s*A
  have ds := block_delta
  have dp : 0 ≤ delta := zero_le_one.trans ds.1
  have ss : 0 ≤ s := div_nonneg (sub_nonneg.mpr ds.1) (by linarith)
  have ks : 0 ≤ delta-s := by
    have sd := div_le_self (sub_nonneg.mpr ds.1) hL
    dsimp [s]
    linarith
  have c0 : 0 ≤ C := add_nonneg zero_le_one (mul_nonneg ss hA)
  have dx := (block_edge f).2
  have dy := (block_edge g).2
  have dz := (block_edge h).2
  change bitHeight w ≤ delta^2*(delta-s)*bitHeight x+delta^2*C
  rcases current_or_next_loss hA hL hF f g win₁ with e1 | e2
  · change bitHeight y ≤ (delta-s)*bitHeight x+C at e1
    nlinarith only [dz,mul_le_mul_of_nonneg_left dy dp,
      mul_le_mul_of_nonneg_left e1 (sq_nonneg delta)]
  rcases current_or_next_loss hA hL hF g h win₂ with e3 | e4
  · change bitHeight z ≤ (delta-s)*bitHeight y+C at e3
    nlinarith only [dz,mul_le_mul_of_nonneg_left e3 dp,mul_le_mul_of_nonneg_left dx (mul_nonneg dp ks),
      mul_nonneg (mul_nonneg dp (sub_nonneg.mpr ds.1)) c0]
  · change bitHeight z ≤ delta*bitHeight y-s*bitHeight x at e2
    change bitHeight w ≤ delta*bitHeight z-s*bitHeight y at e4
    have pos : 0 ≤ delta^2-s := by nlinarith only [ks, mul_nonneg dp (sub_nonneg.mpr ds.1)]
    have gain := mul_nonneg (mul_nonneg (mul_nonneg dp (by linarith [ds.2] : 0 ≤ 2-delta)) ss)
      (block_height_nonneg x)
    nlinarith only [e4,mul_le_mul_of_nonneg_left e2 dp,mul_le_mul_of_nonneg_left dx pos,gain,
      mul_nonneg (sq_nonneg delta) c0]

private theorem delta_microunits :
    (1584962/1000000 : ℝ) < delta ∧ delta < (1584963/1000000 : ℝ) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [delta,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_three_gt_d9,Real.log_three_lt_d9]

/-- The strong Wave 5A row at both windows. -/
theorem overlapping_three_circuit_bound {a b c : Circuit} {x y z w : ℕ}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w)
    (win₁ : bitHeight x ≤ 1208+8*(a.fall:ℝ) ∨
      bitHeight x ≤ 11*max (cofactorBits a x) (cofactorBits b y))
    (win₂ : bitHeight y ≤ 1208+8*(b.fall:ℝ) ∨
      bitHeight y ≤ 11*max (cofactorBits b y) (cofactorBits c z)) :
    bitHeight w ≤ (delta^2*(delta-(delta-1)/11))*bitHeight x+164 := by
  have estimate := three_circuit_of_separation_windows (by norm_num : (0:ℝ) ≤ 1208)
    (by norm_num) (by norm_num) f g h win₁ win₂
  have hi := delta_microunits.2.le
  have dp := zero_le_one.trans block_delta.1
  have bound : delta^2*(1+(delta-1)/11*1208) ≤ 164 := calc
    _ ≤ (1584963/1000000:ℝ)^2 * (1+(1584963/1000000-1)/11*1208) :=
      mul_le_mul (pow_le_pow_left₀ dp hi _) (by linarith) (by linarith [block_delta.1]) (by positivity)
    _ ≤ _ := by norm_num
  exact estimate.trans (add_le_add le_rfl bound)

/-- Three-edge estimate for the weaker T7 parameter row. Both windows are explicit
so this file can be checked independently of the parallel T7 module. -/
theorem three_circuit_t7_parameters {a b c : Circuit} {x y z w : ℕ}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w)
    (win₁ : bitHeight x ≤ 10749+47*(a.fall:ℝ) ∨
      bitHeight x ≤ 50*max (cofactorBits a x) (cofactorBits b y))
    (win₂ : bitHeight y ≤ 10749+47*(b.fall:ℝ) ∨
      bitHeight y ≤ 50*max (cofactorBits b y) (cofactorBits c z)) :
    bitHeight w ≤ (1581054/1000000:ℝ)^3*bitHeight x+319 := by
  have estimate := three_circuit_of_separation_windows (by norm_num : (0:ℝ) ≤ 10749)
    (by norm_num) (by norm_num) f g h win₁ win₂
  have hi := delta_microunits.2.le
  let Q : ℝ := 1584963/1000000
  have dp := zero_le_one.trans block_delta.1
  have sq : delta^2 ≤ Q^2 := pow_le_pow_left₀ dp hi _
  have coeff : delta^2*(delta-(delta-1)/50) ≤ (1581054/1000000:ℝ)^3 := calc
    _ ≤ Q^2*(Q-(Q-1)/50) := mul_le_mul sq (by dsimp [Q]; linarith)
      (by linarith) (sq_nonneg _)
    _ ≤ _ := by norm_num [Q]
  have add : delta^2*(1+(delta-1)/50*10749) ≤ 319 := calc
    _ ≤ Q^2*(1+(Q-1)/50*10749) := mul_le_mul sq (by dsimp [Q]; linarith)
      (by linarith [block_delta.1]) (sq_nonneg _)
    _ ≤ _ := by norm_num [Q]
  exact estimate.trans (add_le_add (mul_le_mul_of_nonneg_right coeff (block_height_nonneg x)) add)

/-- An exact rational comparison of powers certifies the three-block improvement over
the square root of the Wave 5A pair coefficient. -/
theorem three_base_improves_pair :
    (delta^2*(delta-(delta-1)/11))^2 < (delta^2-(delta-1)/11)^3 := by
  have h := delta_microunits
  have d0 : 0 ≤ delta := zero_le_one.trans block_delta.1
  have lo := pow_le_pow_left₀ (by norm_num : 0 ≤ (1584962/1000000:ℝ)) h.1.le 2
  have hi := pow_le_pow_left₀ d0 h.2.le 2
  have t : delta^2*(delta-(delta-1)/11) ≤ (38481/10000:ℝ) := by
    have a := mul_le_mul hi (by linarith [h.2] : delta-(delta-1)/11 ≤ 1.53179)
      (by linarith : 0 ≤ delta-(delta-1)/11) (by positivity)
    linarith
  have u : (24589/10000:ℝ) ≤ delta^2-(delta-1)/11 := by linarith [h.2]
  have tp := pow_le_pow_left₀ (mul_nonneg (sq_nonneg delta)
    (by linarith : 0 ≤ delta-(delta-1)/11)) t 2
  have up := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 24589/10000) u 3
  linarith only [tp,up]

private theorem early_fall_log {x y : ℕ} {a : Circuit} (f : a.Fits x y) (hy : 11 ≤ y) :
    Real.log ((y:ℝ)+1) < delta*Real.log ((x:ℝ)+1)-(a.fall:ℝ)*Real.log 2+1/11 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have kr : (a.rise:ℝ)*Real.log 2 ≤ Real.log ((x:ℝ)+1) := by
    simpa [circuitOdds] using hercher_log_chain (CircuitPath.cons f (.nil y))
  have ident : delta*Real.log 2=Real.log 3 := div_mul_cancel₀ _ hp.ne'
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11)
    (by exact_mod_cast hy : (11:ℝ) ≤ y)
  nlinarith only [valley_log_update f, mul_le_mul_of_nonneg_left kr (sub_nonneg.mpr block_delta.1),
    inv,congrArg ((a.rise:ℝ)* ·) ident]

private theorem triple_large_internal {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) (hy : 11 ≤ y) (hz : 11 ≤ z) :
    bitHeight w < delta^3*bitHeight x - delta^2*a.fall - delta*b.fall := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ds := block_delta
  have dp := zero_le_one.trans ds.1
  have ww := h.choose_spec.2.2.2.2
  have wp : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have last := Real.log_le_log (by positivity : 0 < (3/2:ℝ)*((w:ℝ)+1))
    (show (3/2:ℝ)*((w:ℝ)+1) ≤ 2*w+1 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num)] at last
  have bound := pow_le_pow_left₀ dp ds.2 2
  unfold bitHeight
  field_simp [hp]
  nlinarith only [mul_le_mul_of_nonneg_left (early_fall_log f hy).le (sq_nonneg delta),
    mul_le_mul_of_nonneg_left (early_fall_log g hz).le dp,last,hercher_doubled_log h,
    Real.log_three_gt_d9,Real.log_two_lt_d9,ds.2,bound]

/-- Exact crossing condition for the elementary envelope retaining both complete falls.
Equality in the threshold gives strict height improvement. The small internal
valleys omitted from the analytic comparison are handled by exact finite dynamics. -/
theorem three_circuit_large_falls {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) {α : ℝ} (ha : 1 < α)
    (falls : (delta^3-α)*bitHeight x ≤ delta^2*a.fall+delta*b.fall) :
    bitHeight w < α*bitHeight x := by
  by_cases both : 11 ≤ y ∧ 11 ≤ z
  · linarith only [triple_large_internal f g h both.1 both.2,falls]
  have small : w ≤ 13 := by
    by_cases sy : y < 11
    · have fin : ∀ i : Fin 11, i.val%2=1 → (scanArc 2 i.val).2 ≤ 13 := by decide +kernel
      have scan := congrArg Prod.snd (scanArc_spec (CircuitPath.cons g (.cons h (.nil w))))
      change (scanArc 2 y).2=w at scan
      rw [← scan]
      exact fin ⟨y,sy⟩ f.choose_spec.2.2.2.2
    · have sz : z < 11 := by omega
      have fin : ∀ i : Fin 11, i.val%2=1 → (scanArc 1 i.val).2 ≤ 13 := by decide +kernel
      have scan := congrArg Prod.snd (scanArc_spec (CircuitPath.cons h (.nil w)))
      change (scanArc 1 z).2=w at scan
      rw [← scan]
      exact fin ⟨z,sz⟩ g.choose_spec.2.2.2.2
  have wx : w ≤ x := by
    by_cases lx : 13 ≤ x
    · exact small.trans lx
    · have fin : ∀ i : Fin 13, (scanArc 3 i.val).2 ≤ i.val := by decide +kernel
      have scan := congrArg Prod.snd (scanArc_spec (CircuitPath.cons f (.cons g (.cons h (.nil w)))))
      change (scanArc 3 x).2=w at scan
      rw [← scan]
      exact fin ⟨x,by omega⟩
  have wH : bitHeight w ≤ bitHeight x :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_right wx 1)) (Real.log_nonneg (by norm_num))
  have xH : (0:ℝ) < bitHeight x := (by exact_mod_cast f.choose_spec.1 : (0:ℝ)<a.rise)
    |>.trans_le (block_edge f).1
  exact wH.trans_lt (lt_mul_of_one_lt_left xH ha)

/-- Specialization of the block theorem to successive, overlapping Padé rows. -/
theorem tabulated_three_block_chain
    (window : ∀ {u v s : ℕ} {a b : Circuit}, a.Fits u v → b.Fits v s →
      bitHeight u ≤ 1208+8*(a.fall:ℝ) ∨ bitHeight u ≤ 11*max (cofactorBits a u) (cofactorBits b v))
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (hx : 0 < x) :
    let α := delta^2*(delta-(delta-1)/11)
    let base := α ^ ((3:ℝ)⁻¹)
    let scale := delta^2*(1+164/(α-1))*bitHeight x*base^cs.length
    bitHeight z ≤ scale ∧ (circuitOdds cs : ℝ) ≤ cs.length*scale := by
  have ds : 3/2 < delta := by
    rw [delta,lt_div_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have d2 : (3/2:ℝ)^2 ≤ delta^2 := pow_le_pow_left₀ (by norm_num) ds.le _
  have ha : 1 < delta^2*(delta-(delta-1)/11) := by
    nlinarith only [mul_nonneg (sq_nonneg delta)
      (by linarith [ds] : 0 ≤ delta-(delta-1)/11-1),d2]
  apply affine_block_chain (r:=3) (by decide) ha (by norm_num : (0:ℝ) ≤ 164) _ p hx
  intro u v as q len
  cases q with
  | nil => simp at len
  | cons f r =>
    cases r with
    | nil => simp at len
    | cons g l =>
      cases l with
      | nil => simp at len
      | cons h t =>
        cases t with
        | nil => exact overlapping_three_circuit_bound f g h (window f g) (window g h)
        | cons _ _ => simp at len

end CircuitBlocks

/-! ## Excursion budgets -/

section
open Collatz.Wave5A Collatz.Wave4.CycleArcStability
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

local notation "OpenBudget₅" => (wave5Decl% Collatz.Wave5A.OpenBudget)
local notation "PairCeiling₅" => (wave5Decl% Collatz.Wave5A.PairCeiling)
local notation "grouped_sound₅" => (wave5Decl% Collatz.Wave5A.grouped_sound)
local notation "prefixPair₅" => (wave5Decl% Collatz.Wave5A.prefixPair)
local notation "tail_budget₅" => (wave5Decl% Collatz.Wave5A.tail_budget)
local notation "rotateAt₅" => (wave5Decl% Collatz.Wave5A.rotateAt)
local notation "joinPath₅" => (wave5Decl% Collatz.Wave5A.joinPath)
local notation "highCount₅" => (wave5Decl% Collatz.Wave5A.highCount)
local notation "valley_len₅" => (wave5Decl% Collatz.Wave5A.valley_len)
local notation "reciprocal_by_count₅" => (wave5Decl% Collatz.Wave5A.reciprocal_by_count)
local notation "narrow_logs₅" => (wave5Decl% Collatz.Wave5A.narrow_logs)

private theorem pairRow24527 : PairCeiling₅ 24527 25423 :=
  grouped_sound₅ (s:=408) (by decide) (by decide) (by decide +kernel)

private theorem pairRow39398 : PairCeiling₅ 39398 40790 :=
  grouped_sound₅ (s:=656) (by decide) (by decide) (by decide +kernel)

private theorem pairRow63259 : PairCeiling₅ 63259 65447 :=
  grouped_sound₅ (s:=1054) (by decide) (by decide) (by decide +kernel)

private theorem extend63259 {m A : ℕ} (tail : OpenBudget₅ 101543 m A) :
    OpenBudget₅ 63259 (m+2) (65446+A) :=
  prefixPair₅ pairRow63259 (by decide +kernel) (by omega) tail

private theorem extend39398 {m A : ℕ} (tail : OpenBudget₅ 63259 m A) :
    OpenBudget₅ 39398 (m+2) (40789+A) :=
  prefixPair₅ pairRow39398 (by decide +kernel) (by omega) tail

private theorem extend24527 {m A : ℕ} (tail : OpenBudget₅ 39398 m A) :
    OpenBudget₅ 24527 (m+2) (25422+A) :=
  prefixPair₅ pairRow24527 (by decide +kernel) (by omega) tail

private theorem extend15458 {m A : ℕ} (tail : OpenBudget₅ 24527 m A) :
    OpenBudget₅ 15458 (m+2) (15504+A) :=
  prefixPair₅ (B:=15458) (M:=15505) (fun f g h => (wave5Decl% Collatz.Wave5A.row15458) f g h) (by decide +kernel) (by omega) tail

private theorem extend9737 {m A : ℕ} (tail : OpenBudget₅ 15458 m A) :
    OpenBudget₅ 9737 (m+2) (9781+A) :=
  prefixPair₅ (B:=9737) (M:=9782) (fun f g h => (wave5Decl% Collatz.Wave5A.row9737) f g h) (by decide +kernel) (by omega) tail

private theorem extend6128 {m A : ℕ} (tail : OpenBudget₅ 9737 m A) :
    OpenBudget₅ 6128 (m+2) (6170+A) :=
  prefixPair₅ (B:=6128) (M:=6171) (fun f g h => (wave5Decl% Collatz.Wave5A.row6128) f g h) (by decide +kernel) (by omega) tail

private theorem extend3852 {m A : ℕ} (tail : OpenBudget₅ 6128 m A) :
    OpenBudget₅ 3852 (m+2) (3892+A) :=
  prefixPair₅ (B:=3852) (M:=3893) (fun f g h => (wave5Decl% Collatz.Wave5A.row3852) f g h) (by decide +kernel) (by omega) tail

private theorem extend2417 {m A : ℕ} (tail : OpenBudget₅ 3852 m A) :
    OpenBudget₅ 2417 (m+2) (2455+A) :=
  prefixPair₅ (B:=2417) (M:=2456) (fun f g h => (wave5Decl% Collatz.Wave5A.row2417) f g h) (by decide +kernel) (by omega) tail

private theorem extend1512 {m A : ℕ} (tail : OpenBudget₅ 2417 m A) :
    OpenBudget₅ 1512 (m+2) (1548+A) :=
  prefixPair₅ (B:=1512) (M:=1549) (fun f g h => (wave5Decl% Collatz.Wave5A.row1512) f g h) (by decide +kernel) (by omega) tail

private theorem extend942 {m A : ℕ} (tail : OpenBudget₅ 1512 m A) :
    OpenBudget₅ 942 (m+2) (976+A) :=
  prefixPair₅ (B:=942) (M:=977) (fun f g h => (wave5Decl% Collatz.Wave5A.row942) f g h) (by decide +kernel) (by omega) tail

private theorem extend583 {m A : ℕ} (tail : OpenBudget₅ 942 m A) :
    OpenBudget₅ 583 (m+2) (615+A) :=
  prefixPair₅ (B:=583) (M:=616) (fun f g h => (wave5Decl% Collatz.Wave5A.row583) f g h) (by decide +kernel) (by omega) tail

private theorem extend363 {m A : ℕ} (tail : OpenBudget₅ 583 m A) :
    OpenBudget₅ 363 (m+2) (378+A) :=
  prefixPair₅ (B:=363) (M:=379) (fun f g h => (wave5Decl% Collatz.Wave5A.row363) f g h) (by decide +kernel) (by omega) tail

private theorem extend224 {m A : ℕ} (tail : OpenBudget₅ 363 m A) :
    OpenBudget₅ 224 (m+2) (238+A) :=
  prefixPair₅ (B:=224) (M:=239) (fun f g h => (wave5Decl% Collatz.Wave5A.row224) f g h) (by decide +kernel) (by omega) tail

private theorem extend138 {m A : ℕ} (tail : OpenBudget₅ 224 m A) :
    OpenBudget₅ 138 (m+2) (149+A) :=
  prefixPair₅ (B:=138) (M:=150) (fun f g h => (wave5Decl% Collatz.Wave5A.row138) f g h) (by decide +kernel) (by omega) tail

private theorem extend84 {m A : ℕ} (tail : OpenBudget₅ 138 m A) :
    OpenBudget₅ 84 (m+2) (93+A) :=
  prefixPair₅ (B:=84) (M:=94) (fun f g h => (wave5Decl% Collatz.Wave5A.row84) f g h) (by decide +kernel) (by omega) tail

private theorem extend49 {m A : ℕ} (tail : OpenBudget₅ 84 m A) :
    OpenBudget₅ 49 (m+2) (61+A) :=
  prefixPair₅ (B:=49) (M:=62) (fun f g h => (wave5Decl% Collatz.Wave5A.row49) f g h) (by decide +kernel) (by omega) tail

private theorem tail49_32 : OpenBudget₅ 49 32 173517 := by
  apply extend49 (m:=30) (A:=173456)
  apply extend84 (m:=28) (A:=173363)
  apply extend138 (m:=26) (A:=173214)
  apply extend224 (m:=24) (A:=172976)
  apply extend363 (m:=22) (A:=172598)
  apply extend583 (m:=20) (A:=171983)
  apply extend942 (m:=18) (A:=171007)
  apply extend1512 (m:=16) (A:=169459)
  apply extend2417 (m:=14) (A:=167004)
  apply extend3852 (m:=12) (A:=163112)
  apply extend6128 (m:=10) (A:=156942)
  apply extend9737 (m:=8) (A:=147161)
  apply extend15458 (m:=6) (A:=131657)
  apply extend24527 (m:=4) (A:=106235)
  apply extend39398 (m:=2) (A:=65446)
  apply extend63259 (m:=0) (A:=0)
  exact tail_budget₅ 101543 0 0 (fun _ h => weight_at_most h (by decide +kernel))

private theorem middle49_40 : OpenBudget₅ 49 40 6976898 := by
  apply extend49 (m:=38) (A:=6976837)
  apply extend84 (m:=36) (A:=6976744)
  apply extend138 (m:=34) (A:=6976595)
  apply extend224 (m:=32) (A:=6976357)
  apply extend363 (m:=30) (A:=6975979)
  apply extend583 (m:=28) (A:=6975364)
  apply extend942 (m:=26) (A:=6974388)
  apply extend1512 (m:=24) (A:=6972840)
  apply extend2417 (m:=22) (A:=6970385)
  apply extend3852 (m:=20) (A:=6966493)
  apply extend6128 (m:=18) (A:=6960323)
  apply extend9737 (m:=16) (A:=6950542)
  apply extend15458 (m:=14) (A:=6935038)
  apply extend24527 (m:=12) (A:=6909616)
  apply extend39398 (m:=10) (A:=6868827)
  apply extend63259 (m:=8) (A:=6803381)
  exact tail_budget₅ 101543 8 67 (fun _ h => weight_at_most h (by decide +kernel))

private theorem split_highs {T x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    ∃ a b y, cs=a++b ∧ CircuitPath x a y ∧ CircuitPath y b z ∧ (b=[] ∨ y<T) ∧
      highCount₅ T (circuitValleys x cs) = a.length + highCount₅ T (circuitValleys y b) := by
  induction p with
  | nil => exact ⟨[],[],_,rfl,.nil _,.nil _,Or.inl rfl,rfl⟩
  | @cons x y z c cs f p ih =>
    by_cases high : T≤x
    · obtain ⟨a,b,v,e,front,rest,hb,cnt⟩ := ih
      exact ⟨c::a,b,v,by simp [e],.cons f front,rest,hb,by
        change (if T≤x then 1 else 0) + highCount₅ T (circuitValleys (c.next x) cs)=_
        rw [f.next_eq,ite_eq_left high,cnt,List.length_cons]; omega⟩
    · exact ⟨[],c::cs,x,rfl,.nil _,.cons f p,Or.inr (by omega),by simp⟩

/-- Charge each excursion above a threshold separately. An allowance affine
in its number of high positions can be summed across arbitrarily many returns. -/
private theorem excursion_budget {T B E h x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z)
    (low : x<T) (few : highCount₅ T (circuitValleys x cs) ≤ h)
    (arc : ∀ {u v : ℕ} {ds : List Circuit}, CircuitPath u ds v → u<T →
      0<ds.length → ds.length≤h+1 → circuitOdds ds ≤ B+(ds.length-1)*E) :
    circuitOdds cs ≤ cs.length*B + highCount₅ T (circuitValleys x cs)*E := by
  suffices go : ∀ n {u v : ℕ} {ds : List Circuit}, ds.length ≤ n → CircuitPath u ds v →
      u<T → highCount₅ T (circuitValleys u ds) ≤ h →
      circuitOdds ds ≤ ds.length*B + highCount₅ T (circuitValleys u ds)*E from
    go cs.length (le_refl _) p low few
  intro n
  induction n with
  | zero =>
    intro u v ds depth path start count
    cases ds with
    | nil => exact Nat.zero_le _
    | cons => simp at depth
  | succ n ih =>
    intro u v ds depth p low few
    cases p with
    | nil => exact Nat.zero_le _
    | @cons x y z c cs f tail =>
      obtain ⟨a,b,v,e,front,rest,last,cnt⟩ := split_highs (T:=T) tail
      have count : highCount₅ T (circuitValleys u (c::cs)) =
          a.length+highCount₅ T (circuitValleys v b) := by
        change (if T≤u then 1 else 0) + highCount₅ T (circuitValleys (c.next u) cs)=_
        rw [f.next_eq,ite_eq_right (by omega),Nat.zero_add,cnt]
      have init := arc (CircuitPath.cons f front) low (by simp)
        (by rw [count] at few; simp; omega)
      have next : circuitOdds b ≤ b.length*B+highCount₅ T (circuitValleys v b)*E := by
        rcases last with rfl | l
        · exact Nat.zero_le _
        · exact ih (by simp only [List.length_cons,e,List.length_append] at depth; omega) rest l (by omega)
      rw [count]
      simp only [e,List.length_cons,List.length_append,Nat.succ_mul,Nat.add_mul]
      simp only [List.length_cons,Nat.add_sub_cancel] at init
      simp only [circuitOdds,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at init next ⊢
      omega

private theorem arc49_len16 : OpenBudget₅ 49 16 4058 := by
  apply extend49 (m:=14) (A:=3997)
  apply extend84 (m:=12) (A:=3904)
  apply extend138 (m:=10) (A:=3755)
  apply extend224 (m:=8) (A:=3517)
  apply extend363 (m:=6) (A:=3139)
  apply extend583 (m:=4) (A:=2524)
  apply extend942 (m:=2) (A:=1548)
  apply extend1512 (m:=0) (A:=0)
  exact tail_budget₅ 2417 0 0 (by intro j h; interval_cases j; decide)

private theorem arc49_len24 : OpenBudget₅ 49 24 26356 := by
  apply extend49 (m:=22) (A:=26295)
  apply extend84 (m:=20) (A:=26202)
  apply extend138 (m:=18) (A:=26053)
  apply extend224 (m:=16) (A:=25815)
  apply extend363 (m:=14) (A:=25437)
  apply extend583 (m:=12) (A:=24822)
  apply extend942 (m:=10) (A:=23846)
  apply extend1512 (m:=8) (A:=22298)
  apply extend2417 (m:=6) (A:=19843)
  apply extend3852 (m:=4) (A:=15951)
  apply extend6128 (m:=2) (A:=9781)
  apply extend9737 (m:=0) (A:=0)
  exact tail_budget₅ 15458 0 0 (by intro j h; interval_cases j; decide)

private theorem arc49_len30 : OpenBudget₅ 49 30 108071 := by
  apply extend49 (m:=28) (A:=108010)
  apply extend84 (m:=26) (A:=107917)
  apply extend138 (m:=24) (A:=107768)
  apply extend224 (m:=22) (A:=107530)
  apply extend363 (m:=20) (A:=107152)
  apply extend583 (m:=18) (A:=106537)
  apply extend942 (m:=16) (A:=105561)
  apply extend1512 (m:=14) (A:=104013)
  apply extend2417 (m:=12) (A:=101558)
  apply extend3852 (m:=10) (A:=97666)
  apply extend6128 (m:=8) (A:=91496)
  apply extend9737 (m:=6) (A:=81715)
  apply extend15458 (m:=4) (A:=66211)
  apply extend24527 (m:=2) (A:=40789)
  apply extend39398 (m:=0) (A:=0)
  exact tail_budget₅ 63259 0 0 (by intro j h; interval_cases j; decide)

private theorem excursion40 {x y : ℕ} {ds : List Circuit} (p : CircuitPath x ds y)
    (low : x<2^40) (ne : 0<ds.length) (len : ds.length≤32) :
    circuitOdds ds ≤ 40+(ds.length-1)*6000 := by
  have xl : x<2^49 := by omega
  by_cases h₁ : ds.length≤1
  · have h := tail_budget₅ 40 1 1 (by intro j h; interval_cases j <;> decide) p low h₁
    omega
  by_cases h₂ : ds.length≤16
  · have h := arc49_len16 p xl h₂; omega
  by_cases h₃ : ds.length≤24
  · have h := arc49_len24 p xl h₃; omega
  by_cases h₄ : ds.length≤30
  · have h := arc49_len30 p xl h₄; omega
  have h := tail49_32 p xl len
  omega

private theorem discounted_reciprocals {m M h t F T : ℝ} (sz : m≤M) (count : t≤h)
    (pos : 0<F) (order : F≤T) : (m-h)/F+h/T ≤ (M-t)/F+t/T := by
  have saving := sub_nonneg.mpr (one_div_le_one_div_of_le pos order)
  calc
    _ = m/F-h*(1/F-1/T) := by ring
    _ ≤ M/F-t*(1/F-1/T) := sub_le_sub (div_le_div_of_nonneg_right sz pos.le)
      (mul_le_mul_of_nonneg_right count saving)
    _ = _ := by ring

/-- Charged excursions force at least 32 high valleys before the next directed denominator. -/
private theorem middle_of_excursions {x F M : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (nx : x≠1) (size : cs.length≤M) (limit : M≤49)
    (hf : 0<F) (hF : F≤2^40)
    (cal : ((M:ℝ)-32)/F + 32/(2^40) ≤ logGap 301994 190537) (big : 190537≤circuitOdds cs)
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds.length=cs.length →
      circuitOdds ds=circuitOdds cs → u≠1 → ∀ v∈circuitValleys u ds, F≤v) :
    10781274 ≤ circuitOdds cs := by
  have fo := floor p rfl rfl nx
  have pos := (circuit_log_gap p ne hf fo).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  obtain ⟨l,u,a,b⟩ := narrow_logs₅
  apply directed_gap_cutoff (p:=16785921) (q:=10590737) (P:=301994) (Q:=190537)
    (by decide) K (by decide) (by push_cast; linarith only [l,u,a,b]) pos
  by_cases all : ∀ v ∈ circuitValleys x cs, 2^40 ≤ v
  · apply (reciprocal_gap_le_of_floor p ne (by decide) all).trans_le
    apply (div_le_div_of_nonneg_right (by exact_mod_cast size.trans limit : (cs.length:ℝ) ≤ 49)
      (Nat.cast_nonneg _)).trans
    norm_num [logGap]; linarith only [l,u,a,b]
  push Not at all
  obtain ⟨v,mem,low⟩ := all
  obtain ⟨a',b',rfl,hp,hg⟩ := rotateAt₅ p mem
  have q := joinPath₅ hg hp
  have eo : circuitOdds (b'++a') = circuitOdds (a'++b') := by simp [circuitOdds,add_comm]
  have es : circuitSteps (a'++b') = circuitSteps (b'++a') := by simp [circuitSteps,add_comm]
  have sz : (b'++a').length ≤ M := by simpa [add_comm] using size
  have szR : ((b'++a').length:ℝ) ≤ M := by exact_mod_cast sz
  have nz : b'++a' ≠ [] := by simpa [and_comm] using ne
  have R := reciprocal_by_count₅ (T:=2^40) hf (by decide) (floor q (by simp [add_comm]) eo (by have := certified_valley_floor p ne nx v mem; omega))
  rw [valley_len₅] at R
  have hc : 32 ≤ highCount₅ (2^40) (circuitValleys v (b'++a')) := by
    by_contra! few
    have bound := excursion_budget (h:=31) q low (by omega) excursion40
    omega
  have cr : (32:ℝ) ≤ highCount₅ (2^40) (circuitValleys v (b'++a')) := by exact_mod_cast hc
  rw [es,←eo]
  apply ((individual_reciprocal_gap q nz).trans_le R).trans_le
  exact (discounted_reciprocals (F:=(F:ℝ)) (T:=((2^40:ℕ):ℝ)) szR cr
    (by exact_mod_cast hf) (by exact_mod_cast hF)).trans (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using cal)

end

section FinalDenominator
open Collatz.Wave5A Collatz.Wave4.CycleArcStability
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local notation "OpenBudget₅" => (wave5Decl% Collatz.Wave5A.OpenBudget)
local notation "PairCeiling₅" => (wave5Decl% Collatz.Wave5A.PairCeiling)
local notation "grouped_sound₅" => (wave5Decl% Collatz.Wave5A.grouped_sound)
local notation "prefixPair₅" => (wave5Decl% Collatz.Wave5A.prefixPair)
local notation "tail_budget₅" => (wave5Decl% Collatz.Wave5A.tail_budget)
local notation "floorOfBudget₅" => (wave5Decl% Collatz.Wave5A.floorOfBudget)
local notation "rotateAt₅" => (wave5Decl% Collatz.Wave5A.rotateAt)
local notation "joinPath₅" => (wave5Decl% Collatz.Wave5A.joinPath)
local notation "highCount₅" => (wave5Decl% Collatz.Wave5A.highCount)
local notation "valley_len₅" => (wave5Decl% Collatz.Wave5A.valley_len)
local notation "reciprocal_by_count₅" => (wave5Decl% Collatz.Wave5A.reciprocal_by_count)
local notation "narrow_logs₅" => (wave5Decl% Collatz.Wave5A.narrow_logs)

private theorem pairRow101543 : PairCeiling₅ 101543 118690 :=
  grouped_sound₅ (s:=8500) (by decide) (by decide) (by decide +kernel)

private theorem pairRow171000 : PairCeiling₅ 171000 197140 :=
  grouped_sound₅ (s:=13000) (by decide) (by decide) (by decide +kernel)

private theorem extend101543 {m A : ℕ} (tail : OpenBudget₅ 171000 m A) :
    OpenBudget₅ 101543 (m+2) (118689+A) :=
  prefixPair₅ pairRow101543 (by decide +kernel) (by omega) tail

private theorem extend171000 {m A : ℕ} (tail : OpenBudget₅ 287000 m A) :
    OpenBudget₅ 171000 (m+2) (197139+A) :=
  prefixPair₅ pairRow171000 (by decide +kernel) (by omega) tail

private theorem middle49_45 : OpenBudget₅ 49 45 31198345 := by
  apply extend49 (m:=43) (A:=31198284)
  apply extend84 (m:=41) (A:=31198191)
  apply extend138 (m:=39) (A:=31198042)
  apply extend224 (m:=37) (A:=31197804)
  apply extend363 (m:=35) (A:=31197426)
  apply extend583 (m:=33) (A:=31196811)
  apply extend942 (m:=31) (A:=31195835)
  apply extend1512 (m:=29) (A:=31194287)
  apply extend2417 (m:=27) (A:=31191832)
  apply extend3852 (m:=25) (A:=31187940)
  apply extend6128 (m:=23) (A:=31181770)
  apply extend9737 (m:=21) (A:=31171989)
  apply extend15458 (m:=19) (A:=31156485)
  apply extend24527 (m:=17) (A:=31131063)
  apply extend39398 (m:=15) (A:=31090274)
  apply extend63259 (m:=13) (A:=31024828)
  apply extend101543 (m:=11) (A:=30906139)
  apply extend171000 (m:=9) (A:=30709000)
  exact tail_budget₅ 287000 9 107 (fun _ h => weight_at_most h (by decide +kernel))

private theorem middle49_46 : OpenBudget₅ 49 46 49279345 := by
  apply extend49 (m:=44) (A:=49279284)
  apply extend84 (m:=42) (A:=49279191)
  apply extend138 (m:=40) (A:=49279042)
  apply extend224 (m:=38) (A:=49278804)
  apply extend363 (m:=36) (A:=49278426)
  apply extend583 (m:=34) (A:=49277811)
  apply extend942 (m:=32) (A:=49276835)
  apply extend1512 (m:=30) (A:=49275287)
  apply extend2417 (m:=28) (A:=49272832)
  apply extend3852 (m:=26) (A:=49268940)
  apply extend6128 (m:=24) (A:=49262770)
  apply extend9737 (m:=22) (A:=49252989)
  apply extend15458 (m:=20) (A:=49237485)
  apply extend24527 (m:=18) (A:=49212063)
  apply extend39398 (m:=16) (A:=49171274)
  apply extend63259 (m:=14) (A:=49105828)
  apply extend101543 (m:=12) (A:=48987139)
  apply extend171000 (m:=10) (A:=48790000)
  exact tail_budget₅ 287000 10 170 (fun _ h => weight_at_most h (by decide +kernel))

private theorem suffix84_40 : (wave5Decl% Collatz.Wave5A.OpenBudget) 84 40 7951284 := by
  apply extend84 (m:=38) (A:=7951191)
  apply extend138 (m:=36) (A:=7951042)
  apply extend224 (m:=34) (A:=7950804)
  apply extend363 (m:=32) (A:=7950426)
  apply extend583 (m:=30) (A:=7949811)
  apply extend942 (m:=28) (A:=7948835)
  apply extend1512 (m:=26) (A:=7947287)
  apply extend2417 (m:=24) (A:=7944832)
  apply extend3852 (m:=22) (A:=7940940)
  apply extend6128 (m:=20) (A:=7934770)
  apply extend9737 (m:=18) (A:=7924989)
  apply extend15458 (m:=16) (A:=7909485)
  apply extend24527 (m:=14) (A:=7884063)
  apply extend39398 (m:=12) (A:=7843274)
  apply extend63259 (m:=10) (A:=7777828)
  apply extend101543 (m:=8) (A:=7659139)
  apply extend171000 (m:=6) (A:=7462000)
  exact (wave5Decl% Collatz.Wave5A.tail_budget) 287000 6 26 (fun _ h => weight_at_most h (by decide +kernel))

private theorem arc49_len42 : OpenBudget₅ 49 42 7951345 :=
  extend49 suffix84_40

private theorem excursion49 {x y : ℕ} {ds : List Circuit} (p : CircuitPath x ds y)
    (low : x<2^49) (ne : 0<ds.length) (len : ds.length≤42) :
    circuitOdds ds ≤ 49+(ds.length-1)*260000 := by
  by_cases h₁ : ds.length≤1
  · have h := tail_budget₅ 49 1 1 (by intro j h; interval_cases j <;> decide) p low h₁
    omega
  by_cases h₂ : ds.length≤32
  · have h := tail49_32 p low h₂
    omega
  have h := arc49_len42 p low len
  omega

/-- At the 28-bit floor the 42 high positions enforce the next directed
denominator. Every marked valley can then be raised to the 49-bit floor. -/
private theorem last45_of_floor28 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (nx : x≠1) (size : cs.length≤45) (big : 10781274≤circuitOdds cs)
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds.length=cs.length →
      circuitOdds ds=circuitOdds cs → u≠1 → ∀ v∈circuitValleys u ds, 2^28≤v) : False := by
  have fo := floor p rfl rfl nx
  have pos := (circuit_log_gap p ne (by decide) fo).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  by_cases all : ∀ v ∈ circuitValleys x cs, 2^49 ≤ v
  · exact impossible_at_floor_49 p ne size all
  push Not at all
  obtain ⟨v,mem,low⟩ := all
  obtain ⟨a',b',rfl,hp,hg⟩ := rotateAt₅ p mem
  have q := joinPath₅ hg hp
  have eo : circuitOdds (b'++a') = circuitOdds (a'++b') := by simp [circuitOdds,add_comm]
  have es : circuitSteps (a'++b') = circuitSteps (b'++a') := by simp [circuitSteps,add_comm]
  have sz : (b'++a').length ≤ 45 := by simpa [add_comm] using size
  have szR : ((b'++a').length:ℝ) ≤ 45 := by exact_mod_cast sz
  have nz : b'++a' ≠ [] := by simpa [and_comm] using ne
  have vn : v≠1 := by have := fo v mem; omega
  have R := reciprocal_by_count₅ (T:=2^49) (by decide) (by decide) (floor q (by simp [add_comm]) eo vn)
  rw [valley_len₅] at R
  have hc : 42 ≤ highCount₅ (2^49) (circuitValleys v (b'++a')) := by
    by_contra! few
    have bound := excursion_budget (h:=41) q low (by omega) excursion49
    omega
  have cr : (42:ℝ) ≤ highCount₅ (2^49) (circuitValleys v (b'++a')) := by exact_mod_cast hc
  obtain ⟨l,u,a,b⟩ := narrow_logs₅
  have next : 64497107 ≤ circuitOdds (a'++b') := by
    apply directed_gap_cutoff (p:=85137581) (q:=53715833) (P:=17087915) (Q:=10781274)
      (by decide) K (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    rw [es,←eo]
    apply ((individual_reciprocal_gap q nz).trans_le R).trans_le
    calc
      _ ≤ ((45:ℝ)-42)/268435456+42/562949953421312 := by
        change (_-(_ : ℝ))/(268435456:ℝ) + _/(562949953421312:ℝ) ≤ _
        exact discounted_reciprocals szR cr (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num [logGap]; linarith only [l,u,a,b]
  exact impossible_at_floor_49 p ne size
    (floorOfBudget₅ p size (show 31198345 < circuitOdds (a'++b') by omega) middle49_45)

end FinalDenominator

section Excursion36
open Collatz.Wave4.CycleArcStability Collatz.Wave5A
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/- Bitwise valuation candidates are inexpensive to evaluate. The two exact
factorizations, positivity, and oddness independently certify every edge. -/
private def guessEdge36 (x : ℕ) : Circuit :=
  let k := ((x+1) ^^^ x).log2
  let peak := 3^k*((x+1)/2^k)-1
  ⟨k,(peak ^^^ (peak-1)).log2⟩

private def validEdge36 (x : ℕ) : Bool :=
  let c := guessEdge36 x
  let d := (x+1)/2^c.rise
  let y := c.next x
  decide (0<c.rise ∧ 0<c.fall ∧ x+1=2^c.rise*d ∧
    2^c.fall*y+1=3^c.rise*d ∧ y%2=1)

private theorem matchEdge36 {x y : ℕ} {c : Circuit} (f : c.Fits x y)
    (valid : validEdge36 x) :
    (guessEdge36 x).rise = c.rise ∧ (guessEdge36 x).next x = y := by
  let e := guessEdge36 x
  have g : e.Fits x (e.next x) := ⟨(x+1)/2^e.rise,of_decide_eq_true valid⟩
  have first := scanArc_spec (CircuitPath.cons g (.nil (e.next x)))
  have second := scanArc_spec (CircuitPath.cons f (.nil y))
  have eq : (circuitOdds [e],e.next x) = (circuitOdds [c],y) := first.symm.trans second
  exact ⟨by simpa [circuitOdds,e] using congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private def tripleCheck36 (x : ℕ) : Bool :=
  let a := guessEdge36 x
  let y := a.next x
  let b := guessEdge36 y
  let z := b.next y
  let c := guessEdge36 z
  decide (validEdge36 x = true ∧ validEdge36 y = true ∧ validEdge36 z = true ∧
    a.rise+b.rise+c.rise≤43 ∧ c.next z<2^55)

private theorem tripleTable36 : (List.range 16).all (fun i => (List.range 256).all fun j =>
    tripleCheck36 ((i*256+j+1)*2^24-1)) := by decide +kernel

private theorem largeRisePrefix36 {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) (low : x<2^36)
    (rise : 24≤a.rise) : a.rise+b.rise+c.rise≤43 ∧ w<2^55 := by
  have ex := f.choose_spec.2.2.1
  obtain ⟨q,hq⟩ : 2^24 ∣ x+1 := ex ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 rise) f.choose
  let i := (q-1)/256
  let j := (q-1)%256
  have hi : i<16 := by dsimp [i]; omega
  have hj : j<256 := Nat.mod_lt _ (by decide)
  have idx : (i*256+j+1)*2^24-1=x := by dsimp [i,j]; omega
  have pass := List.all_eq_true.mp (List.all_eq_true.mp tripleTable36 i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  rw [idx] at pass
  simp only [tripleCheck36,decide_eq_true_eq] at pass
  obtain ⟨v₁,v₂,v₃,budget,cap⟩ := pass
  obtain ⟨e₁,y₁⟩ := matchEdge36 f v₁
  rw [y₁] at v₂ v₃ budget cap
  obtain ⟨e₂,y₂⟩ := matchEdge36 g v₂
  rw [y₂] at v₃ budget cap
  obtain ⟨e₃,y₃⟩ := matchEdge36 h v₃
  rw [e₁,e₂,e₃] at budget
  exact ⟨budget,y₃ ▸ cap⟩

private theorem shortRise36 {x y : ℕ} {a : Circuit} (f : a.Fits x y)
    (low : x<2^36) (rise : a.rise≤23) : y<2^49 := by
  have h := (wave5Decl% Collatz.Wave5A.one_fraction) f
  generalize a.rise=k at h rise
  interval_cases k <;> norm_num at h <;> omega

private theorem excursion36 {x y : ℕ} {cs : List Circuit} (p : CircuitPath x cs y)
    (low : x<2^36) (ne : 0<cs.length) (len : cs.length≤43) :
    circuitOdds cs ≤ 36+(cs.length-1)*250000 := by
  have cap : x<2^49 := by omega
  by_cases one : cs.length≤1
  · have h := (wave5Decl% Collatz.Wave5A.tail_budget) 36 1 1
      (by intro j h; interval_cases j <;> decide) p low one
    omega
  by_cases medium : cs.length≤32
  · have h := tail49_32 p cap medium
    omega
  by_cases short : cs.length≤42
  · have h := arc49_len42 p cap short
    omega
  cases p with
  | nil => simp at ne
  | @cons x y w a as f rest =>
    simp only [List.length_cons] at len short ⊢
    by_cases tiny : a.rise≤23
    · have h := arc49_len42 rest (shortRise36 f low tiny) (by omega)
      simp only [circuitOdds,List.map_cons,List.sum_cons] at h ⊢
      omega
    cases rest with
    | nil => simp at short
    | @cons y z w b bs g later =>
      cases later with
      | nil => simp at short
      | @cons z u w c ds h tail =>
        have pref := largeRisePrefix36 f g h low (by omega)
        simp only [List.length_cons] at len short ⊢
        have last := suffix84_40 tail (by have := pref.2; omega) (by omega)
        simp only [circuitOdds,List.map_cons,List.sum_cons] at last ⊢
        have := pref.1
        omega

end Excursion36

section PackedCertificate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
private theorem packed_27 : bandCheck 2016 420 7 4194331 1024 26874038 6561 := by decide +kernel
private theorem packed_539 : bandCheck 2016 420 7 4194843 1024 8959106 2187 := by decide +kernel
private theorem packed_283 : bandCheck 2016 420 7 4194587 1024 26875678 6561 := by decide +kernel
private theorem packed_795 : bandCheck 2016 420 7 4195099 1024 80636876 19683 := by decide +kernel
private theorem packed_155 : bandCheck 2016 420 7 4194459 1024 8958286 2187 := by decide +kernel
private theorem packed_667 : bandCheck 2016 420 7 4194971 1024 26878139 6561 := by decide +kernel
private theorem packed_411 : bandCheck 2016 420 7 4194715 1024 8958833 2187 := by decide +kernel
private theorem packed_91 : bandCheck 2016 420 7 4194395 1024 26874449 6561 := by decide +kernel
private theorem packed_603 : bandCheck 2016 420 7 4194907 1024 8959243 2187 := by decide +kernel
private theorem packed_859 : bandCheck 2016 420 7 4195163 1024 8959790 2187 := by decide +kernel
private theorem packed_251 : bandCheck 2016 420 7 4194555 1024 26875475 6561 := by decide +kernel
private theorem packed_763 : bandCheck 2016 420 7 4195067 1024 8959585 2187 := by decide +kernel
private theorem packed_1019 : bandCheck 2016 420 7 4195323 1024 8960132 2187 := by decide +kernel
private theorem packed_71 : bandCheck 2016 420 7 4194375 1024 8958107 2187 := by decide +kernel
private theorem packed_327 : bandCheck 2016 420 7 4194631 1024 26875961 6561 := by decide +kernel
private theorem packed_839 : bandCheck 2016 420 7 4195143 1024 8959747 2187 := by decide +kernel
private theorem packed_167 : bandCheck 2016 420 7 4194471 1024 26874935 6561 := by decide +kernel
private theorem packed_679 : bandCheck 2016 420 7 4194983 1024 8959405 2187 := by decide +kernel
private theorem packed_935 : bandCheck 2016 420 7 4195239 1024 8959952 2187 := by decide +kernel
private theorem packed_103 : bandCheck 2016 420 7 4194407 1024 26874524 6561 := by decide +kernel
private theorem packed_615 : bandCheck 2016 420 7 4194919 1024 8959268 2187 := by decide +kernel
private theorem packed_359 : bandCheck 2016 420 7 4194663 1024 26876164 6561 := by decide +kernel
private theorem packed_871 : bandCheck 2016 420 7 4195175 1024 80638334 19683 := by decide +kernel
private theorem packed_231 : bandCheck 2016 420 7 4194535 1024 8958448 2187 := by decide +kernel
private theorem packed_743 : bandCheck 2016 420 7 4195047 1024 26878625 6561 := by decide +kernel
private theorem packed_487 : bandCheck 2016 420 7 4194791 1024 8958995 2187 := by decide +kernel
private theorem packed_207 : bandCheck 2016 420 7 4194511 1024 8958397 2187 := by decide +kernel
private theorem packed_719 : bandCheck 2016 420 7 4195023 1024 26878472 6561 := by decide +kernel
private theorem packed_463 : bandCheck 2016 420 7 4194767 1024 8958944 2187 := by decide +kernel
private theorem packed_47 : bandCheck 2016 420 7 4194351 1024 8958055 2187 := by decide +kernel
private theorem packed_559 : bandCheck 2016 420 7 4194863 1024 26877446 6561 := by decide +kernel
private theorem packed_303 : bandCheck 2016 420 7 4194607 1024 8958602 2187 := by decide +kernel
private theorem packed_111 : bandCheck 2016 420 7 4194415 1024 26874575 6561 := by decide +kernel
private theorem packed_623 : bandCheck 2016 420 7 4194927 1024 8959285 2187 := by decide +kernel
private theorem packed_879 : bandCheck 2016 420 7 4195183 1024 8959832 2187 := by decide +kernel
private theorem packed_239 : bandCheck 2016 420 7 4194543 1024 80626184 19683 := by decide +kernel
private theorem packed_751 : bandCheck 2016 420 7 4195055 1024 26878675 6561 := by decide +kernel
private theorem packed_495 : bandCheck 2016 420 7 4194799 1024 26877035 6561 := by decide +kernel
private theorem packed_1007 : bandCheck 2016 420 7 4195311 1024 8960105 2187 := by decide +kernel
private theorem packed_31 : bandCheck 2016 420 7 4194335 1024 26874062 6561 := by decide +kernel
private theorem packed_543 : bandCheck 2016 420 7 4194847 1024 8959114 2187 := by decide +kernel
private theorem packed_799 : bandCheck 2016 420 7 4195103 1024 8959661 2187 := by decide +kernel
private theorem packed_159 : bandCheck 2016 420 7 4194463 1024 80624645 19683 := by decide +kernel
private theorem packed_671 : bandCheck 2016 420 7 4194975 1024 26878162 6561 := by decide +kernel
private theorem packed_415 : bandCheck 2016 420 7 4194719 1024 26876522 6561 := by decide +kernel
private theorem packed_927 : bandCheck 2016 420 7 4195231 1024 8959934 2187 := by decide +kernel
private theorem packed_223 : bandCheck 2016 420 7 4194527 1024 8958431 2187 := by decide +kernel
private theorem packed_479 : bandCheck 2016 420 7 4194783 1024 26876933 6561 := by decide +kernel
private theorem packed_991 : bandCheck 2016 420 7 4195295 1024 8960071 2187 := by decide +kernel
private theorem packed_63 : bandCheck 2016 420 7 4194367 1024 8958089 2187 := by decide +kernel
private theorem packed_319 : bandCheck 2016 420 7 4194623 1024 26875907 6561 := by decide +kernel
private theorem packed_831 : bandCheck 2016 420 7 4195135 1024 8959729 2187 := by decide +kernel
private theorem packed_191 : bandCheck 2016 420 7 4194495 1024 8958362 2187 := by decide +kernel
private theorem packed_703 : bandCheck 2016 420 7 4195007 1024 26878367 6561 := by decide +kernel
private theorem packed_447 : bandCheck 2016 420 7 4194751 1024 80630180 19683 := by decide +kernel
private theorem packed_959 : bandCheck 2016 420 7 4195263 1024 26880007 6561 := by decide +kernel
private theorem packed_127 : bandCheck 2016 420 7 4194431 1024 26874676 6561 := by decide +kernel
private theorem packed_639 : bandCheck 2016 420 7 4194943 1024 80633870 19683 := by decide +kernel
private theorem packed_383 : bandCheck 2016 420 7 4194687 1024 8958772 2187 := by decide +kernel
private theorem packed_895 : bandCheck 2016 420 7 4195199 1024 26879597 6561 := by decide +kernel
private theorem packed_255 : bandCheck 2016 420 7 4194559 1024 26875496 6561 := by decide +kernel
private theorem packed_767 : bandCheck 2016 420 7 4195071 1024 80636330 19683 := by decide +kernel
private theorem packed_511 : bandCheck 2016 420 7 4194815 1024 80631409 19683 := by decide +kernel
private theorem packed_1023 : bandCheck 2016 420 7 4195327 1024 241923752 59049 := by decide +kernel

private theorem packedBand : bandCheck 2016 420 17 4194304 1 4194304 1 :=
  band_join
    (by decide +kernel)
    (band_join
      (by decide +kernel)
      (band_join
        (band_join
          (by decide +kernel)
          (band_join
            (by decide +kernel)
            (band_join
              (band_join
                (band_join
                  (band_join (band_join packed_27 packed_539) (band_join packed_283 packed_795))
                  (band_join (band_join packed_155 packed_667) (band_join packed_411 (by decide +kernel))))
                (band_join
                  (band_join (band_join packed_91 packed_603) (band_join (by decide +kernel) packed_859))
                  (by decide +kernel)))
              (band_join
                (by decide +kernel)
                (band_join
                  (by decide +kernel)
                  (band_join (band_join packed_251 packed_763) (band_join (by decide +kernel) packed_1019)))))))
        (band_join
          (band_join
            (band_join
              (band_join
                (by decide +kernel)
                (band_join
                  (band_join (band_join packed_71 (by decide +kernel)) (band_join packed_327 packed_839))
                  (by decide +kernel)))
              (band_join
                (band_join
                  (by decide +kernel)
                  (band_join (band_join packed_167 packed_679) (band_join (by decide +kernel) packed_935)))
                (band_join
                  (band_join (band_join packed_103 packed_615) (band_join packed_359 packed_871))
                  (band_join (band_join packed_231 packed_743) (band_join packed_487 (by decide +kernel))))))
            (by decide +kernel))
          (band_join
            (band_join
              (band_join
                (by decide +kernel)
                (band_join
                  (by decide +kernel)
                  (band_join (band_join packed_207 packed_719) (band_join packed_463 (by decide +kernel)))))
              (band_join
                (band_join
                  (band_join (band_join packed_47 packed_559) (band_join packed_303 (by decide +kernel)))
                  (by decide +kernel))
                (band_join
                  (band_join (band_join packed_111 packed_623) (band_join (by decide +kernel) packed_879))
                  (band_join (band_join packed_239 packed_751) (band_join packed_495 packed_1007)))))
            (band_join
              (band_join
                (band_join
                  (band_join (band_join packed_31 packed_543) (band_join (by decide +kernel) packed_799))
                  (band_join (band_join packed_159 packed_671) (band_join packed_415 packed_927)))
                (band_join
                  (by decide +kernel)
                  (band_join (band_join packed_223 (by decide +kernel)) (band_join packed_479 packed_991))))
              (band_join
                (band_join
                  (band_join (band_join packed_63 (by decide +kernel)) (band_join packed_319 packed_831))
                  (band_join (band_join packed_191 packed_703) (band_join packed_447 packed_959)))
                (band_join
                  (band_join (band_join packed_127 packed_639) (band_join packed_383 packed_895))
                  (band_join (band_join packed_255 packed_767) (band_join packed_511 packed_1023)))))))))

end PackedCertificate

/-! ## Verified descent and directed lower bounds -/

section
open Collatz.Wave5A
open Collatz.Wave4.CycleArcStability
open Collatz.Wave1.AdversarialBarriers

set_option quotPrecheck false
set_option Elab.async false

local notation "hit₅" => (wave5Decl% Collatz.Wave5A.Descent.enlarged_hits_one)
local notation "close₅" => (wave5Decl% Collatz.Wave5A.Descent.floor_of_hits)
local notation "iterAdd₅" => (wave5Decl% Collatz.Wave5A.Descent.raw_add)
local notation "logs₅" => (wave5Decl% Collatz.Wave5A.narrow_logs)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem tangent_gain {k : ℕ} (hk : 0 < k) :
    9*(3^k-2^k) ≤ (2*k+1)*3^k := by
  by_cases h : k ≤ 3
  · interval_cases k <;> decide
  · exact (Nat.mul_le_mul_left 9 (Nat.sub_le _ _)).trans
      (Nat.mul_le_mul_right _ (by omega))

private theorem weighted_edge {x y F : ℕ} {c : Circuit} (f : c.Fits x y)
    (hf : 0 < F) (floor : F ≤ x) :
    9*F*(logGap (c.rise+c.fall) c.rise + Real.log y - Real.log x) ≤ 2*c.rise+1 := by
  have xp : (0:ℝ) < x := by exact_mod_cast hf.trans_le floor
  have yp : (0:ℝ) < y := by
    have := f.choose_spec.2.2.2.2
    exact_mod_cast (show 0 < y by omega)
  let T : ℝ := (2:ℝ)^(c.rise+c.fall)*y / (3^c.rise*x)
  have tp : 0 < T := by dsimp [T]; positivity
  have logeq : Real.log T = logGap (c.rise+c.fall) c.rise + Real.log y - Real.log x := by
    rw [show T = _ / _ from rfl, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) yp.ne', Real.log_mul (by positivity) xp.ne',
      Real.log_pow, Real.log_pow]
    unfold logGap
    ring
  have h := Real.log_le_sub_one_of_pos tp
  rw [←logeq]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 9*(F:ℝ))).trans
  have ae : (2:ℝ)^(c.rise+c.fall)*y = 3^c.rise*x + ((3^c.rise-2^c.rise:ℕ):ℝ) := by
    exact_mod_cast f.affine
  have te : T - 1 = ((3^c.rise-2^c.rise:ℕ):ℝ)/(3^c.rise*x) := by
    dsimp [T]
    rw [ae,add_div,div_self (by positivity)]
    ring
  rw [te, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have gain : 9*((3^c.rise-2^c.rise:ℕ):ℝ) ≤ (2*(c.rise:ℝ)+1)*3^c.rise := by
    exact_mod_cast tangent_gain f.choose_spec.1
  have floorR : (F:ℝ) ≤ x := by exact_mod_cast floor
  calc
    _ = F*(9*((3^c.rise-2^c.rise:ℕ):ℝ)) := by ring
    _ ≤ x*((2*(c.rise:ℝ)+1)*3^c.rise) :=
      mul_le_mul floorR gain (by positivity) (by positivity)
    _ = _ := by ring

private theorem weighted_path {x z F : ℕ} {cs : List Circuit} (p : CircuitPath x cs z)
    (hf : 0 < F) (floor : ∀ v ∈ circuitValleys x cs, F ≤ v) :
    9*F*(logGap (circuitSteps cs) (circuitOdds cs) + Real.log z - Real.log x) ≤
      2*(circuitOdds cs:ℝ)+cs.length := by
  induction p with
  | nil => simp [circuitSteps,circuitOdds,logGap]
  | @cons x y z c cs f tail ih =>
    simp only [circuitValleys,f.next_eq,List.forall_mem_cons] at floor
    have edge := weighted_edge f hf floor.1
    specialize ih floor.2
    unfold logGap circuitSteps circuitOdds at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_succ] at *
    linarith only [edge,ih]

/-- A rise of length k costs at most (2k+1)/(9F) at a valley above F.
The coefficient is sharp in the elementary gain bound at k = 1 and k = 2. -/
theorem weighted_odd_gap {x F : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (hf : 0 < F) (floor : ∀ v ∈ circuitValleys x cs, F ≤ v) :
    9*F*logGap (circuitSteps cs) (circuitOdds cs) ≤ 2*(circuitOdds cs:ℝ)+cs.length := by
  simpa using weighted_path p hf floor

/-- Every positive start below the fully checked 28-bit bound reaches one. -/
theorem hits_below_28 {x : ℕ} (hx : 0 < x) (cap : x < 2^28) :
    ∃ t, iter t x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : x < 2^22
    · exact hit₅ hx (by omega)
    have eq : 4194304 + 1*(x-2^22) = x := by omega
    obtain ⟨j,hj⟩ := bandCheck_sound (by decide) packedBand (fun q => ⟨0,rfl⟩) (x-2^22)
      (by omega)
    rw [eq] at hj
    have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
      induction k generalizing n with
      | zero => exact hn
      | succ k ih => apply ih; simp only [step]; split <;> omega
    obtain ⟨k,hk⟩ := ih _ hj (pos j x hx) (by omega)
    exact ⟨j+k, by rw [iterAdd₅, hk]⟩

/-- The smaller certified band is available directly to subsequent descent proofs. -/
theorem hits_below_27 {x : ℕ} (hx : 0 < x) (cap : x < 2^27) : ∃ t, iter t x = 1 :=
  hits_below_28 hx (by omega)

/-- Every valley of a nontrivial closed maximal-circuit path is at least 268,435,456. -/
theorem floor_two_pow_twenty_eight {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, 2^28 ≤ v :=
  close₅ p ne hx hits_below_28

/-- Packed shortcut descent certifies the complete band up to 134,217,728. -/
theorem floor_two_pow_twenty_seven {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, 2^27 ≤ v :=
  close₅ p ne hx hits_below_27

/-- Combining the rise-weighted window with m ≤ S−K puts S/K between
the Farey neighbors 50508/31867 and 24727/15601 at the certified floor. -/
theorem odd_floor_all_lengths {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) : 47468 ≤ circuitOdds cs := by
  have floor := floor_two_pow_twenty_eight p ne hx
  have lo := (eliahou_log_ratio p ne (by decide) floor).1
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Kpos : (0:ℝ) < circuitOdds cs := by
    exact_mod_cast (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  obtain ⟨a,b,c,d⟩ := logs₅
  have lo' : (50508:ℝ)/31867 < delta := by
    rw [delta, div_lt_div_iff₀ (by norm_num) two]
    linarith only [a,b,c,d]
  apply farey_denominator_minimal (p:=50508) (q:=31867) (P:=24727) (Q:=15601)
    (A:=circuitSteps cs) (by decide)
  · exact_mod_cast (div_lt_div_iff₀ (by norm_num) Kpos).mp (lo'.trans lo)
  by_contra! contrary
  have cross : 24727*(circuitOdds cs:ℝ) ≤ (circuitSteps cs:ℝ)*15601 := by exact_mod_cast contrary
  have window := weighted_odd_gap p (by decide) floor
  have length : (circuitOdds cs:ℝ)+cs.length ≤ circuitSteps cs := by exact_mod_cast p.count_bounds.2
  norm_num [logGap] at window
  have coeff : 0 ≤ 2415919104*Real.log 2 - 1 := by linarith only [a,b,c,d]
  have cal : (15601:ℝ)*(2415919104*Real.log 3+1) < 24727*(2415919104*Real.log 2-1) := by
    linarith only [a,b,c,d]
  have h₁ := mul_le_mul_of_nonneg_right cross coeff
  have h₂ := mul_lt_mul_of_pos_right cal Kpos
  nlinarith only [h₁,h₂,window,length]

/-- Directed gap comparisons for hypothetical closed nontrivial paths.
The tighter row discounts fourteen high positions. -/
theorem high_circuit_odd_floors {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) :
    (cs.length ≤ 2933 → 79335 ≤ circuitOdds cs) ∧
    (cs.length ≤ 997 → 190537 ≤ circuitOdds cs) := by
  have floor := floor_two_pow_twenty_eight p ne hx
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  obtain ⟨a,b,c,d⟩ := logs₅
  have first (s : cs.length ≤ 2933) : 79335 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=75235) (Q:=47468)
      (by decide) K (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply (reciprocal_gap_le_of_floor p ne (by decide) floor).trans_le
    apply (div_le_div_of_nonneg_right (by exact_mod_cast s : (cs.length:ℝ) ≤ 2933)
      (Nat.cast_nonneg _)).trans
    norm_num [logGap]
    linarith only [a,b,c,d]
  refine ⟨first,fun s => ?_⟩
  have W := many_high_gap (B:=33) (h:=13) p ne hx s (by decide) floor_two_pow_twenty_eight
    (first (by omega)) (by decide) (by norm_num [highWeight])
  apply directed_gap_cutoff (p:=176251) (q:=111202) (P:=125743) (Q:=79335)
    (by decide) K (by decide) (by push_cast; linarith only [a,b,c,d]) pos
  apply W.trans_le
  norm_num [logGap]
  linarith only [a,b,c,d]

end

/-- At most 49 circuits force the next large directed denominator. -/
theorem odd_floor_through_forty_nine {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (nx : x≠1) (size : cs.length≤49) : 10781274≤circuitOdds cs := by
  have big := (high_circuit_odd_floors p ne nx).2 (by omega)
  obtain ⟨l,u,a,b⟩ := (wave5Decl% Collatz.Wave5A.narrow_logs)
  apply middle_of_excursions (F:=2^28) p ne nx size (by decide) (by decide) (by decide)
    (by norm_num [logGap]; linarith only [l,u,a,b]) big
  intro u ds q len _ nontriv
  have hpos := List.length_pos_iff.mpr ne
  exact floor_two_pow_twenty_eight q (List.length_pos_iff.mp (by omega)) nontriv

/-- Every nonempty closed path with at most forty maximal circuits starts at one. -/
theorem forty_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length≤40) : x=1 := by
  by_contra nx
  have mid := odd_floor_through_forty_nine p ne nx (by omega)
  apply Wave5A.impossible_at_floor_49 p ne (by omega)
  exact (wave5Decl% Collatz.Wave5A.floorOfBudget) p size (show 6976898 < circuitOdds cs by omega) middle49_40

/-- Every nonempty closed path with at most 45 maximal circuits starts at one. -/
theorem forty_five_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length≤45) : x=1 := by
  by_contra nx
  apply last45_of_floor28 p ne nx size (odd_floor_through_forty_nine p ne nx (by omega))
  intro u ds q len _ nontriv
  have hpos := List.length_pos_iff.mpr ne
  exact floor_two_pow_twenty_eight q (List.length_pos_iff.mp (by omega)) nontriv

/-- At most 49 circuits cannot close with every marked valley at least 2^49.
The finite rotation ceiling is below the 4.1-trillion determinant cutoff. -/
theorem impossible49_at_floor49 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 49)
    (floor : ∀ v ∈ circuitValleys x cs, 2^49 ≤ v) : False := by
  have finite := ((explicit_odd_ceilings p ne).1 (by omega)).1
  have weight : circuitChainWeight 65 41 49 ≤ 10937501137*41^49 := by decide +kernel
  have upper := finite_rotation_odd_ceiling (b:=372) p ne size (by omega) (by decide)
    (by decide) weight (by decide +kernel)
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have small := reciprocal_gap_le_of_floor p ne (by decide) floor
  have sizeR : (cs.length : ℝ) ≤ 49 := by exact_mod_cast size
  have R : logGap (circuitSteps cs) (circuitOdds cs) < 49/(2:ℝ)^49 :=
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using small : _ < (cs.length:ℝ)/(2:ℝ)^49)
      |>.trans_le (div_le_div_of_nonneg_right sizeR (by positivity))
  obtain ⟨a,b,c,d⟩ := (wave5Decl% Collatz.Wave5A.narrow_logs)
  have lower : 4100000000000 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=1193652440098) (q:=753110839881) (by decide) K pos R
    · push_cast; linarith only [a,b,c,d]
    · push_cast; linarith only [a,b,c,d]
  omega

section FortySix
open Collatz.Wave4.CycleArcStability Collatz.Wave5A
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Every nonempty closed path with at most 46 maximal circuits starts at one. -/
theorem forty_six_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length≤46) : x=1 := by
  by_contra nx
  have big := odd_floor_through_forty_nine p ne nx (by omega)
  have floor := floor_two_pow_twenty_eight p ne nx
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  obtain ⟨l,u,a,b⟩ := (wave5Decl% Collatz.Wave5A.narrow_logs)
  have next : 64497107≤circuitOdds cs := by
    apply directed_gap_cutoff (p:=85137581) (q:=53715833) (P:=17087915) (Q:=10781274)
      (by decide) K (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    by_cases all : ∀ v∈circuitValleys x cs, 2^36≤v
    · apply (reciprocal_gap_le_of_floor p ne (by decide) all).trans_le
      apply (div_le_div_of_nonneg_right (by exact_mod_cast size : (cs.length:ℝ) ≤ 46)
        (Nat.cast_nonneg _)).trans
      norm_num [logGap]
      linarith only [l,u,a,b]
    push Not at all
    obtain ⟨v,mem,low⟩ := all
    obtain ⟨a',b',rfl,hp,hg⟩ := (wave5Decl% Collatz.Wave5A.rotateAt) p mem
    have q := (wave5Decl% Collatz.Wave5A.joinPath) hg hp
    have eo : circuitOdds (b'++a') = circuitOdds (a'++b') := by simp [circuitOdds,add_comm]
    have es : circuitSteps (a'++b') = circuitSteps (b'++a') := by simp [circuitSteps,add_comm]
    have sz : (b'++a').length ≤ 46 := by simpa [add_comm] using size
    have szR : ((b'++a').length:ℝ) ≤ 46 := by exact_mod_cast sz
    have nz : b'++a' ≠ [] := by simpa [and_comm] using ne
    have vn : v≠1 := by have := floor v mem; omega
    have R := (wave5Decl% Collatz.Wave5A.reciprocal_by_count) (T:=2^36) (by decide)
      (by decide) (floor_two_pow_twenty_eight q nz vn)
    rw [(wave5Decl% Collatz.Wave5A.valley_len)] at R
    have hc : 43 ≤ (wave5Decl% Collatz.Wave5A.highCount) (2^36) (circuitValleys v (b'++a')) := by
      by_contra! few
      have bound := excursion_budget (h:=42) q low (by omega) excursion36
      omega
    have cr : (43:ℝ) ≤ (wave5Decl% Collatz.Wave5A.highCount) (2^36) (circuitValleys v (b'++a')) :=
      by exact_mod_cast hc
    rw [es,←eo]
    apply ((individual_reciprocal_gap q nz).trans_le R).trans_le
    calc
      _ ≤ ((46:ℝ)-43)/268435456+43/68719476736 := by
        change (_-(_ : ℝ))/(268435456:ℝ) + _/(68719476736:ℝ) ≤ _
        exact discounted_reciprocals szR cr (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num [logGap]; linarith only [l,u,a,b]
  exact impossible49_at_floor49 p ne (by omega)
    ((wave5Decl% Collatz.Wave5A.floorOfBudget) p size (show 49279345 < circuitOdds cs by omega) middle49_46)

end FortySix

-- Dependency audit

#print axioms penultimate_rise_lt
#print axioms t6_valley_test
#print axioms rotation_odd_ceiling
#print axioms finite_rotation_odd_ceiling
#print axioms explicit_odd_ceilings
#print axioms impossible49_at_floor49
#print axioms affine_block_chain
#print axioms three_circuit_cofactors
#print axioms three_circuit_cofactors_iff
#print axioms three_circuit_outer_cofactors_iff
#print axioms three_circuit_of_separation_windows
#print axioms overlapping_three_circuit_bound
#print axioms three_circuit_t7_parameters
#print axioms three_base_improves_pair
#print axioms three_circuit_large_falls
#print axioms tabulated_three_block_chain
#print axioms weighted_odd_gap
#print axioms hits_below_28
#print axioms hits_below_27
#print axioms floor_two_pow_twenty_eight
#print axioms floor_two_pow_twenty_seven
#print axioms odd_floor_all_lengths
#print axioms high_circuit_odd_floors
#print axioms odd_floor_through_forty_nine
#print axioms forty_circuit_exclusion
#print axioms forty_five_circuit_exclusion
#print axioms forty_six_circuit_exclusion

end Collatz.Wave6.HighCircuitExclusions
