import Collatz.Theory.EffectiveIrrationality
import Collatz.Wave4.CycleArcStability
import Collatz.Wave4.Wave4RedTeam

/-!
# Unconditional circuit exclusions and effective two-circuit growth

The closed-path theorems use T5 and finite kernel certificates. The open-path
estimates identify the exact hypothesis needed from a moving-gap cofactor bound.
Numerical derivations and the synchronized ghost fixtures are in the Wave 5A report.
-/

namespace Collatz.Wave5A

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Theory.EffectiveIrrationality


/-- The explicit T5 polynomial is already larger than the reciprocal window
when the geometric chain has weight at most 10²² and K is at least 10³⁰. -/
private theorem height_beats_polynomial {K N : ℕ} (hk : 10^30 ≤ K)
    (height : 2^(K / 10^22) ≤ N+1) :
    100/(N:ℝ) ≤ twoLogPowerFloor K := by
  let j := K / 10^22 - 7
  have hk' : K ≤ (2*10^22)*j := by dsimp [j]; omega
  have hden : 100 * 2^j ≤ N := by
    rw [show K / 10^22 = j + 7 by dsimp [j]; omega, pow_add] at height
    have := Nat.one_le_two_pow (n:=j)
    omega
  have hd : 100 * (2:ℝ)^j ≤ N := by exact_mod_cast hden
  have hN : (0:ℝ) < N := (by positivity : (0:ℝ) < 100 * (2:ℝ)^j).trans_le hd
  have hfrac : 100/(N:ℝ) ≤ 1/(2:ℝ)^j := by
    rwa [div_le_div_iff₀ hN (by positivity), one_mul]
  have hr : (10:ℝ)^30 ≤ K := by exact_mod_cast hk
  have kp : (0:ℝ) < K := (by norm_num : (0:ℝ) < 10^30).trans_le hr
  have kj : (K:ℝ) ≤ (2*10^22)*j := by exact_mod_cast hk'
  have ten : Real.log 10 ≤ 3 := by
    have a := Real.log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ) ≤ 2^4)
    rw [Real.log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith [Real.log_two_lt_d9]
  have hlog := Real.log_le_sub_one_of_pos (div_pos kp (by norm_num : (0:ℝ)<10^30))
  rw [Real.log_div kp.ne' (by norm_num), Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have jl := mul_le_mul_of_nonneg_left
    (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) j)
  apply hfrac.trans
  apply one_div_le_one_div_of_le (by positivity)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hlog,ten,jl,kj,hr]

private theorem weight100 {m : ℕ} (hm : m ≤ 100) :
    circuitChainWeight 8 5 m ≤ 10^22 * 5^m := by
  interval_cases m <;> decide +kernel

/-- Absolute odd-step ceiling through 100 circuits, without any verification floor. -/
theorem hundred_circuit_odd_ceiling {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hm : cs.length ≤ 100) :
    circuitOdds cs < 10^30 := by
  by_contra! big
  let K := circuitOdds cs
  let D : ℕ := K / 10^22
  let N := 2^D - 1
  have exponent : 1 ≤ K / 10^22 := by dsimp [K]; omega
  have power : 2 ≤ (2:ℕ)^D := (Nat.pow_le_pow_right (by decide : 0 < 2) exponent : 2^1 ≤ 2^D)
  have hn : 0 < N := by dsimp only [N]; omega
  have height : 2^D ≤ N+1 := by dsimp only [N]; omega
  have valley := rotated_valley_floor (B:=K / 10^22) hp (by decide) (by decide)
    (by decide) (by decide) (weight100 hm) (by dsimp [K]; omega)
  have bounds := circuit_log_gap hp hne hn (fun v hv => by
    have h : 2^D ≤ v+1 := valley v hv
    exact Nat.sub_le_of_le_add h)
  have kp : 0 < K := (List.length_pos_iff.mpr hne).trans_le hp.count_bounds.1
  have lo := polynomial_linearFormBound (circuitSteps cs) K kp bounds.1
  have hi := bounds.2.2.trans_le (div_le_div_of_nonneg_right
    (show (cs.length:ℝ) ≤ 100 by exact_mod_cast hm) (Nat.cast_nonneg N))
  exact (not_lt_of_ge ((height_beats_polynomial big height).trans lo)) hi

/-- Complete exclusion of every nonempty closed path of up to twenty maximal circuits. -/
theorem twenty_circuit_exclusion {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hm : cs.length ≤ 20) : x = 1 := by
  by_contra hx
  have := twenty_circuit_lower_bound hp hne hm hx
  have := hundred_circuit_odd_ceiling hp hne (by omega)
  omega


/-! ## Dyadic rise budgets and the closing ternary constraint -/

open Fin.CommRing

/-- At threshold h the arriving odd cofactor must equal this residue modulo 2^h.
Falls of length at least h all give the same residue. -/
private def candidateInverse (k h : ℕ) : ℕ :=
  Nat.powMod ((2^(2*h+1)+1)/3) k (2^h)

private def nextResidue (u h l : ℕ) : ℕ :=
  ((↑u : Fin (2^h)) * (1 - ↑(2^l : ℕ))).val

private def exactRow (B k h u : ℕ) : Bool :=
  (List.range h).all fun j => decide (2^(B-k) < nextResidue u h (j+1))


/-- Bit i survives exactly when the window beginning at i agrees in every
tested bit. All candidate falls are compared in parallel using natural numbers. -/
private def windowMask (word needle length : ℕ) : ℕ → ℕ
  | 0 => 2^length-1
  | j+1 => windowMask word needle length j &&&
      ((word >>> j) ^^^ (if needle.testBit j then 0 else 2^length-1))

private theorem windowMask_hit {word needle L i w : ℕ} (hi : i < L)
    (hit : word / 2^i % 2^w = needle) : (windowMask word needle L w).testBit i := by
  have bit (j : ℕ) (hj : j < w) : word.testBit (j+i) = needle.testBit j := by
    rw [←hit, ←Nat.shiftRight_eq_div_pow]
    simp [Nat.testBit_mod_two_pow,hj,Nat.add_comm]
  have aux (a : ℕ) (ha : a ≤ w) : (windowMask word needle L a).testBit i := by
    induction a with
    | zero => simpa [windowMask] using hi
    | succ a ih =>
      have e := bit a (by omega)
      have prev := ih (by omega)
      cases hbit : needle.testBit a <;>
        simp [windowMask, prev, Nat.testBit_xor, e, hbit, hi]
  exact aux w le_rfl

private def fastRow (B k h u guard : ℕ) : Bool :=
  let t := B-k+guard
  let w := h-t
  let T := 2^t
  decide (t ≤ h ∧ 2^(B-k) ≤ u%T) &&
    decide (windowMask (u*2^w) (u/T) h w = 0)

private theorem exactRow_of_fast {B k h u g : ℕ} (ub : u < 2^h)
    (pass : fastRow B k h u g) : exactRow B k h u := by
  let t := B-k+g
  let w := h-t
  let T := 2^t
  have tp : 0 < T := by positivity
  obtain ⟨⟨th,margin⟩,empty⟩ : (t ≤ h ∧ 2^(B-k) ≤ u%T) ∧
      windowMask (u*2^w) (u/T) h w = 0 := by
    simpa only [fastRow,Bool.and_eq_true,decide_eq_true_eq] using pass
  have tw : t+w=h := Nat.add_sub_of_le th
  simp only [exactRow,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro j jh
  let l := j+1
  let d := nextResidue u h l
  change 2^(B-k) < d
  by_contra! small
  have dm := small.trans margin
  have du : d ≤ u := dm.trans (Nat.mod_le ..)
  have rem : u*2^l % 2^h = u-d := by
    have fe : (↑(u*2^l) : Fin (2^h)) = ↑(u-d) := by
      rw [Nat.cast_sub du,Nat.cast_mul]
      dsimp only [d,nextResidue]
      rw [Fin.cast_val_eq_self]; ring
    have e := congrArg Fin.val fe
    simpa only [Fin.val_natCast, Nat.mod_eq_of_lt ((Nat.sub_le u d).trans_lt ub)] using e
  have divEq : (u-d)/T = u/T := by
    have hu := Nat.mod_add_div u T
    have eu : u-d = (u%T-d)+T*(u/T) := by omega
    rw [eu,Nat.add_mul_div_left _ _ tp, Nat.div_eq_of_lt
      ((Nat.sub_le ..).trans_lt (Nat.mod_lt u tp)), Nat.zero_add]
  have lh : l ≤ h := jh
  have den : (2:ℕ)^h = T*2^w := by rw [←tw, pow_add]
  have window : u*2^w / 2^(h-l) % 2^w = u/T := by
    rw [←divEq, ←rem, den, Nat.mod_mul_right_div_self]
    congr 1
    calc
      _ = (u*2^w*2^l) / (2^(h-l)*2^l) :=
        (Nat.mul_div_mul_right _ _ (by positivity : 0 < (2:ℕ)^l)).symm
      _ = (u*2^l*2^w) / (T*2^w) := by
        rw [←den,←pow_add,Nat.sub_add_cancel lh]; ac_rfl
      _ = _ := Nat.mul_div_mul_right _ _ (by positivity)
  have hit := windowMask_hit (i:=h-l) (L:=h) (by dsimp [l]; omega) window
  simp [empty] at hit

private def cellCheck (B M k u : ℕ) : Bool :=
  let h := M-k
  decide (B+2*k < M) ||
    (decide (u < 2^h ∧ 3^k*u % 2^h = 1 % 2^h) &&
    (fastRow B k h u (M-B-(B.log2+4)) || fastRow B k h u 2 ||
     fastRow B k h u 5 || fastRow B k h u 9 ||
     fastRow B k h u 14 || exactRow B k h u))

/-- Sweep a short interval of first rises. Halving the modulus and dividing the
running inverse by three gives the candidate for the next rise. Each cell
independently verifies its inverse, so only the residue tests enter the proof. -/
private def checkChunk (B M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, k, u =>
    let modulus := 2^(M-k)
    let v := u % modulus
    let next := (v + (((3 - v%3)*(modulus%3))%3)*modulus)/3
    cellCheck B M k next && checkChunk B M n (k+1) next

private theorem chunk_spec {B M n k u : ℕ} (pass : checkChunk B M n k u)
    {i : ℕ} (hi : i < n) : ∃ v, cellCheck B M (k+i) v := by
  induction n generalizing k i u with
  | zero => omega
  | succ n ih =>
    simp only [checkChunk,Bool.and_eq_true] at pass
    cases i with
    | zero => exact ⟨_,by simpa only [Nat.add_zero] using pass.1⟩
    | succ i => simpa only [Nat.add_assoc,Nat.add_comm 1 i] using ih pass.2 (by omega : i<n)

private def pairCheck (B M : ℕ) : Bool :=
  (List.range ((B+31)/32)).all fun block =>
    let a := 32*block
    checkChunk B M (min 32 (B-a)) (a+1) (candidateInverse a (M-a))

private theorem check_spec {B M k : ℕ} (pass : pairCheck B M) (hk : 0 < k) (kb : k ≤ B) :
    ∃ v, cellCheck B M k v := by
  simp only [pairCheck,List.all_eq_true,List.mem_range] at pass
  have cell := chunk_spec (pass ((k-1)/32) (by omega)) (i:=(k-1)%32) (by omega)
  simpa only [show 32*((k-1)/32)+1+(k-1)%32=k by omega] using cell

private theorem cell_sound {x y z B M : ℕ} {c f : Circuit}
    (a : c.Fits x y) (b : f.Fits y z) (cap : x < 2^B)
    (above : B < M) (pass : ∃ u, cellCheck B M c.rise u) : c.rise + f.rise ≤ M-1 := by
  obtain ⟨d,hk,hl,xd,yd,_⟩ := a
  obtain ⟨e,_,_,ye,_,_⟩ := b
  have dp : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at xd
  have kd : 2^c.rise ≤ x+1 := xd ▸ Nat.le_mul_of_pos_right _ dp
  have kB := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (kd.trans cap)
  by_contra! huge
  let h := M-c.rise
  have hh : 0 < h := by dsimp [h]; omega
  have hf : h ≤ f.rise := by dsimp [h]; omega
  let l := min c.fall h
  have lp : 0 < l := lt_min hl hh
  have lh : l ≤ h := min_le_right ..
  have dcap : d ≤ 2^(B-c.rise) := by
    have h : 2^c.rise*d ≤ 2^c.rise*2^(B-c.rise) := by
      simpa only [← pow_add,Nat.add_sub_of_le kB,← xd] using (show x+1 ≤ 2^B from cap)
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have dy : 2^h ∣ y+1 := ye ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 hf) e
  have y0 : (↑y : Fin (2^h)) + 1 = 0 := by
    rw [← Nat.cast_one (R:=Fin (2^h)), ← Nat.cast_add, Fin.natCast_eq_zero]
    exact dy
  have ly : (↑(2^c.fall : ℕ) : Fin (2^h)) = ↑(2^l : ℕ) := by
    by_cases small : c.fall ≤ h
    · simp [l,small]
    · have eq : l=h := min_eq_right (by omega)
      rw [eq, Fin.natCast_eq_zero.mpr (pow_dvd_pow 2 (by omega : h ≤ c.fall)),
        Fin.natCast_eq_zero.mpr (dvd_refl _)]
  obtain ⟨invNat,row⟩ := pass
  simp only [cellCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at row
  rcases row with cheap | row
  · have ep : 0 < e := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ye
    have fy : 2^f.rise ≤ y+1 := ye ▸ Nat.le_mul_of_pos_right _ ep
    have top : y+1 ≤ 3^c.rise*d := yd ▸ Nat.add_le_add_right
      (Nat.le_mul_of_pos_left y (by positivity : 0 < 2^c.fall)) 1
    have hpow : 3^c.rise*d ≤ 2^c.rise*(x+1) := by
      rw [xd,←Nat.mul_assoc,←Nat.mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    have cap' := Nat.mul_le_mul_left (2^c.rise) (show x+1 ≤ 2^B from cap)
    rw [←pow_add] at cap'
    have fr := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (fy.trans (top.trans (hpow.trans cap')))
    omega
  let u : Fin (2^h) := ↑invNat
  have inv : (↑(3^c.rise : ℕ) : Fin (2^h)) * u = 1 := by
    dsimp only [u]
    rw [← Nat.cast_mul, ← Nat.cast_one (R:=Fin (2^h))]
    apply Fin.ext
    exact row.1.2
  have fact := congrArg (Nat.cast (R:=Fin (2^h))) yd
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,ly] at fact
  have deq : (↑d : Fin (2^h)) = u*(1 - ↑(2^l:ℕ)) := by
    calc
      _ = u*((↑(3^c.rise : ℕ) : Fin (2^h))*d) := by rw [← mul_assoc,mul_comm u,inv,one_mul]
      _ = _ := by rw [←fact,show (↑y : Fin (2^h)) = -1 by linear_combination y0]; ring
  have rcap : nextResidue invNat h l ≤ d := by
    change (u*(1-↑(2^l:ℕ))).val ≤ d
    rw [←deq,Fin.val_natCast]
    exact Nat.mod_le ..
  have inner : exactRow B c.rise h invNat := by
    rcases row.2 with ((((h₀|h₁)|h₂)|h₃)|h₄)|ex
    · exact exactRow_of_fast row.1.1 h₀
    · exact exactRow_of_fast row.1.1 h₁
    · exact exactRow_of_fast row.1.1 h₂
    · exact exactRow_of_fast row.1.1 h₃
    · exact exactRow_of_fast row.1.1 h₄
    · exact ex
  simp only [exactRow,List.all_eq_true,List.mem_range,decide_eq_true_eq] at inner
  have chk := inner (l-1) (by omega)
  rw [Nat.sub_add_cancel lp] at chk
  exact (not_lt_of_ge (rcap.trans dcap)) chk


private def PairCeiling (B M : ℕ) : Prop :=
  ∀ {c f : Circuit} {x y z : ℕ}, c.Fits x y → f.Fits y z → x < 2^B → c.rise+f.rise ≤ M-1

private theorem ungrouped {B M : ℕ} (hB : B<M) (pass : pairCheck B M) : PairCeiling B M := by
  intro c f x y z a b low
  obtain ⟨d,hk,_,eq,_,_⟩ := a
  have dp : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq
  have pow : 2^c.rise ≤ x+1 := eq ▸ Nat.le_mul_of_pos_right _ dp
  exact cell_sound ⟨d,hk,by assumption,eq,by assumption,by assumption⟩ b low hB
    (check_spec pass hk ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (pow.trans low)))

private def grouped (B M s : ℕ) : Bool :=
  (List.range (B/s+1)).all fun i =>
    let k := s*i+1
    let t := s-1
    decide (B<k) || cellCheck (B+t) (M-t) k (candidateInverse k (M-t-k))

/-- A group of s consecutive rises uses one modular row at its lower endpoint.
Moving j rises into the odd cofactor costs at most j additional starting bits. -/
private theorem grouped_sound {B M s : ℕ} (hs : 0<s) (slack : B+(s-1)<M-(s-1))
    (pass : grouped B M s) : PairCeiling B M := by
  intro c f x y z a b low
  obtain ⟨d,hk,hf,eq,ey,odd⟩ := a
  have dp : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq
  have pow : 2^c.rise ≤ x+1 := eq ▸ Nat.le_mul_of_pos_right _ dp
  have kB := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (pow.trans low)
  let i := (c.rise-1)/s
  let k := s*i+1
  let j := (c.rise-1)%s
  have split : k+j=c.rise := by
    have e := Nat.div_add_mod (c.rise-1) s
    dsimp [i,k,j]; omega
  have js : j ≤ s-1 := by have := Nat.mod_lt (c.rise-1) hs; dsimp [j]; omega
  have is : i<B/s+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have kk : k≤B := by omega
  simp only [grouped,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at pass
  have checked := (pass i is).resolve_left kk.not_gt
  let d' := 3^j*d
  let x' := 2^k*d'-1
  let c' : Circuit := ⟨k,c.fall⟩
  have ex : x'+1=2^k*d' := by
    have hp : 0 < 2^k*d' := by dsimp [d']; positivity
    dsimp [x']; omega
  have reduced : c'.Fits x' y := by
    refine ⟨d',by dsimp [c',k]; omega,hf,ex,?_,odd⟩
    change 2^c.fall*y+1=3^k*(3^j*d)
    rw [ey,←split,pow_add]; ring
  have low' : x' < 2^(B+(s-1)) := by
    change x'+1 ≤ _
    rw [ex]
    calc
      2^k*d' ≤ 2^k*((2*2)^j*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
      _ = 2^j*(x+1) := by rw [eq,←split,pow_add,Nat.mul_pow]; ring
      _ ≤ 2^(s-1)*2^B := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) js) low
      _ = _ := by rw [←pow_add,Nat.add_comm]
  have endBound := cell_sound reduced b low' slack ⟨_,checked⟩
  change k+f.rise ≤ (M-(s-1))-1 at endBound
  omega

private def gapWalk (D U A : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, x => decide (U ≤ x%D) && gapWalk D U A n ((x*A)%D)

private theorem gapWalk_spec {D U A n x j : ℕ} (h : gapWalk D U A n x) (hj : j<n) :
    U ≤ (x*A^j)%D := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    simp only [gapWalk,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      simpa only [Nat.mod_mul_mod, pow_succ, Nat.mul_assoc,Nat.mul_comm A (A^j)] using
        ih h.2 (show j<n by omega)

private def D : ℕ := 3^1024
private def A : ℕ := Nat.powMod ((D+1)/2) 1536 D

set_option maxRecDepth 16384 in
private theorem arrivalData : A*2^1536 ≡ 1 [MOD D] ∧ gapWalk D (2^1565) A 7020 (D-1) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 2048 in
/-- In the finite-denominator band, a dyadically small endpoint excludes
1024 ternary factors from its arriving rise. One residue covers 1536 falls. -/
private theorem terminalRise {x y : ℕ} {c : Circuit} (p : c.Fits y x)
    (cap : x<2^29) (hf : c.fall ≤ 10781274) : c.rise ≤ 1023 := by
  by_contra! hr
  obtain ⟨d,_,_,_,eq,_⟩ := p
  have div : D ∣ 2^c.fall*x+1 := eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 hr) d
  have md : 2^c.fall*x ≡ D-1 [MOD D] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [show D-1+1=D by exact Nat.sub_add_cancel (show 1 ≤ D from Nat.pow_pos (by decide : 0<3))]
    exact (Nat.modEq_zero_iff_dvd.mpr div).trans (by simp [Nat.ModEq])
  let j := c.fall/1536
  let r := c.fall%1536
  have jl : j<7020 := by dsimp [j]; omega
  have rl : r<1536 := Nat.mod_lt _ (by decide)
  have eq' : 1536*j+r=c.fall := Nat.div_add_mod ..
  have inv := arrivalData.1.pow j
  have resid : 2^r*x ≡ (D-1)*A^j [MOD D] := by
    calc
      2^r*x ≡ (A*2^1536)^j*(2^r*x) [MOD D] := by simpa only [one_pow,one_mul] using (inv.mul_right (2^r*x)).symm
      _ = A^j*(2^c.fall*x) := by rw [mul_pow,←pow_mul,←eq',pow_add]; ring
      _ ≡ _ [MOD D] := by simpa only [Nat.mul_comm (D-1)] using md.mul_left (A^j)
  have lo := gapWalk_spec arrivalData.2 jl
  have hi : 2^r*x < 2^1565 := by
    calc
      _ < 2^r*2^29 := Nat.mul_lt_mul_of_pos_left cap (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge ((resid.symm ▸ lo).trans (Nat.mod_le ..))) hi

private def riseBits (k : Nat) := List.replicate k true
private def fallBits (l : Nat) := List.replicate l false

private theorem reads_append {u v : List Bool} {x y z : Nat}
    (hu : ReadsParity u x y) (hv : ReadsParity v y z) : ReadsParity (u++v) x z := by
  induction u generalizing x with
  | nil => change x=y at hu; subst x; exact hv
  | cons b u ih => exact ⟨hu.1,ih hu.2⟩

private theorem reads_rise {k a x peak : Nat}
    (hx : x+1=2^k*a) (hp : peak+1=3^k*a) : ReadsParity (riseBits k) x peak := by
  induction k generalizing x a with
  | zero => simp [riseBits, ReadsParity] at *; omega
  | succ k ih =>
    have h2 : x+1=2*(2^k*a) := by rw [hx, pow_succ]; ring
    have h3 : (3*x+1)/2+1=2^k*(3*a) := by
      rw [show 2^k*(3*a)=3*(2^k*a) by ring]
      omega
    have hp' : peak+1=3^k*(3*a) := by rw [hp, pow_succ]; ring
    simpa [riseBits,List.replicate_succ,ReadsParity, show x%2=1 by omega]
      using ih h3 hp'

private theorem reads_fall (l y : Nat) : ReadsParity (fallBits l) (2^l*y) y := by
  induction l with
  | zero => simp [fallBits, ReadsParity]
  | succ l ih =>
    have h : 2^(l+1)*y=2^l*y*2 := by rw [pow_succ]; ring
    simpa [h, fallBits, List.replicate_succ, ReadsParity] using ih


private def flips (b : Bool) : List Bool → ℕ
  | [] => 0
  | d :: w => (if b=d then 0 else 1) + flips d w

private theorem oneRun {prev b : Bool} {k : ℕ} (hk : 0 < k) (w : List Bool) :
    flips prev (List.replicate k b ++ w) = (if prev=b then 0 else 1) + flips b w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [List.replicate_succ,List.cons_append,flips]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ,flips] using ih

private theorem seed_mono (c : RiseCylinder) (w : List Bool) : c.seed ≤ (c.read w).seed := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih => exact (Nat.le_add_right _ _).trans (ih (c.extend b))

/-- Check the number of odd bits directly on all sparse dyadic prefixes. -/
private def oddTree (cap : ℕ) : ℕ → ℕ → ℕ → Bool → RiseCylinder → Bool
  | 0, _, _, _, c => decide (cap ≤ c.seed)
  | d+1, swaps, odds, prev, c =>
    decide (cap ≤ c.seed) ||
      [true,false].all fun b =>
        let cost := if prev=b then 0 else 1
        let odd := if b then 1 else 0
        decide (swaps < cost ∨ cap ≤ (c.extend b).seed) ||
          (decide (odd ≤ odds) && oddTree cap d (swaps-cost) (odds-odd) b (c.extend b))

private theorem oddTree_sound {cap d swaps odds prev c} (pass : oddTree cap d swaps odds prev c)
    (w : List Bool) (few : flips prev w ≤ swaps) (low : (c.read w).seed < cap) :
    w.count true ≤ odds := by
  have live := (seed_mono c w).trans_lt low
  induction d generalizing w c prev swaps odds with
  | zero => exact False.elim (live.not_ge (of_decide_eq_true pass))
  | succ d ih =>
    cases w with
    | nil => simp
    | cons b w =>
      simp only [oddTree,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.and_eq_true] at pass
      have cell := (pass.resolve_left live.not_ge) b (by cases b <;> simp)
      have below := (seed_mono (c.extend b) w).trans_lt low
      simp only [flips] at few
      have ok := cell.resolve_left (fun no => no.elim (by omega) below.not_ge)
      have tail := ih ok.2 w (by omega) low below
      cases b <;> simp_all
      omega

set_option maxRecDepth 10000 in
private theorem firstThreeData : oddTree (2^29) 44 4 35 true (emptyCylinder.extend true) := by
  decide +kernel

private theorem firstThree {a b c : Circuit} {x y z v : ℕ}
    (ha : a.Fits x y) (hb : b.Fits y z) (hc : c.Fits z v) (low : x < 2^29) :
    a.rise+b.rise+c.rise ≤ 36 := by
  obtain ⟨_,ar,af,ax,ay,_⟩ := ha
  obtain ⟨_,br,bf,by',bz,_⟩ := hb
  obtain ⟨_,cr,_,cz,cv,_⟩ := hc
  let w := riseBits a.rise ++ fallBits a.fall ++ riseBits b.rise ++ fallBits b.fall ++ riseBits c.rise
  have read : ReadsParity w x (2^c.fall*v) := by
    exact reads_append (reads_append (reads_append (reads_append (reads_rise ax ay)
      (reads_fall _ _)) (reads_rise by' bz)) (reads_fall _ _)) (reads_rise cz cv)
  have small := (parity_least_lift w).2 x _ read
  have cnt : w.count true = a.rise+b.rise+c.rise := by simp [w,riseBits,fallBits,add_assoc,List.count_replicate]
  have sw : flips true w ≤ 4 := by
    dsimp only [w,riseBits,fallBits]
    simp only [List.append_assoc]
    rw [oneRun ar,oneRun af,oneRun br,oneRun bf]
    conv_lhs => rw [←List.append_nil (List.replicate c.rise true),oneRun cr]
    simp [flips]
  obtain ⟨w',eq⟩ : ∃ w', w=true::w' := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ar.ne'
    simp [w,riseBits,hj,List.replicate_succ]
  rw [eq] at small cnt sw
  have od := oddTree_sound firstThreeData w' (by simpa [flips] using sw) (small.trans_lt low)
  simp only [List.count_cons_self] at cnt
  omega


private def OpenBudget (B m K : ℕ) : Prop :=
  ∀ {x y cs}, CircuitPath x cs y → x < 2^B → cs.length ≤ m → circuitOdds cs ≤ K

private theorem tail_budget (B m W : ℕ)
    (weight : ∀ j ≤ m, circuitChainWeight 65 41 j ≤ W*41^j) : OpenBudget B m (B*W) := by
  intro x y cs path cap len
  have chain := path.rise_chain_bound (p:=65) (q:=41) (by decide) (by decide)
  have endBound : (x+1)^circuitChainWeight 65 41 cs.length ≤ (2^B)^(W*41^cs.length) :=
    (Nat.pow_le_pow_left cap _).trans (Nat.pow_le_pow_right (by positivity) (weight _ len))
  have result := chain.trans endBound
  rw [← pow_mul, ← mul_assoc] at result
  exact Nat.le_of_mul_le_mul_right (Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp result)
    (by positivity)

private theorem one_fraction {x y : ℕ} {c : Circuit} (f : c.Fits x y) :
    3*2^c.rise*(y+1) ≤ 2*3^c.rise*(x+1) := by
  obtain ⟨a,_,hf,hx,hy,ho⟩ := f
  have pow : 2 ≤ 2^c.fall := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ c.fall from hf)
  have hly := Nat.mul_le_mul_right y pow
  have p : 0 < y := by omega
  have mid : 3*(y+1) ≤ 2*(3^c.rise*a) := by omega
  rw [hx]
  calc
    _ = 2^c.rise*(3*(y+1)) := by ring
    _ ≤ 2^c.rise*(2*(3^c.rise*a)) := Nat.mul_le_mul_left _ mid
    _ = _ := by ring

private theorem pair_fraction {a b : Circuit} {x y z J : ℕ} (f : a.Fits x y) (g : b.Fits y z)
    (hJ : a.rise+b.rise ≤ J) : 9*2^J*(z+1) ≤ 4*3^J*(x+1) := by
  let k := a.rise+b.rise
  have core : 9*2^k*(z+1) ≤ 4*3^k*(x+1) := by
    dsimp [k]; rw [pow_add,pow_add]
    calc
      _ = (3*2^a.rise)*(3*2^b.rise*(z+1)) := by ring
      _ ≤ (3*2^a.rise)*(2*3^b.rise*(y+1)) := Nat.mul_le_mul_left _ (one_fraction g)
      _ = (2*3^b.rise)*(3*2^a.rise*(y+1)) := by ring
      _ ≤ (2*3^b.rise)*(2*3^a.rise*(x+1)) := Nat.mul_le_mul_left _ (one_fraction f)
      _ = _ := by ring
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hJ
  change J = k+d at hd
  rw [hd,pow_add,pow_add]
  calc
    _ = 2^d*(9*2^k*(z+1)) := by ring
    _ ≤ 3^d*(4*3^k*(x+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d) core
    _ = _ := by ring

/-- Prefix two rises. Once their total is capped at J, the exact circuit factors
save at least 9/4 in the endpoint height, uniformly even at y=1. -/
private theorem prefixPair {B M H m A : ℕ} (cert : PairCeiling B M)
    (transfer : 4*3^(M-1)*2^B ≤ 9*2^(M-1)*2^H) (short : B ≤ M-1+A)
    (tail : OpenBudget H m A) : OpenBudget B (m+2) (M-1+A) := by
  intro x y cs path cap len
  by_cases hl : cs.length ≤ 1
  · have base := tail_budget B 1 1 (by intro j bound; interval_cases j <;> decide) path cap hl
    simpa using base.trans (by simpa using short : B*1 ≤ M-1+A)
  · obtain ⟨a,b,t,rfl⟩ : ∃ (a b : Circuit) (t : List Circuit), cs = a::b::t := by
      cases cs with
      | nil => simp at hl
      | cons a cs => cases cs with
        | nil => simp at hl
        | cons b t => exact ⟨a,b,t,rfl⟩
    cases path with
    | cons f path => cases path with
      | @cons _ z _ _ _ g rem =>
        have J : a.rise+b.rise ≤ M-1 := cert f g cap
        have upper := (pair_fraction f g J).trans (Nat.mul_le_mul_left (4*3^(M-1)) cap)
        have hcap : z+1 ≤ 2^H := Nat.le_of_mul_le_mul_left (upper.trans transfer) (by positivity)
        have bound := tail rem hcap (by simpa using len)
        simpa [circuitOdds,add_assoc] using Nat.add_le_add J bound


private theorem triplePrefix {m A : ℕ} (short : 87 ≤ 36+A)
    (tail : OpenBudget 49 m A) : OpenBudget 29 (m+3) (36+A) := by
  intro x v cs path cap len
  by_cases small : cs.length ≤ 2
  · have := tail_budget 29 2 3 (by intro i hi; interval_cases i <;> decide) path cap small
    omega
  · obtain ⟨a,b,c,rest,rfl⟩ : ∃ a b c rest, cs=a::b::c::rest := by
      cases cs with
      | nil => simp at small
      | cons a cs => cases cs with
        | nil => simp at small
        | cons b cs => cases cs with
          | nil => simp at small
          | cons c rest => exact ⟨a,b,c,rest,rfl⟩
    cases path with
    | cons f rem => cases rem with
      | cons g rem => cases rem with
        | @cons _ z _ _ _ h last =>
          let J := a.rise+b.rise+c.rise
          have cnt : J ≤ 36 := firstThree f g h cap
          have p₁ := pair_fraction f g (le_refl (a.rise+b.rise))
          have p₂ := Collatz.Wave4D.Circuits.chain_growth (.cons h (.nil z))
          simp only [circuitOdds,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at p₂
          have comb : 9*2^J*(z+1) ≤ 4*3^J*(x+1) := by
            dsimp [J]; rw [pow_add _ (a.rise+b.rise),pow_add _ (a.rise+b.rise)]
            calc
              _ = (9*2^(a.rise+b.rise))*(2^c.rise*(z+1)) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ p₂
              _ = 3^c.rise*(9*2^(a.rise+b.rise)*(_+1)) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ p₁
              _ = _ := by ring
          have extn := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (36-J)) comb
          have ext' : 9*2^36*(z+1) ≤ 4*3^36*(x+1) := by
            have pow36 (b : ℕ) : b^36=b^(36-J)*b^J := by
              rw [←pow_add, Nat.sub_add_cancel cnt]
            rw [pow36 2,pow36 3]
            convert extn using 1 <;> ring
          have bound := ext'.trans (Nat.mul_le_mul_left (4*3^36) cap)
          have lim := bound.trans (by decide : 4*3^36*2^29 ≤ 9*2^36*2^49)
          have zcap := Nat.le_of_mul_le_mul_left lim (by positivity)
          have lastOdd := tail last zcap (by simpa [Nat.add_assoc] using len)
          simpa [circuitOdds,J,Nat.add_assoc] using Nat.add_le_add cnt lastOdd

set_option maxRecDepth 32000 in
private theorem row49 : PairCeiling 49 62 :=
  ungrouped (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row84 : PairCeiling 84 94 :=
  ungrouped (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row138 : PairCeiling 138 150 :=
  ungrouped (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row224 : PairCeiling 224 239 :=
  ungrouped (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row363 : PairCeiling 363 379 :=
  ungrouped (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row583 : PairCeiling 583 616 :=
  grouped_sound (s:=9) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row942 : PairCeiling 942 977 :=
  grouped_sound (s:=11) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row1512 : PairCeiling 1512 1549 :=
  grouped_sound (s:=10) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row2417 : PairCeiling 2417 2456 :=
  grouped_sound (s:=9) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row3852 : PairCeiling 3852 3893 :=
  grouped_sound (s:=11) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row6128 : PairCeiling 6128 6171 :=
  grouped_sound (s:=11) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row9737 : PairCeiling 9737 9782 :=
  grouped_sound (s:=11) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
private theorem row15458 : PairCeiling 15458 15505 :=
  grouped_sound (s:=8) (by decide) (by decide) (by decide +kernel)

private theorem lowArc : OpenBudget 29 32 189058 := by
  apply triplePrefix (m:=29) (A:=189022) (by decide)
  apply prefixPair (B:=49) (M:=62) (H:=84) (m:=27) (A:=188961) row49 (by decide +kernel) (by decide)
  apply prefixPair (B:=84) (M:=94) (H:=138) (m:=25) (A:=188868) row84 (by decide +kernel) (by decide)
  apply prefixPair (B:=138) (M:=150) (H:=224) (m:=23) (A:=188719) row138 (by decide +kernel) (by decide)
  apply prefixPair (B:=224) (M:=239) (H:=363) (m:=21) (A:=188481) row224 (by decide +kernel) (by decide)
  apply prefixPair (B:=363) (M:=379) (H:=583) (m:=19) (A:=188103) row363 (by decide +kernel) (by decide)
  apply prefixPair (B:=583) (M:=616) (H:=942) (m:=17) (A:=187488) row583 (by decide +kernel) (by decide)
  apply prefixPair (B:=942) (M:=977) (H:=1512) (m:=15) (A:=186512) row942 (by decide +kernel) (by decide)
  apply prefixPair (B:=1512) (M:=1549) (H:=2417) (m:=13) (A:=184964) row1512 (by decide +kernel) (by decide)
  apply prefixPair (B:=2417) (M:=2456) (H:=3852) (m:=11) (A:=182509) row2417 (by decide +kernel) (by decide)
  apply prefixPair (B:=3852) (M:=3893) (H:=6128) (m:=9) (A:=178617) row3852 (by decide +kernel) (by decide)
  apply prefixPair (B:=6128) (M:=6171) (H:=9737) (m:=7) (A:=172447) row6128 (by decide +kernel) (by decide)
  apply prefixPair (B:=9737) (M:=9782) (H:=15458) (m:=5) (A:=162666) row9737 (by decide +kernel) (by decide)
  apply prefixPair (B:=15458) (M:=15505) (H:=24527) (m:=3) (A:=147162) row15458 (by decide +kernel) (by decide)
  exact tail_budget 24527 3 6 (by intro j hj; interval_cases j <;> decide +kernel)

private theorem middleArc : OpenBudget 49 33 10426162 := by
  apply prefixPair (B:=49) (M:=62) (H:=84) (m:=31) (A:=10426101) row49 (by decide +kernel) (by decide)
  apply prefixPair (B:=84) (M:=94) (H:=138) (m:=29) (A:=10426008) row84 (by decide +kernel) (by decide)
  apply prefixPair (B:=138) (M:=150) (H:=224) (m:=27) (A:=10425859) row138 (by decide +kernel) (by decide)
  apply prefixPair (B:=224) (M:=239) (H:=363) (m:=25) (A:=10425621) row224 (by decide +kernel) (by decide)
  apply prefixPair (B:=363) (M:=379) (H:=583) (m:=23) (A:=10425243) row363 (by decide +kernel) (by decide)
  apply prefixPair (B:=583) (M:=616) (H:=942) (m:=21) (A:=10424628) row583 (by decide +kernel) (by decide)
  apply prefixPair (B:=942) (M:=977) (H:=1512) (m:=19) (A:=10423652) row942 (by decide +kernel) (by decide)
  apply prefixPair (B:=1512) (M:=1549) (H:=2417) (m:=17) (A:=10422104) row1512 (by decide +kernel) (by decide)
  exact tail_budget 2417 17 4312 (by intro j hj; interval_cases j <;> decide +kernel)

end Collatz.Wave5A


/-! ## Affine height and odd-step bounds on open paths -/

namespace Collatz.Wave5A

open Collatz.Theory Collatz.Wave3.TwoSidedCycles

/-- Height in bits, including the shift used in the circuit factorization. -/
noncomputable def bitHeight (x : ℕ) : ℝ := Real.log ((x : ℝ) + 1) / Real.log 2

private theorem bitHeight_nonneg (x : ℕ) : 0 ≤ bitHeight x :=
  div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))
    (Real.log_nonneg (by norm_num))

private theorem delta_ge_one : 1 ≤ delta := by
  rw [delta, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
  exact Real.log_le_log (by norm_num) (by norm_num)

private theorem edge_bits {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    c.rise ≤ bitHeight x ∧ bitHeight y ≤ delta * bitHeight x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr := hercher_log_chain (CircuitPath.cons h (.nil y))
  have hg := hercher_doubled_log h
  constructor
  · apply (le_div_iff₀ h2).2
    simpa [circuitOdds] using hr
  · unfold bitHeight
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h2.le
    exact (Real.log_le_log (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) y])).trans hg

/-- Shifting each height by t absorbs the affine cost of a pair. -/
private theorem shifted_pair_chain {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t)
    (pair : ∀ {x y z : ℕ} {a c : Circuit}, a.Fits x y → c.Fits y z →
      bitHeight z + t ≤ b^2 * (bitHeight x + t))
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    bitHeight z + t ≤ delta * (bitHeight x + t) * b^cs.length ∧
    (circuitOdds cs : ℝ) ≤ cs.length * (delta * (bitHeight x + t) * b^cs.length) := by
  have hd := delta_ge_one
  have hb0 : 0 ≤ b := by linarith
  induction cs using List.twoStepInduction generalizing x z with
  | nil =>
    cases p
    simp only [List.length_nil, pow_zero, mul_one, circuitOdds, List.map_nil, List.sum_nil,
      Nat.cast_zero, zero_mul, le_refl, and_true]
    exact le_mul_of_one_le_left (add_nonneg (bitHeight_nonneg _) ht) hd
  | singleton a =>
    cases p with
    | cons f tail =>
      cases tail
      obtain ⟨kr, hy⟩ := edge_bits f
      have H : 0 ≤ bitHeight x + t := add_nonneg (bitHeight_nonneg _) ht
      have D := le_mul_of_one_le_left H hd
      have B := le_mul_of_one_le_right (mul_nonneg (by linarith : 0 ≤ delta) H) hb
      simp only [List.length_cons, List.length_nil, Nat.zero_add, pow_one,
        Nat.cast_one, one_mul, circuitOdds, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact ⟨(by nlinarith [mul_nonneg (sub_nonneg.mpr hd) ht] : _ ≤ delta * (bitHeight x+t)) |>.trans B,
        kr.trans ((by linarith : bitHeight x ≤ delta*(bitHeight x+t)).trans B)⟩
  | cons_cons a c cs ih _ =>
    cases p with
    | cons f pt =>
      cases pt with
      | cons g tail =>
        obtain ⟨hy, krest⟩ := ih tail
        have D := pair f g
        have H : 0 ≤ bitHeight x + t := add_nonneg (bitHeight_nonneg _) ht
        let M := delta * (bitHeight x+t) * b^(cs.length+2)
        have m0 : 0 ≤ delta * (bitHeight x+t) := mul_nonneg (by linarith) H
        have m1 : delta * (bitHeight x+t) ≤ M :=
          le_mul_of_one_le_right m0 (one_le_pow₀ hb)
        have m2 : bitHeight x ≤ M := by
          have := le_mul_of_one_le_left H hd
          dsimp only [M] at *
          linarith
        have htail : _ ≤ M := calc
          _ ≤ delta * (b^2 * (bitHeight x+t)) * b^cs.length := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left D (by linarith)) (pow_nonneg hb0 _)
          _ = M := by dsimp only [M]; rw [pow_add]; ring
        obtain ⟨r₁,e₁⟩ := edge_bits f
        have r₂ := (edge_bits g).1.trans e₁
        have r₂' : (c.rise : ℝ) ≤ M :=
          r₂.trans ((mul_le_mul_of_nonneg_left (by linarith : bitHeight x ≤ bitHeight x+t)
            (by linarith : 0 ≤ delta)).trans m1)
        have kt := krest.trans (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg cs.length))
        refine ⟨hy.trans htail, ?_⟩
        change ((a.rise + (c.rise + circuitOdds cs) : ℕ) : ℝ) ≤
          ((cs.length+1+1 : ℕ) : ℝ) * M
        push_cast
        linarith [r₁.trans m2]

/-- An explicit affine estimate on every adjacent pair gives both an endpoint bound
and a total odd-step bound on every open path, including paths of odd length. -/
theorem affine_pair_chain {α C : ℝ} (ha : 1 < α) (hC : 0 ≤ C)
    (pair : ∀ {x y z : ℕ} {a c : Circuit}, a.Fits x y → c.Fits y z →
      bitHeight z ≤ α * bitHeight x + C)
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    let scale := delta * (bitHeight x + C / (α - 1)) * (Real.sqrt α)^cs.length
    bitHeight z ≤ scale ∧ (circuitOdds cs : ℝ) ≤ cs.length * scale := by
  have ha0 : 0 ≤ α := by linarith
  have hs := Real.sq_sqrt ha0
  have hpos : 0 < α-1 := by linarith
  have ht : 0 ≤ C / (α-1) := div_nonneg hC hpos.le
  have eq := div_mul_cancel₀ C hpos.ne'
  have result := shifted_pair_chain (b := Real.sqrt α) (t := C/(α-1))
    (by nlinarith [Real.sqrt_nonneg α, sq_nonneg (Real.sqrt α-1),
      Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ α by linarith)]) ht (by
      intro u v w a c f g
      rw [hs]
      nlinarith only [pair f g, eq]) p
  exact ⟨(le_add_of_nonneg_right ht).trans result.1, result.2⟩

/-- The per-circuit exponential base in the affine chain is strictly below Hercher's. -/
theorem sqrt_pair_exponent_lt {α : ℝ} (hα : α < delta^2) : Real.sqrt α < delta :=
  (Real.sqrt_lt' (lt_of_lt_of_le zero_lt_one delta_ge_one)).2 hα

end Collatz.Wave5A

/-! ## Large first falls and shared cofactor bounds -/

namespace Collatz.Wave5AGrowth

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Theory.EffectiveIrrationality Collatz.Wave5A

private theorem log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem delta_bounds : 1 < delta ∧ delta < 2 := by
  unfold delta
  constructor
  · rw [lt_div_iff₀ log2pos]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · rw [div_lt_iff₀ log2pos]
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

private theorem edge_factors {x y : ℕ} {c : Circuit} (h : c.Fits x y) :
    0 < cofactor c x ∧ x+1 = 2^c.rise * cofactor c x ∧
      2^c.fall*y+1 = 3^c.rise * cofactor c x := by
  obtain ⟨d,_,_,hx,hy,_⟩ := h
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro he; simp [he] at hx)
  simpa [cofactor, hx, Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^c.rise)] using
    (show 0 < d ∧ 2^c.rise*d=2^c.rise*d ∧ 2^c.fall*y+1=3^c.rise*d from ⟨hd,rfl,hy⟩)

/-- A five-or-higher intermediate valley allows the second fall to absorb the
rounding cost from the first. This keeps all bits of the first fall. -/
theorem full_first_fall {x y z : ℕ} {c n : Circuit} (h : c.Fits x y)
    (g : n.Fits y z) (hy : 5 ≤ y) :
    bitHeight z < delta^2 * bitHeight x - delta * c.fall := by
  obtain ⟨hD,hE⟩ := delta_bounds
  have h2 := log2pos
  have pos : 0 ≤ delta := by linarith
  have kr : (c.rise:ℝ) * Real.log 2 ≤ Real.log ((x:ℝ)+1) := by
    simpa [circuitOdds] using hercher_log_chain (CircuitPath.cons h (.nil y))
  have ident : delta * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ h2.ne'
  have kr' := mul_le_mul_of_nonneg_left kr (sub_nonneg.mpr hD.le)
  have upd := valley_log_update h
  have y5 : (5:ℝ) ≤ y := by exact_mod_cast hy
  have ry := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) y5
  have first : Real.log ((y:ℝ)+1) <
      delta * Real.log ((x:ℝ)+1) - c.fall*Real.log 2 + 1/5 := by
    nlinarith only [upd, kr', ry, congrArg ((c.rise:ℝ) * ·) ident]
  have zo := g.choose_spec.2.2.2.2
  have zp : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have second := Real.log_le_log (by positivity : 0 < (3 / 2:ℝ)*((z:ℝ)+1))
    (show (3/2:ℝ)*((z:ℝ)+1) ≤ 2*z+1 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num)] at second
  have zl : Real.log ((z:ℝ)+1) <
      delta^2 * Real.log ((x:ℝ)+1) - delta * c.fall * Real.log 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left first.le pos, second, hercher_doubled_log g,
      Real.log_two_lt_d9, Real.log_three_gt_d9, hE]
  unfold bitHeight
  field_simp [h2]
  linarith only [zl]

/-- For any target above one, the first fall threshold is exactly the
solution of the full-fall linear envelope. This is a sufficient condition. -/
theorem large_first_fall {x y z : ℕ} {c n : Circuit} (h : c.Fits x y)
    (g : n.Fits y z) {α : ℝ} (ha : 1 < α)
    (fall : (delta^2-α) * bitHeight x ≤ delta*c.fall) :
    bitHeight z < α * bitHeight x := by
  by_cases hy : 5 ≤ y
  · linarith only [full_first_fall h g hy, fall]
  have yo := h.choose_spec.2.2.2.2
  have ys : y=1 ∨ y=3 := by omega
  have scan := congrArg Prod.snd (scanArc_spec (CircuitPath.cons g (.nil z)))
  have hz : z=1 := by
    rcases ys with rfl | rfl
    · exact scan.symm.trans (show (scanArc 1 1).2=1 by decide +kernel)
    · exact scan.symm.trans (show (scanArc 1 3).2=1 by decide +kernel)
  have kr : (c.rise:ℝ) ≤ bitHeight x := by
    apply (le_div_iff₀ log2pos).2
    simpa [circuitOdds] using hercher_log_chain (CircuitPath.cons h (.nil y))
  have hp : (1:ℝ) ≤ c.rise := by exact_mod_cast h.choose_spec.1
  rw [hz, show bitHeight 1=1 by norm_num [bitHeight,log2pos.ne']]
  exact ha.trans_le (le_mul_of_one_le_right (by linarith) (hp.trans kr))

/-- The number of bits in the odd part of a valley plus one. -/
noncomputable def cofactorBits (c : Circuit) (x : ℕ) : ℝ :=
  Real.log (cofactor c x) / Real.log 2

private theorem cofactor_bits_nonneg {x y : ℕ} {c : Circuit} (h : c.Fits x y) :
    0 ≤ cofactorBits c x :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (edge_factors h).1)) log2pos.le

private theorem height_factor {x y : ℕ} {c : Circuit} (h : c.Fits x y) :
    bitHeight x = c.rise + cofactorBits c x := by
  obtain ⟨hd, hx, _⟩ := edge_factors h
  have hp : 0 < (cofactor c x:ℝ) := by exact_mod_cast hd
  have eq : (x:ℝ)+1 = (2:ℝ)^c.rise*cofactor c x := by exact_mod_cast hx
  simp [bitHeight,cofactorBits,eq,Real.log_mul (by positivity : (2:ℝ)^c.rise ≠ 0) hp.ne',
    Real.log_pow,add_div,log2pos.ne']

private theorem edge_cost {x y : ℕ} {c : Circuit} (h : c.Fits x y) :
    bitHeight y + (delta-1)*cofactorBits c x + (c.fall-1:ℝ) ≤ delta*bitHeight x := by
  have lo := (step_loss_bounds h).1
  have id := step_loss_identity h
  unfold bitHeight cofactorBits
  field_simp [log2pos]
  nlinarith only [id,lo]

private theorem pair_cost {x y z : ℕ} {c n : Circuit} (h : c.Fits x y) (g : n.Fits y z) :
    bitHeight z ≤ delta^2*bitHeight x -
      (delta-1)*(c.fall+cofactorBits c x+cofactorBits n y) + delta := by
  have hδ := delta_bounds.1
  have δp : 0 ≤ delta := by linarith
  have u := cofactor_bits_nonneg h
  have fl : (1:ℝ) ≤ n.fall := by exact_mod_cast g.choose_spec.2.1
  have flc : (0:ℝ) ≤ c.fall := Nat.cast_nonneg _
  have cost := mul_le_mul_of_nonneg_left (edge_cost h) δp
  have cost' := edge_cost g
  have dcost : 0 ≤ (delta-1)^2 * cofactorBits c x := mul_nonneg (sq_nonneg _) u
  nlinarith only [cost,cost',fl,flc,dcost]
/-- Transfer a pointwise linear bound on the first rise in terms of the two
cofactor heights and the first fall. The S-unit estimate is an explicit premise. -/
theorem pair_of_rise_bound {x y z : ℕ} {c n : Circuit} (h : c.Fits x y) (g : n.Fits y z)
    {B : ℝ} (hB : 0 ≤ B)
    (rise : c.rise ≤ B*(2+c.fall+cofactorBits c x+cofactorBits n y)) :
    bitHeight z ≤ (delta^2-(delta-1)/(B+1))*bitHeight x + (3*delta-2) := by
  have hδ := delta_bounds.1
  have u := cofactor_bits_nonneg h
  have v := cofactor_bits_nonneg g
  have flc : (0:ℝ) ≤ c.fall := Nat.cast_nonneg _
  have paid := pair_cost h g
  have H : bitHeight x/(B+1) ≤ 2+c.fall+cofactorBits c x+cofactorBits n y := by
    apply (div_le_iff₀ (by linarith)).2
    rw [height_factor h]
    linarith only [rise,flc,u,v]
  have result := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hδ.le)
  rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc]
  linarith only [paid,result]

/-- Denominator of a polynomial two-log floor. -/
noncomputable def powerDenominator (j a b : ℕ) : ℝ := (10:ℝ)^a*(j:ℝ)^b

/-- Smaller of the two effective T5 ceilings at a ternary exponent. -/
noncomputable def ternaryValleyCap (j : ℕ) : ℝ :=
  min (powerDenominator j 1300 600) (powerDenominator j 28200 22)

attribute [local irreducible] powerDenominator ternaryValleyCap

/-- Cancellation down to a pure power of three makes the homogeneous
T5 bounds applicable at every first fall. -/
theorem pure_cofactor_valley {x y z J : ℕ} {c n : Circuit} (h : c.Fits x y) (g : n.Fits y z)
    (hk : 0 < J) (cancel : 3^c.rise*cofactor c x = 3^J*cofactor n y) :
    (y : ℝ) < ternaryValleyCap J := by
  have dpos := (edge_factors g).1
  have hY := (edge_factors h).2.2.trans cancel
  have hr := (edge_factors g).2.1
  let T := (2:ℝ)^c.fall
  let d : ℝ := cofactor n y
  have dp : 0 < d := by dsimp only [d]; exact_mod_cast dpos
  have tp : 1 < T := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt h.choose_spec.2.1)
  have yo := h.choose_spec.2.2.2.2
  have yp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have den : 0 < T*y+1 := by positivity
  have num : 0 < T*((y:ℝ)+1) := by positivity
  have h1 : (y:ℝ)+1 = (2:ℝ)^n.rise*d := by dsimp only [d]; exact_mod_cast hr
  have h2 : T*y+1 = (3:ℝ)^J*d := by dsimp only [T,d]; exact_mod_cast hY
  have h3 : T*((y:ℝ)+1) = (2:ℝ)^(c.fall+n.rise)*d := by
    rw [h1,pow_add]; dsimp only [T]; ring
  let R := T*((y:ℝ)+1)/(T*y+1)
  have r1 : 1 < R := by
    apply (lt_div_iff₀ den).2
    linarith only [tp]
  have id : ((c.fall+n.rise:ℕ):ℝ)*Real.log 2 - J*Real.log 3 = Real.log R := by
    dsimp only [R]
    rw [Real.log_div num.ne' den.ne',h3,h2,Real.log_mul (by positivity) dp.ne',
      Real.log_mul (by positivity) dp.ne',Real.log_pow,Real.log_pow]
    ring
  have small : Real.log R < 1 / (y:ℝ) := by
    apply (Real.log_le_sub_one_of_pos (by linarith : 0 < R)).trans_lt
    apply (sub_lt_iff_lt_add).2
    apply (div_lt_iff₀ den).2
    field_simp [yp]
    nlinarith only [yp]
  have kpos : 0 < (J:ℝ) := by exact_mod_cast hk
  have form_lt : |((c.fall+n.rise:ℕ):ℝ)*Real.log 2 - J*Real.log 3| < 1/(y:ℝ) := by
    rw [id,abs_of_pos (Real.log_pos r1)]
    exact small
  have cap (a b : ℕ) (floor : 1/((10:ℝ)^a*(J:ℝ)^b) ≤
      |((c.fall+n.rise:ℕ):ℝ)*Real.log 2 - J*Real.log 3|) :
      (y:ℝ) < powerDenominator J a b := by
    unfold powerDenominator
    exact lt_of_one_div_lt_one_div (mul_pos (pow_pos (by norm_num) a) (pow_pos kpos b))
      (floor.trans_lt form_lt)
  unfold ternaryValleyCap
  exact lt_min (cap 1300 600 (two_log_power_bound (c.fall+n.rise) J hk))
    (cap 28200 22 (two_log_power_bound_twenty_two (c.fall+n.rise) J hk))


/-- Relative to a common odd factor, any two powers of three cancel, including
when a positive ternary exponent occurs in the second cofactor. -/
theorem shared_cofactor_valley {x y z a b w : ℕ} {c n : Circuit} (h : c.Fits x y)
    (g : n.Fits y z) (hd : cofactor c x = 3^a*w) (he : cofactor n y = 3^b*w) :
    let J := c.rise+a-b
    0 < J ∧ (J:ℝ) ≤ bitHeight x ∧
      (y:ℝ) < ternaryValleyCap J := by
  let J := c.rise+a-b
  change 0 < J ∧ (J:ℝ) ≤ bitHeight x ∧ _
  have ep := (edge_factors g).1
  have hey := (edge_factors g).2.1
  have peak := (edge_factors h).2.2
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro hw; simp [hw] at he; omega)
  have ng : 1 < (2:ℕ)^n.rise := one_lt_pow₀ (by decide) g.choose_spec.1.ne'
  have e_lt : cofactor n y < y+1 := by
    rw [hey]; simpa using (Nat.mul_lt_mul_of_pos_right ng ep)
  have rise_lt : cofactor n y < 3^c.rise*cofactor c x := e_lt.trans_le (by
    rw [← peak]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) 1)
  have ba : b < c.rise+a := by
    rw [hd,he,← Nat.mul_assoc,← pow_add] at rise_lt
    by_contra! hb
    exact (not_lt_of_ge (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) hb))) rise_lt
  have jpos : 0<J := by dsimp [J]; omega
  have jf : J+b=c.rise+a := by dsimp [J]; omega
  have cancel : 3^c.rise*cofactor c x = 3^J*cofactor n y := by
    rw [he,hd,← Nat.mul_assoc,← pow_add,← jf,pow_add]; ring
  have dle : 2^a ≤ cofactor c x := by
    rw [hd]; exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a).trans (Nat.le_mul_of_pos_right _ wp)
  have dle' : (2:ℝ)^a ≤ cofactor c x := by exact_mod_cast dle
  have ai : (a:ℝ) ≤ cofactorBits c x := by
    apply (le_div_iff₀ log2pos).2
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) dle'
  have jj : J ≤ c.rise+a := by omega
  have jj' : (J:ℝ) ≤ c.rise+a := by exact_mod_cast jj
  have jh : (J:ℝ) ≤ bitHeight x := by rw [height_factor h]; linarith
  exact ⟨jpos,jh,pure_cofactor_valley h g jpos cancel⟩

/-- Equal odd cofactors give the exponent of the first rise itself. -/
theorem equal_cofactor_valley {x y z : ℕ} {c n : Circuit} (h : c.Fits x y) (g : n.Fits y z)
    (same : cofactor c x = cofactor n y) :
    (y : ℝ) < ternaryValleyCap c.rise :=
  pure_cofactor_valley h g h.choose_spec.1 (congrArg (3^c.rise * ·) same)

end Collatz.Wave5AGrowth

/-! ## Directed comparisons with several large valleys -/

namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability

private def highCount (T : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => (if T ≤ v then 1 else 0) + highCount T vs

/-- Geometric cost of successive high positions above the dyadic cap, at slope 65/41. -/
noncomputable def highWeight : ℕ → ℝ
  | 0 => 0
  | i+1 => 1 + (65/41:ℝ) * highWeight i

private theorem highWeight_nonneg (i : ℕ) : 0 ≤ highWeight i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [highWeight]; positivity

private theorem highWeight_mono : Monotone highWeight := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [highWeight]
  linarith [highWeight_nonneg i]

private theorem bits_of_cap {x B : ℕ} (h : x < 2^B) : bitHeight x ≤ B := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
  have hx : (x:ℝ)+1 ≤ (2:ℝ)^B := by exact_mod_cast (show x+1 ≤ 2^B by omega)
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hx

private theorem delta_upper_precise : delta ≤ 65/41 := by
  rw [delta, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- Only a position above the chosen cap can propagate the current geometric
height into the next position. Each visit below the cap restarts the estimate. -/
private theorem high_count_budget {x z B : ℕ} {cs : List Circuit} (p : CircuitPath x cs z)
    {V : ℝ} (hv : bitHeight x ≤ V) (hB : (65/41:ℝ)*B ≤ V) :
    (circuitOdds cs : ℝ) ≤ cs.length * B +
      V * highWeight (highCount (2^B) (circuitValleys x cs)) := by
  induction p generalizing V with
  | nil => simp [circuitOdds, circuitValleys, highCount, highWeight]
  | @cons x y z c cs f path ih =>
    have ⟨kr, hy⟩ := edge_bits f
    have step := hy.trans (mul_le_mul_of_nonneg_right delta_upper_precise (bitHeight_nonneg x))
    have hV : 0 ≤ V := (bitHeight_nonneg _).trans hv
    simp only [circuitValleys, f.next_eq, highCount, List.length_cons, Nat.cast_succ,
      circuitOdds, List.map_cons, List.sum_cons, Nat.cast_add]
    by_cases hi : 2^B ≤ x
    · rw [ite_eq_left hi, Nat.one_add, highWeight]
      have keep : (65/41:ℝ)*B ≤ 65/41*V := by linarith
      have rest := ih (step.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) keep
      change (c.rise : ℝ) + (circuitOdds cs : ℝ) ≤ _
      linarith only [rest, kr, hv, Nat.cast_nonneg (α:=ℝ) B]
    · rw [ite_eq_right hi, zero_add]
      have hx := bits_of_cap (lt_of_not_ge hi)
      have rest := ih (step.trans ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans hB)) hB
      change (c.rise : ℝ) + (circuitOdds cs : ℝ) ≤ _
      linarith only [rest, kr, hx]

private theorem reciprocal_by_count {N T : ℕ} (hn : 0 < N) (ht : 0 < T)
    {vs : List ℕ} (floor : ∀ v ∈ vs, N ≤ v) :
    (vs.map (fun (v : ℕ) => 1/(v:ℝ))).sum ≤
      (vs.length - (highCount T vs : ℝ)) / N + (highCount T vs : ℝ) / T := by
  induction vs with
  | nil => simp [highCount]
  | cons v vs ih =>
    have rest := ih (fun w hw => floor w (List.mem_cons_of_mem _ hw))
    have base := floor v (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, highCount]
    by_cases high : T ≤ v
    · rw [ite_eq_left high, Nat.cast_add, Nat.cast_one]
      have head := one_div_le_one_div_of_le (by exact_mod_cast ht : (0:ℝ)<T)
        (by exact_mod_cast high : (T:ℝ)≤v)
      convert add_le_add head rest using 1
      ring
    · rw [ite_eq_right high, zero_add]
      have head := one_div_le_one_div_of_le (by exact_mod_cast hn : (0:ℝ)<N)
        (by exact_mod_cast base : (N:ℝ)≤v)
      convert add_le_add head rest using 1
      ring

private theorem rotateAt {x z u : ℕ} {cs : List Circuit} (p : CircuitPath x cs z)
    (mem : u ∈ circuitValleys x cs) :
    ∃ a b, cs=a++b ∧ CircuitPath x a u ∧ CircuitPath u b z := by
  induction p with
  | nil => simp [circuitValleys] at mem
  | cons f _ ih =>
    simp only [circuitValleys, f.next_eq, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨[], _, rfl, .nil _, .cons f ‹_›⟩
    · obtain ⟨a,b,rfl,h₁,h₂⟩ := ih mem
      exact ⟨_::a,b,rfl,.cons f h₁,h₂⟩

private theorem joinPath {x y z : ℕ} {a b : List Circuit}
    (p : CircuitPath x a y) (q : CircuitPath y b z) : CircuitPath x (a++b) z := by
  induction p with
  | nil => exact q
  | cons f _ ih => exact .cons f (ih q)

private theorem valley_len (x : ℕ) (cs : List Circuit) : (circuitValleys x cs).length = cs.length := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => simp [circuitValleys, ih]

/-- A prescribed number of high positions is forced by a lower bound on total
rises. Subtract their individual savings from the common-floor reciprocal sum. -/
theorem many_high_gap {x F B M L h : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nontriv : x ≠ 1) (size : cs.length ≤ M) (bh : 0 < F ∧ F ≤ 2^B)
    (verified : ∀ {w : ℕ} {ds : List Circuit}, CircuitPath w ds w → ds ≠ [] → w ≠ 1 →
      ∀ v ∈ circuitValleys w ds, F ≤ v)
    (big : L ≤ circuitOdds cs) (hm : h+1 ≤ M)
    (budget : (M:ℝ)*B + (65/41:ℝ)*B*highWeight h < L) :
    logGap (circuitSteps cs) (circuitOdds cs) <
      (M - ((h+1 : ℕ):ℝ))/(F:ℝ) + ((h+1 : ℕ):ℝ)/(2:ℝ)^B := by
  have iT : 1/(2:ℝ)^B ≤ 1/(F:ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast bh.1) (by exact_mod_cast bh.2)
  have common := certified_valley_floor p ne nontriv
  by_cases all : ∀ u ∈ circuitValleys x cs, 2^B ≤ u
  · have r := reciprocal_gap_le_of_floor p ne (by positivity) all
    rw [Nat.cast_pow, Nat.cast_ofNat] at r
    have s : (cs.length:ℝ) ≤ M := by exact_mod_cast size
    have leM : ((h+1:ℕ):ℝ) ≤ M := by exact_mod_cast hm
    apply r.trans_le
    calc
      _ ≤ (M:ℝ)/(2:ℝ)^B := div_le_div_of_nonneg_right s (by positivity)
      _ = (M - ((h+1:ℕ):ℝ)) * (1/(2:ℝ)^B) + ((h+1:ℕ):ℝ)/(2:ℝ)^B := by ring
      _ ≤ _ := by
        rw [div_eq_mul_one_div ((M:ℝ)-((h+1:ℕ):ℝ))]
        exact add_le_add (mul_le_mul_of_nonneg_left iT (sub_nonneg.mpr leM)) (le_refl _)
  push Not at all
  obtain ⟨u,mem,low⟩ := all
  have ubase := common u mem
  obtain ⟨a,b,rfl,p₁,p₂⟩ := rotateAt p mem
  have q := joinPath p₂ p₁
  have eo : circuitOdds (a++b) = circuitOdds (b++a) := by simp [circuitOdds,add_comm]
  have es : circuitSteps (a++b) = circuitSteps (b++a) := by simp [circuitSteps,add_comm]
  have sz : (b++a).length ≤ M := by simpa [add_comm] using size
  have szR : ((b++a).length:ℝ) ≤ M := by exact_mod_cast sz
  have nz : b++a ≠ [] := by simpa [and_comm] using ne
  have floor := verified q nz (by omega)
  have G := individual_reciprocal_gap q nz
  have R := reciprocal_by_count (T:=2^B) bh.1 (by positivity) floor
  rw [valley_len, Nat.cast_pow, Nat.cast_ofNat] at R
  have H : h+1 ≤ highCount (2^B) (circuitValleys u (b++a)) := by
    by_contra! bad
    have upper := high_count_budget q ((bits_of_cap low).trans (show (B:ℝ) ≤ (65/41:ℝ)*B by
      linarith [Nat.cast_nonneg (α:=ℝ) B])) (le_refl _)
    have mono := highWeight_mono (show highCount (2^B) (circuitValleys u (b++a)) ≤ h by omega)
    rw [eo] at big
    have bk : (L:ℝ) ≤ circuitOdds (b++a) := by exact_mod_cast big
    linarith only [mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ (65/41:ℝ)*B),
      mul_le_mul_of_nonneg_right szR (Nat.cast_nonneg B), budget, upper, bk]
  have hR : ((h+1:ℕ):ℝ) ≤ highCount (2^B) (circuitValleys u (b++a)) := by exact_mod_cast H
  rw [es, eo]
  apply (G.trans_le R).trans_le
  have saved := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr iT)
  have sizeTerm := mul_le_mul_of_nonneg_right szR (by positivity : 0 ≤ 1/(F:ℝ))
  linear_combination saved + sizeTerm

/-- Compare a rational reciprocal window to a directed logarithmic gap using
integer powers and the elementary inequality 1-1/t ≤ log t. -/
private theorem power_gap {p q u v : ℕ} (hv : 0 < v)
    (test : v*3^q + u*2^p ≤ v*2^p) : (u:ℝ)/v ≤ logGap p q := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (3:ℝ)^q/2^p)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  have raw : (v:ℝ)*3^q + u*2^p ≤ v*2^p := by exact_mod_cast test
  have frac : (u:ℝ)/v ≤ 1-(3:ℝ)^q/2^p := by
    have V : (0:ℝ)<v := by exact_mod_cast hv
    field_simp
    linarith only [raw]
  unfold logGap
  linarith

private theorem lower_power {p q : ℕ} (h : 2^p < 3^q) : 0 < q*Real.log 3-p*Real.log 2 := by
  have hr : (2:ℝ)^p < 3^q := by exact_mod_cast h
  simpa only [Real.log_pow, sub_pos] using Real.log_lt_log (by positivity) hr

/-- The common descent floor alone crosses the penultimate positive semiconvergent. -/
theorem sixty_four_circuit_bootstrap {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nontriv : x ≠ 1) (size : cs.length ≤ 64) : 15601 ≤ circuitOdds cs := by
  have floor := certified_valley_floor p ne nontriv
  have small := reciprocal_gap_le_of_floor p ne (by decide) floor
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have sizeR : (cs.length:ℝ) ≤ 64 := by exact_mod_cast size
  apply directed_gap_cutoff (p:=1054) (q:=665) (P:=23673) (Q:=14936) (by decide)
    (lt_of_lt_of_le (List.length_pos_iff.mpr ne) p.count_bounds.1) (by decide)
    (lower_power (by decide +kernel)) pos
  exact small.trans_le ((div_le_div_of_nonneg_right sizeR (by positivity)).trans
    (power_gap (v:=2^20) (u:=64) (by decide) (by decide +kernel)))

theorem thirty_one_circuit_bootstrap {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nontriv : x ≠ 1) (size : cs.length ≤ 31) : 47468 ≤ circuitOdds cs := by
  have big := sixty_four_circuit_bootstrap p ne nontriv (by omega)
  have R := many_high_gap (B:=28) (h:=11) p ne nontriv size (by decide) certified_valley_floor big (by decide)
    (by norm_num [highWeight])
  have pos := (circuit_log_gap p ne (by decide) (certified_valley_floor p ne nontriv)).1
  apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=24727) (Q:=15601) (by decide)
    (lt_of_lt_of_le (List.length_pos_iff.mpr ne) p.count_bounds.1) (by decide)
    (lower_power (by decide +kernel)) pos
  apply R.trans_le
  apply le_trans _ (power_gap (u:=4876) (v:=2^28) (by decide) (by decide +kernel))
  norm_num

theorem twenty_five_circuit_bootstrap {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nontriv : x ≠ 1) (size : cs.length ≤ 25) : 79335 ≤ circuitOdds cs := by
  have big := thirty_one_circuit_bootstrap p ne nontriv (by omega)
  have R := many_high_gap (B:=24) (h:=14) p ne nontriv size (by decide) certified_valley_floor big (by decide)
    (by norm_num [highWeight])
  have pos := (circuit_log_gap p ne (by decide) (certified_valley_floor p ne nontriv)).1
  apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=75235) (Q:=47468) (by decide)
    (lt_of_lt_of_le (List.length_pos_iff.mpr ne) p.count_bounds.1) (by decide)
    (lower_power (by decide +kernel)) pos
  apply R.trans_le
  apply le_trans _ (power_gap (u:=175) (v:=2^24) (by decide) (by decide +kernel))
  norm_num

end Collatz.Wave5A

/-! ## From finite rise budgets to floors on closed paths -/

namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles

private theorem floorOfBudget {x B m K : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (size : cs.length ≤ m) (big : K < circuitOdds cs)
    (budget : OpenBudget B m K) : ∀ v ∈ circuitValleys x cs, 2^B ≤ v := by
  intro v hv
  by_contra! low
  obtain ⟨a,b,rfl,ha,hb⟩ := rotateAt p hv
  have h := budget (joinPath hb ha) low (by simpa only [List.length_append,add_comm] using size)
  exact (not_le.mpr big) (by simpa [circuitOdds,add_comm] using h)

private theorem allValleysPos {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    ∀ v ∈ circuitValleys x cs, 1 ≤ v := by
  induction p with
  | nil => simp [circuitValleys]
  | @cons x y z c cs f _ ih =>
    simp only [circuitValleys,f.next_eq,List.forall_mem_cons]
    refine ⟨?_,ih⟩
    obtain ⟨d,hr,_,hx,_,_⟩ := f
    have dp : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ c.rise from hr)
    have le := (Nat.le_mul_of_pos_right (2^c.rise) dp)
    omega

private theorem peelLast {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (ne : cs ≠ []) :
    ∃ (t : List Circuit) (c : Circuit) (y : ℕ), cs=t++[c] ∧ CircuitPath x t y ∧ c.Fits y z := by
  induction p with
  | nil => contradiction
  | @cons x y z c cs f tail ih =>
    by_cases e : cs = []
    · subst cs; cases tail; exact ⟨[],c,x,rfl,.nil _,f⟩
    · obtain ⟨t,a,v,rfl,path,g⟩ := ih e
      exact ⟨c::t,a,v,rfl,.cons f path,g⟩

private theorem smallClosedImpossible {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (size : cs.length ≤ 33) (cap : x < 2^29) (big : 190537 ≤ circuitOdds cs)
    (finite : circuitOdds cs < 10781274) : False := by
  have ne : cs ≠ [] := by rintro rfl; simp [circuitOdds] at big
  have cmp := (p.eliahou_bounds ne (by decide : 0<1) (allValleysPos p)).2
  have S : circuitSteps cs ≤ 2*circuitOdds cs := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    simpa only [one_pow,Nat.mul_one,show 3*1+1=2^2 by decide,pow_mul] using cmp
  obtain ⟨t,c,y,rfl,front,last⟩ := peelLast p ne
  have tcount : circuitOdds t ≤ circuitSteps t := by have := front.count_bounds.2; omega
  have co : circuitOdds (t++[c]) = circuitOdds t + c.rise := by simp [circuitOdds]
  have len : t.length ≤ 32 := by simp at size; omega
  have steps : circuitSteps (t++[c]) = circuitSteps t + (c.rise+c.fall) := by simp [circuitSteps]
  have hf : c.fall ≤ 10781274 := by rw [steps,co] at S; rw [co] at finite; omega
  have term := terminalRise last cap hf
  have pre := lowArc front cap len
  omega

/-- The next directed denominator raises the floor again by twenty bits. -/
theorem finite_middle_floor {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (size : cs.length ≤ 33) (big : 10781274 ≤ circuitOdds cs) :
    ∀ v ∈ circuitValleys x cs, 2^49 ≤ v :=
  floorOfBudget p size (by omega) middleArc

/-- From a small marked valley, the finite prefix rows and the arriving
ternary check bound the entire rotated cycle by 190081 in the critical band. -/
theorem finite_pair_floor {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (size : cs.length ≤ 33) (big : 190537 ≤ circuitOdds cs) :
    ∀ v ∈ circuitValleys x cs, 2^29 ≤ v := by
  intro v hv
  by_cases next : 10781274 ≤ circuitOdds cs
  · have h := finite_middle_floor p size next v hv
    omega
  by_contra! low
  obtain ⟨a,b,rfl,ha,hb⟩ := rotateAt p hv
  have eq : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds,add_comm]
  exact smallClosedImpossible (joinPath hb ha) (by simpa only [List.length_append,add_comm] using size)
    low (eq ▸ big) (by omega)

end Collatz.Wave5A

/-! ## Certified descent below 4,718,592 -/


namespace Collatz.Wave5A.Descent
open Collatz.Theory Collatz.Wave1.AdversarialBarriers Collatz.Wave3.TwoSidedCycles

/- The Wave 4A cylinder checker and its soundness lemmas are private.
Replay their proof here at the larger depth, with a longer singleton descent. -/
private theorem raw_add (s t x : ℕ) : iter (s+t) x = iter t (iter s x) := by
  induction s generalizing x with
  | zero => simp [iter]
  | succ s ih => simp [Nat.succ_add, iter, ih]

private def gain : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => gain k (shortStep n) * (if n%2=0 then 1 else 3)

private theorem block_lift (k r q : ℕ) :
    shortIter k (r+2^k*q) = shortIter k r + gain k r*q := by
  induction k generalizing r q with
  | zero => simp [shortIter,gain]
  | succ k ih =>
    let f := if r%2=0 then 1 else 3
    have hs : shortStep (r+2^(k+1)*q) = shortStep r+2^k*(f*q) := by
      rw [Nat.pow_add_one', Nat.mul_assoc]
      have e : (r+2*(2^k*q))%2 = r%2 := by omega
      simp only [f,shortStep,e]
      split
      · simp only [Nat.one_mul]; omega
      · rw [Nat.mul_left_comm (2^k) 3]; omega
    simp only [shortIter,hs,ih,gain,Nat.mul_assoc,f]

/- Each 13-bit field holds the slope or intercept after eight shortcut steps
on one residue class modulo 256. The kernel recomputes every field below. -/
private def slope8 (r : ℕ) : ℕ := (0xcd0a22c5b22d916c83cc1e60f307983cc0a205107983cc03605144581440a205116c806c5b201b16c81440a205100480245b201b16c8b640a2051079814403605107983cc01200907983cc0a200916c8b6403601b028806c0a201b079802401200907983cc0a200944583cc1e60f3079806c0a201b07983cc03601b00d806c03601b07981440a2051079800d11600316c83cc1e60f302881441e600344583cc1e60f316c806c0a201b00d806c03601b02881440a201b07983cc01200907980245b200902881440a205100d806c1e60034458b641e60f307981445b2051028814403601b028814401201b16c83cc1e60f307980241e6009445806c03601b00d806c1e600907983cc03601b16c806c0a201b028814400600316c8b641e600307983cc0a205100d81441e605116c806c03601b028814403600316c8b640a205102881441e605116c8b6401200902881440a200916c806c03601b02880245b200907981440a205100d806c0a200916c81440a205144580241e6009028814401200907983cc036009028814403601b028806c1e601b079806c03601b02881440a2001 >>> (13*r))%8192
private def intercept8 (r : ℕ) : ℕ := (0xcd022285b02d816783c81dc0f207603b00a005007483a4034050401813009804c151006853801a14a812809404a004002050e01a13f09f808e047068811c02e04706703380100080650328086008128894402c016020805808001605f001c00e00705e02f007c00833402d816c0b6059805007601405782bc028014009804c02601405380e00700380520008b620020ef82841420a101a80d41360022ab82601300980de8044062011008004002201101780bc05e011044822400a005043001431600501580b005802c00700380fa00222285b00f207903b00a02bc028013009801a00d012809400800d09f81ac0d606b03380100ca0041bd002c01600b005802c0bc00402d816c01400a083802803a00a00e007000200107903c80a0001026013003401a004006808e01a067002001000800b005800e00105b02d8028014009805007001405082840040020088044022002044801400a00500700080f2002013003401a00d002001001600202d802801400a0790004034001004002000200100a00500040010028014004002002000801400200400040020010010008002000 >>> (13*r))%8192

private theorem jump_rows : ∀ r : Fin 256,
    slope8 r = gain 8 r ∧ intercept8 r = shortIter 8 r := by decide +kernel

private def jump8 (n : ℕ) : ℕ := intercept8 (n%256) + slope8 (n%256)*(n/256)

private theorem jump8_eq (n : ℕ) : jump8 n = shortIter 8 n := by
  let r : Fin 256 := ⟨n%256,Nat.mod_lt _ (by decide)⟩
  have er : (r : ℕ)+2^8*(n/256)=n := Nat.mod_add_div n 256
  calc
    jump8 n = shortIter 8 r + gain 8 r*(n/256) := by
      change intercept8 r + slope8 r * (n/256) = _
      rw [(jump_rows r).1,(jump_rows r).2]
    _ = shortIter 8 ((r : ℕ)+2^8*(n/256)) := (block_lift 8 r _).symm
    _ = shortIter 8 n := by rw [er]

private def reachesBelow (a : ℕ) : ℕ → ℕ → Bool
  | 0, b => b < a
  | t+1, b => b < a || reachesBelow a t (jump8 b)

private theorem reachesBelow_sound {a b t : ℕ} (h : reachesBelow a t b) :
    ∃ j, iter j b < a := by
  induction t generalizing b with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ t ih =>
    simp only [reachesBelow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0,h⟩
    · obtain ⟨j,hj⟩ := ih h
      obtain ⟨i,_,_,hi⟩ := shortIter_realized 8 b
      exact ⟨i+j, by rwa [raw_add, ← hi, ← jump8_eq]⟩

/-- Check a full dyadic cylinder at once if its affine image is already lower.
At singleton leaves it suffices to find any ordinary descent. -/
private def descentTree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, b, _ => a ≤ 1 || reachesBelow a 40 b
  | h+1, a, m, b, s =>
    (b < a && s ≤ m) || (a ≤ 1 && b ≤ a && s < m) ||
      (descentTree h a (2*m) (shortStep b) (if b%2=0 then s else 3*s) &&
       descentTree h (a+m) (2*m) (shortStep (b+s)) (if (b+s)%2=0 then s else 3*s))

private theorem step_lift (b s q : ℕ) :
    shortStep (b+2*(s*q)) = shortStep b + (if b%2=0 then s else 3*s)*q := by
  have eq : (b+2*(s*q))%2=b%2 := by omega
  simp only [shortStep, eq]
  split <;> ring_nf <;> omega

private theorem descentTree_sound {h a m b s : ℕ} (pass : descentTree h a m b s)
    (reach : ∀ q, ∃ j, iter j (a+m*q) = b+s*q) :
    ∀ q < 2^h, 1 < a+m*q → ∃ j, iter j (a+m*q) < a+m*q := by
  induction h generalizing a m b s with
  | zero =>
    intro q hq hpos
    have : q=0 := by simpa using hq
    subst q
    simp only [Nat.mul_zero, Nat.add_zero] at *
    simp only [descentTree, Bool.or_eq_true, decide_eq_true_eq] at pass
    obtain ⟨i,hi⟩ := reach 0
    simp only [Nat.mul_zero, Nat.add_zero] at hi
    obtain ⟨j,hj⟩ := reachesBelow_sound (pass.resolve_left (by omega))
    exact ⟨i+j, by rw [raw_add, hi]; exact hj⟩
  | succ h ih =>
    intro q hq hpos
    simp only [descentTree, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨i,hi⟩ := reach q
    rcases pass with ((⟨hb,hs⟩ | ⟨⟨ha,hb⟩,hs⟩) | ⟨p0,p1⟩)
    · exact ⟨i, hi ▸ Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right _ hs)⟩
    · have hqp : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hpos; omega
      exact ⟨i, hi ▸ Nat.add_lt_add_of_le_of_lt hb (Nat.mul_lt_mul_of_pos_right hs hqp)⟩
    · have child (d : ℕ) : ∀ k, ∃ j, iter j ((a+m*d)+(2*m)*k) =
          shortStep (b+s*d)+(if (b+s*d)%2=0 then s else 3*s)*k := by
        intro k
        obtain ⟨j,hj⟩ := reach (d+2*k)
        obtain ⟨t,_,_,ht⟩ := shortIter_realized 1 (b+s*(d+2*k))
        refine ⟨j+t, ?_⟩
        rw [show a+m*d+2*m*k=a+m*(d+2*k) by ring, raw_add, hj, ← ht]
        change shortStep _ = _
        rw [show b+s*(d+2*k)=(b+s*d)+2*(s*k) by ring, step_lift]
      have bound : q/2 < 2^h := by rw [pow_succ] at hq; omega
      by_cases he : q%2=0
      · have eq : a+(2*m)*(q/2)=a+m*q := by rw [mul_comm 2 m, mul_assoc, show 2*(q/2)=q by omega]
        simpa only [eq] using ih p0 (by simpa using child 0) (q/2) bound (eq.symm ▸ hpos)
      · have eq : a+m+(2*m)*(q/2)=a+m*q := by
          rw [mul_comm 2 m, mul_assoc, add_assoc, Nat.add_comm m, ← Nat.mul_succ, show (2*(q/2)).succ=q by omega]
        simpa only [eq] using ih p1 (by simpa using child 1) (q/2) bound (eq.symm ▸ hpos)

private theorem tree_children {h a m b s : ℕ}
    (left : descentTree h a (2*m) (shortStep b) (if b%2=0 then s else 3*s) = true)
    (right : descentTree h (a+m) (2*m) (shortStep (b+s))
      (if (b+s)%2=0 then s else 3*s) = true) :
    descentTree (h+1) a m b s = true := by
  simp only [descentTree, Bool.or_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨left,right⟩

/- Split the first eight shortcut decisions so each remaining subtree is
kernel-checked separately. Prefix numbers are the actual start residues. -/
section
set_option Elab.async false
set_option maxRecDepth 4096

private theorem prefix_27 : descentTree 14 27 256 242 2187 = true := by decide +kernel
private theorem prefix_155 : descentTree 14 155 256 445 729 = true := by decide +kernel
private theorem prefix_91 : descentTree 14 91 256 263 729 = true := by decide +kernel
private theorem prefix_251 : descentTree 14 251 256 719 729 = true := by decide +kernel
private theorem prefix_71 : descentTree 14 71 256 206 729 = true := by decide +kernel
private theorem prefix_167 : descentTree 14 167 256 479 729 = true := by decide +kernel
private theorem prefix_103 : descentTree 14 103 256 890 2187 = true := by decide +kernel
private theorem prefix_231 : descentTree 14 231 256 661 729 = true := by decide +kernel
private theorem prefix_207 : descentTree 14 207 256 593 729 = true := by decide +kernel
private theorem prefix_47 : descentTree 14 47 256 137 729 = true := by decide +kernel
private theorem prefix_111 : descentTree 14 111 256 319 729 = true := by decide +kernel
private theorem prefix_239 : descentTree 14 239 256 2051 2187 = true := by decide +kernel
private theorem prefix_31 : descentTree 14 31 256 91 729 = true := by decide +kernel
private theorem prefix_159 : descentTree 14 159 256 1367 2187 = true := by decide +kernel
private theorem prefix_223 : descentTree 14 223 256 638 729 = true := by decide +kernel
private theorem prefix_63 : descentTree 14 63 256 182 729 = true := by decide +kernel
private theorem prefix_191 : descentTree 14 191 256 1640 2187 = true := by decide +kernel
private theorem prefix_127 : descentTree 14 127 256 1093 2187 = true := by decide +kernel
private theorem prefix_255 : descentTree 14 255 256 6560 6561 = true := by decide +kernel

private theorem base_pass : descentTree 22 0 1 0 1 = true :=
  tree_children
    (by decide +kernel)
    (tree_children
      (by decide +kernel)
      (tree_children
        (tree_children
          (by decide +kernel)
          (tree_children
            (by decide +kernel)
            (tree_children
              (tree_children
                (tree_children prefix_27 prefix_155)
                (tree_children prefix_91 (by decide +kernel)))
              (tree_children (by decide +kernel) (tree_children (by decide +kernel) prefix_251)))))
        (tree_children
          (tree_children
            (tree_children
              (tree_children (by decide +kernel) (tree_children prefix_71 (by decide +kernel)))
              (tree_children
                (tree_children (by decide +kernel) prefix_167)
                (tree_children prefix_103 prefix_231)))
            (by decide +kernel))
          (tree_children
            (tree_children
              (tree_children (by decide +kernel) (tree_children (by decide +kernel) prefix_207))
              (tree_children
                (tree_children prefix_47 (by decide +kernel))
                (tree_children prefix_111 prefix_239)))
            (tree_children
              (tree_children
                (tree_children prefix_31 prefix_159)
                (tree_children (by decide +kernel) prefix_223))
              (tree_children
                (tree_children prefix_63 prefix_191)
                (tree_children prefix_127 prefix_255)))))))

/- Extend the verified band by another half million starts. -/
private theorem upper_prefix_27 : descentTree 14 4194331 32 10616903 81 = true := by decide +kernel
private theorem upper_prefix_7 : descentTree 14 4194311 32 10616852 81 = true := by decide +kernel
private theorem upper_prefix_15 : descentTree 14 4194319 32 10616872 81 = true := by decide +kernel
private theorem upper_prefix_31 : descentTree 14 4194335 32 31850738 243 = true := by decide +kernel

private theorem upper_pass : descentTree 19 (2^22) 1 (2^22) 1 = true :=
  tree_children
    (by decide +kernel)
    (tree_children
      (by decide +kernel)
      (tree_children
        (tree_children (by decide +kernel) (tree_children (by decide +kernel) upper_prefix_27))
        (tree_children
          (tree_children upper_prefix_7 (by decide +kernel))
          (tree_children upper_prefix_15 upper_prefix_31))))

end

private theorem base_hits_one {x : ℕ} (hx : 0 < x) (hbase : x < 2^22) :
    ∃ t, iter t x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases he : x=1
    · exact ⟨0, he⟩
    have lower := descentTree_sound base_pass (fun q => ⟨0,rfl⟩) x hbase (by simp; omega)
    simp only [one_mul, zero_add] at lower
    obtain ⟨j,hj⟩ := lower
    have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
      induction k generalizing n with
      | zero => exact hn
      | succ k ih => apply ih; simp only [step]; split <;> omega
    obtain ⟨i,hi⟩ := ih _ hj (pos _ _ hx) (by omega)
    exact ⟨j+i, by rw [raw_add, hi]⟩

private theorem enlarged_hits_one {x : ℕ} (hx : 0 < x) (hbound : x < 9*2^19) :
    ∃ t, iter t x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : x < 2^22
    · exact base_hits_one hx small
    have eq : 2^22 + 1*(x-2^22) = x := by omega
    have lower := descentTree_sound upper_pass (fun q => ⟨0,rfl⟩) (x-2^22)
      (by omega) (eq.symm ▸ (show 1 < x by omega))
    rw [eq] at lower
    obtain ⟨j,hj⟩ := lower
    have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
      induction k generalizing n with
      | zero => exact hn
      | succ k ih => apply ih; simp only [step]; split <;> omega
    obtain ⟨k,hk⟩ := ih _ hj (pos _ _ hx) (by omega)
    exact ⟨j+k, by rw [raw_add, hk]⟩

private theorem starts_odd {x y : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y)
    (hne : cs ≠ []) : x%2=1 := by
  cases hp with
  | nil => contradiction
  | cons fit _ =>
    obtain ⟨a, hr, _, hx, _, _⟩ := fit
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [hk,pow_succ] at hx
    have hd : 2 ∣ x+1 := ⟨2^k*a, by rw [hx]; ring⟩
    omega

private theorem periodic_hit {x period t : ℕ} (hp : 0 < period) (closed : iter period x=x)
    (hit : iter t x=1) : x=1 ∨ x=2 ∨ x=4 := by
  have lap (q : ℕ) : iter (period*q) x = x := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, raw_add, ih, closed]
  have stay (i z : ℕ) (hz : z=1 ∨ z=2 ∨ z=4) : iter i z=1 ∨ iter i z=2 ∨ iter i z=4 := by
    induction i generalizing z with
    | zero => exact hz
    | succ i ih => apply ih; rcases hz with rfl | rfl | rfl <;> decide
  have le : t ≤ period*t := by simpa using Nat.mul_le_mul_right t hp
  have h := stay (period*t-t) 1 (Or.inl rfl)
  rw [← hit, ← raw_add, Nat.add_sub_of_le le, lap, hit] at h
  exact h

private theorem floor_of_hits {N x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hx : x ≠ 1) (hitCovered : ∀ {u : ℕ}, 0 < u → u < N → ∃ t, iter t u = 1) :
    ∀ v ∈ circuitValleys x cs, N ≤ v := by
  have odd := starts_odd hp hne
  intro v hv
  obtain ⟨j,hj,he⟩ := hp.valley_occurs hv
  by_contra! small
  have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
    induction k generalizing n with
    | zero => exact hn
    | succ k ih => apply ih; simp only [step]; split <;> omega
  obtain ⟨t,hit⟩ := hitCovered (he ▸ pos j x (by omega)) small
  have h := periodic_hit (t:=j+t) (by omega) hp.iter_eq (by rw [raw_add, he, hit])
  omega

/-- Every valley of a nontrivial closed circuit path exceeds the verified descent band. -/
theorem floor_twenty_two {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, 2^22 ≤ v :=
  floor_of_hits hp hne hx base_hits_one

/-- Including the extra dyadic interval gives a valley floor of 4,718,592. -/
theorem floor_nine_times_two_pow_nineteen {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, 9*2^19 ≤ v :=
  floor_of_hits hp hne hx enlarged_hits_one

end Collatz.Wave5A.Descent

/-! ## The first directed comparison through 33 circuits -/

namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability

/-- Counting high positions at the enlarged descent floor crosses the upper
denominator 79,335 even for 33-circuit paths. -/
theorem thirty_three_circuit_lower_bound {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nontriv : x ≠ 1) (size : cs.length ≤ 33) : 190537 ≤ circuitOdds cs := by
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (certified_valley_floor p ne nontriv)).1
  have floor := Descent.floor_nine_times_two_pow_nineteen p ne nontriv
  have sizeR : (cs.length:ℝ) ≤ 33 := by exact_mod_cast size
  have common := (reciprocal_gap_le_of_floor p ne (by decide) floor).trans_le
    (div_le_div_of_nonneg_right sizeR (Nat.cast_nonneg _))
  have middle : 79335 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=75235) (Q:=47468) (by decide)
      K (by decide) (lower_power (by decide +kernel)) pos
    exact common.trans_le (power_gap (by decide) (by decide +kernel))
  have T := many_high_gap (B:=28) (h:=15) p ne nontriv size (by decide)
    Descent.floor_nine_times_two_pow_nineteen middle (by decide) (by norm_num [highWeight])
  apply directed_gap_cutoff (p:=176251) (q:=111202) (P:=125743) (Q:=79335) (by decide)
    K (by decide) (lower_power (by decide +kernel)) pos
  apply T.trans_le
  apply le_trans _ (power_gap (u:=8848) (v:=9*2^28) (by decide) (by decide +kernel))
  norm_num

end Collatz.Wave5A

/-! ## Explicit growth constants and synchronized endpoints -/

namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave5AGrowth

/-- Explicit transfer for the tabulated (2,1) Padé parameters. The size
alternative is the only external number-theoretic input needed on paper. -/
theorem tabulated_pair_bound {x y z : ℕ} {c n : Circuit} (f : c.Fits x y) (g : n.Fits y z)
    (window : bitHeight x ≤ 1208 + 8*(c.fall:ℝ) ∨
      bitHeight x ≤ 11 * max (cofactorBits c x) (cofactorBits n y)) :
    bitHeight z ≤ (delta^2 - (delta-1)/11) * bitHeight x + 68 := by
  have u := cofactor_bits_nonneg f
  have v := cofactor_bits_nonneg g
  have fc : (0:ℝ) ≤ c.fall := Nat.cast_nonneg _
  have height : bitHeight x ≤ 1208+11*(c.fall+cofactorBits c x+cofactorBits n y) := by
    rcases window with w | w
    · linarith
    · rcases le_total (cofactorBits c x) (cofactorBits n y) with l | l
      · rw [max_eq_right l] at w; linarith
      · rw [max_eq_left l] at w; linarith
  have a := mul_le_mul_of_nonneg_left height (sub_nonneg.mpr delta_ge_one)
  nlinarith only [a, pair_cost f g, delta_upper_precise]

/-- Explicit multiplicative constant after iterating any pointwise affine
pair bound. The displayed period, if any, need not be primitive. -/
theorem affine_pair_odd_ceiling {α C : ℝ} (ha : 1 < α) (hC : 0 ≤ C)
    (pair : ∀ {x y z : ℕ} {a c : Circuit}, a.Fits x y → c.Fits y z →
      bitHeight z ≤ α * bitHeight x + C)
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (hx : 0 < x) :
    (circuitOdds cs : ℝ) ≤ delta*(1+C/(α-1))*cs.length*bitHeight x*(Real.sqrt α)^cs.length := by
  have h1 : 1 ≤ bitHeight x := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ x+1 by omega))
  have ht := div_nonneg hC (sub_nonneg.mpr ha.le)
  have shift : bitHeight x + C/(α-1) ≤ (1+C/(α-1))*bitHeight x := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr h1)]
  calc
    _ ≤ _ := (affine_pair_chain ha hC pair p).2
    _ ≤ cs.length * (delta * ((1+C/(α-1))*bitHeight x) * (Real.sqrt α)^cs.length) := by
      gcongr
      · exact delta_ge_one.trans' zero_le_one
    _ = _ := by ring

/-- The swapped first pair in one of four equal affine quarters inserts
2λ/9. The closing equations force a strict displacement between two marked
valleys incompatible with their simultaneous integrality. -/
theorem quarter_endpoint_obstruction {slope C x₀ x₂ x₃ : ℝ} {u v : ℕ}
    (pos : 0 < slope)
    (first : (v:ℝ) = slope*x₀ + C + 2*slope/9)
    (second : x₂ = slope * v + C) (third : x₃ = slope*x₂ + C)
    (close : x₀ = slope*x₃ + C) (mark : 4*(u:ℝ) = 3*x₀+1) : False := by
  let A := 1+slope+slope^2
  have hA : 0 < A := by dsimp [A]; positivity
  have D : 0 < 1+slope*A := by positivity
  have identity : ((v:ℝ)-x₀)*(1+slope*A) = (2*slope/9)*A := by
    dsimp [A]
    linear_combination (1+slope+slope^2)*first - slope^2*second - slope*third - close
  have lower : 0 < (v:ℝ)-x₀ := by
    apply (mul_pos_iff_of_pos_right D).mp
    rw [identity]
    positivity
  have upper : (v:ℝ)-x₀ < 2/9 := by
    apply (mul_lt_mul_iff_left₀ D).mp
    rw [identity]
    linarith
  have lo : 4*u < 3*v+1 := by exact_mod_cast (by linarith : 4*(u:ℝ) < 3*v+1)
  have hi : 3*v+1 < 4*u+1 := by exact_mod_cast (by linarith : 3*(v:ℝ)+1 < 4*u+1)
  omega

end Collatz.Wave5A

/-! ## The final gap at a 49-bit valley floor -/

namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Theory.EffectiveIrrationality

private theorem narrow_logs :
    (1177830356563834545387941094705217:ℝ)/10^34 ≤ 2*Real.log 3-3*Real.log 2 ∧
    2*Real.log 3-3*Real.log 2 ≤ 1177830356563834545387941094705218/10^34 ∧
    (521160011390140183616307870527840:ℝ)/10^34 ≤ 8*Real.log 2-5*Real.log 3 ∧
    8*Real.log 2-5*Real.log 3 ≤ 521160011390140183616307870527841/10^34 := by
  have a := log_enclose_rational (u:=1/9) (n:=42)
    (lo:=1177830356563834545387941094705217/10^34)
    (hi:=1177830356563834545387941094705218/10^34) (by norm_num) (by norm_num) (by decide +kernel)
  have b := log_enclose_rational (u:=13/256) (n:=34)
    (lo:=521160011390140183616307870527840/10^34)
    (hi:=521160011390140183616307870527841/10^34) (by norm_num) (by norm_num) (by decide +kernel)
  have ea : 1 - ((1/9:ℚ):ℝ) = 2^3/3^2 := by norm_num
  have eb : 1 - ((13/256:ℚ):ℝ) = 3^5/2^8 := by norm_num
  rw [ea,Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at a
  rw [eb,Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at b
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_ofNat] at a b
  exact ⟨by linarith only [a.1], by linarith only [a.2], by linarith only [b.1], by linarith only [b.2]⟩

set_option exponentiation.threshold 512 in
/-- At 49 bits a directed determinant forces a trillion odd inputs. Up to 45
circuits the geometric height at that count contradicts T5's finite gap. -/
theorem impossible_at_floor_49 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 45) (floor : ∀ v ∈ circuitValleys x cs, 2^49 ≤ v) : False := by
  have small := reciprocal_gap_le_of_floor p ne (by decide) floor
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have sizeR : (cs.length:ℝ) ≤ 45 := by exact_mod_cast size
  have R : logGap (circuitSteps cs) (circuitOdds cs) < 45/(2:ℝ)^49 :=
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using small : _ < (cs.length:ℝ)/(2:ℝ)^49)
      |>.trans_le (div_le_div_of_nonneg_right sizeR (by positivity))
  obtain ⟨a,b,c,d⟩ := narrow_logs
  have big : 10^12 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=1193652440098) (q:=753110839881) (by decide) K pos R
    · push_cast; linarith only [a,b,c,d]
    · push_cast; linarith only [a,b,c,d]
  have weight : circuitChainWeight 8 5 cs.length ≤ 2600000000*5^cs.length := by
    generalize cs.length = m at size ⊢
    interval_cases m <;> decide +kernel
  have V := rotated_valley_floor (B:=380) p (by decide) (by decide) (by decide) (by decide)
    weight (by omega)
  have gap := reciprocal_gap_le_of_floor (N:=2^380-1) p ne (by decide) (fun v hv => by
    have := V v hv; omega)
  have bound := hundred_circuit_odd_ceiling p ne (by omega)
  have lo := finite_two_log_bound (S:=circuitSteps cs) K (by omega : circuitOdds cs ≤ 10^100)
  change _ ≤ |logGap (circuitSteps cs) (circuitOdds cs)| at lo
  rw [abs_of_pos pos] at lo
  have U := gap.trans_le (div_le_div_of_nonneg_right sizeR (Nat.cast_nonneg _))
  exact (not_lt_of_ge ((by norm_num : (45:ℝ)/((2^380-1:ℕ):ℝ) ≤ 1/10^110).trans lo)) U

/-- A floor-only and two multi-position steps beyond the complete exclusions.
Each bound concerns a hypothetical nontrivial closed path. -/
theorem high_circuit_lower_bounds {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nontriv : x ≠ 1) :
    (cs.length ≤ 259 → 15601 ≤ circuitOdds cs) ∧
    (cs.length ≤ 88 → 47468 ≤ circuitOdds cs) ∧ (cs.length ≤ 59 → 79335 ≤ circuitOdds cs) := by
  have floor := Descent.floor_twenty_two p ne nontriv
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have first (s : cs.length ≤ 259) : 15601 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=1054) (q:=665) (P:=23673) (Q:=14936) (by decide) K
      (by decide) (lower_power (by decide +kernel)) pos
    apply (reciprocal_gap_le_of_floor p ne (by decide) floor).trans_le
    exact (div_le_div_of_nonneg_right (by exact_mod_cast s : (cs.length:ℝ) ≤ 259)
      (Nat.cast_nonneg _)).trans (power_gap (by decide) (by decide +kernel))
  have second (s : cs.length ≤ 88) : 47468 ≤ circuitOdds cs := by
    have R := many_high_gap (B:=28) (h:=11) p ne nontriv s (by decide) Descent.floor_twenty_two
      (first (by omega)) (by decide) (by norm_num [highWeight])
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=24727) (Q:=15601) (by decide) K
      (by decide) (lower_power (by decide +kernel)) pos
    exact R.trans_le ((by norm_num : _ ≤ (4876:ℝ)/((2^28:ℕ):ℝ)).trans
      (power_gap (by decide) (by decide +kernel)))
  refine ⟨first,second,fun s => ?_⟩
  have R := many_high_gap (B:=27) (h:=13) p ne nontriv s (by decide) Descent.floor_twenty_two
    (second (by omega)) (by decide) (by norm_num [highWeight])
  apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=75235) (Q:=47468) (by decide) K
    (by decide) (lower_power (by decide +kernel)) pos
  exact R.trans_le ((by norm_num : _ ≤ (1454:ℝ)/((2^27:ℕ):ℝ)).trans
    (power_gap (by decide) (by decide +kernel)))

end Collatz.Wave5A

/-! ## Complete exclusion through 33 circuits -/

namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability

/-- The 29-bit reciprocal window crosses the conspicuous gap between
the upper denominator 190,537 and its next Farey competitor. -/
theorem large_odd_count_of_floor_29 {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 34)
    (floor : ∀ v ∈ circuitValleys x cs, 2^29 ≤ v) : 10781274 ≤ circuitOdds cs := by
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have R := reciprocal_gap_le_of_floor p ne (by decide) floor
  obtain ⟨l,u,a,b⟩ := narrow_logs
  apply directed_gap_cutoff (p:=16785921) (q:=10590737) (P:=301994) (Q:=190537) (by decide) K
    (by decide) (by push_cast; linarith only [l,u,a,b]) pos
  apply R.trans_le
  apply (div_le_div_of_nonneg_right (by exact_mod_cast size : (cs.length:ℝ) ≤ 34)
    (Nat.cast_nonneg _)).trans
  norm_num [logGap]
  linarith only [l,u,a,b]

/-- Complete unconditional exclusion beyond Wave 4A. No minimality or
primitivity assumption is needed on the displayed closed path. -/
theorem thirty_three_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 33) : x = 1 := by
  by_contra nontriv
  have k := thirty_three_circuit_lower_bound p ne nontriv (by omega)
  have floor := finite_pair_floor p size k
  have K := large_odd_count_of_floor_29 p ne (by omega) floor
  exact impossible_at_floor_49 p ne (by omega) (finite_middle_floor p size K)

end Collatz.Wave5A

namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave5AGrowth

/-- With the displayed moving-gap input the chained odd-step coefficient
can be rounded to 76; all remaining constants are explicit. -/
theorem tabulated_odd_ceiling
    (windows : ∀ {x y z : ℕ} {c n : Circuit}, c.Fits x y → n.Fits y z →
      bitHeight x ≤ 1208 + 8*(c.fall:ℝ) ∨ bitHeight x ≤ 11*max (cofactorBits c x) (cofactorBits n y))
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (hx : 0 < x) :
    let α := delta^2-(delta-1)/11
    Real.sqrt α < delta ∧ (circuitOdds cs : ℝ) ≤ 76*cs.length*bitHeight x*(Real.sqrt α)^cs.length := by
  let α := delta^2-(delta-1)/11
  have lower : 19/12 ≤ delta := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
    linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have slope := delta_upper_precise
  have hα : (245/100:ℝ) ≤ α := by
    dsimp only [α]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lower)
      (by linarith : 0 ≤ delta + 19/12), slope]
  have frac := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 68)
    (by norm_num : (0:ℝ)<145/100) (by linarith : 145/100 ≤ α-1)
  have coeff : delta*(1+68/(α-1)) ≤ 76 := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) frac) (by linarith : 0 ≤ delta))
    linarith only [slope]
  have strict : α < delta^2 := by dsimp only [α]; linarith only [lower]
  refine ⟨sqrt_pair_exponent_lt strict, ?_⟩
  have chain := affine_pair_odd_ceiling (α:=α) (C:=68) (by linarith) (by norm_num)
    (fun f g => tabulated_pair_bound f g (windows f g)) p hx
  apply chain.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg cs.length)) (bitHeight_nonneg x))
    (pow_nonneg (Real.sqrt_nonneg _) _)

end Collatz.Wave5A


namespace Collatz.Wave5A
open Collatz.Theory Collatz.Wave3.TwoSidedCycles

/-- The normalized Eliahou window supplies an odd-step floor at every
circuit count. Its first positive rational competitor has denominator 8286. -/
theorem odd_floor_any_circuit_count {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nontriv : x ≠ 1) : 8286 ≤ circuitOdds cs := by
  let F : ℕ := 9*2^19
  obtain ⟨lo,hi⟩ := eliahou_log_ratio p ne (by decide)
    (Descent.floor_nine_times_two_pow_nineteen p ne nontriv)
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Kpos : (0:ℝ) < circuitOdds cs := by
    exact_mod_cast (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  obtain ⟨a,b,c,d⟩ := narrow_logs
  have lo' : (1054:ℝ)/665 < delta := by
    rw [delta, div_lt_div_iff₀ (by norm_num) two]
    linarith only [a,b,c,d]
  have hi' : Real.log (3 + 1/(F:ℝ)) / Real.log 2 < 12079/7621 := by
    have he : (3:ℝ) + 1/F = 3*(1+1/(3*F)) := by norm_num [F]
    have ht : 0 < (1:ℝ)+1/(3*F) := by positivity
    have tail := Real.log_le_sub_one_of_pos ht
    rw [he,Real.log_mul (by norm_num) ht.ne', div_lt_div_iff₀ two (by norm_num)]
    norm_num [F] at tail ⊢
    linarith only [a,b,c,d,tail]
  apply farey_denominator_minimal (p:=1054) (q:=665) (P:=12079) (Q:=7621) (A:=circuitSteps cs) (by decide)
  · exact_mod_cast (div_lt_div_iff₀ (by norm_num) Kpos).mp (lo'.trans lo)
  · exact_mod_cast (div_lt_div_iff₀ Kpos (by norm_num)).mp (hi.trans_lt hi')

end Collatz.Wave5A

/-! ## Kernel dependency audit -/

#print axioms Collatz.Wave5A.hundred_circuit_odd_ceiling
#print axioms Collatz.Wave5A.twenty_circuit_exclusion
#print axioms Collatz.Wave5A.affine_pair_chain
#print axioms Collatz.Wave5A.sqrt_pair_exponent_lt
#print axioms Collatz.Wave5AGrowth.full_first_fall
#print axioms Collatz.Wave5AGrowth.large_first_fall
#print axioms Collatz.Wave5AGrowth.pair_of_rise_bound
#print axioms Collatz.Wave5AGrowth.pure_cofactor_valley
#print axioms Collatz.Wave5AGrowth.shared_cofactor_valley
#print axioms Collatz.Wave5AGrowth.equal_cofactor_valley
#print axioms Collatz.Wave5A.many_high_gap
#print axioms Collatz.Wave5A.sixty_four_circuit_bootstrap
#print axioms Collatz.Wave5A.thirty_one_circuit_bootstrap
#print axioms Collatz.Wave5A.twenty_five_circuit_bootstrap
#print axioms Collatz.Wave5A.finite_middle_floor
#print axioms Collatz.Wave5A.finite_pair_floor
#print axioms Collatz.Wave5A.Descent.floor_twenty_two
#print axioms Collatz.Wave5A.Descent.floor_nine_times_two_pow_nineteen
#print axioms Collatz.Wave5A.thirty_three_circuit_lower_bound
#print axioms Collatz.Wave5A.tabulated_pair_bound
#print axioms Collatz.Wave5A.affine_pair_odd_ceiling
#print axioms Collatz.Wave5A.quarter_endpoint_obstruction
#print axioms Collatz.Wave5A.impossible_at_floor_49
#print axioms Collatz.Wave5A.high_circuit_lower_bounds
#print axioms Collatz.Wave5A.large_odd_count_of_floor_29
#print axioms Collatz.Wave5A.thirty_three_circuit_exclusion
#print axioms Collatz.Wave5A.tabulated_odd_ceiling
#print axioms Collatz.Wave5A.odd_floor_any_circuit_count
