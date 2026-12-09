import Mathlib
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave1.AdversarialBarriers

/-! # Algebraic forcing for shortcut Collatz circuits -/

namespace Collatz.Wave5E

open Collatz.Theory Collatz.Wave1.AdversarialBarriers

/-- The unsigned determinant in the contracting case. -/
def determinant (cs : List Circuit) : Nat :=
  2 ^ circuitSteps cs - 3 ^ circuitOdds cs

/-- Expand the maximal rises and falls in chronological shortcut order. -/
def compressedWord : List Circuit → List Bool
  | [] => []
  | c :: cs => List.replicate c.rise true ++ (List.replicate c.fall false ++ compressedWord cs)

private theorem rise_prefix (k : Nat) (w : List Bool) :
    ghostSum (List.replicate k true ++ w) =
      ghostMul w * (3 ^ k - 2 ^ k) + 2 ^ k * ghostSum w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ghostSum, ih, ghostMul_eq]
    simp only [List.count_append, List.count_replicate, BEq.rfl, ↓reduceIte, pow_add, pow_succ]
    have hle : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
    have hle' : 2^k * 2 ≤ 3^k * 3 := Nat.mul_le_mul hle (by decide)
    zify [hle, hle']
    rw [ghostMul_eq]
    push_cast
    ring

private theorem fall_prefix (l : Nat) (w : List Bool) :
    ghostSum (List.replicate l false ++ w) = 2 ^ l * ghostSum w := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, List.cons_append, ghostSum, ih, pow_succ]
    ac_rfl

/-- The compressed offset is exactly the chronological parity-word offset. -/
theorem compressed_word_data (cs : List Circuit) :
    (compressedWord cs).length = circuitSteps cs ∧
    (compressedWord cs).count true = circuitOdds cs ∧
    ghostSum (compressedWord cs) = circuitOffset cs := by
  induction cs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨hl, hc, hn⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp [compressedWord, hl, circuitSteps, Nat.add_assoc]
    · simp [compressedWord, hc, circuitOdds, List.count_replicate]
    · simp [compressedWord, rise_prefix, fall_prefix, ghostMul_eq, hc,
        List.count_replicate, circuitOffset, hn, pow_add, mul_assoc]

/-- Turning each odd branch into two original steps gives the exact raw period. -/
private theorem trace_iter {w : List Bool} {x y : Nat} (h : ghostTrace 1 w x y) :
    iter (w.length + w.count true) x = y := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih =>
    have ht := ih h.2
    have hb := h.1
    cases b with
    | false =>
      change x % 2 = 0 at hb
      simpa [ghostStep, hb, step, iter, Nat.succ_add] using ht
    | true =>
      change x % 2 = 1 at hb
      have he : (3*x+1)%2 = 0 := by omega
      simpa [ghostStep, hb, he, step, iter, Nat.succ_add] using ht

/-- Full determinant divisibility forces every parity bit, and returns in
exactly the prescribed number of shortcut steps (and raw steps). -/
theorem compressed_circuit_replay (cs : List Circuit)
    (hD : 0 < determinant cs) (hd : determinant cs ∣ circuitOffset cs) :
    let x := circuitOffset cs / determinant cs
    ghostTrace 1 (compressedWord cs) x x ∧ iter (circuitSteps cs + circuitOdds cs) x = x := by
  dsimp only
  obtain ⟨hl, hc, hn⟩ := compressed_word_data cs
  have hm : determinant cs * (circuitOffset cs / determinant cs) = circuitOffset cs :=
    Nat.mul_div_cancel' hd
  have hs : 2 ^ circuitSteps cs = 3 ^ circuitOdds cs + determinant cs := by
    dsimp [determinant] at hD ⊢
    omega
  have ht := ghostTrace_of_equation (compressedWord cs) 1
    (circuitOffset cs / determinant cs) (circuitOffset cs / determinant cs) (by decide) (by
      rw [hl, ghostMul_eq, hc, hn, hs, Nat.add_mul, hm, Nat.mul_one])
  exact ⟨ht, by simpa only [hl, hc] using trace_iter ht⟩

private theorem iter_join (a b x : Nat) : iter (a+b) x = iter b (iter a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih => simp [Nat.succ_add, iter, ih]

private theorem iter_from_one (k : Nat) : iter k 1 = 1 ∨ iter k 1 = 2 ∨ iter k 1 = 4 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [iter_join k 1]
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- The odd start above one precludes entry into the ordinary cycle through one.
The tuple may in particular have positive run lengths; the proof needs no
additional validity hypothesis on its run lengths. -/
theorem not_conjecture_of_compressed_circuit (cs : List Circuit)
    (hD : 0 < determinant cs) (hd : determinant cs ∣ circuitOffset cs)
    (hx : 1 < circuitOffset cs / determinant cs)
    (ho : (circuitOffset cs / determinant cs) % 2 = 1) : ¬ Collatz.Conjecture := by
  let x := circuitOffset cs / determinant cs
  let p := circuitSteps cs + circuitOdds cs
  have hp : 0 < p := by
    by_contra! he
    have hz : circuitSteps cs = 0 := by dsimp [p] at he; omega
    simp [determinant, hz] at hD
  have hret : iter p x = x := (compressed_circuit_replay cs hD hd).2
  have hmul (a : Nat) : iter (a*p) x = x := by
    induction a with
    | zero => simp [iter]
    | succ a ih => rw [Nat.succ_mul, iter_join, ih, hret]
  intro h
  obtain ⟨j, hj⟩ := h x (by dsimp [x]; omega)
  have hle : j ≤ j*p := Nat.le_mul_of_pos_right j hp
  have hback := hmul j
  rw [← Nat.add_sub_of_le hle, iter_join, hj] at hback
  have hc := iter_from_one (j*p-j)
  rw [hback] at hc
  dsimp [x] at hc
  omega

private def signedStep (q z : ℤ) : ℤ :=
  if z % 2 = 0 then z / 2 else (3*z+q)/2

/-- Check the endpoint and odd count. Every interior state must exceed the
starting minimum, which also certifies that this is the first return. -/
private def checkInterior (q x : ℤ) (K : ℕ) : ℕ → ℤ → ℕ → Bool
  | 0, z, odds => z == x && odds == K
  | n+1, z, odds => decide (x < z) &&
      checkInterior q x K n (signedStep q z) (odds + (z % 2).toNat)

/-- An exact positive primitive cycle of the signed shortcut map, at its minimum. -/
def controlCertificate (q x : ℤ) (S K : ℕ) : Bool :=
  match S with
  | 0 => false
  | n+1 => decide (0 < x) && checkInterior q x K n (signedStep q x) (x % 2).toNat

theorem control_minima :
    controlCertificate (-1) 17 11 7 = true ∧
    controlCertificate 5 19 5 3 = true ∧ controlCertificate 5 187 27 17 = true ∧
    controlCertificate 13 211 8 5 = true ∧ controlCertificate 13 131 24 15 = true ∧
    controlCertificate 29 3811 65 41 = true ∧ controlCertificate 29 7055 65 41 = true :=
  by decide +kernel

namespace Interlace

set_option maxRecDepth 10000

/-- Determinant for h blocks, each with five odd inputs in eight steps. -/
def gap (h : ℕ) := 256^h - 243^h

def denominator : ℕ := Nat.lcm (gap 514) (gap 526)

/-- A single periodically recurring pulse, viewed just before block i. -/
private def pulse (h i : ℕ) : ℕ := 256^(h-1-i%h) * 243^(i%h)

/-- Numerator at the start of block i, over the fixed odd denominator. -/
def phase (i : ℕ) : ℕ :=
  211 * (denominator / 13) + 16 *
    (pulse 514 (i+513) * (denominator / gap 514) +
     pulse 526 (i+524) * (denominator / gap 526))

private theorem pulse_advance {h : ℕ} (hh : 0 < h) (i : ℕ) :
    256 * pulse h (i+1) = 243 * pulse h i + (if i%h+1 = h then gap h else 0) := by
  have hlt := Nat.mod_lt i hh
  rw [pulse, pulse, ← Nat.mod_add_mod i h 1]
  by_cases he : i%h+1 = h
  · have he' : h-1 = i%h := by omega
    simp only [he, Nat.mod_self, Nat.sub_zero, pow_zero, mul_one, ite_true,
      show h-1-i%h = 0 by omega, one_mul]
    rw [gap, he', ← pow_succ', he, ← pow_succ', he]
    exact (Nat.add_sub_of_le (Nat.pow_le_pow_left (by decide) h)).symm
  · have hs : i%h+1 < h := by omega
    simp only [Nat.mod_eq_of_lt hs, ite_eq_right he, add_zero]
    have hr : h-1-i%h = (h-1-(i%h+1))+1 := by omega
    rw [hr, pow_succ, pow_succ]
    ring

private def plain : List Bool := [true,true,true,true,true,false,false,false]
private def marked : List Bool := [true,true,true,true,false,true,false,false]

/-- Mark residue zero mod 514 and residue one mod 526. They have opposite parity. -/
def block (i : ℕ) : List Bool :=
  if (i+513)%514+1 = 514 ∨ (i+524)%526+1 = 526 then marked else plain

private theorem block_affine (i : ℕ) :
    256 * phase (i+1) = 243 * phase i + ghostSum (block i) * denominator := by
  have e := pulse_advance (h := 514) (by decide) (i+513)
  have o := pulse_advance (h := 526) (by decide) (i+524)
  have b : 13*(denominator/13) = denominator := by decide +kernel
  have u : gap 514 * (denominator/gap 514) = denominator :=
    Nat.mul_div_cancel' (Nat.dvd_lcm_left ..)
  have v : gap 526 * (denominator/gap 526) = denominator :=
    Nat.mul_div_cancel' (Nat.dvd_lcm_right ..)
  have ep := congrArg (· * (denominator / gap 514)) e
  have op := congrArg (· * (denominator / gap 526)) o
  simp only [Nat.add_mul] at ep op
  unfold phase block
  rw [show i+1+513 = i+513+1 by omega, show i+1+524 = i+524+1 by omega]
  have pm : ghostSum plain = 211 := by decide
  have mm : ghostSum marked = 227 := by decide
  by_cases hx : (i+513)%514+1 = 514 <;> by_cases hy : (i+524)%526+1 = 526
  · omega
  all_goals simp only [hx, hy, ite_true, ite_false, zero_mul, add_zero, u, v] at ep op
  all_goals simp [hx, hy, pm, mm]
  all_goals linarith only [b, ep, op]

private theorem ghostTrace_iter {q x y : ℕ} {w : List Bool} (h : ghostTrace q w x y) :
    (ghostStep q)^[w.length] x = y := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih => exact ih h.2

/-- Symbolic replay of every eight-bit block, including its individual parities. -/
theorem phase_trace (i : ℕ) : ghostTrace denominator (block i) (phase i) (phase (i+1)) := by
  apply ghostTrace_of_equation (block i) denominator (phase i) (phase (i+1)) (by decide +kernel)
  have hl : (block i).length = 8 := by unfold block; split <;> rfl
  have hm : ghostMul (block i) = 243 := by unfold block; split <;> decide
  rw [hl,hm]
  exact block_affine i

private theorem phase_iter (i : ℕ) :
    (ghostStep denominator)^[8*i] (phase 0) = phase i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hl : (block i).length = 8 := by unfold block; split <;> rfl
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih]
    simpa only [hl] using (ghostTrace_iter (q := denominator) (x := phase i)
      (y := phase (i+1)) (w := block i) (phase_trace i))

private theorem four_rises (q x y k : ℕ) (w : List Bool)
    (h : ghostTrace q (List.replicate k true ++ w) x y) :
    x ≤ (ghostStep q)^[k] x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ghostTrace] at h
    have hx : x%2 = 1 := h.1
    have grow : x ≤ ghostStep q x := by simp [ghostStep, hx]; omega
    exact grow.trans (ih _ h.2)

private theorem four_halvings (q x k : ℕ) (hk : k ≤ 4) (hx : 16*q < x) :
    q < (ghostStep q)^[k] x := by
  have lower (j n : ℕ) : n ≤ 2^j * (ghostStep q)^[j] n := by
    induction j generalizing n with
    | zero => simp
    | succ j ih =>
      have h : n ≤ 2 * ghostStep q n := by unfold ghostStep; split <;> omega
      exact h.trans (by simpa [pow_succ', mul_assoc] using
        Nat.mul_le_mul_left 2 (ih (ghostStep q n)))
  by_contra! neg
  have h := (lower k x).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hk) neg)
  omega

/-- Every shortcut state of the primitive rational orbit exceeds one. -/
theorem all_states_above_one (t : ℕ) :
    denominator < (ghostStep denominator)^[t] (phase 0) := by
  let i := t/8
  let j := t%8
  have small : j < 8 := Nat.mod_lt _ (by decide)
  have splitTime : t = j+8*i := (Nat.mod_add_div t 8).symm
  rw [splitTime, Function.iterate_add_apply, phase_iter]
  have b : 16*denominator < 211*(denominator/13) := by decide +kernel
  have above : 16*denominator < phase i := by unfold phase; omega
  by_cases hj : j ≤ 4
  · exact four_halvings _ _ _ hj above
  · have grow : phase i ≤ (ghostStep denominator)^[4] (phase i) := by
      have tr := phase_trace i
      unfold block at tr
      split at tr
      · exact four_rises _ _ _ 4 [false,true,false,false] tr
      · exact four_rises _ _ _ 4 [true,false,false,false] tr
    have ht : j = (j-4)+4 := by omega
    rw [ht, Function.iterate_add_apply]
    exact four_halvings _ _ _ (by omega) (above.trans_le grow)

/-- The million-step rational is in lowest terms. Its period is primitive:
the only prime divisors of the exhibited return time are 2, 257 and 263,
and deleting any one such prime changes the start. -/
theorem million_step_witness :
    denominator > 1 ∧ denominator < phase 0 ∧ Nat.Coprime (phase 0) denominator ∧
    denominator.log2 = 8307 ∧
    Function.minimalPeriod (ghostStep denominator) (phase 0) = 1081456 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have ret : Function.IsPeriodicPt (ghostStep denominator) 1081456 (phase 0) := by
    change (ghostStep denominator)^[8*135182] (phase 0) = phase 0
    rw [phase_iter]
    decide +kernel
  by_contra ne
  obtain ⟨p, hp, hdiv, hbad⟩ := Nat.exists_prime_and_dvd_and_dvd_div ret.minimalPeriod_dvd ne
  have hp' : p = 2 ∨ p = 257 ∨ p = 263 := by
    change p ∣ 2^4 * (257*263) at hdiv
    rw [hp.dvd_mul, hp.dvd_mul] at hdiv
    rcases hdiv with ht | ht | ht
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp
        (hp.dvd_of_dvd_pow ht))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp ht))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 263)).mp ht))
  have hfalse := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hbad
  rcases hp' with rfl | rfl | rfl
  · change (ghostStep denominator)^[8*67591] (phase 0) = phase 0 at hfalse
    rw [phase_iter] at hfalse
    exact (by decide +kernel : phase 67591 ≠ phase 0) hfalse
  · change (ghostStep denominator)^[8*526] (phase 0) = phase 0 at hfalse
    rw [phase_iter] at hfalse
    exact (by decide +kernel : phase 526 ≠ phase 0) hfalse
  · change (ghostStep denominator)^[8*514] (phase 0) = phase 0 at hfalse
    rw [phase_iter] at hfalse
    exact (by decide +kernel : phase 514 ≠ phase 0) hfalse

end Interlace

end Collatz.Wave5E


namespace Collatz.Wave5E

open Collatz.Theory

/-- Total number of even shortcut steps. -/
def falls (cs : List Circuit) : Nat := (cs.map Circuit.fall).sum

/-- Common-rise cancellation at prescribed total fall length. -/
def riseFactor (g L : Nat) : Nat := Nat.gcd (3 ^ g - 2 ^ g) (2 ^ L - 1)

private theorem steps_split (cs : List Circuit) : circuitSteps cs = circuitOdds cs + falls cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.rise + c.fall + circuitSteps cs = c.rise + circuitOdds cs + (c.fall + falls cs)
    rw [ih]
    omega

private theorem rise_dvd_odds {cs : List Circuit} {g : Nat}
    (h : ∀ c ∈ cs, g ∣ c.rise) : g ∣ circuitOdds cs := by
  induction cs with
  | nil => exact dvd_zero _
  | cons c cs ih =>
    exact dvd_add (h c List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem c hx)))

private theorem rise_dvd_offset {cs : List Circuit} {g : Nat}
    (h : ∀ c ∈ cs, g ∣ c.rise) : 3 ^ g - 2 ^ g ∣ circuitOffset cs := by
  induction cs with
  | nil => exact dvd_zero _
  | cons c cs ih =>
    exact dvd_add (dvd_mul_of_dvd_right (Nat.pow_sub_pow_dvd_pow_sub_pow 3 2
      (h c List.mem_cons_self)) _) (dvd_mul_of_dvd_right
      (ih (fun x hx => h x (List.mem_cons_of_mem c hx))) _)

/-- Every term shares the rise factor, and the total denominator shares its
intersection with the fall factor. Natural subtraction permits an empty list. -/
theorem common_rise_gcd_dvd_both (cs : List Circuit) (g : Nat)
    (h : ∀ c ∈ cs, g ∣ c.rise) :
    riseFactor g (falls cs) ∣ Nat.gcd (determinant cs) (circuitOffset cs) := by
  let M := riseFactor g (falls cs)
  have hA : M ∣ 3 ^ g - 2 ^ g := Nat.gcd_dvd_left _ _
  have hB : M ∣ 2 ^ falls cs - 1 := Nat.gcd_dvd_right _ _
  have hK := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).2
    (hA.trans (Nat.pow_sub_pow_dvd_pow_sub_pow 3 2 (rise_dvd_odds h)))
  have hL : 1 ≡ 2 ^ falls cs [MOD M] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).2 hB
  have ht := hK.symm.trans (by simpa using hL.mul_left (2 ^ circuitOdds cs))
  exact Nat.dvd_gcd (by simpa [determinant, steps_split, pow_add] using ht.dvd')
    (hA.trans (rise_dvd_offset h))

/-- In the contracting case this is the *entire* gcd of the determinant with
the common local factor, including prime-power multiplicities. -/
theorem common_rise_exact_factor (K L g : Nat) (hg : 0 < g) (hk : g ∣ K)
    (hpos : 3 ^ K ≤ 2 ^ (K + L)) :
    Nat.gcd (3 ^ g - 2 ^ g) (2 ^ (K + L) - 3 ^ K) = riseFactor g L := by
  let A := 3 ^ g - 2 ^ g
  have hk' : 2 ^ K ≡ 3 ^ K [MOD A] :=
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide : 2 ≤ 3) K)).2
      (Nat.pow_sub_pow_dvd_pow_sub_pow 3 2 hk)
  have hle : 2 ^ K ≤ 2 ^ (K + L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc := Nat.ModEq.sub_left hpos hle hk'.symm
  have hodd : Odd A := Nat.Odd.sub_even (Nat.pow_le_pow_left (by decide : 2 ≤ 3) g)
    (by exact (show Odd (3 : Nat) by decide).pow) (Even.pow_of_ne_zero (by decide) hg.ne')
  have hcop : (2 ^ K).Coprime A := hodd.coprime_two_left.pow_left K
  rw [Nat.gcd_comm, hc.gcd_eq, Nat.gcd_comm]
  change Nat.gcd A (2 ^ (K + L) - 2 ^ K) = riseFactor g L
  rw [pow_add, show 2 ^ K * 2 ^ L - 2 ^ K = 2 ^ K * (2 ^ L - 1) by
    rw [Nat.mul_sub, Nat.mul_one]]
  exact hcop.gcd_mul_left_cancel_right _

/-- After cancellation, integrality still requires the full residual divisor.
Multiplication by either strict upper bound for the shared factor exceeds D. -/
theorem common_rise_residual (cs : List Circuit) (g : Nat)
    (hg : 0 < g) (hL : 0 < falls cs) (hD : 0 < determinant cs)
    (h : ∀ c ∈ cs, g ∣ c.rise) :
    let M := riseFactor g (falls cs)
    let q := determinant cs / M
    (q ∣ circuitOffset cs / M ↔ determinant cs ∣ circuitOffset cs) ∧
      q * M = determinant cs ∧ determinant cs < q * min (2 ^ falls cs) (3 ^ g) := by
  let M := riseFactor g (falls cs)
  have hb := common_rise_gcd_dvd_both cs g h
  have hd : M ∣ determinant cs := hb.trans (Nat.gcd_dvd_left _ _)
  have hn : M ∣ circuitOffset cs := hb.trans (Nat.gcd_dvd_right _ _)
  have he := Nat.div_mul_cancel hd
  have hq : 0 < determinant cs / M :=
    Nat.div_pos (Nat.le_of_dvd hD hd) (Nat.pos_of_dvd_of_pos hd hD)
  have hf := Nat.one_lt_pow hL.ne' (by decide : 1 < 2)
  have hr := Nat.pow_lt_pow_left (by decide : 2 < 3) hg.ne'
  have h1 : M ≤ 2 ^ falls cs - 1 :=
    Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have h2 : M ≤ 3 ^ g - 2 ^ g :=
    Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have h2pos := Nat.two_pow_pos g
  refine ⟨Nat.div_dvd_div_iff_right hd hn, he, ?_⟩
  calc
    determinant cs = determinant cs / M * M := he.symm
    _ < _ := Nat.mul_lt_mul_of_pos_left (lt_min (by omega) (by omega)) hq

/-- Many positive rises impose a second, usually much smaller, ceiling on
free cancellation: the m-th power of M is strictly below 3^K. -/
theorem common_rise_circuit_count_bound (cs : List Circuit) (g : Nat)
    (hg : 0 < g) (hne : cs ≠ []) (h : ∀ c ∈ cs, 0 < c.rise ∧ g ∣ c.rise) :
    riseFactor g (falls cs) ^ cs.length < 3 ^ circuitOdds cs := by
  have hcount (ds : List Circuit) (hh : ∀ c ∈ ds, 0 < c.rise ∧ g ∣ c.rise) :
      g * ds.length ≤ circuitOdds ds := by
    induction ds with
    | nil => simp [circuitOdds]
    | cons c ds ih =>
      have hc := hh c List.mem_cons_self
      have ha := Nat.le_of_dvd hc.1 hc.2
      have ht := ih (fun x hx => hh x (List.mem_cons_of_mem c hx))
      change g * (ds.length + 1) ≤ c.rise + circuitOdds ds
      rw [Nat.mul_add, Nat.mul_one]
      omega
  have hr := Nat.pow_lt_pow_left (by decide : 2 < 3) hg.ne'
  have hp := Nat.two_pow_pos g
  have hb : riseFactor g (falls cs) ≤ 3 ^ g - 2 ^ g :=
    Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  calc
    _ < (3 ^ g) ^ cs.length := Nat.pow_lt_pow_left (by omega) (by simpa using hne)
    _ = 3 ^ (g * cs.length) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (hcount cs h)

end Collatz.Wave5E

namespace Collatz.Wave5E

open Collatz.Theory Collatz.Wave1.AdversarialBarriers
open scoped BigOperators

/-- Compose equal-slope blocks with denominators A, multipliers B, and
chronologically indexed additive numerators F. Signed F also represent changes. -/
def blockTotal (A B : ℤ) (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | r + 1 => B * blockTotal A B F r + A ^ r * F r

/-- Full geometric cofactor, with one term for each block position. -/
def repetitionFactor (A B : ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, A ^ i * B ^ (r - 1 - i)

/-- The actual homogeneous cyclotomic value at integer coordinates. -/
noncomputable def homogeneousPhi (d : ℕ) (A B : ℤ) : ℤ :=
  let p := Polynomial.cyclotomic d ℤ
  MvPolynomial.eval ![A, B] (p.homogenize p.natDegree)

private theorem geometry_succ (A B : ℤ) (r : ℕ) :
    repetitionFactor A B (r+1) = A^r + B * repetitionFactor A B r := by
  simpa [repetitionFactor] using geom_sum₂_succ_eq A B (n := r)

/-- With a constant base numerator C, the exact change is a weighted sum
of the local signed perturbations. -/
theorem twisted_repetition_identity (A B C : ℤ) (δ : ℕ → ℤ) (r : ℕ) :
    blockTotal A B (fun i => C + δ i) r =
      C * repetitionFactor A B r + blockTotal A B δ r := by
  induction r with
  | zero => simp [blockTotal, repetitionFactor]
  | succ r ih => rw [blockTotal, ih, geometry_succ, blockTotal]; ring

theorem repetition_denominator (A B : ℤ) (r : ℕ) :
    A^r - B^r = repetitionFactor A B r * (A-B) :=
  (geom_sum₂_mul A B r).symm

/-- The entire determinant divides the perturbed numerator exactly when
the perturbation clears the full repetition cofactor and the corrected
base numerator clears the original determinant. No coprimality is needed. -/
theorem full_twist_criterion (A B C : ℤ) (δ : ℕ → ℤ) (r : ℕ)
    : A^r - B^r ∣ blockTotal A B (fun i => C + δ i) r ↔
      ∃ t : ℤ, blockTotal A B δ r = repetitionFactor A B r * t ∧ A-B ∣ C+t := by
  rw [repetition_denominator, twisted_repetition_identity]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(A-B)*u-C, ?_, u, by ring⟩
    linear_combination hu
  · rintro ⟨t, ht, u, hu⟩
    refine ⟨u, ?_⟩
    rw [ht]
    linear_combination repetitionFactor A B r * hu

private theorem geom_poly_degree (r : ℕ) :
    (∑ i ∈ Finset.range (r+1), (Polynomial.X : Polynomial ℤ)^i).natDegree = r := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · simp [Polynomial.coeff_X_pow]

private theorem eval_geom_homogeneous (A B : ℤ) (r : ℕ) :
    let p := ∑ i ∈ Finset.range (r+1), (Polynomial.X : Polynomial ℤ)^i
    MvPolynomial.eval ![A,B] (p.homogenize p.natDegree) = repetitionFactor A B (r+1) := by
  dsimp only
  rw [geom_poly_degree, Polynomial.homogenize_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hr : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp [Polynomial.homogenize_X_pow hr]

/-- Every individual homogeneous cyclotomic factor with index d > 1
dividing r divides the geometric cofactor, including composite r. -/
theorem homogeneousPhi_dvd_repetition {r d : ℕ} (hr : 0 < r) (hd : 1 < d)
    (hdiv : d ∣ r) (A B : ℤ) : homogeneousPhi d A B ∣ repetitionFactor A B r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hp := Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ hdiv (by omega)
  have he := map_dvd (MvPolynomial.eval ![A,B]) (Polynomial.homogenize_dvd hp)
  simpa only [homogeneousPhi, eval_geom_homogeneous] using he

/-- The geometric cofactor equals the product over *all* nonunit
divisor indices. At a prime index this product has just one factor. -/
theorem repetitionFactor_eq_cyclotomic_product {r : ℕ} (hr : 0 < r) (A B : ℤ) :
    repetitionFactor A B r = ∏ d ∈ r.divisors.erase 1, homogeneousPhi d A B := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [← eval_geom_homogeneous, ← Polynomial.prod_cyclotomic_eq_geom_sum hr ℤ,
    Polynomial.natDegree_prod _ _ (fun d _ => Polynomial.cyclotomic_ne_zero d ℤ),
    Polynomial.homogenize_finsetProd (fun _ _ => le_rfl), map_prod]
  rfl

/-- Two equal-slope blocks cancel the full cyclotomic cofactor exactly when
their local numerators agree modulo A+B. -/
theorem two_block_cancellation_iff {A B : ℤ} (cop : IsCoprime A B) (C₀ C₁ : ℤ) :
    A+B ∣ B*C₀ + A*C₁ ↔ A+B ∣ C₁-C₀ := by
  rw [show B*C₀+A*C₁ = C₀*(A+B)+A*(C₁-C₀) by ring,
    dvd_add_right (dvd_mul_left (A+B) C₀)]
  constructor
  · obtain ⟨u, v, huv⟩ := cop
    rintro ⟨t, ht⟩
    refine ⟨(u-v)*t + v*(C₁-C₀), ?_⟩
    linear_combination (u-v)*ht - (C₁-C₀)*huv
  · intro h; exact dvd_mul_of_dvd_right h A

/-- In the open strip |C₁-C₀| < A+B there is no unequal-numerator twist
clearing the two-block cofactor. -/
theorem two_block_small_twist {A B : ℤ} (cop : IsCoprime A B) {C₀ C₁ : ℤ}
    (small : |C₁-C₀| < A+B) : A+B ∣ B*C₀+A*C₁ ↔ C₁ = C₀ := by
  rw [two_block_cancellation_iff cop]
  exact ⟨fun h => sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h small), fun h => by simp [h]⟩

private theorem blockTotal_head (A B : ℤ) (F : ℕ → ℤ) (r : ℕ) :
    blockTotal A B F (r+1) = B^r * F 0 + A * blockTotal A B (fun i => F (i+1)) r := by
  induction r with
  | zero => simp [blockTotal]
  | succ r ih => rw [blockTotal, ih, blockTotal, pow_succ]; ring

/-- Every exact affine endpoint equation lifts to an integer state at each
block boundary when the two slope coordinates are coprime. -/
private theorem integral_block_carries {A B : ℤ} (cop : IsCoprime A B) (ha : A ≠ 0)
    (r : ℕ) (F : ℕ → ℤ) (x y : ℤ)
    (he : A^r*y = B^r*x + blockTotal A B F r) :
    ∃ c : ℕ → ℤ, c 0 = x ∧ c r = y ∧ ∀ i < r, A*c (i+1) = B*c i + F i := by
  induction r generalizing F x with
  | zero => simp [blockTotal] at he; exact ⟨fun _ => y, he, rfl, by simp⟩
  | succ r ih =>
    let T := blockTotal A B (fun i => F (i+1)) r
    rw [blockTotal_head, pow_succ, pow_succ] at he
    have hd : A ∣ B^r * (B*x + F 0) := by
      refine ⟨A^r * y - T, ?_⟩
      dsimp only [T]
      linear_combination -he
    obtain ⟨z, hz⟩ := cop.pow_right.dvd_of_dvd_mul_left hd
    have rest : A^r * y = B^r * z + T := by
      apply mul_left_cancel₀ ha (a := A)
      dsimp only [T]
      linear_combination he + B^r * hz
    obtain ⟨c, hstart, hend, hsteps⟩ := ih _ z rest
    let c' : ℕ → ℤ := fun | 0 => x | n+1 => c n
    refine ⟨c', rfl, hend, ?_⟩
    intro i hi
    cases i with
    | zero => change A*c 0 = B*x+F 0; rw [hstart, hz]
    | succ i => exact hsteps i (by omega)

private theorem carry_upcross (c : ℕ → ℤ) (hc : c 0 ≤ 0) {j : ℕ} (hj : 0 < c j) :
    ∃ i < j, c i ≤ 0 ∧ 0 < c (i+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hd : c j ≤ 0
    · exact ⟨j, by omega, hd, hj⟩
    · obtain ⟨i, hi, h₀, h₁⟩ := ih (by omega)
      exact ⟨i, by omega, h₀, h₁⟩

private theorem positive_excursion_width {A B : ℤ} (ha : 0 < A) (hb : 0 < B)
    (c : ℕ → ℤ) (r j : ℕ) (h₀ : c 0 = 0) (hr : c r = 0) (hj : j ≤ r) (hc : 0 < c j) :
    ∃ u < r, ∃ v < r, A+B ≤
      (A*c (u+1)-B*c u) - (A*c (v+1)-B*c v) := by
  obtain ⟨u, hu, hu₀, hu₁⟩ := carry_upcross c h₀.le hc
  obtain ⟨i, hi, hi₀, hi₁⟩ := carry_upcross (fun t => c (r-t))
    (by simpa using hr.le) (j := r-j) (by simpa [Nat.sub_sub_self hj] using hc)
  let v := r-(i+1)
  have hv : v+1 = r-i := by dsimp [v]; omega
  have hv₀ : 0 < c v := hi₁
  have hv₁ : c (v+1) ≤ 0 := hv ▸ hi₀
  refine ⟨u, by omega, v, by dsimp [v]; omega, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ c (u+1) by omega) ha.le
  have h₂ := mul_le_mul_of_nonneg_left hu₀ hb.le
  have h₃ := mul_le_mul_of_nonneg_left hv₁ ha.le
  have h₄ := mul_le_mul_of_nonneg_left (show 1 ≤ c v by omega) hb.le
  linarith

/-- For any number of equal-slope blocks, a local numerator alphabet of width
strictly less than A+B can clear the entire geometric cofactor only by being
constant. In integer affine arithmetic the threshold is sharp already at r=2. -/
theorem narrow_alphabet_repetition_iff {A B : ℤ} (cop : IsCoprime A B)
    (ha : 0 < A) (hb : 0 < B) (r : ℕ) (F : ℕ → ℤ)
    (narrow : ∀ i < r, ∀ j < r, F i - F j < A+B) :
    repetitionFactor A B r ∣ blockTotal A B F r ↔ ∃ t : ℤ, ∀ i < r, F i = t := by
  constructor
  · rintro ⟨t, ht⟩
    let δ := fun i => F i - t
    have hz := twisted_repetition_identity A B t δ r
    simp only [δ, add_sub_cancel] at hz
    have zero : blockTotal A B δ r = 0 := by
      dsimp only [δ]
      linear_combination ht - hz
    obtain ⟨c, h₀, hr, hsteps⟩ := integral_block_carries cop ha.ne' r δ 0 0 (by simp [zero])
    have hdiff (i : ℕ) (hi : i < r) : A*c (i+1) - B*c i = F i-t := by
      rw [hsteps i hi]; dsimp only [δ]; ring
    have flat (j : ℕ) (hj : j ≤ r) : c j = 0 := by
      rcases lt_trichotomy (c j) 0 with neg | same | pos
      · obtain ⟨u, hu, v, hv, hw⟩ := positive_excursion_width ha hb (fun i => -c i) r j
          (by simp [h₀]) (by simp [hr]) hj (by simpa using neg)
        have hs := narrow v hv u hu
        simp only [mul_neg] at hw
        linarith [hdiff u hu, hdiff v hv]
      · exact same
      · obtain ⟨u, hu, v, hv, hw⟩ := positive_excursion_width ha hb c r j h₀ hr hj pos
        rw [hdiff u hu, hdiff v hv] at hw
        linarith [narrow u hu v hv]
    refine ⟨t, fun i hi => ?_⟩
    have h := hdiff i hi
    rw [flat (i+1) (by omega), flat i (by omega)] at h
    omega
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    induction r with
    | zero => simp [blockTotal, repetitionFactor]
    | succ r ih =>
      rw [blockTotal, geometry_succ, ht r (by omega), ih (by
        intro i hi j hj; exact narrow i (by omega) j (by omega)) (by
        intro i hi; exact ht i (by omega))]
      ring

private theorem blockTotal_scale (A B H : ℤ) (F : ℕ → ℤ) (r : ℕ) :
    blockTotal A B (fun i => H * F i) r = H * blockTotal A B F r := by
  induction r with
  | zero => simp [blockTotal]
  | succ r ih => rw [blockTotal, ih, blockTotal]; ring

/-- A common spacing H of the local numerators can be divided out whenever
it is a unit modulo the repetition cofactor. Hence the effective width is
the width of the normalized alphabet. -/
theorem normalized_alphabet_repetition_iff {A B H : ℤ} (cop : IsCoprime A B)
    (ha : 0 < A) (hb : 0 < B) (r : ℕ) (C : ℤ) (F : ℕ → ℤ)
    (unit : IsCoprime (repetitionFactor A B r) H)
    (narrow : ∀ i < r, ∀ j < r, F i - F j < A+B) :
    repetitionFactor A B r ∣ blockTotal A B (fun i => C + H*F i) r ↔
      ∃ t : ℤ, ∀ i < r, F i = t := by
  rw [twisted_repetition_identity, blockTotal_scale,
    dvd_add_right (dvd_mul_left _ _), unit.dvd_mul_left_iff]
  exact narrow_alphabet_repetition_iff cop ha hb r F narrow

/-- The repetition cofactor stays coprime to the denominator of any one
block. In particular a power-of-two spacing can be normalized for Collatz. -/
theorem repetitionFactor_coprime_base {A B : ℤ} (cop : IsCoprime A B) {r : ℕ}
    (hr : 0 < r) : IsCoprime (repetitionFactor A B r) A := by
  have constant (n : ℕ) : blockTotal A B (fun _ => 1) n = repetitionFactor A B n := by
    induction n with
    | zero => simp [blockTotal, repetitionFactor]
    | succ n ih => rw [blockTotal, ih, geometry_succ]; ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have eqn := blockTotal_head A B (fun _ => 1) n
  simp only [constant, mul_one] at eqn
  rw [eqn]
  exact (cop.symm.pow_left (m := n)).add_mul_left_left _

/-- Equal local numerators determine equal parity words at fixed length
and multiplier. Thus the constant alphabet in the obstruction corresponds
to literal copies of the same block. -/
theorem equal_offset_iff_word {u v : List Bool} (hS : u.length = v.length)
    (hM : ghostMul u = ghostMul v) : ghostSum u = ghostSum v ↔ u = v := by
  refine ⟨?_, fun h => congrArg ghostSum h⟩
  intro hN
  induction u generalizing v with
  | nil => simpa using hS.symm
  | cons b u ih =>
    cases v with
    | nil => simp at hS
    | cons d v =>
      have odd (w : List Bool) : ghostMul w % 2 = 1 := by
        rw [ghostMul_eq, Nat.pow_mod]; simp
      have ou := odd u
      have ov := odd v
      have len : u.length = v.length := by simpa using hS
      cases b <;> cases d <;> simp only [ghostMul, ghostSum] at hN hM
      · exact congrArg (false :: ·) (ih len hM (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih len (by omega) (by omega))

/-- At the width threshold, even positive unequal abstract numerators can
clear the complete two-block cofactor. Realizability by parity words is a
separate condition on the numerator alphabet. -/
theorem alphabet_width_boundary (A B : ℤ) :
    (A+B+1) - 1 = A+B ∧ A+B ∣ B*(A+B+1) + A*1 := by
  exact ⟨by ring, B+1, by ring⟩

/-- Two actual positive-rise, positive-fall blocks attain normalized width
A+B after removing the compulsory factor two from their offset spacing.
The remaining base denominator is 1319, with primitive shortcut period 22. -/
theorem valley_alphabet_boundary :
    let u : List Circuit := [⟨3,2⟩, ⟨1,1⟩, ⟨2,2⟩]
    let v : List Circuit := [⟨1,4⟩, ⟨5,1⟩]
    circuitSteps u = 11 ∧ circuitSteps v = 11 ∧ circuitOdds u = 6 ∧ circuitOdds v = 6 ∧
    circuitOffset u = 1441 ∧ circuitOffset v - circuitOffset u = 2*(2^11+3^6) ∧
    circuitOffset (u++v) * 1319 = determinant (u++v) * 5537 ∧ Nat.Coprime 5537 1319 ∧
    (ghostStep 1319)^[22] 5537 = 5537 ∧
    ∀ j : Fin 22, 0 < j.val → (ghostStep 1319)^[j.val] 5537 ≠ 5537 := by
  decide +kernel

/-- Modulo an individual cyclotomic factor, forcing is exactly a
zero-sum condition on the signed perturbations. -/
theorem cyclotomic_twist_criterion {r d : ℕ} (hr : 0 < r) (hd : 1 < d)
    (hdiv : d ∣ r) (A B C : ℤ) (δ : ℕ → ℤ) :
    homogeneousPhi d A B ∣ blockTotal A B (fun i => C + δ i) r ↔
      homogeneousPhi d A B ∣ blockTotal A B δ r := by
  rw [twisted_repetition_identity]
  exact dvd_add_right (dvd_mul_of_dvd_right (homogeneousPhi_dvd_repetition hr hd hdiv A B) C)

private theorem offset_append (x y : List Circuit) :
    circuitOffset (x++y) =
      3^(circuitOdds y) * circuitOffset x + 2^(circuitSteps x) * circuitOffset y := by
  induction x with
  | nil => simp [circuitOffset, circuitSteps]
  | cons c x ih =>
    simp only [List.cons_append, circuitOffset, circuitOdds, circuitSteps, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, pow_add] at *
    rw [ih]
    ring

/-- Concatenate the first r equally long blocks in chronological order. -/
def circuitPrefix (blocks : ℕ → List Circuit) : ℕ → List Circuit
  | 0 => []
  | r+1 => circuitPrefix blocks r ++ blocks r

/-- Connect signed block arithmetic to the exact compressed circuit numerator. -/
theorem compressed_block_total (blocks : ℕ → List Circuit) (s k r : ℕ)
    (hs : ∀ i < r, circuitSteps (blocks i) = s)
    (hk : ∀ i < r, circuitOdds (blocks i) = k) :
    circuitSteps (circuitPrefix blocks r) = s*r ∧ circuitOdds (circuitPrefix blocks r) = k*r ∧
    (circuitOffset (circuitPrefix blocks r) : ℤ) =
      blockTotal (2^s) (3^k) (fun i => circuitOffset (blocks i)) r := by
  induction r with
  | zero => simp [circuitPrefix, circuitSteps, circuitOdds, circuitOffset, blockTotal]
  | succ r ih =>
    obtain ⟨hs₀, hk₀, hN⟩ := ih (fun i hi => hs i (by omega)) (fun i hi => hk i (by omega))
    have hs₁ := hs r (by omega)
    have hk₁ := hk r (by omega)
    have hS (u v : List Circuit) : circuitSteps (u++v) = circuitSteps u + circuitSteps v := by
      simp [circuitSteps]
    have hK (u v : List Circuit) : circuitOdds (u++v) = circuitOdds u + circuitOdds v := by
      simp [circuitOdds]
    simp only [circuitPrefix, hS, hK, hs₀, hk₀, hs₁, hk₁, Nat.mul_succ, true_and,
      offset_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul,
      hN, blockTotal]

/-- The parity word read by the shortcut map at fixed odd denominator q. -/
def orbitWord (q : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | s+1, x => decide (x % 2 = 1) :: orbitWord q s (ghostStep q x)

private theorem orbitWord_affine (q s x : ℕ) (hq : q % 2 = 1) :
    2^s * (ghostStep q)^[s] x =
      ghostMul (orbitWord q s x) * x + ghostSum (orbitWord q s x) * q := by
  induction s generalizing x with
  | zero => simp [orbitWord, ghostMul, ghostSum]
  | succ s ih =>
    let f := ghostStep q
    let w := orbitWord q s (f x)
    calc
      _ = 2 * (2^s * (f^[s] (f x))) := by
        rw [Function.iterate_succ_apply, pow_succ]; ring
      _ = 2 * (ghostMul w * f x + ghostSum w * q) := by rw [ih]
      _ = _ := by
        rw [mul_add, show 2 * (ghostMul w * f x) = ghostMul w * (2 * f x) by ring]
        by_cases he : x % 2 = 0
        · have step : 2 * f x = x := by simp [f, ghostStep, he]; omega
          have ho : x % 2 ≠ 1 := by omega
          simp only [orbitWord, ho, decide_false, ghostMul, ghostSum, step]
          dsimp only [w,f]
          ring
        · have step : 2 * f x = 3*x+q := by simp [f, ghostStep, he]; omega
          have ho : x % 2 = 1 := by omega
          simp only [orbitWord, ho, decide_true, ghostMul, ghostSum, step]
          dsimp only [w,f]
          ring

/-- At any phase j of a contracting closed trace, return to the same point
is equivalent to equality of its entire cyclic parity word. This inspects
all shifts, including shifts that cross the chosen block boundaries. -/
theorem phase_return_iff_word (q S x j : ℕ) (hq : q % 2 = 1)
    (closed : (ghostStep q)^[S] x = x)
    (gap : ghostMul (orbitWord q S x) < 2^S) :
    (ghostStep q)^[j] x = x ↔ orbitWord q S ((ghostStep q)^[j] x) = orbitWord q S x := by
  constructor
  · intro h; rw [h]
  · intro same
    let y := (ghostStep q)^[j] x
    have hy : (ghostStep q)^[S] y = y := by
      dsimp only [y]
      rw [← Function.iterate_add_apply, Nat.add_comm S j, Function.iterate_add_apply, closed]
    have hx := orbitWord_affine q S x hq
    have hY := orbitWord_affine q S y hq
    rw [closed] at hx
    change orbitWord q S y = orbitWord q S x at same
    rw [hy, same] at hY
    have h (z : ℕ) (hz : 2^S * z = ghostMul (orbitWord q S x) * z +
        ghostSum (orbitWord q S x) * q) :
        (2^S - ghostMul (orbitWord q S x)) * z = ghostSum (orbitWord q S x) * q := by
      rw [Nat.sub_mul, hz]; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt gap) ((h y hY).trans (h x hx).symm)

/-- Exact period S can be certified by checking every proper cyclic shift
of the realized word; when a shorter word repeats, its rotation is equal. -/
theorem primitive_cycle_iff_word (q S x : ℕ) (hq : q % 2 = 1)
    (closed : (ghostStep q)^[S] x = x) (gap : ghostMul (orbitWord q S x) < 2^S) :
    (∀ j, 0 < j → j < S → (ghostStep q)^[j] x ≠ x) ↔
    ∀ j, 0 < j → j < S → orbitWord q S ((ghostStep q)^[j] x) ≠ orbitWord q S x := by
  constructor
  · intro h j hj hS he
    exact h j hj hS ((phase_return_iff_word q S x j hq closed gap).mpr he)
  · intro h j hj hS he
    exact h j hj hS ((phase_return_iff_word q S x j hq closed gap).mp he)

end Collatz.Wave5E

namespace Collatz.Wave5E.Interlace

open Collatz.Wave1.AdversarialBarriers

private theorem affine_prefix (d : ℕ) (P C : ℕ → ℕ)
    (step : ∀ n, 256 * P (n+1) = 243 * P n + C n * d) (r : ℕ) :
    (256 : ℤ)^r * P r = (243 : ℤ)^r * P 0 +
      blockTotal 256 243 (fun i => C i) r * d := by
  induction r with
  | zero => simp only [pow_zero, blockTotal, zero_mul, add_zero]
  | succ r ih =>
    have h : (256 : ℤ) * P (r+1) = 243 * P r + C r * d := by exact_mod_cast step r
    rw [pow_succ, mul_assoc, h, blockTotal, pow_succ]
    linear_combination 243 * ih

private theorem extract_gcd (r x y d G : ℕ) (N : ℤ)
    (hy : y = x) (hd : 0 < d) (cop : x.Coprime d)
    (fac : G*d = gap r) (aff : (256:ℤ)^r * y = (243:ℤ)^r*x + N*d) :
    N = (G*x : ℕ) ∧ Nat.gcd (gap r) N.natAbs = G := by
  subst y
  have Dcast : (gap r : ℤ) = (256:ℤ)^r - 243^r := by
    simp only [gap, Nat.cast_sub (Nat.pow_le_pow_left (by decide : 243 ≤ 256) _),
      Nat.cast_pow, Nat.cast_ofNat]
  have prod : (gap r : ℤ) * x = N * d := by
    rw [Dcast, sub_mul, aff, add_sub_cancel_left]
  rw [← fac, Nat.cast_mul] at prod
  have N_eq : N = (G*x : ℕ) := by
    apply mul_right_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
    push_cast
    linear_combination -prod
  refine ⟨N_eq, ?_⟩
  rw [N_eq, Int.natAbs_natCast, ← fac, Nat.gcd_mul_left, cop.symm.gcd_eq_one, Nat.mul_one]

private theorem fast_gap (r : ℕ) :
    gap r = Nat.powMod 256 r 0 - Nat.powMod 243 r 0 := by
  simp only [gap, Nat.powMod_def, Nat.mod_zero]

private theorem log_of_bracket (k n : ℕ)
    (lo : Nat.powMod 2 k 0 ≤ n) (hi : n < Nat.powMod 2 (k+1) 0) : n.log2 = k := by
  simp only [Nat.powMod_def, Nat.mod_zero] at lo hi
  exact (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo))).2 ⟨lo, hi⟩

/-- Exact gcd and bit lengths for the actual million-step block numerator.
The induction over abstract phases avoids expanding the 135182 blocks. -/
theorem million_step_cancellation :
    let D := gap 135182
    let G := D / denominator
    let N := blockTotal 256 243 (fun i => ghostSum (block i)) 135182
    N = (G * phase 0 : ℕ) ∧ Nat.gcd D N.natAbs = G ∧
      D.log2 = 1081455 ∧ G.log2 = 1073148 := by
  let G := gap 135182 / denominator
  have fac : G*denominator = gap 135182 := by
    dsimp only [G]
    rw [fast_gap]
    decide +kernel
  have h := extract_gcd 135182 (phase 0) (phase 135182) denominator G
    (blockTotal 256 243 (fun i => ghostSum (block i)) 135182)
    (by decide +kernel) (Nat.zero_lt_of_lt million_step_witness.1) million_step_witness.2.2.1
    fac
    (affine_prefix denominator phase (fun i => ghostSum (block i)) block_affine 135182)
  have bitsD : (gap 135182).log2 = 1081455 := by
    rw [fast_gap]
    apply log_of_bracket <;> decide +kernel
  have bitsG : G.log2 = 1073148 := by
    dsimp only [G]
    rw [fast_gap]
    apply log_of_bracket <;> decide +kernel
  exact ⟨h.1, h.2, bitsD, bitsG⟩

end Collatz.Wave5E.Interlace

namespace Collatz.Wave5E

open Collatz.Wave1.AdversarialBarriers

/-- A right displacement of at most b places from the floor offsets gives a
uniform cap on the exact multiplier-free numerator, with no logarithms. -/
theorem displaced_numerator_cap {K S b : ℕ} (e : ℕ → ℕ) (hK : 0 < K)
    (contract : 3 ^ K ≤ 2 ^ S) (band : ∀ j < K, e j ≤ j * S / K + b) :
    3 * (∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ e j) ≤ K * 2 ^ (S + b) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range K, 2 ^ (S + b) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : e j * K ≤ j * S + b * K := by
        have h := Nat.mul_le_mul_right K (band j hj')
        rw [Nat.add_mul] at h
        exact h.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
      have hex : K - 1 - j + 1 = K-j := by omega
      rw [← Nat.mul_assoc, ← pow_succ', hex]
      apply (Nat.pow_le_pow_iff_left hK.ne').mp
      have hp : (3^(K-j))^K = (3^K)^(K-j) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hjK : K - j + j = K := by omega
      have exponents : S*(K-j)+(j*S+b*K) = (S+b)*K := by
        calc
          _ = S*(K-j+j)+b*K := by ring
          _ = _ := by rw [hjK]; ring
      rw [Nat.mul_pow, hp, ← pow_mul 2 (e j) K]
      calc
        _ ≤ (2^S)^(K-j) * 2^(j*S+b*K) := Nat.mul_le_mul
          (Nat.pow_le_pow_left contract _) (Nat.pow_le_pow_right (by decide) he)
        _ = (2^(S+b))^K := by rw [← pow_mul, ← pow_add, exponents, pow_mul]
    _ = _ := by simp

/-- A capped positive integer fixed point must satisfy its prefix congruence.
If the least dyadic lift is already too high, the whole suffix family fails. -/
theorem no_integer_below_prefix_lift (w : List Bool) (cap r : ℕ)
    (small : r < 2 ^ w.length) (above : cap < r)
    (lift : 2 ^ w.length ∣ ghostMul w * r + ghostSum w) :
    ¬ ∃ x y : ℕ, x ≤ cap ∧ 2 ^ w.length * y = ghostMul w * x + ghostSum w := by
  rintro ⟨x, y, hx, hy⟩
  have hd : 2 ^ w.length ∣ ghostMul w * x + ghostSum w := ⟨y, hy.symm⟩
  have eqn := hd.modEq_zero_nat.trans lift.modEq_zero_nat.symm
  have hmul := Nat.ModEq.add_right_cancel' (ghostSum w) eqn
  have cop : (2 ^ w.length).Coprime (ghostMul w) := by
    rw [ghostMul_eq]
    exact Nat.Coprime.pow _ _ (by decide)
  have hres := Nat.ModEq.cancel_left_of_coprime cop hmul
  change x % 2 ^ w.length = r % 2 ^ w.length at hres
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt small] at hres
  omega

/-- Chronological first 121 letters of the astronomical CRT target. -/
def largeTargetPrefix : List Bool :=
  (List.range 121).map fun j =>
    let S := 18340740190704
    let K := 11571718688839
    decide ((j*K + S-1)/S < ((j+1)*K + S-1)/S)

/-- At this prefix even the smallest integer lift exceeds the gap-derived cap. -/
theorem large_target_prefix_obstruction :
    ¬ ∃ x y : ℕ, x ≤ 598175459583703669648434071 ∧
      2 ^ largeTargetPrefix.length * y = ghostMul largeTargetPrefix * x + ghostSum largeTargetPrefix :=
  no_integer_below_prefix_lift largeTargetPrefix _ 1258613761933057455076475595107752955
    (by decide +kernel) (by decide) (by decide +kernel)

end Collatz.Wave5E

#print axioms Collatz.Wave5E.compressed_word_data
#print axioms Collatz.Wave5E.compressed_circuit_replay
#print axioms Collatz.Wave5E.not_conjecture_of_compressed_circuit
#print axioms Collatz.Wave5E.control_minima
#print axioms Collatz.Wave5E.Interlace.phase_trace
#print axioms Collatz.Wave5E.Interlace.all_states_above_one
#print axioms Collatz.Wave5E.Interlace.million_step_witness
#print axioms Collatz.Wave5E.common_rise_gcd_dvd_both
#print axioms Collatz.Wave5E.common_rise_exact_factor
#print axioms Collatz.Wave5E.common_rise_residual
#print axioms Collatz.Wave5E.common_rise_circuit_count_bound
#print axioms Collatz.Wave5E.twisted_repetition_identity
#print axioms Collatz.Wave5E.repetition_denominator
#print axioms Collatz.Wave5E.full_twist_criterion
#print axioms Collatz.Wave5E.homogeneousPhi_dvd_repetition
#print axioms Collatz.Wave5E.repetitionFactor_eq_cyclotomic_product
#print axioms Collatz.Wave5E.two_block_cancellation_iff
#print axioms Collatz.Wave5E.two_block_small_twist
#print axioms Collatz.Wave5E.narrow_alphabet_repetition_iff
#print axioms Collatz.Wave5E.normalized_alphabet_repetition_iff
#print axioms Collatz.Wave5E.repetitionFactor_coprime_base
#print axioms Collatz.Wave5E.equal_offset_iff_word
#print axioms Collatz.Wave5E.alphabet_width_boundary
#print axioms Collatz.Wave5E.valley_alphabet_boundary
#print axioms Collatz.Wave5E.cyclotomic_twist_criterion
#print axioms Collatz.Wave5E.compressed_block_total
#print axioms Collatz.Wave5E.phase_return_iff_word
#print axioms Collatz.Wave5E.primitive_cycle_iff_word
#print axioms Collatz.Wave5E.Interlace.million_step_cancellation
#print axioms Collatz.Wave5E.displaced_numerator_cap
#print axioms Collatz.Wave5E.no_integer_below_prefix_lift
#print axioms Collatz.Wave5E.large_target_prefix_obstruction
