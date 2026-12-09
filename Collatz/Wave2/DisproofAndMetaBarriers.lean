import Collatz.Wave1.AdelicSpectral
import Collatz.Wave1.AdversarialBarriers
import Collatz.Wave1.ReverseTree

namespace Collatz.Wave2.DisproofAndMetaBarriers

open Collatz.Wave1.AdversarialBarriers

/-! ## A primitive family of rational cycles approaching 2 -/

/-- The two-step blocks in chronological order. -/
def alternatingPairs (first : Bool) : Nat → List Bool
  | 0 => []
  | t + 1 => first :: (!first) :: alternatingPairs first t

/-- The near-two phase is the cyclic rotation starting at the first of two even steps.
Its successor is the phase with word `0(10)^t`. -/
def nearTwoWord (t : Nat) : List Bool := false :: alternatingPairs false t

def nearTwoDen (t : Nat) : Nat := 2 * 4 ^ t - 3 ^ t
def nearTwoNum (t : Nat) : Nat := 4 * (4 ^ t - 3 ^ t)

private theorem pairs_counts (b : Bool) (t : Nat) :
    (alternatingPairs b t).length = 2*t ∧ (alternatingPairs b t).count true = t := by
  induction t with
  | zero => simp [alternatingPairs]
  | succ t ih =>
    cases b <;> simp [alternatingPairs, ih] <;> omega

private theorem pairs_sum (b : Bool) (t : Nat) :
    ghostSum (alternatingPairs b t) = (if b then 1 else 2) * (4^t - 3^t) := by
  induction t with
  | zero => simp [alternatingPairs, ghostSum]
  | succ t ih =>
    have hle := Nat.pow_le_pow_left (by decide : 3 ≤ 4) t
    have hm := ghostMul_eq (alternatingPairs b t)
    rw [(pairs_counts b t).2] at hm
    cases b <;> simp only [alternatingPairs, Bool.not_false, Bool.not_true, ghostSum,
      ghostMul, hm, ih, Nat.pow_succ] <;> simp_all <;> omega

private theorem word_cycle (t : Nat) (b : Bool) :
    let w := false :: alternatingPairs b t
    let p := 2 * ((if b then 1 else 2) * (4 ^ t - 3 ^ t))
    nearTwoDen t % 2 = 1 ∧ ghostTrace (nearTwoDen t) w p p := by
  let w := false :: alternatingPairs b t
  have hl : w.length = 2*t+1 := by simp [w, (pairs_counts b t).1]
  have hc : w.count true = t := by simp [w, (pairs_counts b t).2]
  have hpow : 2 ^ w.length = 2 * 4 ^ t := by
    rw [hl, Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  have hle := Nat.pow_le_pow_left (by decide : 3 ≤ 4) t
  have hpos := Nat.pow_pos (n := t) (by decide : 0 < 4)
  have h := ghostCycle_of_word w (by rw [hc, hpow]; omega)
  dsimp only at h
  rw [hc, hpow] at h
  simpa only [w, ghostSum, pairs_sum, nearTwoDen] using h

/-- The displayed phase has coprime numerator and denominator and lies strictly
below two. Both orientations of the prescribed cycle have their actual traces. -/
theorem nearTwoGhost (t : Nat) (ht : 0 < t) :
    let q := nearTwoDen t
    let p := nearTwoNum t
    0 < p ∧ 1 < q ∧ Nat.gcd p q = 1 ∧ q % 2 = 1 ∧
      p + 2 * 3^t = 2*q ∧
      ghostTrace q (nearTwoWord t) p p ∧
      ghostTrace q (false :: alternatingPairs true t) (p/2) (p/2) := by
  have hlt := Nat.pow_lt_pow_left (by decide : 3 < 4) (show t ≠ 0 by omega)
  have hpos := Nat.pow_pos (n := t) (by decide : 0 < 3)
  have h := word_cycle t false
  have h' := word_cycle t true
  dsimp only at h h' ⊢
  have ho : Nat.gcd 2 (nearTwoDen t) = 1 := by
    rw [Nat.gcd_rec, h.1]
    decide
  have ho4 : Nat.gcd 4 (nearTwoDen t) = 1 :=
    Nat.gcd_pow_left_of_gcd_eq_one (k := 2) ho
  have hq : nearTwoDen t = 4^t + (4^t - 3^t) := by unfold nearTwoDen; omega
  have hcop : Nat.gcd (nearTwoNum t) (nearTwoDen t) = 1 := by
    rw [nearTwoNum, Nat.gcd_mul_right_left_of_gcd_eq_one ho4, hq,
      Nat.gcd_add_self_right, Nat.gcd_self_sub_left (Nat.le_of_lt hlt)]
    exact Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 3 4 = 1)
  have hp : nearTwoNum t = 2 * (2 * (4^t-3^t)) := by unfold nearTwoNum; omega
  refine ⟨by rw [hp]; omega, by rw [hq]; omega, hcop, h.1, ?_, ?_, ?_⟩
  · rw [hq, hp]; omega
  · simpa only [nearTwoWord, hp, Bool.false_eq_true, ↓reduceIte] using h.2
  · simpa [hp] using h'.2

private theorem bernoulli_bound (t : Nat) : (t+3) * 3^t ≤ 3 * 4^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h := Nat.mul_le_mul_right 4 ih
    rw [Nat.pow_succ 3 t, Nat.pow_succ 4 t]
    grind

/-- Quantified real convergence from below, expressed entirely with natural arithmetic. -/
theorem nearTwoGhost_limit (H t : Nat) (ht : 3*H+1 ≤ t) :
    nearTwoNum t < 2 * nearTwoDen t ∧
    H * (2 * nearTwoDen t - nearTwoNum t) < nearTwoDen t := by
  have h := nearTwoGhost t (by omega)
  dsimp only at h
  have hid := h.2.2.2.2.1
  have hpos := Nat.pow_pos (n := t) (by decide : 0 < 3)
  have hber := bernoulli_bound t
  have hlt : (3*H+3) * 3^t < (t+3) * 3^t :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have hden : nearTwoDen t + 3^t = 2*4^t := by
    have := Nat.pow_le_pow_left (by decide : 3 ≤ 4) t
    unfold nearTwoDen; omega
  have herr : 2 * nearTwoDen t - nearTwoNum t = 2 * 3^t := by omega
  rw [herr]
  constructor
  · omega
  · grind

private theorem iterate_front (f : Nat → Nat) (i x : Nat) :
    controlIter f (i+1) x = controlIter f i (f x) := by
  induction i with
  | zero => rfl
  | succ i h => exact congrArg f h

private theorem trace_end {q x y : Nat} {w : List Bool} (h : ghostTrace q w x y) :
    controlIter (ghostStep q) w.length x = y := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih => exact (iterate_front _ _ _).trans (ih h.2)

private theorem trace_pair_parity {q x y t : Nat}
    (h : ghostTrace q (alternatingPairs false t) x y) (i : Nat) (hi : i < 2*t) :
    controlIter (ghostStep q) i x % 2 = i % 2 := by
  induction t generalizing x i with
  | zero => omega
  | succ t ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      cases i with
      | zero => exact h.2.1
      | succ i =>
        rw [iterate_front, iterate_front, ih h.2.2 i (by omega)]
        omega

/-- The least period is exactly `2*t+1`. Time zero is the only beginning of
two successive even steps in a period; all the `t` odd steps are isolated. -/
theorem nearTwoGhost_leastPeriod (t : Nat) (ht : 0 < t) :
    let q := nearTwoDen t
    let p := nearTwoNum t
    (nearTwoWord t).count true = t ∧
      controlIter (ghostStep q) (2*t+1) p = p ∧
      (∀ i, i < 2*t → controlIter (ghostStep q) (i+1) p % 2 = i % 2) ∧
      ∀ j, 0 < j → j < 2*t+1 → controlIter (ghostStep q) j p ≠ p := by
  dsimp only
  have h := (nearTwoGhost t ht).2.2.2.2.2.1
  have hl : (nearTwoWord t).length = 2*t+1 := by simp [nearTwoWord, (pairs_counts false t).1]
  have hp : ∀ i, i < 2*t →
      controlIter (ghostStep (nearTwoDen t)) (i+1) (nearTwoNum t) % 2 = i % 2 := by
    intro i hi
    rw [iterate_front]
    exact trace_pair_parity h.2 i hi
  refine ⟨by simp [nearTwoWord, (pairs_counts false t).2], hl ▸ trace_end h, hp, ?_⟩
  rintro (_ | i) hpos hj hret
  · omega
  have h₀ : nearTwoNum t % 2 = 0 := h.1
  have h₁ : ghostStep (nearTwoDen t) (nearTwoNum t) % 2 = 0 := hp 0 (by omega)
  have hb := hp i (by omega)
  rw [hret, h₀] at hb
  have hb' := hp (i+1) (by omega)
  rw [controlIter, hret, h₁] at hb'
  omega

#print axioms nearTwoGhost
#print axioms nearTwoGhost_limit
#print axioms nearTwoGhost_leastPeriod

/-- A phase halfway through the same cycle with `2*j` odd steps. -/
def middleWord (j : Nat) : List Bool :=
  alternatingPairs true j ++ false :: alternatingPairs true j

private theorem trace_append {q x y z : Nat} {u v : List Bool}
    (hu : ghostTrace q u x y) (hv : ghostTrace q v y z) : ghostTrace q (u ++ v) x z := by
  induction u generalizing x with
  | nil => exact hu ▸ hv
  | cons b u ih => exact ⟨hu.1, ih hu.2⟩

private theorem pairs_trace (j q x y : Nat) (hq : q % 2 = 1)
    (heq : 4^j * y = 3^j*x + (4^j-3^j)*q) :
    ghostTrace q (alternatingPairs true j) x y := by
  apply ghostTrace_of_equation _ _ _ _ hq
  rw [(pairs_counts true j).1, ghostMul_eq, (pairs_counts true j).2, pairs_sum, Nat.pow_mul]
  simpa using heq

/-- A positive noninteger periodic rational agrees with 1 simultaneously modulo
`12^j` and to real precision `1/H`. The two equal blocks straddle one extra even step. -/
theorem simultaneousGhostNearOne (H j : Nat) (hj : 3*H+1 ≤ j) :
    let q := nearTwoDen (2*j)
    let p := q - 12^j
    0 < p ∧ p < q ∧ Nat.gcd p q = 1 ∧ Nat.gcd (12^j) q = 1 ∧
      p + 12^j = q ∧ H*(q-p) < q ∧
      (middleWord j).count true = 2*j ∧
      ghostTrace q (middleWord j) p p := by
  let f := 4^j
  let g := 3^j
  let q := nearTwoDen (2*j)
  let p := q - 12^j
  have hlt : g < f := Nat.pow_lt_pow_left (by decide) (by omega)
  have hg : 0 < g := Nat.pow_pos (by decide)
  have hj2 : j+j = 2*j := by omega
  have hfg : 12^j = f*g := Nat.mul_pow 4 3 j
  have hg2 : 3^(2*j) = g*g := by rw [← hj2, Nat.pow_add]
  have hf2 : 4^(2*j) = f*f := by rw [← hj2, Nat.pow_add]
  have hsq : g*g < f*f := Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega)
  have hprod : f*g < f*f := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hq : q + g*g = 2*(f*f) := by
    dsimp only [q, nearTwoDen]
    rw [hg2, hf2]; omega
  have hp : p + f*g = q := by dsimp only [p]; rw [hfg]; omega
  have hdiff : q-p = f*g := by omega
  have hg0 : 3^(2*j) % 3 = 0 := by
    obtain ⟨e, he⟩ : ∃ e, 2*j = e+1 := ⟨2*j-1, by omega⟩
    simp [he, Nat.pow_succ]
  have hf1 : 4^(2*j) % 3 = 1 := by
    rw [Nat.pow_mod]; simp
  have ho := (word_cycle (2*j) false).1
  have hc2 : Nat.gcd 2 q = 1 := by rw [Nat.gcd_rec, ho]; decide
  have hc3 : Nat.gcd 3 q = 1 := by
    have qmod := congrArg (· % 3) hq
    rw [← hg2, ← hf2, Nat.add_mod, hg0, Nat.mul_mod, hf1] at qmod
    have : q%3 = 2 := by omega
    rw [Nat.gcd_rec, this]; decide
  have hc4 : Nat.gcd 4 q = 1 := Nat.gcd_pow_left_of_gcd_eq_one (k := 2) hc2
  have hden : Nat.gcd (12^j) q = 1 := by
    exact Nat.gcd_pow_left_of_gcd_eq_one (Nat.Coprime.mul_left hc4 hc3)
  have hcop : Nat.gcd p q = 1 := by
    change Nat.gcd (q - 12^j) q = 1
    rw [Nat.gcd_self_sub_left (by rw [hfg]; omega)]
    exact hden
  have hb := bernoulli_bound j
  change (j+3)*g ≤ 3*f at hb
  have : (3*H+3)*g < (j+3)*g := Nat.mul_lt_mul_of_pos_right (by omega) hg
  have hsmall : H*g < f := by grind
  have hbound := Nat.mul_lt_mul_of_pos_right hsmall (show 0 < f by omega)
  have hgprod : 0 < f*g := Nat.mul_pos (by omega) hg
  change 0 < p ∧ p < q ∧ Nat.gcd p q = 1 ∧ Nat.gcd (12^j) q = 1 ∧
    p+12^j = q ∧ H*(q-p)<q ∧ (middleWord j).count true = 2*j ∧ ghostTrace q (middleWord j) p p
  refine ⟨by omega, by omega, hcop, hden, by rwa [hfg], ?_, ?_, ?_⟩
  · rw [hdiff]; grind
  · simp [middleWord, (pairs_counts true j).2]; omega
  · let z := f*f - g*g
    have hz : z + g*g = f*f := by dsimp only [z]; omega
    have hsub : f-g+g = f := Nat.sub_add_cancel (by omega)
    apply trace_append (y := 2*z)
    · apply pairs_trace _ _ _ _ ho
      change f*(2*z) = g*p + (f-g)*q
      grind
    · have hstep : ghostStep q (2*z) = z := by simp [ghostStep]
      refine ⟨by simp, ?_⟩
      rw [hstep]
      apply pairs_trace j q z p ho
      change f*p = g*z + (f-g)*q
      grind

#print axioms simultaneousGhostNearOne

private theorem bounded_collision (B : Nat) (f : Nat → Nat) (h : ∀ n, f n ≤ B) :
    ∃ i j, i < j ∧ f i = f j := by
  induction B generalizing f with
  | zero => exact ⟨0, 1, by decide, by have := h 0; have := h 1; omega⟩
  | succ B ih =>
    classical
    by_cases twice : ∃ i j, i < j ∧ f i = f j
    · exact twice
    by_cases attains : ∃ n, f n = B+1
    · obtain ⟨n, hn⟩ := attains
      have hb (i : Nat) : f (n+1+i) ≤ B := by
        have hn' : f n ≠ f (n+1+i) := fun e => twice ⟨n, n+1+i, by omega, e⟩
        have := h (n+1+i); omega
      obtain ⟨i, j, hij, he⟩ := ih (fun i => f (n+1+i)) hb
      exact ⟨n+1+i, n+1+j, by omega, he⟩
    · exact ih f fun n => by have := h n; have hn : f n ≠ B+1 := fun e => attains ⟨n,e⟩; omega

private theorem unit_period (x M : Nat) (hx : 0 < x) (hM : 1 < M) (hc : Nat.Coprime x M) :
    ∃ k, 0 < k ∧ x^k % M = 1 := by
  obtain ⟨i, j, hij, he⟩ := bounded_collision M (fun n => x^n % M)
    (fun n => Nat.le_of_lt (Nat.mod_lt _ (by omega)))
  let k := j-i
  have hj : j = i+k := by dsimp [k]; omega
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
  change M ∣ x^j-x^i at hd
  rw [hj, Nat.pow_add, ← Nat.mul_sub_one] at hd
  obtain ⟨v,hv⟩ := (hc.pow_left i).symm.dvd_of_dvd_mul_left hd
  have hpos := Nat.pow_pos (n := k) hx
  have heq : x^k = 1 + M*v := by omega
  exact ⟨k, by dsimp [k]; omega, by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]⟩

private theorem even_trace (a q z : Nat) : ghostTrace q (List.replicate a false) (2^a*z) z := by
  induction a with
  | zero => simp [ghostTrace]
  | succ a ih =>
    rw [List.replicate_succ, Nat.pow_succ, Nat.mul_right_comm]
    simpa [ghostTrace, ghostStep] using ih

private theorem power_one_multiple {x k M : Nat} (e : Nat) (h : x^k % M = 1) (hM : 1 < M) :
    x^(k*e) % M = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt hM]

/-- Simultaneous real and finite-prime agreement at the integer 1, for every
auxiliary modulus coprime to 6. Both parity blocks grow with the requested precision. -/
theorem ghostNearOne_allModuli (M H B : Nat) (hM : 1 < M) (h6 : Nat.Coprime 6 M) :
    ∃ a j p q : Nat, 0 < a ∧ B < j ∧ 0 < p ∧ p < q ∧
      Nat.Coprime (12^j*M) q ∧ 12^j*M ∣ q-p ∧ H*(q-p) < q ∧
      ghostTrace q (alternatingPairs true (j+1) ++ List.replicate a false ++
        alternatingPairs true j) p p := by
  have h2 : Nat.Coprime 2 M := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6
  have h3 : Nat.Coprime 3 M := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) h6
  obtain ⟨a, ha, hcM⟩ := unit_period 2 M (by decide) hM h2
  obtain ⟨b, hb, hgM⟩ := unit_period 3 M (by decide) hM h3
  let L := 3*H+B+1
  let j := a*b*L
  have hj : L ≤ j := by
    rw [show j = L*(a*b) by dsimp [j]; ac_rfl]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hb)
  have hjH : 3*H+1 ≤ j := by dsimp only [L] at hj; omega
  have hjB : B < j := by dsimp only [L] at hj; omega
  let c := 2^a
  let f := 4^j
  let g := 3^j
  have hc : 1 < c := Nat.one_lt_pow (by omega) (by decide)
  have hg : 0 < g := Nat.pow_pos (by decide)
  have hlt : g < f := Nat.pow_lt_pow_left (by decide) (by omega)
  have hfM : f % M = 1 := by
    change (2^2)^j % M = 1
    rw [← Nat.pow_mul, show 2*j = a*(2*b*L) by dsimp [j]; ac_rfl]
    exact power_one_multiple _ hcM hM
  have hgM' : g % M = 1 := by
    rw [show g = 3^(b*(a*L)) by dsimp [g,j]; congr 1; ac_rfl]
    exact power_one_multiple _ hgM hM
  let z := 4*(f*f) - 3*(g*g)
  let q := 4*c*(f*f) - 3*(g*g)
  let d := 4*(c-1)*f*g
  let p := q-d
  have hsq : g*g < f*f := Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega)
  have hprod : f*g < f*f := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hcf := Nat.le_mul_of_pos_right (f*f) (show 0 < c by omega)
  have hz : z + 3*(g*g) = 4*(f*f) := by dsimp only [z]; omega
  have hq : q + 3*(g*g) = 4*c*(f*f) := by dsimp only [q]; rw [Nat.mul_assoc]; grind
  have hc' : c-1+1 = c := by omega
  have hdpos : 0 < d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) hg
  have hdBound : 4*(c-1)*(f*f) < q := by
    have e := congrArg (fun x => 4*x*(f*f)) hc'
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at e
    omega
  have hdlt : d < q := by
    apply Nat.lt_of_le_of_lt _ hdBound
    dsimp only [d]
    rw [Nat.mul_assoc (4*(c-1)) f g]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hprod)
  have hp : p+d=q := Nat.sub_add_cancel (Nat.le_of_lt hdlt)
  have herr : q-p=d := by omega
  have hrem {x : Nat} (hx : x % M = 1) : M ∣ x-1 :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hx.trans (Nat.mod_eq_of_lt hM).symm))
  have hdM := hrem hcM
  have h12 : 12^j = f*g := Nat.mul_pow 4 3 j
  have hlocal : 12^j * M ∣ q-p := by
    obtain ⟨k, hk⟩ := hdM
    refine ⟨4*k, ?_⟩
    rw [herr, h12]
    change 4*(2^a-1)*f*g = _
    rw [hk]; ac_rfl
  have hgcdM : Nat.Coprime M q := by
    have hmul {x y : Nat} (hx : x%M=1) (hy : y%M=1) : (x*y)%M=1 := by
      rw [Nat.mul_mod, hx, hy]; simpa using Nat.mod_eq_of_lt hM
    have hmod {x : Nat} (k : Nat) (hx : x%M=1) : (k*x)%M=k%M := by
      rw [Nat.mul_mod, hx, Nat.mul_one, Nat.mod_mod]
    have hU := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hmod 4 (hmul hcM (hmul hfM hfM))))
    have hV := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hmod 3 (hmul hgM' hgM')))
    have he := Nat.dvd_sub hU hV
    have : 4*c*(f*f)-4-(3*(g*g)-3) = q-1 := by
      have := Nat.mul_pos hg hg
      omega
    rw [← Nat.mul_assoc, this] at he
    obtain ⟨v,hv⟩ := he
    have hrepr : q = 1+M*v := by omega
    simp [Nat.Coprime, hrepr]
  have hgOdd : g%2=1 := by dsimp only [g]; rw [Nat.pow_mod]; simp
  have ho : q%2=1 := by
    have e := congrArg (·%2) hq
    simp [Nat.add_mod, Nat.mul_mod, hgOdd] at e
    omega
  have hcop2 : Nat.Coprime 2 q := by rw [Nat.Coprime, Nat.gcd_rec, ho]; decide
  have hcop3 : Nat.Coprime 3 q := by
    have hbase : Nat.Coprime 3 2 := by decide
    have hfour : Nat.Coprime 3 4 := hbase.pow_right 2
    have hf := hfour.pow_right j
    have hc2 := hbase.pow_right a
    have hwhole : Nat.Coprime 3 (4*c*(f*f)) :=
      (hfour.mul_right hc2).mul_right (hf.mul_right hf)
    rw [← hq, Nat.Coprime, Nat.gcd_add_mul_left_right] at hwhole
    exact hwhole
  have hc12 : Nat.Coprime (12^j*M) q := by
    apply Nat.Coprime.mul_left _ hgcdM
    exact (Nat.Coprime.mul_left (hcop2.pow_left 2) hcop3).pow_left j
  have hbnd : H*g < f := by
    have h := bernoulli_bound j
    change (j+3)*g ≤ 3*f at h
    have := Nat.mul_lt_mul_of_pos_right (show 3*H+3 < j+3 by omega) hg
    grind
  refine ⟨a,j,p,q,ha,hjB,by omega,by omega,hc12,hlocal,?_,?_⟩
  · rw [herr]
    have := Nat.mul_le_mul_left (4*(c-1)*f) (Nat.le_of_lt hbnd)
    dsimp only [d]; grind
  · rw [List.append_assoc]
    apply trace_append (y := c*z)
    · apply pairs_trace _ _ _ _ ho
      rw [Nat.pow_succ, Nat.pow_succ]
      change f*4*(c*z) = g*3*p + (f*4-g*3)*q
      have hsub : f*4-g*3+g*3=f*4 := by omega
      dsimp only [d] at hp
      grind
    · apply trace_append (even_trace a q z)
      apply pairs_trace _ _ _ _ ho
      change f*p = g*z + (f-g)*q
      have hsub : f-g+g=f := by omega
      dsimp only [d] at hp
      grind

#print axioms ghostNearOne_allModuli

end Collatz.Wave2.DisproofAndMetaBarriers

namespace Collatz.Wave2.DisproofAndMetaBarriers

open Collatz.Wave1
open ReverseTree (short shortIter)
open AdversarialBarriers (ghostTrace)

/-- The actual shortcut orbit at natural denominator one follows this chronological word. -/
abbrev Reads (w : List Bool) (n : Nat) := ghostTrace 1 w n (shortIter w.length n)

/-- Each listed stage includes its terminating even input, including the last stage. -/
def stageWord : List Nat → List Bool
  | [] => []
  | k :: ks => List.replicate k true ++ false :: stageWord ks

private theorem trajectory_agrees (m n : Nat) : AdelicSpectral.trajectory m n = shortIter m n := by
  have snoc (j x : Nat) : shortIter (j+1) x = short (shortIter j x) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => exact ih (short x)
  induction m with
  | zero => rfl
  | succ m ih => rw [snoc, ← ih]; rfl

private theorem reads_of_bits (w : List Bool) (n : Nat)
    (h : ∀ i : Fin w.length, AdelicSpectral.bit i n = w[i]) : Reads w n := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    constructor
    · have he := h ⟨0, by simp⟩
      change decide (n % 2 = 1) = b at he
      cases b <;> simp_all <;> omega
    · apply ih (short n)
      intro i
      have he := h ⟨i.val + 1, by simp⟩
      change AdelicSpectral.bit (i.val+1) n = (b::w)[i.val+1] at he
      change AdelicSpectral.bit i.val (short n) = w[i.val]
      simpa only [AdelicSpectral.bit, trajectory_agrees, shortIter, List.getElem_cons_succ] using he

private theorem bit_on_lift (i m n k : Nat) (hi : i < m) :
    AdelicSpectral.bit i (n + 2^m*k) = AdelicSpectral.bit i n := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ m from hi)
  rw [he, Nat.pow_add, Nat.pow_succ]
  have heq : 2^i * 2 * 2^e * k = 2^i * (2 * (2^e*k)) := by ac_rfl
  rw [heq]
  unfold AdelicSpectral.bit
  rw [AdelicSpectral.modular_periodicity, Nat.mul_left_comm (3^_) 2]
  simp

/-- Arbitrarily large starts in any specified class modulo an odd modulus realize any word. -/
theorem word_in_odd_progression (w : List Bool) (M c B : Nat) (hM : Nat.Coprime 2 M) :
    ∃ n, B < n ∧ n % M = c % M ∧ Reads w n := by
  obtain ⟨r, hr⟩ := (AdelicSpectral.ParityBijection w.length).2 (fun i => w[i])
  have ho : M % 2 = 1 := by
    change Nat.gcd 2 M = 1 at hM
    rw [Nat.gcd_rec] at hM
    rcases Nat.mod_two_eq_zero_or_one M with he|he
    · simp [he] at hM
    · exact he
  have hpos : 0 < M := by omega
  let k := c + (M-1)*r.val + M*(B+1)
  let n := r.val + (M+1)^w.length * k
  have h1 : 1 ≤ (M+1)^w.length := Nat.pow_pos (by omega)
  have hk : B < k := by
    have := Nat.le_mul_of_pos_left (B+1) hpos
    dsimp [k]; omega
  refine ⟨n, by dsimp [n]; have := Nat.le_mul_of_pos_left k h1; omega, ?_, ?_⟩
  · have aux : (M+1)^w.length % M = 1 % M := by
      rw [Nat.pow_mod, Nat.add_mod_left, ← Nat.pow_mod, Nat.one_pow]
    have hx : r.val + k = c + M * (r.val + (B+1)) := by
      have hm : M = (M-1)+1 := by omega
      have hmul : M * r.val = (M-1)*r.val + r.val := by
        calc M*r.val = ((M-1)+1)*r.val := congrArg (· * r.val) hm
             _ = _ := by simp [Nat.add_mul]
      dsimp [k]; rw [Nat.mul_add M r.val, hmul]; omega
    change (r.val + (M+1)^w.length * k) % M = _
    calc
      _ = (r.val + 1 * k) % M := by
        rw [Nat.add_mod, Nat.mul_mod, aux, ← Nat.mul_mod, ← Nat.add_mod]
      _ = _ := by rw [Nat.one_mul, hx, Nat.add_mul_mod_self_left]
  · apply reads_of_bits
    intro i
    have hd : 2 ^ w.length ∣ (M+1)^w.length :=
      by
        obtain ⟨e, he⟩ : 2 ∣ M+1 := by omega
        exact ⟨e^w.length, by rw [he, Nat.mul_pow]⟩
    obtain ⟨d, hd⟩ := hd
    dsimp [n]; rw [hd, Nat.mul_assoc, bit_on_lift _ _ _ _ i.isLt]
    exact congrFun hr i

/-- Prescribed exact successive odd-run lengths with an arbitrarily large multiple of M
as starting value. An empty list and zero-length runs have their literal word meanings. -/
theorem arbitrary_stage_climb (ks : List Nat) (M B : Nat) (hM : Nat.Coprime 2 M) :
    ∃ n, B < n ∧ M ∣ n ∧ Reads (stageWord ks) n := by
  obtain ⟨n, hn, hm, hw⟩ := word_in_odd_progression (stageWord ks) M 0 B hM
  exact ⟨n, hn, Nat.dvd_of_mod_eq_zero (by simpa using hm), hw⟩

#print axioms word_in_odd_progression
#print axioms arbitrary_stage_climb

end Collatz.Wave2.DisproofAndMetaBarriers

namespace Collatz.Wave2.DisproofAndMetaBarriers

open Collatz.Wave1
open ReverseTree (short shortIter)

private theorem shortcut_append (a b n : Nat) :
    shortIter (a+b) n = shortIter b (shortIter a n) := by
  induction a generalizing n with
  | zero => simp [shortIter]
  | succ a ih => simpa only [Nat.succ_add, shortIter] using ih (short n)

private theorem reads_append (u v : List Bool) (n : Nat) :
    Reads (u ++ v) n ↔ Reads u n ∧ Reads v (shortIter u.length n) := by
  induction u generalizing n with
  | nil => simp [Reads, AdversarialBarriers.ghostTrace, shortIter]
  | cons b u ih =>
    change (_ ∧ Reads (u ++ v) (short n)) ↔ (_ ∧ Reads u (short n)) ∧ _
    rw [ih]; exact and_assoc.symm

private theorem odd_eq {n : Nat} (h : n % 2 = 1) : 2 * short n = 3*n+1 := by
  simp [short, h]; omega

private theorem stage_growth (k n : Nat) (h : Reads (List.replicate (k+2) true ++ [false]) n) :
    (∀ i, i ≤ k+3 → n ≤ shortIter i n) ∧ 9*n ≤ 8*shortIter (k+3) n := by
  induction k generalizing n with
  | zero =>
    have h0 := odd_eq h.1
    have h1 : 2 * short (short n) = 3*short n+1 := odd_eq h.2.1
    have he : short (short n) % 2 = 0 := h.2.2.1
    have h2 : 2 * short (short (short n)) = short (short n) := by
      rw [short, ite_eq_left he]; omega
    constructor
    · intro i hi
      match i with
      | 0 => exact Nat.le_refl _
      | 1 => change n ≤ short n; omega
      | 2 => change n ≤ short (short n); omega
      | 3 => change n ≤ short (short (short n)); omega
      | j+4 => omega
    · change 9*n ≤ 8*short (short (short n)); omega
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, List.replicate_succ, List.cons_append] at h
    have ho := odd_eq h.1
    have hle : n ≤ short n := by omega
    obtain ⟨hp, hg⟩ := ih (short n) h.2
    constructor
    · intro i hi
      cases i with
      | zero => exact Nat.le_refl _
      | succ i => exact Nat.le_trans hle (hp i (by omega))
    · exact Nat.le_trans (Nat.mul_le_mul_left 9 hle) hg

/-- Runs of length at least two stay above each stage's start, even through the reset.
After r complete stages the height has increased by a factor at least (9/8)^r. -/
theorem expanding_stages (extra : List Nat) (n : Nat)
    (h : Reads (stageWord (extra.map (·+2))) n) :
    (∀ t, t ≤ (stageWord (extra.map (·+2))).length → n ≤ shortIter t n) ∧
    9^extra.length * n ≤ 8^extra.length * shortIter (stageWord (extra.map (·+2))).length n := by
  induction extra generalizing n with
  | nil => simp [stageWord, shortIter]
  | cons k ks ih =>
    let u := List.replicate (k+2) true ++ [false]
    let v := stageWord (ks.map (·+2))
    have hu : u.length = k+3 := by simp [u]
    have hw : stageWord ((k::ks).map (·+2)) = u ++ v := by simp [stageWord, u, v]
    rw [hw] at h ⊢
    obtain ⟨ha,hb⟩ := (reads_append u v n).mp h
    obtain ⟨hp,hg⟩ := stage_growth k n ha
    rw [← hu] at hp hg
    obtain ⟨hq,hf⟩ := ih (shortIter u.length n) hb
    change _ ≤ 8^ks.length * shortIter v.length _ at hf
    rw [List.length_append, shortcut_append]
    constructor
    · intro t ht
      by_cases he : t ≤ u.length
      · exact hp t he
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge he)
        rw [shortcut_append]
        exact Nat.le_trans (hp _ (Nat.le_refl _)) (hq j (show j ≤ v.length by omega))
    · simp only [List.length_cons, Nat.pow_succ]
      calc
        9^ks.length * 9 * n = 9^ks.length * (9*n) := Nat.mul_assoc ..
        _ ≤ 9^ks.length * (8 * shortIter u.length n) := Nat.mul_le_mul_left _ hg
        _ = 8 * (9^ks.length * shortIter u.length n) := by ac_rfl
        _ ≤ 8 * (8^ks.length * shortIter v.length (shortIter u.length n)) := Nat.mul_le_mul_left _ hf
        _ = _ := by ac_rfl

private theorem odd_modulus {k n : Nat} (h : Reads (List.replicate k true) n) : 2^k ∣ n+1 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ] at h
    obtain ⟨q,hq⟩ := ih (n := short n) h.2
    have hx := odd_eq h.1
    apply (Nat.Coprime.pow_left (k+1) (show Nat.Coprime 2 3 by decide)).dvd_of_dvd_mul_left
    exact ⟨q, by rw [Nat.pow_succ, Nat.mul_right_comm (2^k), ← hq]; omega⟩

private theorem odd_dominates_shorter {k n : Nat} (h : Reads (List.replicate k true) n) :
    ∀ m s, m < n → s ≤ k → shortIter s m < shortIter k n := by
  induction k generalizing n with
  | zero => intro m s hm hs; cases s <;> simp_all [shortIter]
  | succ k ih =>
    rw [List.replicate_succ] at h
    have hx := odd_eq h.1
    intro m s hm hs
    cases s with
    | zero =>
      exact ih (n := short n) h.2 m 0 (by omega) (Nat.zero_le _)
    | succ s =>
      have hlt : short m < short n := by
        unfold short at ⊢; split <;> simp [show n%2 = 1 from h.1] <;> omega
      exact ih h.2 (short m) s hlt (by omega)

/-- Every member of the prescribed parity and ternary class excludes all smaller
seeds with reverse clock at most B through the entire prescribed forward word. -/
theorem multistage_join_bound (B n : Nat) (extra : List Nat) (h3 : 3^B ∣ n)
    (hw : Reads (List.replicate B true ++ stageWord (extra.map (·+2))) n) :
    ∀ m s t, s ≤ B → t ≤ (List.replicate B true ++ stageWord (extra.map (·+2))).length →
      shortIter s m = shortIter t n → n ≤ m := by
  let u := List.replicate B true
  let v := stageWord (extra.map (·+2))
  obtain ⟨ha,hb⟩ := (reads_append u v n).mp hw
  have hu : u.length = B := List.length_replicate
  rw [hu] at hb
  intro m s t hs ht he
  by_cases early : t ≤ B
  · exact ReverseTree.mixed_barrier n m s t
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 early) (odd_modulus ha))
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 hs) h3) he
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
    change B+j ≤ (u++v).length at ht
    rw [List.length_append, hu] at ht
    have hj := (expanding_stages extra _ hb).1 j (show j ≤ v.length by omega)
    rw [shortcut_append] at he
    exact Nat.le_of_not_lt (fun hm => by have := odd_dominates_shorter ha m s hm hs; omega)

/-- A finite reverse clock B cannot find a smaller join anywhere on these entire multi-stage
prefixes. Beyond the initial B odd steps, the forward clock can include arbitrarily many resets. -/
theorem multistage_no_bounded_join (B N : Nat) (extra : List Nat) :
    let w := List.replicate B true ++ stageWord (extra.map (·+2))
    ∃ n, N < n ∧ 3^w.length ∣ n ∧ Reads w n ∧
      ∀ m s t, s ≤ B → t ≤ w.length → shortIter s m = shortIter t n → n ≤ m := by
  let u := List.replicate B true
  let v := stageWord (extra.map (·+2))
  have hM := Nat.Coprime.pow_right (u++v).length (show Nat.Coprime 2 3 by decide)
  obtain ⟨n, hn, hr, hw⟩ := word_in_odd_progression (u ++ v) (3^(u++v).length) 0 N hM
  have h3full : 3^(u++v).length ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hr)
  have h3 : 3^B ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by simp [u])) h3full
  exact ⟨n, hn, h3full, hw, multistage_join_bound B n extra h3 hw⟩

#print axioms multistage_join_bound
#print axioms expanding_stages
#print axioms multistage_no_bounded_join

end Collatz.Wave2.DisproofAndMetaBarriers

namespace Collatz.Wave2.DisproofAndMetaBarriers

open Collatz.Wave1
open ReverseTree (shortIter)

/-- The phase at time t, observed through its next h shortcut parity bits. -/
def forwardWindow (h n t : Nat) (j : Fin h) : Bool := AdelicSpectral.bit j (shortIter t n)

private theorem uniform_height (n i P : Nat) (hi : i ≤ P) :
    2^P * (shortIter i n + 1) ≤ 3^P * (n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he := AdversarialBarriers.shiftedHeight_bound i n
  have agree (j x : Nat) : AdversarialBarriers.shortIter j x = shortIter j x := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => exact ih (ReverseTree.short x)
  rw [agree] at he
  rw [Nat.pow_add, Nat.pow_add]
  calc
    2^i * 2^k * (shortIter i n + 1) = 2^k * (2^i * (shortIter i n + 1)) := by ac_rfl
    _ ≤ 3^k * (3^i*(n+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) he
    _ = _ := by ac_rfl

/-- While all P+1 observed states fit below 2^h, their h-bit words separate them.
In particular every injective positive orbit has at least P+1 distinct h-factors here. -/
theorem distinct_windows_of_height (n h P : Nat) (height : 3^P * (n+1) ≤ 2^(P+h))
    (inj : Function.Injective (fun i : Fin (P+1) => shortIter i.val n)) :
    Function.Injective (fun i : Fin (P+1) => forwardWindow h n i.val) := by
  have small (i : Fin (P+1)) : shortIter i.val n < 2^h := by
    have bound := Nat.le_trans (uniform_height n i.val P (by have := i.isLt; omega)) height
    rw [Nat.pow_add] at bound
    exact (Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide))).mp bound
  intro i j eq
  let x : Fin (2^h) := ⟨shortIter i.val n, small i⟩
  let y : Fin (2^h) := ⟨shortIter j.val n, small j⟩
  have hxy := (AdelicSpectral.ParityBijection h).1 (a₁ := x) (a₂ := y) eq
  exact inj (congrArg Fin.val hxy)

/-- An injective natural orbit has h+2 distinct length-h factors already in its first
2h+1 bits for every h ≥ 5(n+1). This excludes Sturmian complexity h+1. -/
theorem sturmian_complexity_obstruction (n h : Nat) (hh : 5*(n+1) ≤ h)
    (inj : Function.Injective (fun i : Nat => shortIter i n)) :
    Function.Injective (fun i : Fin (h+2) => forwardWindow h n i.val) := by
  apply distinct_windows_of_height n h (h+1)
  · have coeff : 9*(n+1) ≤ 2*(h+3) := by omega
    have he := Nat.mul_le_mul_right (3^h) coeff
    have hb := Nat.mul_le_mul_left 2 (bernoulli_bound h)
    have result : 3*(3^(h+1)*(n+1)) ≤ 3*(2^(h+1+h)) := by
      calc
        _ = (9*(n+1))*3^h := by rw [Nat.pow_succ]; grind
        _ ≤ (2*(h+3))*3^h := he
        _ = 2*((h+3)*3^h) := by ac_rfl
        _ ≤ 2*(3*4^h) := hb
        _ = _ := by
          rw [Nat.pow_add (a := 2) (m := h+1), Nat.pow_succ,
            show (4:Nat)^h = 2^h*2^h by rw [← Nat.mul_pow]]
          ac_rfl
    exact (Nat.mul_le_mul_left_iff (by decide : 0 < 3)).mp result
  · intro i j e; exact Fin.ext (inj e)

#print axioms distinct_windows_of_height
#print axioms sturmian_complexity_obstruction

end Collatz.Wave2.DisproofAndMetaBarriers

namespace Collatz.Wave2.DisproofAndMetaBarriers

/-! ## A two-pattern obstruction to cube-free symbolic escape -/

private def cubeBuffer : Nat → List Bool
  | 0 => []
  | a+1 => cubeBuffer a ++ [true,true,false]

private def avoidsTwoCubes (w : List Bool) : Prop :=
  ¬ List.IsInfix [true,true,true] w ∧ ¬ List.IsInfix (cubeBuffer 3) w

private theorem avoids_suffix (u v : List Bool) (h : avoidsTwoCubes (u ++ v)) : avoidsTwoCubes v :=
  ⟨fun e => h.1 (List.infix_append_of_infix_right e),
   fun e => h.2 (List.infix_append_of_infix_right e)⟩

/-- Each complete 110 adds one to the score; either 10 or 0 pays for up to
two preceding copies. The unfinished tail can contribute two more ones. -/
private theorem twoCubeScore (w : List Bool) (a : Nat) (ha : a ≤ 2)
    (h : avoidsTwoCubes (cubeBuffer a ++ w)) :
    a + 8*w.count true ≤ 5*w.length + 8 := by
  match w with
  | [] | [true] | [true,true] => simp <;> omega
  | false :: v =>
    have hv := avoids_suffix (cubeBuffer a ++ [false]) v (by simpa [List.append_assoc] using h)
    have ih := twoCubeScore v 0 (by decide) hv
    simp at ih ⊢; omega
  | true :: false :: v =>
    have hv := avoids_suffix (cubeBuffer a ++ [true,false]) v (by simpa [List.append_assoc] using h)
    have ih := twoCubeScore v 0 (by decide) hv
    simp at ih ⊢; omega
  | true :: true :: true :: v =>
    exact False.elim (h.1 ⟨cubeBuffer a,v,by simp⟩)
  | true :: true :: false :: v =>
    have hv : avoidsTwoCubes (cubeBuffer (a+1) ++ v) := by
      simpa [cubeBuffer, List.append_assoc] using h
    have hne : a ≠ 2 := by
      intro he
      subst a
      exact hv.2 List.infix_append_left
    have ih := twoCubeScore v (a+1) (by omega) hv
    simp at ih ⊢; omega
termination_by structural w

/-- Absence of these two specific cubes already bounds the asymptotic upper
one-density by 5/8. The additive 8 accounts for both ends of a finite word. -/
theorem two_cube_density_bound (w : List Bool)
    (h₁ : ¬ List.IsInfix [true,true,true] w)
    (h₂ : ¬ List.IsInfix [true,true,false,true,true,false,true,true,false] w) :
    8*w.count true ≤ 5*w.length + 8 := by
  simpa using twoCubeScore w 0 (by decide) ⟨h₁,h₂⟩

#print axioms two_cube_density_bound

end Collatz.Wave2.DisproofAndMetaBarriers
