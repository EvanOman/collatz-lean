import Collatz.Wave3.TwoSidedCycles

/-! Exact estimates for maximal circuits of the positive shortcut map. -/

namespace Collatz.Wave4.CycleArcStability

open Collatz.Theory Collatz.Wave3.TwoSidedCycles
open Collatz.Wave1.AdversarialBarriers (shortStep shortIter shortIter_realized)

/-! ## The reciprocal sum over individual valleys -/

private theorem one_reciprocal {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    logGap (c.rise + c.fall) c.rise + Real.log y - Real.log x < 1 / (x : ℝ) := by
  have affine := h.affine
  obtain ⟨d,hk,_,he,_,ho⟩ := h
  have hx : 0 < x := by
    have hd : 0 < d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ c.rise from hk)
    have := Nat.mul_le_mul hp hd
    omega
  have xp : (0:ℝ) < x := by exact_mod_cast hx
  have yp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have natlt : 2^(c.rise+c.fall) * y < 3^c.rise*(x+1) := by
    rw [affine, Nat.mul_add_one]
    have := Nat.sub_lt (show 0 < (3:ℕ)^c.rise by positivity)
      (show 0 < (2:ℕ)^c.rise by positivity)
    omega
  have realLt : (2:ℝ)^(c.rise+c.fall) * y < 3^c.rise*((x:ℝ)+1) := by exact_mod_cast natlt
  have logLt := Real.log_lt_log (by positivity) realLt
  rw [Real.log_mul (by positivity) yp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at logLt
  have bound := Real.log_le_sub_one_of_pos (show 0 < ((x:ℝ)+1)/x by positivity)
  rw [Real.log_div (by positivity) xp.ne', add_div, div_self xp.ne'] at bound
  unfold logGap
  linarith

private theorem open_reciprocal_gap {x y : ℕ} {cs : List Circuit} (p : CircuitPath x cs y)
    (ne : cs ≠ []) :
    logGap (circuitSteps cs) (circuitOdds cs) + Real.log y - Real.log x <
      ((circuitValleys x cs).map (fun v : ℕ => (1 : ℝ) / v)).sum := by
  induction p with
  | nil => contradiction
  | @cons x y z c cs fit path ih =>
    have one := one_reciprocal fit
    by_cases hn : cs = []
    · subst cs
      cases path
      simpa [circuitSteps,circuitOdds,circuitValleys] using one
    · specialize ih hn
      simp only [circuitValleys,fit.next_eq,List.map_cons,List.sum_cons]
      unfold circuitSteps circuitOdds logGap at *
      simp only [List.map_cons,List.sum_cons,Nat.cast_add] at *
      linarith

/-- Hercher's window with one reciprocal per starting valley, including multiplicities. -/
theorem individual_reciprocal_gap {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) :
    logGap (circuitSteps cs) (circuitOdds cs) <
      ((circuitValleys x cs).map (fun v : ℕ => (1 : ℝ) / v)).sum := by
  simpa using open_reciprocal_gap p ne

/-- Uniform-floor specialization of the individual reciprocal window. -/
theorem reciprocal_gap_le_of_floor {x N : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hn : 0 < N) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    logGap (circuitSteps cs) (circuitOdds cs) < cs.length / (N:ℝ) := by
  apply (individual_reciprocal_gap p ne).trans_le
  clear p ne
  induction cs generalizing x with
  | nil => simp [circuitValleys]
  | cons c cs ih =>
    simp only [circuitValleys,List.forall_mem_cons] at floor
    have tail := ih floor.2
    have head := one_div_le_one_div_of_le (by exact_mod_cast hn : 0 < (N:ℝ))
      (by exact_mod_cast floor.1 : (N:ℝ) ≤ x)
    simpa [circuitValleys,add_div,add_comm] using add_le_add head tail

/-! ## Valuations of adjacent rises -/

/-- The odd factor of the starting valley plus one. -/
def cofactor (c : Circuit) (x : ℕ) : ℕ := (x+1) / 2^c.rise

private theorem factors {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    0 < cofactor c x ∧ cofactor c x % 2 = 1 ∧
    x+1 = 2^c.rise * cofactor c x ∧ 2^c.fall * y + 1 = 3^c.rise * cofactor c x := by
  obtain ⟨a,ha,hx,_⟩ := h.boundaries
  obtain ⟨d,_,_,hd,hy,_⟩ := h
  have e : a=d := Nat.eq_of_mul_eq_mul_left (by positivity) (hx.symm.trans hd)
  subst d
  have hc : cofactor c x = a := by
    simp [cofactor, hx, Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^c.rise)]
  exact hc ▸ ⟨by omega, ha, hx, hy⟩

/-- The dyadic and ternary factorizations of the same endpoint retain the full fall. -/
theorem endpoint_coupling {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    2^c.fall * (y+1) = 3^c.rise * cofactor c x + (2^c.fall-1) ∧
    2^c.fall * y + 1 ≡ 0 [MOD 3^c.rise] := by
  have hy := (factors h).2.2.2
  constructor
  · rw [Nat.mul_add_one, ← hy]
    have : 0 < (2:ℕ)^c.fall := by positivity
    omega
  · simp [hy, Nat.ModEq]

/-- The arriving ternary valuation also records every factor of three in d. -/
theorem incoming_three_valuation {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    padicVal 3 (2^c.fall*y+1) = c.rise + padicVal 3 (cofactor c x) := by
  rw [(factors h).2.2.2, padicVal_mul isPrime_three (by positivity) (factors h).1,
    padicVal_self_pow (by decide)]

/-- Exact successor valuation for every adjacent pair of maximal circuits. -/
theorem adjacent_valuation {c n : Circuit} {x y z : ℕ} (h : c.Fits x y) (h' : n.Fits y z) :
    padicVal 2 (3^c.rise * cofactor c x + (2^c.fall-1)) = c.fall + n.rise := by
  rw [← (endpoint_coupling h).1, (factors h').2.2.1, ← Nat.mul_assoc, ← pow_add]
  apply padicVal_eq_of_factor (by decide) (Nat.mul_pos (by positivity) (factors h').1) rfl
  have := (factors h').2.1
  omega

/-- At fall one there is no rounding ambiguity in either division or valuation. -/
theorem one_fall_coupling {c n : Circuit} {x y z : ℕ} (h : c.Fits x y) (h' : n.Fits y z)
    (hf : c.fall = 1) :
    y+1 = (3^c.rise * cofactor c x + 1)/2 ∧
    n.rise = padicVal 2 (3^c.rise * cofactor c x + 1) - 1 := by
  have a := (endpoint_coupling h).1
  have b := adjacent_valuation h h'
  rw [hf] at a b
  norm_num at a b
  omega

/-- Each threshold selects one residue of the cofactor, since the multiplier is odd. -/
theorem one_fall_threshold {c n : Circuit} {x y z : ℕ} (h : c.Fits x y) (h' : n.Fits y z)
    (hf : c.fall = 1) (r : ℕ) :
    r ≤ n.rise ↔ 2^(r+1) ∣ 3^c.rise * cofactor c x + 1 := by
  rw [padicVal_dvd_iff (by decide) (by omega : 0 < 3^c.rise * cofactor c x + 1)]
  have b := adjacent_valuation h h'
  simp [hf] at b
  omega

private theorem modEight (k : ℕ) : (3:ℕ)^k % 8 = if k%2=0 then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

/-- At the first nontrivial threshold only the parity of the rise is required. -/
theorem one_fall_threshold_two {c n : Circuit} {x y z : ℕ} (h : c.Fits x y) (h' : n.Fits y z)
    (hf : c.fall = 1) :
    2 ≤ n.rise ↔ cofactor c x % 8 = (if c.rise%2=0 then 7 else 5) := by
  rw [one_fall_threshold h h' hf, Nat.dvd_iff_mod_eq_zero]
  change (3^c.rise * cofactor c x + 1) % 8 = 0 ↔ _
  rw [Nat.add_mod, Nat.mul_mod, modEight]
  split <;> omega

private theorem three_lift_multiplier (n : ℕ) :
    ∃ u : ℕ, 3 ^ (2 ^ (n+1)) = 1 + 2 ^ (n+3) * u ∧ u % 2 = 1 := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨u, hu, ho⟩ := ih
    refine ⟨u + 2^(n+2) * u^2, ?_, ?_⟩
    · rw [show 2^(n+1+1) = 2^(n+1)*2 by ring, pow_mul, hu]
      ring
    · rw [show 2^(n+2) = 2 * 2^(n+1) by ring, mul_assoc]
      omega

private theorem five_lift (n : ℕ) :
    ∃ k a : ℕ, 0 < k ∧ 5*3^k+1 = 2^(n+3)*a := by
  induction n with
  | zero => exact ⟨1,2,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨k,a,hk,ha⟩ := ih
    by_cases he : a % 2 = 0
    · refine ⟨k, a/2, hk, ?_⟩
      rw [ha, pow_succ (2:ℕ) (n+3), mul_assoc, show 2 * (a / 2) = a by omega]
    · obtain ⟨u, hu, ho⟩ := three_lift_multiplier n
      let b := a + 5*3^k*u
      have hb : b % 2 = 0 := by
        dsimp [b]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 5, Nat.pow_mod]
        simp [ho, show a%2=1 by omega]
      refine ⟨k + 2^(n+1), b/2, by positivity, ?_⟩
      rw [pow_add, hu, pow_succ (2:ℕ) (n+3), mul_assoc, show 2*(b/2)=b by omega]
      calc
        _ = (5*3^k+1) + 2^(n+3)*(5*3^k*u) := by ring
        _ = _ := by rw [ha]; dsimp [b]; ring

/-- Fixed odd cofactor five and a single fall allow arbitrarily large
successor valuations on positive integer circuits. -/
theorem five_cofactor_unbounded_successor (n : ℕ) :
    ∃ k y : ℕ, (Circuit.mk k 1).Fits (2^k * 5 - 1) y ∧
      n+2 ≤ padicVal 2 (y+1) := by
  obtain ⟨k,a,hk,ha⟩ := five_lift n
  let y := 2^(n+2)*a-1
  have hpos : 0 < 2^(n+2)*a := by
    rw [pow_succ, mul_assoc] at ha
    by_contra! h
    have : a = 0 := by simpa using h
    simp [this] at ha
  have hy : y+1=2^(n+2)*a := by dsimp [y]; omega
  have hodd : y%2=1 := by
    rw [show 2^(n+2)=2*2^(n+1) by ring, mul_assoc] at hy
    omega
  refine ⟨k,y,⟨5,hk,Nat.zero_lt_succ _,?_,?_, hodd⟩,?_⟩
  · change 2^k*5-1+1=2^k*5
    have : 0 < 2^k*5 := by positivity
    omega
  · change 2^1*y+1=3^k*5
    rw [show 2^(n+3)=2*2^(n+2) by ring,mul_assoc, ←hy] at ha
    omega
  · exact (padicVal_dvd_iff (by decide : 2≤2) (by omega : 0<y+1)).mp ⟨a,hy⟩

private theorem three_period (r : ℕ) : 3^(2^(r+1)) ≡ 1 [MOD 2^(r+3)] := by
  obtain ⟨u,hu,_⟩ := three_lift_multiplier r
  simp [Nat.ModEq,hu]

/-- For threshold r+2, only k modulo 2^(r+1) and d modulo 2^(r+3) are needed. -/
theorem one_fall_residue_table {c n : Circuit} {x y z : ℕ} (h : c.Fits x y)
    (h' : n.Fits y z) (hf : c.fall=1) (r : ℕ) :
    r+2 ≤ n.rise ↔
      (3^(c.rise % 2^(r+1)) * (cofactor c x % 2^(r+3)) + 1) % 2^(r+3) = 0 := by
  rw [one_fall_threshold h h' hf, Nat.dvd_iff_mod_eq_zero]
  let m := 2^(r+1)
  let M := 2^(r+3)
  have hu : 3^m ≡ 1 [MOD M] := three_period r
  have hpow : 3^c.rise ≡ 3^(c.rise % m) [MOD M] := by
    calc
      3^c.rise = 3^(c.rise%m) * (3^m)^(c.rise/m) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 3^(c.rise%m)*1^(c.rise/m) [MOD M] :=
        (hu.pow _).mul_left _
      _ = _ := by simp
  exact (show (3^c.rise * cofactor c x + 1) % M =
      (3^(c.rise%m) * (cofactor c x%M) + 1) % M from
    (hpow.mul (Nat.mod_modEq _ _).symm).add_right 1) ▸ Iff.rfl

private theorem unit_circuit_prefix (r u : ℕ) :
    CircuitPath (1 + 2*4^r*u) (List.replicate r (Circuit.mk 1 1)) (1 + 2*3^r*u) := by
  induction r generalizing u with
  | zero => simpa using (CircuitPath.nil (1+2*u))
  | succ r ih =>
    rw [List.replicate_succ]
    have h : (Circuit.mk 1 1).Fits (1 + 2*4^(r+1)*u) (1 + 2*4^r*(3*u)) := by
      refine ⟨1+4*4^r*u, by decide, by decide, ?_, ?_, ?_⟩
      · change 1 + 2*4^(r+1)*u + 1 = 2^1*(1+4*4^r*u)
        ring
      · change 2^1*(1+2*4^r*(3*u))+1 = 3^1*(1+4*4^r*u)
        ring
      · rw [mul_assoc]
        omega
    have tail := ih (3*u)
    rw [show 1+2*3^(r+1)*u = 1+2*3^r*(3*u) by ring]
    exact .cons h tail

/-- An unbounded family of Mersenne starts followed by r unit rise/fall circuits,
with the intermediate and final heights explicit. -/
theorem mersenne_unit_arc (r n : ℕ) :
    let k := 2^(2*r+n+1)+1
    ∃ u : ℕ, 0 < u ∧
      (Circuit.mk k 1).Fits (2^k-1) (1+2*4^r*u) ∧
      CircuitPath (1+2*4^r*u) (List.replicate r (Circuit.mk 1 1)) (1+2*3^r*u) := by
  let k := 2^(2*r+n+1)+1
  obtain ⟨a, ha, hao⟩ := three_lift_multiplier (2*r+n)
  let u := 3*2^(n+1)*a
  have ha0 : 0<a := by omega
  have hu : 0<u := by dsimp [u]; positivity
  have h4 : (4:ℕ)^r = 2^(2*r) := by rw [pow_mul]; norm_num
  refine ⟨u, hu, ⟨1,?_,Nat.zero_lt_one,?_,?_,?_⟩,unit_circuit_prefix r u⟩
  · change 0<k
    exact Nat.zero_lt_succ _
  · change 2^k-1+1=2^k*1
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  · change 2^1*(1+2*4^r*u)+1=3^k*1
    rw [show (3:ℕ)^k=3^(2^(2*r+n+1))*3 by rfl, ha, h4]
    dsimp [u]
    rw [show (2:ℕ)^(2*r+n+3)=2^(2*r)*2^n*8 by rw [pow_add, pow_add]; ring]
    ring
  · rw [mul_assoc]
    omega

/-! ## Exact losses for two circuits and arbitrary arcs -/

/-- Log height lost from the Hercher upper exponent in a maximal circuit. -/
noncomputable def stepLoss (c : Circuit) (x y : ℕ) : ℝ :=
  (delta - 1) * Real.log (cofactor c x) +
    (Real.log ((2:ℝ)^c.fall * y + 1) - Real.log ((y:ℝ)+1))

private theorem delta_logTwo : delta * Real.log 2 = Real.log 3 :=
  div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'

theorem step_loss_identity {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    Real.log ((y:ℝ)+1) + stepLoss c x y = delta * Real.log ((x:ℝ)+1) := by
  obtain ⟨hd,_,hx,hy⟩ := factors h
  have hd' : (0:ℝ) < cofactor c x := by exact_mod_cast hd
  have hx' : (x:ℝ)+1 = 2^c.rise * (cofactor c x : ℝ) := by exact_mod_cast hx
  have hy' : (2:ℝ)^c.fall * y + 1 = 3^c.rise * (cofactor c x : ℝ) := by exact_mod_cast hy
  rw [stepLoss, hx', hy', Real.log_mul (show (3:ℝ)^c.rise ≠ 0 by positivity) hd'.ne',
    Real.log_mul (show (2:ℝ)^c.rise ≠ 0 by positivity) hd'.ne', Real.log_pow, Real.log_pow]
  linear_combination -(c.rise:ℝ) * delta_logTwo

/-- Cofactor and fall costs sandwich the exact loss to within one bit. -/
theorem step_loss_bounds {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    (delta-1) * Real.log (cofactor c x) + ((c.fall:ℝ)-1) * Real.log 2 ≤ stepLoss c x y ∧
    stepLoss c x y ≤ (delta-1) * Real.log (cofactor c x) + c.fall * Real.log 2 := by
  obtain ⟨_,_,hl,_,_,ho⟩ := h
  have hy : 1 ≤ (y:ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
  have hpow : 1 ≤ (2:ℝ)^c.fall := one_le_pow₀ (by norm_num)
  have hn : (0:ℝ) < 2^c.fall * y + 1 := by positivity
  have hlower := Real.log_le_log (by positivity : 0 < (2:ℝ)^c.fall * (y+1))
    (show (2:ℝ)^c.fall * (y+1) ≤ 2 * (2^c.fall * y + 1) by
      nlinarith [mul_nonneg (le_of_lt (by positivity : 0 < (2:ℝ)^c.fall)) (sub_nonneg.mpr hy)])
  have hupper := Real.log_le_log hn (show (2:ℝ)^c.fall * y + 1 ≤ 2^c.fall * (y+1) by linarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hn.ne'] at hlower
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hupper
  unfold stepLoss
  constructor <;> linarith

/-- The discounted sum of physical losses, with one term for each circuit. -/
noncomputable def arcLoss (x : ℕ) : List Circuit → ℝ
  | [] => 0
  | c :: cs => delta^cs.length * stepLoss c x (c.next x) + arcLoss (c.next x) cs

/-- Exact r-circuit stability, including the zero-length arc. -/
theorem arc_loss_identity {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    Real.log ((z:ℝ)+1) + arcLoss x cs = delta^cs.length * Real.log ((x:ℝ)+1) := by
  induction p with
  | nil => simp [arcLoss]
  | @cons x y z c cs fit _ ih =>
    simp only [arcLoss, fit.next_eq, List.length_cons, pow_succ]
    linear_combination ih + delta^cs.length * step_loss_identity fit

/-- A relative shortfall at the final height is equivalent to the total loss budget. -/
theorem arc_near_extremal_iff {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (ε : ℝ) :
    (delta^cs.length-ε) * Real.log ((x:ℝ)+1) ≤ Real.log ((z:ℝ)+1) ↔
      arcLoss x cs ≤ ε * Real.log ((x:ℝ)+1) := by
  have := arc_loss_identity p
  constructor <;> intro h <;> linarith

theorem two_circuit_near_extremal_iff {c n : Circuit} {x y z : ℕ}
    (h : c.Fits x y) (g : n.Fits y z) (ε : ℝ) :
    (delta^2-ε) * Real.log ((x:ℝ)+1) ≤ Real.log ((z:ℝ)+1) ↔
      delta * stepLoss c x y + stepLoss n y z ≤ ε * Real.log ((x:ℝ)+1) := by
  simpa [arcLoss, h.next_eq, g.next_eq] using
    arc_near_extremal_iff (CircuitPath.cons h (.cons g (.nil z))) ε

/-- Observable lower bound on loss from the r local cofactors and fall lengths. -/
noncomputable def arcCost (x : ℕ) : List Circuit → ℝ
  | [] => 0
  | c :: cs => delta^cs.length * ((delta-1) * Real.log (cofactor c x) +
      ((c.fall:ℝ)-1) * Real.log 2) + arcCost (c.next x) cs

/-- The bracket from the observable local costs has width at most one weighted bit per fall. -/
theorem arc_loss_bounds {x z : ℕ} {cs : List Circuit} (path : CircuitPath x cs z) :
    arcCost x cs ≤ arcLoss x cs ∧ arcLoss x cs ≤ arcCost x cs +
      (∑ i ∈ Finset.range cs.length, delta^i) * Real.log 2 := by
  have hd : 0 ≤ delta := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  induction path with
  | nil => simp [arcLoss,arcCost]
  | @cons x y z c cs fit path ih =>
    obtain ⟨lo,hi⟩ := step_loss_bounds fit
    have hlo := mul_le_mul_of_nonneg_left lo (pow_nonneg hd cs.length)
    have hhi := mul_le_mul_of_nonneg_left hi (pow_nonneg hd cs.length)
    simp only [arcCost,arcLoss,fit.next_eq,List.length_cons,Finset.sum_range_succ]
    constructor
    · exact add_le_add hlo ih.1
    · linarith only [hhi,ih.2]

/-- A near-extremal r-arc must pay for every cofactor and all but one bit of each fall. -/
theorem near_arc_cost_budget {x z : ℕ} {cs : List Circuit} (path : CircuitPath x cs z)
    (ε : ℝ) (near : (delta^cs.length-ε)*Real.log ((x:ℝ)+1) ≤ Real.log ((z:ℝ)+1)) :
    arcCost x cs ≤ ε * Real.log ((x:ℝ)+1) :=
  (arc_loss_bounds path).1.trans ((arc_near_extremal_iff path ε).1 near)

/-- The two ways in which the doubled-endpoint bound can lose height are independent. -/
theorem doubled_log_equality_iff {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    Real.log (2*(y:ℝ)+1) = delta * Real.log ((x:ℝ)+1) ↔
      x+1=2^c.rise ∧ c.fall=1 := by
  obtain ⟨d, _, hf, hx, hy, ho⟩ := h
  have hd : 0<d := by cases d <;> simp_all
  have hy0 : 0<y := by omega
  have hx' : (x:ℝ)+1=2^c.rise*(d:ℝ) := by exact_mod_cast hx
  have hf2 : 2^1 ≤ 2^c.fall := Nat.pow_le_pow_right (by decide) hf
  have hpeak : 2*y+1 ≤ 3^c.rise*d := by rw [← hy]; gcongr; exact hf2
  have hl := Real.log_le_log (by positivity : 0 < 2*(y:ℝ)+1)
    (show 2*(y:ℝ)+1 ≤ 3^c.rise*(d:ℝ) by exact_mod_cast hpeak)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 1 < delta := by
    rw [delta, lt_div_iff₀ h2, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hexp : delta * Real.log ((x:ℝ)+1) =
      c.rise*Real.log 3 + delta*Real.log d := by
    rw [hx', Real.log_mul (by positivity) (by positivity), Real.log_pow,
      mul_add, mul_left_comm, delta_logTwo]
  rw [hexp]
  constructor
  · intro he
    have hd1 : d = 1 := by
      by_contra hn
      have hp : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1<d by omega))
      nlinarith [mul_pos (sub_pos.mpr hδ) hp]
    subst d
    simp only [Nat.mul_one] at hx hy
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero] at he
    rw [← Real.log_pow] at he
    have heq : (2*(y:ℝ)+1) = 3^c.rise := Real.log_injOn_pos
      (by change 0 < 2*(y:ℝ)+1; positivity) (by change 0 < (3:ℝ)^c.rise; positivity) he
    have hnat : 2*y+1=3^c.rise := by exact_mod_cast heq
    have hf' : (2:ℕ)^c.fall=2^1 :=
      Nat.eq_of_mul_eq_mul_right hy0 (by omega : 2^c.fall*y = 2*y)
    exact ⟨hx,(Nat.pow_right_injective (by decide : 1<2)) hf'⟩
  · rintro ⟨hx1,hf1⟩
    have hd1 : d=1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^c.rise)
      (by simpa [← hx1] using hx.symm)
    subst d
    simp [hf1] at hy
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, ← Real.log_pow]
    congr 1
    exact_mod_cast hy

/-- Only the root loop can attain two consecutive doubled-endpoint equalities. -/
theorem consecutive_doubled_equalities_root {c e : Circuit} {x y z : ℕ}
    (h : c.Fits x y) (h' : e.Fits y z)
    (eq₁ : Real.log (2*(y:ℝ)+1) = delta * Real.log ((x:ℝ)+1))
    (eq₂ : Real.log (2*(z:ℝ)+1) = delta * Real.log ((y:ℝ)+1)) :
    x=1 ∧ y=1 ∧ z=1 := by
  obtain ⟨hx,hf⟩ := (doubled_log_equality_iff h).mp eq₁
  obtain ⟨hy,hg⟩ := (doubled_log_equality_iff h').mp eq₂
  obtain ⟨d,_,_,hx',hz,_⟩ := h
  obtain ⟨a,hs,_,hy',hw,_⟩ := h'
  have hd : d=1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^c.rise)
    (by simpa [←hx] using hx'.symm)
  have ha : a=1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^e.rise)
    (by simpa [←hy] using hy'.symm)
  simp [hf, hd] at hz
  simp [hg, ha] at hw
  have hs1 : e.rise=1 := by
    by_contra hn
    obtain ⟨j,hj⟩ : ∃ j, e.rise=2+j := ⟨e.rise-2,by omega⟩
    rw [hj, pow_add] at hy
    norm_num at hy
    have hm := modEight c.rise
    split at hm <;> omega
  rw [hs1] at hy hw
  have hY : y=1 := by norm_num at hy; omega
  have hr1 : c.rise=1 := Nat.pow_right_injective (by decide : 1 < 3)
    (show (3:ℕ)^c.rise=3^1 by rw [←hz,hY])
  rw [hr1] at hx
  norm_num at hx hw
  exact ⟨by omega, hY, by omega⟩

/-! ## Conditioned multi-rise certificates -/

/-- Compute the two maximal runs using integer valuations. -/
def scanBlock (x : ℕ) : Circuit :=
  let k := padicVal 2 (x+1)
  ⟨k, padicVal 2 (3^k * ((x+1)/2^k) - 1)⟩

private theorem scanBlock_eq {c : Circuit} {x y : ℕ} (h : c.Fits x y) : scanBlock x = c := by
  obtain ⟨_,ha,hx,hy⟩ := factors h
  have hk := padicVal_eq_of_factor (by decide : 2 ≤ 2) (Nat.zero_lt_succ x) hx (by omega)
  have ho := h.choose_spec.2.2.2.2
  have he : 3^c.rise * cofactor c x - 1 = 2^c.fall * y := by omega
  have hf := padicVal_eq_of_factor (by decide : 2 ≤ 2)
    (Nat.mul_pos (by positivity : 0 < (2:ℕ)^c.fall) (by omega : 0 < y))
    (rfl : 2^c.fall*y = 2^c.fall*y) (by omega)
  unfold scanBlock
  dsimp only [cofactor] at he
  simp only [hk, he, hf]

/-- Return (total odd rises, terminal valley) after exactly r maximal circuits. -/
def scanArc : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0,x)
  | r+1, x =>
    let c := scanBlock x
    let (K,y) := scanArc r (c.next x)
    (c.rise+K,y)

theorem scanArc_spec {x y : ℕ} {cs : List Circuit} (h : CircuitPath x cs y) :
    scanArc cs.length x = (circuitOdds cs,y) := by
  induction h with
  | nil => rfl
  | @cons x y z c cs fit _ ih =>
    simp only [List.length_cons, scanArc, scanBlock_eq fit, fit.next_eq, ih]
    rfl

/-- Enumerate only the lifts of the supplied ternary residue. Both height caps are strict.
The limit bounds all eligible odd starts, even when none has the proposed rise word. -/
def conditionedCheck (B b a r B' limit : ℕ) : Bool :=
  let M := 3^b
  (List.range (2^B / M + 1)).all fun j =>
    let x := a % M + M*j
    let result := scanArc r x
    decide (x < 2^B → x%2=1 → result.2 < 2^B' → result.1 ≤ limit)

theorem conditionedCheck_iff (B b a r B' limit : ℕ) :
    conditionedCheck B b a r B' limit = true ↔
      ∀ x < 2^B, x%2=1 → x ≡ a [MOD 3^b] → (scanArc r x).2 < 2^B' →
        (scanArc r x).1 ≤ limit := by
  simp only [conditionedCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hall x hx ho hm hy
    have hq : x / 3^b ≤ 2^B / 3^b := Nat.div_le_div_right (Nat.le_of_lt hx)
    have he : a % 3^b + 3^b*(x/3^b) = x := by
      rw [← (show x % 3^b = a % 3^b from hm)]
      exact Nat.mod_add_div _ _
    have h := hall (x/3^b) (by omega)
    rw [he] at h
    exact h hx ho hy
  · intro h j _ hx ho hy
    exact h _ hx ho (by simp [Nat.ModEq]) hy

theorem conditioned_multi_rise {B b a r B' limit x y : ℕ} {cs : List Circuit}
    (cert : conditionedCheck B b a r B' limit = true) (p : CircuitPath x cs y)
    (len : cs.length = r) (hx : x < 2^B) (ho : x%2=1) (res : x ≡ a [MOD 3^b])
    (hy : y < 2^B') : circuitOdds cs ≤ limit := by
  subst r
  have s := scanArc_spec p
  have bound := (conditionedCheck_iff ..).1 cert x hx ho res (by simpa only [s] using hy)
  simpa only [s] using bound

/-- A real preceding Syracuse word supplies the residue hypothesis of the checker. -/
theorem conditioned_multi_rise_of_past {B b r B' limit u y : ℕ} {cs : List Circuit}
    (hu : u%2=1) (p : CircuitPath (syrIter b u) cs y) (len : cs.length = r)
    (cert : conditionedCheck B b (pastResidue (syrPath b u)) r B' limit = true)
    (hx : syrIter b u < 2^B) (hy : y < 2^B') : circuitOdds cs ≤ limit :=
  conditioned_multi_rise cert p len hx (syrIter_odd b u hu) (pastResidue_spec b u).1 hy

private theorem scanBlock_fits (x : ℕ) (ho : x%2=1) :
    (scanBlock x).Fits x ((scanBlock x).next x) := by
  let k := padicVal 2 (x+1)
  obtain ⟨d,hd,odd⟩ := padicVal_factor (by decide : 2 ≤ 2) (Nat.zero_lt_succ x)
  change x+1 = 2^k*d at hd
  have hk : 0 < k := by
    by_contra! hn
    rw [show k=0 by omega, pow_zero, one_mul] at hd
    omega
  have dp : 0 < d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd
  have big : 1 < (3:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  let peak := 3^k*d-1
  have pos : 0 < peak := by
    have := Nat.mul_le_mul (show 2 ≤ 3^k from big) (show 1 ≤ d from dp)
    dsimp [peak]; omega
  have even : peak%2=0 := by
    have hm : (3^k*d)%2=1 := by rw [Nat.mul_mod, Nat.pow_mod]; simp [show d%2=1 by omega]
    dsimp [peak]; omega
  let l := padicVal 2 peak
  obtain ⟨y,hy,hyodd⟩ := padicVal_factor (by decide : 2 ≤ 2) pos
  change peak = 2^l*y at hy
  have hl : 0 < l := by
    by_contra! hn
    rw [show l=0 by omega,pow_zero,one_mul] at hy
    omega
  have eqc : scanBlock x = ⟨k,l⟩ := by
    change (⟨k, padicVal 2 (3^k*((x+1)/2^k)-1)⟩ : Circuit) = ⟨k,l⟩
    rw [hd,Nat.mul_div_cancel_left _ (by positivity)]
  have fit : (Circuit.mk k l).Fits x y := by
    refine ⟨d,hk,hl,hd,?_,by omega⟩
    change 2^l*y+1=3^k*d
    dsimp [peak] at pos hy
    omega
  rwa [eqc,fit.next_eq]

/-- Every scan of an odd input has an actual maximal path attaining both outputs. -/
theorem scanArc_realizes (r x : ℕ) (ho : x%2=1) :
    ∃ cs, cs.length=r ∧ CircuitPath x cs (scanArc r x).2 ∧ circuitOdds cs=(scanArc r x).1 := by
  induction r generalizing x with
  | zero => exact ⟨[],rfl,.nil x,rfl⟩
  | succ r ih =>
    have fit := scanBlock_fits x ho
    obtain ⟨cs,hl,path,hs⟩ := ih _ fit.choose_spec.2.2.2.2
    exact ⟨scanBlock x :: cs, by simp [hl], .cons fit path, by simp [scanArc,circuitOdds] at hs ⊢; omega⟩

/-- Complete path-level characterization of the endpoint- and residue-conditioned row. -/
theorem conditionedCheck_paths_iff (B b a r B' limit : ℕ) :
    conditionedCheck B b a r B' limit = true ↔
      ∀ {x y : ℕ} {cs : List Circuit}, CircuitPath x cs y → cs.length = r →
        x < 2^B → x%2=1 → x ≡ a [MOD 3^b] → y < 2^B' → circuitOdds cs ≤ limit := by
  constructor
  · intro cert x y cs path len cap odd res last
    exact conditioned_multi_rise cert path len cap odd res last
  · intro sound
    apply (conditionedCheck_iff ..).2
    intro x cap odd res last
    obtain ⟨cs,len,path,exactK⟩ := scanArc_realizes r x odd
    exact exactK ▸ sound path len cap odd res last

/-- Concrete open arcs exceed even 8/5 in log-height ratio at finite starting heights. -/
theorem finite_growth_witnesses :
    scanArc 2 28287 = (19,15677509) ∧ (28287+1:ℕ)^8 < (15677509+1)^5 ∧
    scanArc 3 159487 = (24,335604991) ∧ (159487+1:ℕ)^8 < (335604991+1)^5 := by decide +kernel

/-- The conditional ceiling is attained. Keeping only the past residue, or keeping
only the two height bounds, admits a rise sum of at least six. -/
theorem ghost_joint_row :
    conditionedCheck 31 18 183569044 3 30 4 = true ∧
    570989533 % 3^18 = 183569044 ∧ scanArc 3 570989533 = (4,90332329) ∧
    1345830511 % 3^18 = 183569044 ∧ scanArc 3 1345830511 = (7,1437173501) ∧
    scanArc 3 15 = (6,1) := by decide +kernel

/-- The projection from the (15601,24727) ghost at phase 15600. The anchor is the
least valley. One odd gap leads to the anchor, then five gaps lead to the endpoint.
The arrival residue is derived from a real 18-gap past ending at the starting valley. -/
theorem ghost_joint_exclusion {u x y v : ℕ} {cycle seg : List Circuit}
    (closed : CircuitPath u cycle u) (ne : cycle ≠ []) (hK : circuitOdds cycle = 15601)
    (hS : circuitSteps cycle = 24727) (least : ∀ t ∈ circuitValleys u cycle, u ≤ t)
    (hv : v%2=1) (cut : syrIter 18 v = x)
    (past : syrPath 18 v = [2,1,2,1,2,2,2,1,2,1,1,2,3,2,3,1,1,2])
    (before : syrPath 1 x = [3]) (anchor : syrIter 1 x = u)
    (after : syrPath 5 u = [1,2,1,1,2]) (finish : syrIter 5 u = y)
    (arc : CircuitPath x seg y) (len : seg.length = 3) : circuitOdds seg ≤ 4 := by
  have cap : u < 2^29 := by
    by_contra! hu
    have b := (closed.eliahou_bounds ne (by decide : 0 < 2^29)
      (fun t ht => hu.trans (least t ht))).2
    rw [hK,hS] at b
    exact (not_lt_of_ge b) (by decide +kernel)
  have eqx := syrAffine 1 x
  have eqy := syrAffine 5 u
  rw [before,anchor] at eqx
  rw [after,finish] at eqy
  norm_num [syrOffset] at eqx eqy
  have res := (pastResidue_spec 18 v).1
  rw [cut,past] at res
  have hr : pastResidue [2,1,2,1,2,2,2,1,2,1,1,2,3,2,3,1,1,2] ≡
      183569044 [MOD 3^18] := by decide +kernel
  have oddx := syrIter_odd 18 v hv
  rw [cut] at oddx
  apply conditioned_multi_rise ghost_joint_row.1 arc len _ oddx (res.trans hr) _ <;> omega

/-- A diagnostic with both caps measured on the rational fixture gives a second strict row. -/
theorem ghost_measured_row :
    conditionedCheck 18 7 1282 2 21 8 = true ∧
    51583 % 3^7 = 1282 ∧ scanArc 2 51583 = (8,20657) ∧
    226543 % 3^7 = 1282 ∧ scanArc 2 226543 = (18,83701957) ∧
    scanArc 2 159 = (10,577) := by decide +kernel

private theorem literal_first {x u : ℕ} (a : 8*u=3*x+1) (o : u%2=1) : (Circuit.mk 1 2).Fits x u := by
  exact ⟨(x+1)/2,by decide,by decide,by change x+1=2*((x+1)/2); omega,
    by change 4*u+1=3*((x+1)/2); omega,o⟩

private theorem literal_second {u w : ℕ} (a : 8*w=9*u+5) (o : w%2=1) : (Circuit.mk 2 1).Fits u w := by
  exact ⟨(u+1)/4,by decide,by decide,by change u+1=4*((u+1)/4); omega,
    by change 2*w+1=9*((u+1)/4); omega,o⟩

private theorem literal_third {w y : ℕ} (a : 16*y=27*w+19) (o : y%2=1) : (Circuit.mk 3 1).Fits w y := by
  exact ⟨(w+1)/8,by decide,by decide,by change w+1=8*((w+1)/8); omega,
    by change 2*y+1=27*((w+1)/8); omega,o⟩

/-- With the literal flanking gaps the three-circuit segment is forced. This version
needs no supplied circuit decomposition or claimed rise sum for the local word. -/
theorem ghost_joint_word_impossible {u x v : ℕ} {cycle : List Circuit}
    (closed : CircuitPath u cycle u) (ne : cycle ≠ []) (hK : circuitOdds cycle = 15601)
    (hS : circuitSteps cycle = 24727) (least : ∀ t ∈ circuitValleys u cycle, u ≤ t)
    (hv : v%2=1) (cut : syrIter 18 v = x)
    (past : syrPath 18 v = [2,1,2,1,2,2,2,1,2,1,1,2,3,2,3,1,1,2])
    (before : syrPath 1 x = [3]) (anchor : syrIter 1 x = u)
    (after : syrPath 5 u = [1,2,1,1,2]) : False := by
  let w := syrIter 2 u
  let y := syrIter 5 u
  have ab := after
  simp only [syrPath,List.cons.injEq,and_true] at ab
  have head : syrPath 2 u = [1,2] := by simp [syrPath,ab]
  have tail : syrPath 3 w = [1,1,2] := by simp [w,syrIter,syrPath,ab]
  have a := syrAffine 1 x
  have b := syrAffine 2 u
  have c := syrAffine 3 w
  rw [before,anchor] at a
  rw [head] at b
  rw [tail] at c
  change 2 ^ ([1,2] : List ℕ).sum * w = _ at b
  change 2 ^ ([1,1,2] : List ℕ).sum * y = _ at c
  norm_num [syrOffset] at a b c
  have oddU := syrIter_odd 1 x (by rw [←cut]; exact syrIter_odd 18 v hv)
  rw [anchor] at oddU
  have oddW : w%2=1 := syrIter_odd 2 u oddU
  have oddY : y%2=1 := syrIter_odd 5 u oddU
  have path := CircuitPath.cons (literal_first a oddU) (.cons (literal_second b oddW)
    (.cons (literal_third c oddY) (.nil y)))
  have bound := ghost_joint_exclusion closed ne hK hS least hv cut past before anchor
    after (rfl : syrIter 5 u = y) path rfl
  exact (by decide : ¬ (6 ≤ 4)) bound

/-- The four-circuit count-derived row has an attaining start and each ablation passes. -/
theorem ghost_four_circuit_row :
    conditionedCheck 31 17 54428881 4 33 8 = true ∧
    1345830511 % 3^17 = 54428881 ∧ scanArc 4 1345830511 = (8,538940063) ∧
    1604110837 % 3^17 = 54428881 ∧ scanArc 4 1604110837 = (20,41672503147) ∧
    scanArc 4 63 = (15,445) := by decide +kernel

/-! ## Descent and directed continued-fraction cutoffs -/

private theorem raw_add (s t x : ℕ) : iter (s+t) x = iter t (iter s x) := by
  induction s generalizing x with
  | zero => simp [iter]
  | succ s ih => simp [Nat.succ_add, iter, ih]

private def reachesBelow (a : ℕ) : ℕ → ℕ → Bool
  | 0, b => b < a
  | t+1, b => b < a || reachesBelow a t (shortStep b)

private theorem reachesBelow_sound {a b t : ℕ} (h : reachesBelow a t b) :
    ∃ j, iter j b < a := by
  have h' : ∃ j, shortIter j b < a := by
    induction t generalizing b with
    | zero => exact ⟨0, of_decide_eq_true h⟩
    | succ t ih =>
      simp only [reachesBelow, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨0,h⟩
      · obtain ⟨j,hj⟩ := ih h
        exact ⟨j+1,hj⟩
  obtain ⟨j,hj⟩ := h'
  obtain ⟨i,_,_,hi⟩ := shortIter_realized j b
  exact ⟨i, hi ▸ hj⟩

/-- Check a full dyadic cylinder at once if its affine image is already lower.
At singleton leaves it suffices to find any ordinary descent. -/
private def descentTree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, b, _ => a ≤ 1 || reachesBelow a 225 b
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

set_option maxRecDepth 4096 in
private theorem base_pass : descentTree 20 0 1 0 1 = true := by decide +kernel

private theorem base_hits_one {x : ℕ} (hx : 0 < x) (hbase : x < 2^20) :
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

/-- Every valley of a nontrivial closed circuit path exceeds the verified descent band. -/
theorem certified_valley_floor {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, 2^20 ≤ v := by
  have odd := starts_odd hp hne
  intro v hv
  obtain ⟨j,hj,he⟩ := hp.valley_occurs hv
  by_contra! small
  have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
    induction k generalizing n with
    | zero => exact hn
    | succ k ih => apply ih; simp only [step]; split <;> omega
  obtain ⟨t,hit⟩ := base_hits_one (he ▸ pos j x (by omega)) small
  have h := periodic_hit (t:=j+t) (by omega) hp.iter_eq (by rw [raw_add, he, hit])
  omega

private theorem append_path {x y z : ℕ} {a b : List Circuit}
    (ha : CircuitPath x a y) (hb : CircuitPath y b z) : CircuitPath x (a++b) z := by
  induction ha with
  | nil => exact hb
  | cons fit _ ih => exact .cons fit (ih hb)

private theorem valley_split {x y v : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y)
    (hv : v ∈ circuitValleys x cs) :
    ∃ a b : List Circuit, cs=a++b ∧ CircuitPath x a v ∧ CircuitPath v b y := by
  induction hp with
  | nil => simp [circuitValleys] at hv
  | @cons x y z c cs f path ih =>
    simp only [circuitValleys,f.next_eq,List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨[],c::cs,rfl,.nil _,.cons f path⟩
    · obtain ⟨a,b,rfl,ha,hb⟩ := ih hv
      exact ⟨c::a,b,rfl,.cons f ha,hb⟩

/-- Rotate the integer height chain to bound every valley, at any circuit count. -/
theorem rotated_valley_floor {x B p q W : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hW : 0 < W) (hq : 0 < q) (hqp : q ≤ p) (slope : 3^q ≤ 2^p)
    (weight : circuitChainWeight p q cs.length ≤ W*q^cs.length) (big : W*B ≤ circuitOdds cs) :
    ∀ v ∈ circuitValleys x cs, 2^B ≤ v+1 := by
  intro v hv
  obtain ⟨a,b,rfl,ha,hb⟩ := valley_split hp hv
  have chain := (append_path hb ha).rise_chain_bound hqp slope
  have ho : circuitOdds (b++a)=circuitOdds (a++b) := by simp [circuitOdds,add_comm]
  have hl : (b++a).length=(a++b).length := by simp [add_comm]
  rw [ho,hl] at chain
  let m := (a++b).length
  have h : (2^B)^(W*q^m) ≤ (v+1)^(W*q^m) := by
    rw [← pow_mul, ← mul_assoc, Nat.mul_comm B W]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ big)).trans
      (chain.trans (Nat.pow_le_pow_right (by omega) weight))
  exact (Nat.pow_le_pow_iff_left (by positivity : W*q^m ≠ 0)).mp h

/-- Between a lower and upper unimodular approximant, a positive log gap smaller
than the upper gap excludes every smaller denominator, including fractions lying
outside that Farey interval. -/
theorem directed_gap_cutoff {S K p q P Q : ℕ} (hq : 0 < q) (hK : 0 < K)
    (det : P*q=p*Q+1) (lower : 0 < q*Real.log 3-p*Real.log 2)
    (pos : 0 < logGap S K) (small : logGap S K < logGap P Q) : q+Q ≤ K := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have cross : p*K < S*q := by
    have h := add_pos (mul_pos hqR pos) (mul_pos hKR lower)
    dsimp [logGap] at h
    have ha : 0 < ((S:ℝ)*q-p*K)*Real.log 2 := by linarith only [h]
    exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_right l2).mp ha)
  apply farey_denominator_minimal det cross
  by_contra! bad
  have a : (1:ℝ) ≤ (S:ℝ)*q-p*K := by
    have h : (p:ℝ)*K+1 ≤ S*q := by exact_mod_cast Nat.succ_le_of_lt cross
    linarith
  have b : (P:ℝ)*K ≤ S*Q := by exact_mod_cast bad
  have d : (P:ℝ)*q=p*Q+1 := by exact_mod_cast det
  have eq : logGap S K = ((S:ℝ)*q-p*K)*logGap P Q +
      ((S:ℝ)*Q-P*K)*(q*Real.log 3-p*Real.log 2) := by
    unfold logGap
    linear_combination (-(S:ℝ)*Real.log 2+K*Real.log 3)*d
  have up := mul_le_mul_of_nonneg_right a (le_of_lt (pos.trans small))
  have lo := mul_nonneg (sub_nonneg.mpr b) lower.le
  linarith only [up, lo, eq, small]

/-- Permit an independent target denominator in the positive determinant argument. -/
theorem linear_gap_cutoff {S K p q bound : ℕ} {G : ℝ} (hq : 0 < q) (hK : 0 < K)
    (pos : 0 < logGap S K) (small : logGap S K < G) (below : 0 < q*Real.log 3-p*Real.log 2)
    (cal : q*G + bound*(q*Real.log 3-p*Real.log 2) ≤ Real.log 2) : bound < K := by
  by_contra! hK'
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have he := mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ bound by exact_mod_cast hK') below.le
  have eq : ((q:ℝ)*S-p*K)*Real.log 2=q*logGap S K+K*(q*Real.log 3-p*Real.log 2) := by
    unfold logGap; ring
  have h := add_pos (mul_pos hqR pos) (mul_pos hKR below)
  rw [← eq] at h
  have cross : p*K < q*S := by exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_right l2).mp h)
  have unit : (p:ℝ)*K+1 ≤ q*S := by exact_mod_cast Nat.succ_le_of_lt cross
  have lo := mul_le_mul_of_nonneg_right unit l2.le
  have hi := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left small hqR) he
  nlinarith only [lo,hi,cal,eq]

/-! Wave 3 keeps its numerical Taylor enclosures private. Replay the same finite
rational certificates locally to use their two endpoints at new denominators. -/

private def logPartial (u : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, u ^ (i + 1) / (i + 1)

/-- Rational outward rounding of the Taylor estimate for -log(1-u). -/
private theorem log_enclose {u lo hi : ℚ} {n : ℕ} (h0 : 0 ≤ u) (h1 : u < 1)
    (cert : lo ≤ logPartial u n - u^(n+1)/(1-u) ∧
      logPartial u n + u^(n+1)/(1-u) ≤ hi) :
    (lo : ℝ) ≤ -Real.log (1 - (u : ℝ)) ∧ -Real.log (1 - (u : ℝ)) ≤ (hi : ℝ) := by
  have hp : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have hu : (u : ℝ) < 1 := by exact_mod_cast h1
  have h := Real.abs_log_sub_add_sum_range_le (x := (u : ℝ)) (by rwa [abs_of_nonneg hp]) n
  rw [abs_of_nonneg hp, abs_le] at h
  have hl : (lo : ℝ) ≤ (logPartial u n : ℝ) - (u : ℝ)^(n+1)/(1-u) := by exact_mod_cast cert.1
  have hr : (logPartial u n : ℝ) + (u : ℝ)^(n+1)/(1-u) ≤ (hi : ℝ) := by exact_mod_cast cert.2
  simp only [logPartial, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one] at hl hr
  constructor <;> linarith [h.1, h.2]

private def scale : ℕ := 10^64
private def log2Floor : ℕ := 6931471805599453094172321214581765680755001343602552541206800094
private def log3Floor : ℕ := 10986122886681096913952452369225257046474905578227494517346943336

set_option maxRecDepth 8192 in
private theorem scaled_log_two :
    (log2Floor : ℝ) / scale ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Floor + 1 : ℝ) / scale := by
  have h := log_enclose (u := 1/2) (n := 224)
    (lo := (log2Floor : ℚ) / scale) (hi := (log2Floor + 1 : ℚ) / scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] at h
  simpa only [one_div, Real.log_inv, neg_neg] using h

set_option maxRecDepth 8192 in
private theorem scaled_log_three :
    (log3Floor : ℝ) / scale ≤ Real.log 3 ∧ Real.log 3 ≤ (log3Floor + 1 : ℝ) / scale := by
  have h := log_enclose (u := 2/3) (n := 388)
    (lo := (log3Floor : ℚ) / scale) (hi := (log3Floor + 1 : ℚ) / scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] at h
  simpa only [one_div, Real.log_inv, neg_neg] using h

/-- Calibrated directed Farey rows for the lower-step, middle-step and final-step updates. -/
private theorem calibrations :
    0 < (31867:ℝ)*Real.log 3 - 50508*Real.log 2 ∧ 15/(2:ℝ)^20 ≤ logGap 24727 15601 ∧
    0 < (111202:ℝ)*Real.log 3 - 176251*Real.log 2 ∧ 15/((2:ℝ)^24-1) ≤ logGap 125743 79335 ∧
    0 < (10590737:ℝ)*Real.log 3 - 16785921*Real.log 2 ∧ 15/((2:ℝ)^96-1) ≤ logGap 301994 190537 ∧
    0 < (2180796053156940756896192173706:ℝ)*Real.log 3 - 3456479965974452268626125476129*Real.log 2 ∧
    (2180796053156940756896192173706:ℝ)*(15/((2:ℝ)^128-1)) +
      (35*10^30:ℝ)*(2180796053156940756896192173706*Real.log 3 -
        3456479965974452268626125476129*Real.log 2) ≤ Real.log 2 := by
  obtain ⟨l2,u2⟩ := scaled_log_two
  obtain ⟨l3,u3⟩ := scaled_log_three
  norm_num [logGap,log2Floor,log3Floor,scale] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem weight_fifteen {m : ℕ} (hm : m ≤ 15) :
    circuitChainWeight 8 5 m ≤ 1920*5^m := by interval_cases m <;> decide +kernel

/-- At most fifteen maximal circuits force strictly more than 35·10³⁰ odd steps
on any nontrivial closed path. Starting valley and period multiplicity are unrestricted. -/
theorem fifteen_circuit_lower_bound {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hm : cs.length ≤ 15) (hx : x ≠ 1) : 35*10^30 < circuitOdds cs := by
  have hK := lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1
  have floor := certified_valley_floor hp hne hx
  have pos := (circuit_log_gap hp hne (by decide) floor).1
  have gap {N : ℕ} (hN : 0 < N) (all : ∀ v ∈ circuitValleys x cs, N ≤ v) :
      logGap (circuitSteps cs) (circuitOdds cs) < 15/(N:ℝ) :=
    (reciprocal_gap_le_of_floor hp hne hN all).trans_le (by gcongr; exact_mod_cast hm)
  have next {B : ℕ} (hB : 1920*B ≤ circuitOdds cs) : ∀ v ∈ circuitValleys x cs, 2^B-1 ≤ v := by
    have low := rotated_valley_floor hp (by decide) (by decide) (by decide) (by decide)
      (weight_fifteen hm) hB
    intro v hv
    have := low v hv
    omega
  obtain ⟨a,b,c,d,e,f,g,h⟩ := calibrations
  have stage₁ : 47468 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=24727) (Q:=15601) (by decide) hK
      (by decide) a pos
    exact (gap (by decide) floor).trans_le (by norm_num at b ⊢; exact b)
  have stage₂ : 190537 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=176251) (q:=111202) (P:=125743) (Q:=79335) (by decide) hK
      (by decide) c pos
    exact (gap (by decide) (next (B:=24) (by omega))).trans_le (by norm_num at d ⊢; exact d)
  have stage₃ : 10781274 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=16785921) (q:=10590737) (P:=301994) (Q:=190537) (by decide) hK
      (by decide) e pos
    exact (gap (by decide) (next (B:=96) (by omega))).trans_le (by norm_num at f ⊢; exact f)
  apply linear_gap_cutoff (q:=2180796053156940756896192173706) (p:=3456479965974452268626125476129)
    (by decide) hK pos (gap (by decide) (next (B:=128) (by omega))) g
  norm_num at h ⊢
  exact h



/-! ## Converting bounded two-rise windows into longer open-path bounds -/

private def ArcBudget (B m K : ℕ) : Prop :=
  ∀ {x y cs}, CircuitPath x cs y → x < 2^B → cs.length ≤ m → circuitOdds cs ≤ K

private theorem tail_budget (B m W : ℕ)
    (weight : ∀ j ≤ m, circuitChainWeight 65 41 j ≤ W*41^j) : ArcBudget B m (B*W) := by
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
private theorem prepend_pair {B M H m A : ℕ} (cert : riseHeightCheck B M 2 = true)
    (transfer : 4*3^(M-2)*2^B ≤ 9*2^(M-2)*2^H) (short : B ≤ M-2+A)
    (tail : ArcBudget H m A) : ArcBudget B (m+2) (M-2+A) := by
  intro x y cs path cap len
  by_cases hl : cs.length ≤ 1
  · have base := tail_budget B 1 1 (by intro j bound; interval_cases j <;> decide) path cap hl
    simpa using base.trans (by simpa using short : B*1 ≤ M-2+A)
  · obtain ⟨a,b,t,rfl⟩ : ∃ (a b : Circuit) (t : List Circuit), cs = a::b::t := by
      cases cs with
      | nil => simp at hl
      | cons a cs => cases cs with
        | nil => simp at hl
        | cons b t => exact ⟨a,b,t,rfl⟩
    cases path with
    | cons f path => cases path with
      | @cons _ z _ _ _ g rem =>
        have pair : CircuitPath x [a,b] z := .cons f (.cons g (.nil _))
        have J : a.rise+b.rise ≤ M-2 := by simpa [circuitOdds] using multiRise_height_bound pair cap cert
        have upper := (pair_fraction f g J).trans (Nat.mul_le_mul_left (4*3^(M-2)) cap)
        have hcap : z+1 ≤ 2^H := Nat.le_of_mul_le_mul_left (upper.trans transfer) (by positivity)
        have bound := tail rem hcap (by simpa using len)
        simpa [circuitOdds,add_assoc] using Nat.add_le_add J bound

private theorem budget_floor {x B m K : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (size : cs.length ≤ m) (big : K < circuitOdds cs) (budget : ArcBudget B m K) :
    ∀ v ∈ circuitValleys x cs, 2^B ≤ v := by
  intro v hv
  by_contra! cap
  obtain ⟨a,b,rfl,ha,hb⟩ := valley_split hp hv
  have h := budget (append_path hb ha) cap (by simpa only [List.length_append,add_comm] using size)
  exact (not_le.mpr big) (by simpa only [circuitOdds,List.map_append,List.sum_append,add_comm] using h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
private theorem budget_21 : ArcBudget 21 19 45617 := by
  apply prepend_pair (B:=21) (M:=31) (H:=37) (m:=17) (A:=45588) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=37) (M:=46) (H:=62) (m:=15) (A:=45544) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=62) (M:=74) (H:=103) (m:=13) (A:=45472) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=103) (M:=114) (H:=168) (m:=11) (A:=45360) (by decide +kernel) (by decide +kernel) (by decide)
  exact tail_budget 168 11 270 (by intro j hj; interval_cases j <;> decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
private theorem budget_23 : ArcBudget 23 19 75172 := by
  apply prepend_pair (B:=23) (M:=31) (H:=39) (m:=17) (A:=75143) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=39) (M:=49) (H:=66) (m:=15) (A:=75096) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=66) (M:=78) (H:=110) (m:=13) (A:=75020) (by decide +kernel) (by decide +kernel) (by decide)
  exact tail_budget 110 13 682 (by intro j hj; interval_cases j <;> decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
private theorem budget_29 : ArcBudget 29 19 142440 := by
  apply prepend_pair (B:=29) (M:=37) (H:=49) (m:=17) (A:=142405) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=49) (M:=62) (H:=83) (m:=15) (A:=142345) (by decide +kernel) (by decide +kernel) (by decide)
  exact tail_budget 83 15 1715 (by intro j hj; interval_cases j <;> decide +kernel)

private theorem reciprocal_list {N : ℕ} (hn : 0 < N) {vs : List ℕ}
    (floor : ∀ v ∈ vs, N ≤ v) :
    (vs.map (fun v : ℕ => (1 : ℝ) / v)).sum ≤ vs.length / (N:ℝ) := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at floor
    have a := one_div_le_one_div_of_le (by exact_mod_cast hn : 0 < (N:ℝ))
      (by exact_mod_cast floor.1 : (N:ℝ) ≤ x)
    simpa [add_div, add_comm] using add_le_add a (ih floor.2)

private theorem reciprocal_list_high {N T v : ℕ} {vs : List ℕ}
    (hn : 0 < N) (ht : 0 < T) (floor : ∀ u ∈ vs, N ≤ u) (mem : v ∈ vs) (high : T ≤ v) :
    (vs.map (fun u : ℕ => (1 : ℝ) / u)).sum + 1/(N:ℝ) ≤ vs.length / (N:ℝ) + 1/(T:ℝ) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
  have A := reciprocal_list hn (vs:=a) (fun u hu => floor u (by simp [hu]))
  have B := reciprocal_list hn (vs:=b) (fun u hu => floor u (by simp [hu]))
  have V := one_div_le_one_div_of_le (by exact_mod_cast ht : 0 < (T:ℝ))
    (by exact_mod_cast high : (T:ℝ) ≤ v)
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one, add_div]
  linarith

private theorem high_valley {x y R : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y)
    (big : R*cs.length < circuitOdds cs) :
    ∃ v ∈ circuitValleys x cs, 2^(R+1) ≤ v+1 := by
  induction hp with
  | nil => simp [circuitOdds] at big
  | @cons x y z c cs f path ih =>
    simp only [circuitOdds, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at big
    by_cases hr : R < c.rise
    · obtain ⟨d,hd,he,_⟩ := f.boundaries
      have hdpos : 0<d := by omega
      have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr) hdpos
      exact ⟨x, by simp [circuitValleys], by simpa [he] using h⟩
    · obtain ⟨v,hv,h⟩ := ih (by unfold circuitOdds; omega)
      exact ⟨v, by simp [circuitValleys, f.next_eq, hv], h⟩

/-- For twenty circuits a single high valley already saves the reciprocal needed
for the first large directed-denominator jump. -/
theorem twenty_circuit_bootstrap {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hm : cs.length ≤ 20) (hx : x ≠ 1) : 47468 ≤ circuitOdds cs := by
  have hK := lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1
  have floor := certified_valley_floor hp hne hx
  have pos := (circuit_log_gap hp hne (by decide) floor).1
  have cal : 0 < (665:ℝ)*Real.log 3-1054*Real.log 2 ∧
      20/(2:ℝ)^20 ≤ logGap 485 306 ∧
      0 < (31867:ℝ)*Real.log 3-50508*Real.log 2 ∧
      19/(2:ℝ)^20 + 1/(2^49-1:ℝ) ≤ logGap 24727 15601 := by
    obtain ⟨l2,u2⟩ := scaled_log_two
    obtain ⟨l3,u3⟩ := scaled_log_three
    norm_num [logGap,log2Floor,log3Floor,scale] at l2 u2 l3 u3 ⊢
    exact ⟨by linarith only [l3,u2], by linarith only [l2,u3],
      by linarith only [l3,u2], by linarith only [l2,u3]⟩
  have stage : 971 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=1054) (q:=665) (P:=485) (Q:=306) (by decide) hK
      (by decide) cal.1 pos
    apply (reciprocal_gap_le_of_floor hp hne (by decide) floor).trans_le
    apply le_trans _ cal.2.1
    have bound : (cs.length:ℝ) / (2:ℝ)^20 ≤ 20/(2:ℝ)^20 := by
      gcongr
      exact_mod_cast hm
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using bound
  obtain ⟨v,hv,high⟩ := high_valley (R:=48) hp (by omega)
  have sum := reciprocal_list_high (N:=2^20) (T:=2^49-1) (by decide) (by decide) floor hv
    (by omega)
  have lv : (circuitValleys x cs).length = cs.length := by
    clear * - cs x
    induction cs generalizing x with
    | nil => rfl
    | cons c cs ih => simp [circuitValleys, ih]
  have len : ((circuitValleys x cs).length:ℝ) ≤ 20 := by rw [lv]; exact_mod_cast hm
  apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=24727) (Q:=15601) (by decide) hK
    (by decide) cal.2.2.1 pos
  apply (individual_reciprocal_gap hp hne).trans_le
  apply le_trans _ cal.2.2.2
  norm_num at sum ⊢
  linarith only [len,sum]

private theorem nineteen_calibration :
    0 < (31867:ℝ)*Real.log 3-50508*Real.log 2 ∧ 19/(2:ℝ)^20 ≤ logGap 24727 15601 ∧
    19/(2:ℝ)^21 ≤ logGap 75235 47468 ∧
    0 < (111202:ℝ)*Real.log 3-176251*Real.log 2 ∧ 19/(2:ℝ)^23 ≤ logGap 125743 79335 ∧
    0 < (10590737:ℝ)*Real.log 3-16785921*Real.log 2 ∧ 19/(2:ℝ)^29 ≤ logGap 301994 190537 ∧
    0 < (2180796053156940756896192173706:ℝ)*Real.log 3-3456479965974452268626125476129*Real.log 2 ∧
    (2180796053156940756896192173706:ℝ)*(19/((2:ℝ)^128-1)) +
      (35*10^30:ℝ)*(2180796053156940756896192173706*Real.log 3-
        3456479965974452268626125476129*Real.log 2) ≤ Real.log 2 := by
  obtain ⟨l2,u2⟩ := scaled_log_two
  obtain ⟨l3,u3⟩ := scaled_log_three
  norm_num [logGap,log2Floor,log3Floor,scale] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Two-rise certificates sharpen the initial height chain through nineteen circuits. -/
theorem nineteen_circuit_lower_bound {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hm : cs.length ≤ 19) (hx : x ≠ 1) : 35*10^30 < circuitOdds cs := by
  have hK := lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1
  have floor := certified_valley_floor hp hne hx
  have pos := (circuit_log_gap hp hne (by decide) floor).1
  have gap {N : ℕ} (hN : 0 < N) (all : ∀ v ∈ circuitValleys x cs, N ≤ v) :
      logGap (circuitSteps cs) (circuitOdds cs) < 19/(N:ℝ) :=
    (reciprocal_gap_le_of_floor hp hne hN all).trans_le (by gcongr; exact_mod_cast hm)
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := nineteen_calibration
  have stage₁ : 47468 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=24727) (Q:=15601) (by decide) hK
      (by decide) a pos
    exact (gap (by decide) floor).trans_le (by norm_num at b ⊢; exact b)
  have stage₂ : 79335 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=75235) (Q:=47468) (by decide) hK
      (by decide) a pos
    exact (gap (by decide) (budget_floor hp hm (by omega) budget_21)).trans_le
      (by norm_num at c ⊢; exact c)
  have stage₃ : 190537 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=176251) (q:=111202) (P:=125743) (Q:=79335) (by decide) hK
      (by decide) d pos
    exact (gap (by decide) (budget_floor hp hm (by omega) budget_23)).trans_le
      (by norm_num at e ⊢; exact e)
  have stage₄ : 10781274 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=16785921) (q:=10590737) (P:=301994) (Q:=190537) (by decide) hK
      (by decide) f pos
    exact (gap (by decide) (budget_floor hp hm (by omega) budget_29)).trans_le
      (by norm_num at g ⊢; exact g)
  have weight {j : ℕ} (hj : j ≤ 19) : circuitChainWeight 65 41 j ≤ 10839*41^j := by
    interval_cases j <;> decide +kernel
  have high := rotated_valley_floor (B:=128) hp (by decide) (by decide) (by decide) (by decide)
    (weight hm) (by omega)
  have finalFloor : ∀ v ∈ circuitValleys x cs, 2^128-1 ≤ v := fun v hv => by
    have := high v hv; omega
  apply linear_gap_cutoff (q:=2180796053156940756896192173706) (p:=3456479965974452268626125476129)
    (by decide) hK pos (gap (by decide) finalFloor) h
  norm_num at i ⊢
  exact i


/-! ## Isolating the one possible low valley on twenty circuits -/

private theorem split_before_entry {x y w : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y)
    (hw : w ∈ circuitValleys x cs) : ∃ a b : List Circuit,
      cs = a++b ∧ b ≠ [] ∧ CircuitPath x a w ∧ CircuitPath w b y := by
  induction hp with
  | nil => simp [circuitValleys] at hw
  | @cons x y z c cs f path ih =>
    simp only [circuitValleys,f.next_eq,List.mem_cons] at hw
    rcases hw with eq | hw
    · subst w; exact ⟨[],c::cs,rfl,by simp,.nil _,.cons f path⟩
    · obtain ⟨a,b,rfl,hb,ha,hr⟩ := ih hw
      exact ⟨c::a,b,rfl,hb,.cons f ha,hr⟩

private theorem two_low_budget {B A K x y : ℕ} {a b : List Circuit}
    (f : CircuitPath x a y) (g : CircuitPath y b x) (ha : 0 < a.length) (hb : 0 < b.length)
    (length : a.length+b.length ≤ 20) (low : x < 2^B) (low' : y < 2^B)
    (budget : ArcBudget B 19 A) (short : B*67+A ≤ K) (balanced : 2*(B*270) ≤ K) :
    circuitOdds a+circuitOdds b ≤ K := by
  have eight : ArcBudget B 8 (B*67) := tail_budget B 8 67 (by intro j hj; interval_cases j <;> decide +kernel)
  have eleven : ArcBudget B 11 (B*270) := tail_budget B 11 270 (by intro j hj; interval_cases j <;> decide +kernel)
  by_cases a8 : a.length ≤ 8
  · have := eight f low a8
    have := budget g low' (by omega)
    omega
  by_cases b8 : b.length ≤ 8
  · have := eight g low' b8
    have := budget f low (by omega)
    omega
  have := eleven f low (by omega)
  have := eleven g low' (by omega)
  omega

private theorem valley_count (x : ℕ) (cs : List Circuit) : (circuitValleys x cs).length=cs.length := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => simp [circuitValleys,ih]

/-- If two low valleys would give too few total rises, rotation leaves at most one
exceptional reciprocal. This argument permits repeated visits to the same height. -/
private theorem one_low_window {B A K x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 20) (base : ∀ v ∈ circuitValleys x cs, 2^20 ≤ v)
    (hB : 20 ≤ B) (big : K < circuitOdds cs) (budget : ArcBudget B 19 A)
    (short : B*67+A ≤ K) (balanced : 2*(B*270) ≤ K) :
    logGap (circuitSteps cs) (circuitOdds cs) < 1/(2:ℝ)^20+19/(2:ℝ)^B := by
  by_cases all : ∀ v ∈ circuitValleys x cs, 2^B ≤ v
  · apply (reciprocal_gap_le_of_floor hp ne (by positivity) all).trans_le
    rw [Nat.cast_pow,Nat.cast_ofNat]
    have inverse := one_div_le_one_div_of_le (show 0 < (2:ℝ)^20 by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hB)
    have len : (cs.length:ℝ) / (2:ℝ)^B ≤ 20/(2:ℝ)^B := by gcongr; exact_mod_cast size
    rw [show (20:ℝ)=1+19 by norm_num,add_div] at len
    linarith only [inverse,len]
  · push Not at all
    obtain ⟨v,hv,low⟩ := all
    have first := base v hv
    obtain ⟨a,b,rfl,ha,hb⟩ := valley_split hp hv
    have path := append_path hb ha
    have stepEq : circuitSteps (a++b)=circuitSteps (b++a) := by simp [circuitSteps, add_comm]
    have oddEq : circuitOdds (a++b)=circuitOdds (b++a) := by simp [circuitOdds, add_comm]
    have len : (b++a).length ≤ 20 := by simpa only [List.length_append,add_comm] using size
    rw [stepEq,oddEq]
    rw [oddEq] at big
    cases shape : b++a with
    | nil => simp [shape,circuitOdds] at big
    | cons c t =>
      rw [shape] at path big len
      have gap := individual_reciprocal_gap path (by simp)
      cases path with
      | @cons _ u _ _ _ f tail =>
        have high : ∀ w ∈ circuitValleys u t, 2^B ≤ w := by
          intro w hw
          by_contra! lw
          obtain ⟨i,j,rfl,jne,head,last⟩ := split_before_entry tail hw
          have cut := two_low_budget (a:=c::i) (.cons f head) last (by simp)
            (List.length_pos_iff.mpr jne) (by simp only [List.length_cons, List.length_append] at len ⊢; omega) low lw budget short balanced
          have contrary : circuitOdds (c::(i++j)) ≤ K := by simpa [circuitOdds,add_assoc] using cut
          omega
        have head := one_div_le_one_div_of_le (show 0 < (2:ℝ)^20 by positivity)
          (show (2:ℝ)^20 ≤ v by exact_mod_cast first)
        have rem := reciprocal_list (N:=2^B) (by positivity) high
        rw [valley_count,Nat.cast_pow,Nat.cast_ofNat] at rem
        have lenR : (t.length:ℝ) ≤ 19 := by exact_mod_cast (show t.length ≤ 19 by simp only [List.length_cons] at len; omega)
        have sum := add_le_add head (rem.trans (div_le_div_of_nonneg_right lenR (by positivity)))
        exact gap.trans_le (by simpa [circuitValleys,f.next_eq] using sum)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
private theorem budget_twenty_29 : ArcBudget 29 20 147202 := by
  apply prepend_pair (B:=29) (M:=37) (H:=49) (m:=18) (A:=147167) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=49) (M:=62) (H:=83) (m:=16) (A:=147107) (by decide +kernel) (by decide +kernel) (by decide)
  apply prepend_pair (B:=83) (M:=93) (H:=136) (m:=14) (A:=147016) (by decide +kernel) (by decide +kernel) (by decide)
  exact tail_budget 136 14 1081 (by intro j hj; interval_cases j <;> decide +kernel)

/-- Unconditional finite cutoff for up to twenty maximal circuits. At two stages,
the reciprocal window permits one lower valley and uses sharper floors at the rest. -/
theorem twenty_circuit_lower_bound {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hm : cs.length ≤ 20) (hx : x ≠ 1) : 72722580972698292428980549124384 ≤ circuitOdds cs := by
  have hK := lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1
  have floor := certified_valley_floor hp hne hx
  have pos := (circuit_log_gap hp hne (by decide) floor).1
  have stage₁ := twenty_circuit_bootstrap hp hne hm hx
  have gap {N : ℕ} (hN : 0 < N) (all : ∀ v ∈ circuitValleys x cs, N ≤ v) :
      logGap (circuitSteps cs) (circuitOdds cs) < 20/(N:ℝ) :=
    (reciprocal_gap_le_of_floor hp hne hN all).trans_le (by gcongr; exact_mod_cast hm)
  have cal : 1/(2:ℝ)^20+19/(2:ℝ)^21 ≤ logGap 75235 47468 ∧
      1/(2:ℝ)^20+19/(2:ℝ)^23 ≤ logGap 125743 79335 ∧
      20/(2:ℝ)^29 ≤ logGap 301994 190537 ∧
      0 < (37451688512927616592938370649045:ℝ)*Real.log 3-
        59359521881679554191162820996351*Real.log 2 ∧
      20/((2:ℝ)^128-1) ≤ logGap 55903041915705101922536695520222 35270892459770675836042178475339 := by
    obtain ⟨l2,u2⟩ := scaled_log_two
    obtain ⟨l3,u3⟩ := scaled_log_three
    norm_num [logGap,log2Floor,log3Floor,scale] at l2 u2 l3 u3 ⊢
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [l2,u2,l3,u3]
  obtain ⟨a,_,_,b,_,c,_,_,_⟩ := nineteen_calibration
  have stage₂ : 79335 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=75235) (Q:=47468) (by decide) hK
      (by decide) a pos
    exact (one_low_window (K:=47467) hp hne hm floor (by decide) (by omega) budget_21
      (by decide) (by decide)).trans_le cal.1
  have stage₃ : 190537 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=176251) (q:=111202) (P:=125743) (Q:=79335) (by decide) hK
      (by decide) b pos
    exact (one_low_window (K:=79334) hp hne hm floor (by decide) (by omega) budget_23
      (by decide) (by decide)).trans_le cal.2.1
  have stage₄ : 10781274 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=16785921) (q:=10590737) (P:=301994) (Q:=190537) (by decide) hK
      (by decide) c pos
    exact (gap (by decide) (budget_floor hp hm (by omega) budget_twenty_29)).trans_le
      (by have := cal.2.2.1; norm_num at this ⊢; exact this)
  have weight {j : ℕ} (hj : j ≤ 20) : circuitChainWeight 65 41 j ≤ 17184*41^j := by
    interval_cases j <;> decide +kernel
  have high := rotated_valley_floor (B:=128) hp (by decide) (by decide) (by decide) (by decide)
    (weight hm) (by omega)
  have finalFloor : ∀ v ∈ circuitValleys x cs, 2^128-1 ≤ v := fun v hv => by
    have := high v hv; omega
  apply directed_gap_cutoff (p:=59359521881679554191162820996351) (q:=37451688512927616592938370649045)
    (P:=55903041915705101922536695520222) (Q:=35270892459770675836042178475339)
    (by decide +kernel) hK (by decide +kernel) cal.2.2.2.1 pos
  exact (gap (by decide) finalFloor).trans_le (by
    have := cal.2.2.2.2
    norm_num at this ⊢
    exact this)


/-! ## Axiom audit -/

#print axioms individual_reciprocal_gap
#print axioms reciprocal_gap_le_of_floor
#print axioms endpoint_coupling
#print axioms incoming_three_valuation
#print axioms adjacent_valuation
#print axioms one_fall_coupling
#print axioms one_fall_threshold
#print axioms one_fall_threshold_two
#print axioms five_cofactor_unbounded_successor
#print axioms one_fall_residue_table
#print axioms mersenne_unit_arc
#print axioms step_loss_identity
#print axioms step_loss_bounds
#print axioms arc_loss_identity
#print axioms arc_near_extremal_iff
#print axioms two_circuit_near_extremal_iff
#print axioms arc_loss_bounds
#print axioms near_arc_cost_budget
#print axioms doubled_log_equality_iff
#print axioms consecutive_doubled_equalities_root
#print axioms scanArc_spec
#print axioms conditionedCheck_iff
#print axioms conditioned_multi_rise
#print axioms conditioned_multi_rise_of_past
#print axioms scanArc_realizes
#print axioms conditionedCheck_paths_iff
#print axioms finite_growth_witnesses
#print axioms ghost_joint_row
#print axioms ghost_joint_exclusion
#print axioms ghost_measured_row
#print axioms ghost_joint_word_impossible
#print axioms ghost_four_circuit_row
#print axioms certified_valley_floor
#print axioms rotated_valley_floor
#print axioms directed_gap_cutoff
#print axioms linear_gap_cutoff
#print axioms fifteen_circuit_lower_bound
#print axioms twenty_circuit_bootstrap
#print axioms nineteen_circuit_lower_bound
#print axioms twenty_circuit_lower_bound

end Collatz.Wave4.CycleArcStability
