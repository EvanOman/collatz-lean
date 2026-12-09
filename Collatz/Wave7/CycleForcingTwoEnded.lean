import Collatz.Wave6.CycleForcingPrefixTwists

/-! Two finite ends of a proposed return, equal-slope carries, and periodic defects. -/

namespace Collatz.Wave7E

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E Collatz.Wave6E

private theorem trace_affine {w : List Bool} {x y : ℕ} (h : ghostTrace 1 w x y) :
    2 ^ w.length * y = ghostMul w * x + ghostSum w := by
  induction w generalizing x with
  | nil => simpa [ghostTrace, ghostMul, ghostSum] using h.symm
  | cons b w ih =>
    have eqn := ih h.2
    have parity := h.1
    cases b with
    | false =>
      change x % 2 = 0 at parity
      simp [ghostStep, parity] at eqn
      have : 2 * (x / 2) = x := by omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      grind
    | true =>
      change x % 2 = 1 at parity
      simp [ghostStep, parity] at eqn
      have : 2 * ((3*x+1) / 2) = 3*x+1 := by omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      grind

/-- A natural terminal predecessor above a chosen lower bound exists exactly when
the endpoint satisfies both the order condition and the ternary congruence. -/
theorem terminal_iff (w : List Bool) (R L : ℕ) :
    (∃ z, L ≤ z ∧ ghostTrace 1 w z R) ↔
    ghostSum w + ghostMul w * L ≤ 2 ^ w.length * R ∧
      2 ^ w.length * R ≡ ghostSum w [MOD ghostMul w] := by
  constructor
  · rintro ⟨z, hz, ht⟩
    rw [trace_affine ht]
    exact ⟨by simpa [Nat.add_comm] using
      Nat.add_le_add_right (Nat.mul_le_mul_left (ghostMul w) hz) (ghostSum w),
      by simp [Nat.ModEq, Nat.add_mod]⟩
  · rintro ⟨hle, hmod⟩
    have hC : ghostSum w ≤ 2 ^ w.length * R := by omega
    obtain ⟨z, eqn⟩ := (Nat.modEq_iff_exists_eq_add hC).mp hmod.symm
    have hpos : 0 < ghostMul w := by rw [ghostMul_eq]; positivity
    refine ⟨z, ?_, ghostTrace_of_equation _ 1 _ _ (by decide) (by simpa [Nat.add_comm] using eqn)⟩
    exact Nat.le_of_mul_le_mul_left (by omega : ghostMul w * L ≤ ghostMul w * z) hpos

/-- Two-ended compatibility at a fixed integer. The free middle can impose
additional conditions. The lower bound L is on the terminal input. -/
theorem two_ended_iff (u v : List Bool) (R U L : ℕ) :
    (2^71 ≤ R ∧ R ≤ U ∧ (∃ y, ghostTrace 1 u R y) ∧ ∃ z, L ≤ z ∧ ghostTrace 1 v z R) ↔
      2^71 ≤ R ∧ R ≤ U ∧ R % 2^u.length = leastLift u ∧
        ghostSum v + ghostMul v * L ≤ 2^v.length * R ∧
        2^v.length * R ≡ ghostSum v [MOD ghostMul v] := by
  rw [realizes_prefix_iff, terminal_iff]

/-- The minimum includes the input and each of the n outputs. -/
theorem minPrefix_iff (F n x : ℕ) :
    F ≤ minPrefix n x ↔ ∀ i ≤ n, F ≤ (ghostStep 1)^[i] x := by
  induction n generalizing x with
  | zero => simp [minPrefix]
  | succ n ih =>
    rw [minPrefix, le_min_iff, ih]
    constructor
    · rintro ⟨hx, h⟩ (_ | i) hi
      · exact hx
      · exact h _ (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

/-- A power-of-two lift gives a constructive family of long all-odd prefixes.
Every intermediate shortcut state is at least the initial one. -/
theorem odd_run (n m : ℕ) (hm : 0 < m) :
    ghostTrace 1 (List.replicate n true) (2^n*m-1) (3^n*m-1) ∧
      minPrefix n (2^n*m-1) = 2^n*m-1 := by
  induction n generalizing m with
  | zero => simp [minPrefix, ghostTrace]
  | succ n ih =>
    have hp : 0 < 2^n*m := by positivity
    have he : 2^(n+1)*m = 2*(2^n*m) := by rw [pow_succ]; ring
    have ho : (2^(n+1)*m-1)%2 = 1 := by rw [he]; omega
    have hs : ghostStep 1 (2^(n+1)*m-1) = 2^n*(3*m)-1 := by
      unfold ghostStep
      split_ifs with hx
      · omega
      rw [he]
      rw [show 2^n*(3*m) = 3*(2^n*m) by ring]
      omega
    obtain ⟨ht, hmin⟩ := ih (3*m) (by omega)
    rw [List.replicate_succ, ghostTrace, minPrefix, hs, hmin,
      show 3^(n+1)*m = 3^n*(3*m) by rw [pow_succ]; ring]
    refine ⟨⟨ho, ht⟩, min_eq_left ?_⟩
    rw [he, show 2^n*(3*m) = 3*(2^n*m) by ring]
    omega

private theorem orbit_trace (n x : ℕ) :
    ghostTrace 1 (orbitWord 1 n x) x ((ghostStep 1)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine ⟨?_, ih _⟩
    by_cases h : x % 2 = 1
    · simp [h]
    · simp [h]; omega

/-- Replay a chronological bit mask using natural shortcut steps. -/
private theorem mask_trace {n x y mask : ℕ}
    (hm : maskWord n mask = orbitWord 1 n x) (he : (ghostStep 1)^[n] x = y) :
    ghostTrace 1 (maskWord n mask) x y := hm ▸ he ▸ orbit_trace n x

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- The main signature admits independent integer traces on both ends.
The minimum on each segment includes all its intermediate states. -/
theorem main_two_ended :
    let R := 296052238360822362914422783
    let z := 1057054193446792833754646679475180544799245756458189
    let u := maskWord 650 0x131ea975b0cdbb2375f59fd9f734fcf9ae6aee0ebac53e3cd4f51d46ffb5c402615d9d93fef920fee38be2bafba37f7f4e9bd2a7a07adb4b8cb270e2f62d41f5de077fc61c4d835467fffffffffffffffff
    let v := maskWord 183 0x28522a2a445155249088a4452908aa90a5249548aa4a49
    2^71 ≤ R ∧ R ≤ 598175459583703669648434071 ∧
      u.count true = 401 ∧ v.count true = 64 ∧
      ghostTrace 1 u R 13412023632334240111444 ∧ ghostTrace 1 v z R ∧
      minPrefix 650 R = 13412023632334240111444 ∧ minPrefix 183 z = R := by
  dsimp only
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    mask_trace (by decide +kernel) (by decide +kernel),
    mask_trace (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- An all-odd prefix and an independently specified 64-odd terminal word.
The ternary division computes the natural predecessor without guessing it. -/
theorem long_two_ended :
    let R := 2^2049-1
    let v := maskWord 198 0x524508a11422a452a924a92888888a29222a9422852514911
    let z := (2^198*R-ghostSum v)/3^64
    2^71 ≤ R ∧ R ≤ 2^2140 ∧
      ghostTrace 1 (List.replicate 2049 true) R (3^2049-1) ∧ minPrefix 2049 R = R ∧
      v.count true = 64 ∧ ghostTrace 1 v z R ∧ minPrefix 198 z = R := by
  dsimp only
  obtain ⟨ht, hm⟩ := odd_run 2049 1 (by decide)
  simp only [Nat.mul_one] at ht hm
  exact ⟨by decide +kernel, by decide +kernel, ht, hm, by decide +kernel,
    mask_trace (by decide +kernel) (by decide +kernel), by decide +kernel⟩

end Collatz.Wave7E

namespace Collatz.Wave7E

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E

/-- Three distinct attainable digits give a primitive 75-step control with
reduced denominator 119. The first edge already prescribes the base factor. -/
theorem prescribed_carry_119 :
    let C := fun i : ℕ => [2075160832,76906660,18848191].getD i (0:ℤ)
    let c := fun i : ℕ => [0,60,9,0].getD i (0:ℤ)
    let starts : List ℕ := [256,7396,1327]
    let E := repetitionFactor 33554432 4782969 3
    (241777 : ℤ) ∣ C 0 - 33554432*c 1 ∧
      (∀ i : Fin 3, 33554432*c (i.val+1) = 4782969*c i.val + (C i.val-61894912)) ∧
      E = 1309266507366193 ∧ blockTotal 33554432 4782969 C 3 = E * 61894912 ∧
      Nat.gcd 61894912 (33554432 - 4782969) = 241777 ∧
      33554432 - 4782969 = (119 : ℕ) * 241777 ∧
      starts.map (fun x => ghostSum (orbitWord 119 25 x)) = [2075160832,76906660,18848191] ∧
      starts.map (fun x => (orbitWord 119 25 x).count true) = [14,14,14] ∧
      starts.map (fun x => (ghostStep 119)^[25] x) = [7396,1327,256] ∧
      controlCertificate 119 1 75 42 = true ∧
      (∀ i : Fin 75, i.val = 0 ∨ (ghostStep 119)^[i.val] 256 ≠ 256) := by decide +kernel

/-- With two distinct digits the smallest residual of the scan is 79.
The aligned control returns for the first time at 44 shortcut steps. -/
theorem prescribed_carry_79 :
    let C := fun i : ℕ => [13943882,1183823].getD i (0:ℤ)
    let c := fun i : ℕ => [0,3,0].getD i (0:ℤ)
    let starts : List ℕ := [26,263]
    let E := repetitionFactor 4194304 59049 2
    (52345 : ℤ) ∣ C 0 - 4194304*c 1 ∧
      (∀ i : Fin 2, 4194304*c (i.val+1) = 59049*c i.val + (C i.val-1360970)) ∧
      E = 4253353 ∧ blockTotal 4194304 59049 C 2 = E * 1360970 ∧
      Nat.gcd 1360970 (4194304 - 59049) = 52345 ∧
      4194304 - 59049 = (79 : ℕ) * 52345 ∧
      starts.map (fun x => ghostSum (orbitWord 79 22 x)) = [13943882,1183823] ∧
      starts.map (fun x => (orbitWord 79 22 x).count true) = [10,10] ∧
      starts.map (fun x => (ghostStep 79)^[22] x) = [263,26] ∧
      controlCertificate 79 1 44 20 = true ∧
      (∀ i : Fin 44, i.val = 0 ∨ (ghostStep 79)^[i.val] 26 ≠ 26) := by decide +kernel

open Collatz.Wave6E

/-- Test the floor *before* each step; the last output may be below the floor. -/
private def rayCheck (lo y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, k => x == y && k == 0
  | n+1, x, k => decide (lo ≤ x) && decide (x%2 ≤ k) &&
      rayCheck lo y n (ghostStep 1 x) (k-x%2)

private theorem ray_sound {lo y n x k : ℕ} (hc : rayCheck lo y n x k = true) :
    (ghostStep 1)^[n] x = y ∧ (orbitWord 1 n x).count true = k ∧
      ∀ i < n, lo ≤ (ghostStep 1)^[i] x := by
  induction n generalizing x k with
  | zero =>
    simp [rayCheck] at hc
    simp [hc, orbitWord]
  | succ n ih =>
    simp only [rayCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlo, hk⟩, hr⟩ := hc
    obtain ⟨he, hw, hs⟩ := ih hr
    refine ⟨by simpa [Function.iterate_succ_apply] using he, ?_, ?_⟩
    · by_cases h : x%2 = 1
      · simp [orbitWord, h, hw]; omega
      · have hz : x%2 = 0 := by omega
        simp [orbitWord, hw, hz]
    · rintro (_ | i) hi
      · exact hlo
      · exact hs _ (by omega)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
/-- Initial traces exclude all earlier floor drops, including at even shortcut phases. -/
theorem first_floor_drops :
    ∀ b ∈ ([(296052238360822362914422783,655,1257377215531335010448),
        (2^2049-1,17224,1991429551659795492862),
        (2^2051-1,17226,1991429551659795492862)] : List (ℕ × ℕ × ℕ)),
      (∀ i < b.2.1, 2^71 ≤ (ghostStep 1)^[i] b.1) ∧
        (ghostStep 1)^[b.2.1] b.1 = b.2.2 ∧ b.2.2 < 2^71 := by
  have cert {x n y k : ℕ} (h : rayCheck (2^71) y n x k = true) (drop : y < 2^71) :
      (∀ i < n, 2^71 ≤ (ghostStep 1)^[i] x) ∧ (ghostStep 1)^[n] x = y ∧ y < 2^71 :=
    ⟨(ray_sound h).2.2, (ray_sound h).1, drop⟩
  intro b hb
  simp only [List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | empty
  · exact cert (k:=402) (by decide +kernel) (by decide)
  · exact cert (k:=9619) (by decide +kernel) (by decide)
  · exact cert (k:=9619) (by decide +kernel) (by decide)
  · cases empty

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
/-- A 16,500-step actual integer prefix and a 200-step returning ending. -/
theorem extended_two_ended :
    let R := 2^2051-1
    let m := 55391269333512066681936631335433558181070125319141224856351770305
    let u := orbitWord 1 16500 R
    let v := maskWord 200 0x422888a22a952908a54228508a444524a908a515285088a511
    let z := (2^200*R-ghostSum v)/3^64
    2^71 ≤ R ∧ R ≤ 2^2140 ∧ 2^71 ≤ m ∧ u.count true = 9252 ∧ ghostTrace 1 u R m ∧ minPrefix 16500 R = m ∧
      v.count true = 64 ∧ ghostTrace 1 v z R ∧ minPrefix 200 z = R := by
  dsimp only
  let m := 55391269333512066681936631335433558181070125319141224856351770305
  have h := ray_sound (lo:=m) (y:=m) (n:=16500) (x:=2^2051-1) (k:=9252) (by decide +kernel)
  have ht := orbit_trace 16500 (2^2051-1)
  rw [h.1] at ht
  refine ⟨by decide +kernel, by decide +kernel, by decide, h.2.1, ht, ?_, by decide +kernel,
    mask_trace (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  apply Nat.le_antisymm
  · have all := (minPrefix_iff (minPrefix 16500 (2^2051-1)) _ _).mp le_rfl 16500 le_rfl
    rwa [h.1] at all
  · apply (minPrefix_iff _ _ _).mpr
    intro i hi
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact h.2.2 i lt
    · exact h.1.ge

end Collatz.Wave7E

-- Dual pulse section

namespace Collatz.Wave7E.Pulses

open Collatz.Wave5E Collatz.Wave6E

/-- The smaller integer L/G clears the reduced denominator precisely when G
divides the numerator. When the other components vanish modulo G and the
remaining multiplier is a unit, only the combined signed amplitude matters. -/
theorem dual_pulse_criterion (L G : ℕ) (N T W u v : ℤ) (hL : 0 < L) (hG : G ∣ L)
    (hT : (G : ℤ) ∣ T) (unit : IsCoprime (G : ℤ) W) (total : N = T + W*(u+v)) :
    L / L.gcd N.natAbs ∣ L / G ↔ (G : ℤ) ∣ u+v := by
  rw [Nat.div_dvd_div_iff_left hL (Nat.gcd_dvd_left ..) hG, Nat.dvd_gcd_iff,
    and_iff_right hG, ← Int.natCast_dvd_natCast, Int.dvd_natAbs, total,
    dvd_add_right hT, unit.dvd_mul_left_iff]

/-- Q is the part of the period 3p determinant left after dividing out D_p. -/
def q (A B : ℤ) (p : ℕ) := (A^p)^2 + A^p*B^p + (B^p)^2

def weight (A B : ℤ) (n j : ℕ) := A^j * B^(n-1-j)

/-- The opposite attainable changes are separated by p in a period of 3p.
Their combined multiplier has a full factor A^p-B^p, including Phi_p. -/
theorem opposite_pair (A B u : ℤ) (p a : ℕ) (hp : 1 < p) (ha : a < p) :
    let V := u*weight A B (3*p) a - u*weight A B (3*p) (a+p)
    let W := -u*A^a*B^(2*p-1-a)
    V = (A^p-B^p)*W ∧ A^(3*p)-B^(3*p) = (A^p-B^p)*q A B p ∧
      homogeneousPhi p A B ∣ V := by
  dsimp only
  have hv : u*weight A B (3*p) a-u*weight A B (3*p) (a+p) =
      (A^p-B^p)*(-u*A^a*B^(2*p-1-a)) := by
    simp only [weight, show 3*p-1-a = (2*p-1-a)+p by omega,
      show 3*p-1-(a+p) = 2*p-1-a by omega, pow_add]
    ring
  refine ⟨hv, ?_, ?_⟩
  · rw [Nat.mul_comm 3 p, pow_mul, pow_mul]
    unfold q
    ring
  · rw [hv, repetition_denominator A B p]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (homogeneousPhi_dvd_repetition (by omega) hp dvd_rfl A B) _) _

private abbrev s : ℕ := 18340740190704
private abbrev k : ℕ := 11571718688839
private abbrev r : ℕ := 3*1009*1013*1019

/-- A background marker every third block, with one insertion and one deletion
in each period 3p. The two exceptional block indices differ by p. -/
def flag (p a i : ℕ) : Bool :=
  if i%(3*p) = a then true else if i%(3*p) = a+p then false else decide (i%3 = (a+p)%3)

def labels (i : ℕ) : Bool × Bool × Bool := (flag 1009 0 i, flag 1013 1 i, flag 1019 2 i)

/-- Local numerator with independently attainable shifts at three separate ranks. -/
def digits (C u v w : ℤ) (i : ℕ) : ℤ :=
  C + (if (labels i).1 then u else 0) + (if (labels i).2.1 then v else 0) +
    (if (labels i).2.2 then w else 0)

private theorem flag_period (p a t i : ℕ) (ht : 3*p ∣ t) :
    flag p a (i+t) = flag p a i := by
  obtain ⟨v, rfl⟩ := ht
  unfold flag
  rw [Nat.add_mul_mod_self_left]
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Each coordinate has a unique pair of consecutive marks. A period must
therefore fix the starting residue of that pair in each of the three clocks. -/
theorem labels_period_iff (t : ℕ) : (∀ i, labels (i+t) = labels i) ↔ r ∣ t := by
  constructor
  · intro h
    have pair (p a b : ℕ) (hp : 0 < p) (hl : ∀ i, flag p a (i+t) = flag p a i)
        (h₁ : flag p a b = true) (h₂ : flag p a (b+1) = true)
        (uniq : ∀ n : Fin (3*p), flag p a (b+n.val) = true →
          flag p a (b+1+n.val) = true → n.val = 0) : 3*p ∣ t := by
      let n : Fin (3*p) := ⟨t%(3*p), Nat.mod_lt _ (by omega)⟩
      have move (i : ℕ) : flag p a (i+n.val) = flag p a (i+t) := by
        have ht : i+t = (i+n.val)+(3*p)*(t/(3*p)) := by
          dsimp [n]
          have := Nat.mod_add_div t (3*p)
          omega
        rw [ht, flag_period _ _ _ _ (dvd_mul_right ..)]
      exact Nat.dvd_of_mod_eq_zero (uniq n ((move b).trans ((hl b).trans h₁))
        ((move (b+1)).trans ((hl (b+1)).trans h₂)))
    have f := pair 1009 0 0 (by decide) (fun i => congrArg Prod.fst (h i))
      (by decide) (by decide) (by intro n; have := n.isLt; simp [flag]; omega)
    have g := pair 1013 1 0 (by decide) (fun i => congrArg (fun z => z.2.1) (h i))
      (by decide) (by decide) (by intro n; have := n.isLt; simp [flag]; omega)
    have u := pair 1019 2 1 (by decide) (fun i => congrArg (fun z => z.2.2) (h i))
      (by decide) (by decide) (by intro n; have := n.isLt; simp [flag]; omega)
    exact (show Nat.lcm (Nat.lcm (3*1009) (3*1013)) (3*1019) = r by decide) ▸
      Nat.lcm_dvd (Nat.lcm_dvd f g) u
  · intro h i
    unfold labels
    rw [flag_period 1009 0 t i (dvd_trans (by decide : 3*1009 ∣ r) h),
      flag_period 1013 1 t i (dvd_trans (by decide : 3*1013 ∣ r) h),
      flag_period 1019 2 t i (dvd_trans (by decide : 3*1019 ∣ r) h)]

/-- The shifted odd ranks are given globally. Only local ranks 1, 3 and 5 move,
each by at most one slot. -/
def shift (i : ℕ) : Fin 10 :=
  if (i%k = 1 ∧ (labels (i/k)).1) ∨ (i%k = 3 ∧ (labels (i/k)).2.1) ∨ (i%k = 5 ∧ (labels (i/k)).2.2) then 1 else 0

theorem rank_order (i : ℕ) : i*s/k + (shift i).val < (i+1)*s/k + (shift (i+1)).val := by
  have inc : i*s/k < (i+1)*s/k := by dsimp [s,k]; omega
  by_cases hm : i%k = 1 ∨ i%k = 3 ∨ i%k = 5
  · have skip : i*s/k+1 < (i+1)*s/k := by dsimp [s,k] at *; omega
    have bound : (shift i).val ≤ 1 := by unfold shift; split <;> decide
    omega
  · have zero : (shift i).val = 0 := by simp [shift, not_or.mp hm |>.1,
        not_or.mp (not_or.mp hm |>.2) |>.1, not_or.mp (not_or.mp hm |>.2) |>.2]
    omega

/-- Unrotated chronological odd positions. -/
def position (i : ℕ) := i*s/k+(shift i).val

private theorem cross_block (c i : ℕ) : (i+c*k)*s/k = i*s/k+c*s := by
  rw [Nat.add_mul, mul_right_comm c k s, Nat.add_mul_div_right _ _ (by decide : 0 < k)]

private theorem shift_components (i : ℕ) :
    (shift (i*k+1)).val = (if (labels i).1 then 1 else 0) ∧
    (shift (i*k+3)).val = (if (labels i).2.1 then 1 else 0) ∧
    (shift (i*k+5)).val = (if (labels i).2.2 then 1 else 0) := by
  have md (a : ℕ) (ha : a < k) : (i*k+a)%k = a := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have dv (a : ℕ) (ha : a < k) : (i*k+a)/k = i := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < k),
      Nat.div_eq_of_lt ha, Nat.zero_add]
  simp only [shift, md 1 (by decide), md 3 (by decide), md 5 (by decide), dv 1 (by decide),
    dv 3 (by decide), dv 5 (by decide)]
  rcases labels i with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide

/-- Closure and primitivity in odd-position coordinates. If a parity word were
an e-fold repetition, its length and weight would split as e*t and e*n, and the
chronological odd positions would translate by t after every n odd ranks. -/
theorem primitive_positions :
    (∀ i, position (i+r*k) = position i+r*s) ∧
    ∀ e t n : ℕ, 0 < e → e*t=r*s → e*n=r*k →
      (∀ i, position (i+n) = position i+t) → e=1 := by
  constructor
  · intro i
    have h := (labels_period_iff r).mpr dvd_rfl (i/k)
    have md : (i+r*k)%k = i%k := Nat.add_mul_mod_self_right ..
    have dv : (i+r*k)/k = i/k+r := Nat.add_mul_div_right _ _ (by decide)
    have sh : shift (i+r*k) = shift i := by simp only [shift, md, dv, h]
    rw [position, position, cross_block, sh]
    omega
  · intro e t n he ht hn rep
    have de : e ∣ Nat.gcd (r*s) (r*k) := Nat.dvd_gcd ⟨t, ht.symm⟩ ⟨n, hn.symm⟩
    have dg : Nat.gcd (r*s) (r*k) = r := by decide
    rw [dg] at de
    obtain ⟨c, hc⟩ := de
    have et : t = c*s := Nat.eq_of_mul_eq_mul_left he (by rw [ht,hc,Nat.mul_assoc])
    have en : n = c*k := Nat.eq_of_mul_eq_mul_left he (by rw [hn,hc,Nat.mul_assoc])
    have xs (i : ℕ) : (shift (i+c*k)).val = (shift i).val := by
      have z := rep i
      rw [position, position, et, en, cross_block] at z
      omega
    have dec (i a : ℕ) : (shift ((i+c)*k+a)).val = (shift (i*k+a)).val := by
      rw [show (i+c)*k+a = (i*k+a)+c*k by ring]
      exact xs _
    have pe : ∀ i, labels (i+c) = labels i := by
      intro i
      obtain ⟨u,v,w⟩ := shift_components i
      obtain ⟨x,y,z⟩ := shift_components (i+c)
      have h₁ := (x.symm.trans (dec i 1)).trans u
      have h₂ := (y.symm.trans (dec i 3)).trans v
      have h₃ := (z.symm.trans (dec i 5)).trans w
      have bit (a b : Bool) (hb : (if a then (1:ℕ) else 0) = (if b then 1 else 0)) : a = b := by
        cases a <;> cases b <;> simp_all
      exact Prod.ext (bit _ _ h₁) (Prod.ext (bit _ _ h₂) (bit _ _ h₃))
    have cr : 0 < c := by by_contra! hz; simp_all
    have le : r ≤ c := Nat.le_of_dvd cr ((labels_period_iff c).mp pe)
    have mul : e*c ≤ 1*c := by simpa only [one_mul, ← hc] using le
    exact le_antisymm (Nat.le_of_mul_le_mul_right mul cr) he

private theorem floor_of_gap {s₀ k₀ F b : ℕ} (hk : 0 < k₀) (hb : 3^k₀ ≤ 2^s₀)
    (gap : (2^s₀-3^k₀)*b ≤ 3^k₀) (budget : F*3072 ≤ k₀*b)
    (sh : ℕ → Fin 10) (o r₀ e : ℕ) :
    F*((2^s₀)^r₀-(3^k₀)^r₀) ≤ 2^e * Compression.rotatedNumerator s₀ k₀ sh o r₀ := by
  apply Compression.rotated_floor hk hb
  calc
    _ ≤ (k₀*b)*(2^s₀-3^k₀) := Nat.mul_le_mul_right _ budget
    _ = k₀*((2^s₀-3^k₀)*b) := by ac_rfl
    _ ≤ k₀*3^k₀ := Nat.mul_le_mul_left _ gap

/-- The all-phase lower bound applies to the actual two-pulse rank schedule. -/
theorem floor_witness (o e : ℕ) :
    2^77 * (((2:ℕ)^18340740190704)^r - (3^11571718688839)^r) ≤
      2^e * Compression.rotatedNumerator 18340740190704 11571718688839 shift o r :=
  floor_of_gap (s₀ := 18340740190704) (k₀ := 11571718688839) (F := 2^77) (b := 2^46) (by decide) Slope.target_gap.1.le Slope.target_gap.2.le
    (by decide +kernel) shift o r e


private def delta (p a : ℕ) (u : ℤ) (i : ℕ) :=
  (if i%(3*p) = a then u else 0) - (if i%(3*p) = a+p then u else 0)

private theorem total_sum (A B : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    blockTotal A B f n = ∑ j ∈ Finset.range n, weight A B n j * f j := by
  induction n with
  | zero => simp [blockTotal]
  | succ n ih =>
    rw [blockTotal, ih, Finset.mul_sum, Finset.sum_range_succ]
    simp only [weight, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [show n-j = (n-1-j)+1 by omega, pow_succ]
    ring

private theorem total_append (A B : ℤ) (f : ℕ → ℤ) (m n : ℕ) :
    blockTotal A B f (m+n) = B^n * blockTotal A B f m +
      A^m * blockTotal A B (fun i => f (m+i)) n := by
  induction n with
  | zero => simp [blockTotal]
  | succ n ih => rw [Nat.add_succ, blockTotal, ih, blockTotal, pow_add, pow_succ]; ring

private theorem diagonal (A B : ℤ) (f : ℕ → ℤ) (h n : ℕ)
    (per : ∀ i, f (h+i) = f i) (dvd : h ∣ n) :
    (A^h-B^h) * blockTotal A B f n = (A^n-B^n) * blockTotal A B f h := by
  obtain ⟨c, rfl⟩ := dvd
  have long (i : ℕ) : f (h*c+i) = f i := by
    induction c generalizing i with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, Nat.add_assoc, ih, per]
  have eqn := total_append A B f h (h*c)
  rw [Nat.add_comm h (h*c), total_append A B f (h*c) h] at eqn
  simp only [per, long] at eqn
  linear_combination -eqn

private theorem delta_short (A B u : ℤ) (p a : ℕ) (hp : 1 < p) (ha : a < p) :
    blockTotal A B (delta p a u) (3*p) =
      u*weight A B (3*p) a - u*weight A B (3*p) (a+p) := by
  rw [total_sum]
  have he (j : ℕ) (hj : j ∈ Finset.range (3*p)) :
      weight A B (3*p) j * delta p a u j =
        (if j = a then weight A B (3*p) j * u else 0) -
        (if j = a+p then weight A B (3*p) j * u else 0) := by
    simp only [delta, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), mul_sub, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib]
  simp [show a < 3*p by omega, show a+p < 3*p by omega]
  ring

private theorem one_channel (A B u : ℤ) (hab : B < A) (hb : 0 ≤ B)
    (p a n : ℕ) (hp : 1 < p) (ha : a < p) (period : 3*p ∣ n) :
    A^n-B^n ∣ q A B p * blockTotal A B (delta p a u) n := by
  have dg := diagonal A B (delta p a u) (3*p) n (by intro i; simp [delta]) period
  obtain ⟨v, df, _⟩ := opposite_pair A B u p a hp ha
  rw [delta_short A B u p a hp ha, v, df] at dg
  have nz : A^p-B^p ≠ 0 := sub_ne_zero.mpr (pow_lt_pow_left₀ hab hb (by omega : p ≠ 0)).ne'
  refine ⟨-u*A^a*B^(2*p-1-a), mul_left_cancel₀ nz ?_⟩
  linear_combination dg

private def background (p a : ℕ) (u : ℤ) (i : ℕ) : ℤ :=
  if i%3 = (a+p)%3 then u else 0

private theorem flag_split (p a : ℕ) (u : ℤ) (i : ℕ) (hp : 0 < p)
    (distinct : a%3 ≠ (a+p)%3) :
    (if flag p a i then u else 0) = background p a u i + delta p a u i := by
  have hmod : i%3 = (i%(3*p))%3 := (Nat.mod_mod_of_dvd i (dvd_mul_right ..)).symm
  by_cases h : i%(3*p) = a
  · simp [flag, delta, background, h, hp.ne', hmod.trans (congrArg (·%3) h), distinct]
  by_cases g : i%(3*p) = a+p
  · simp [flag, delta, background, g, hmod.trans (congrArg (·%3) g)]
  · simp [flag, delta, background, h, g]

private theorem total_add (A B : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    blockTotal A B (fun i => f i + g i) n = blockTotal A B f n + blockTotal A B g n := by
  simp [total_sum, mul_add, Finset.sum_add_distrib]

/-- The three signed pairs give a much smaller clearing multiple for the true
weighted numerator, even when factors of the short determinants overlap. -/
theorem clearing (A B C u v w : ℤ) (hab : B < A) (hb : 0 ≤ B) :
    A^r-B^r ∣ ((A^3-B^3) * q A B 1009 * q A B 1013 * q A B 1019) *
      blockTotal A B (digits C u v w) r := by
  let bg := fun i => C + background 1009 0 u i + background 1013 1 v i + background 1019 2 w i
  let L := (A^3-B^3) * q A B 1009 * q A B 1013 * q A B 1019
  have de : digits C u v w = fun i => ((bg i + delta 1009 0 u i) + delta 1013 1 v i) +
      delta 1019 2 w i := by
    funext i
    change C + (if flag 1009 0 i then u else 0) + (if flag 1013 1 i then v else 0) +
      (if flag 1019 2 i then w else 0) = _
    rw [flag_split 1009 0 u i (by decide) (by decide),
      flag_split 1013 1 v i (by decide) (by decide), flag_split 1019 2 w i (by decide) (by decide)]
    dsimp only [bg]
    ring
  change A^r-B^r ∣ L * _
  rw [de, total_add, total_add, total_add, mul_add, mul_add, mul_add]
  have lift {x y : ℤ} (hx : x ∣ L) (hy : A^r-B^r ∣ x*y) : A^r-B^r ∣ L*y :=
    hy.trans (mul_dvd_mul_right hx _)
  apply dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
  · exact periodic_component_clears A B bg 3 r (by intro i; simp [bg, background]) (by decide) L
      ⟨q A B 1009*q A B 1013*q A B 1019, by dsimp [L]; ring⟩
  · exact lift ⟨(A^3-B^3)*q A B 1013*q A B 1019, by dsimp [L]; ring⟩
      (one_channel A B u hab hb 1009 0 r (by decide) (by decide) (by decide))
  · exact lift ⟨(A^3-B^3)*q A B 1009*q A B 1019, by dsimp [L]; ring⟩
      (one_channel A B v hab hb 1013 1 r (by decide) (by decide) (by decide))
  · exact lift ⟨(A^3-B^3)*q A B 1009*q A B 1013, by dsimp [L]; ring⟩
      (one_channel A B w hab hb 1019 2 r (by decide) (by decide) (by decide))

private theorem q_three_more (A B : ℤ) (n : ℕ) (h : q A B 1 ∣ q A B n) :
    q A B 1 ∣ q A B (n+3) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨B^6*c+(A-B)*((A^n)^2*(A^3+B^3)+A^n*B^n*B^3), ?_⟩
  simp only [q, pow_one, pow_add] at hc ⊢
  linear_combination B^6 * hc

private theorem q_base_factor (A B : ℤ) (p : ℕ) (res : p%3=1 ∨ p%3=2) :
    q A B 1 ∣ q A B p := by
  have base : q A B 1 ∣ q A B (p%3) := by
    rcases res with one | two
    · simpa only [one] using (dvd_rfl : q A B 1 ∣ q A B 1)
    · rw [two]
      exact ⟨A^2-A*B+B^2, by unfold q; ring⟩
  have row (n : ℕ) : q A B 1 ∣ q A B (3*n+p%3) := by
    induction n with
    | zero => simpa only [Nat.mul_zero, Nat.zero_add] using base
    | succ n ih =>
      rw [show 3*(n+1)+p%3=(3*n+p%3)+3 by omega]
      exact q_three_more A B _ ih
  simpa only [Nat.div_add_mod] using row (p/3)

/-- In either nonzero residue class modulo three, the full divisor
G=(A^p-B^p)/(A-B) occurs both in the old cofactor F and in the paired
amplitude V. Its complementary factor H satisfies Q_p=Q_1 H. -/
theorem same_period_cofactor (A B u : ℤ) (p a : ℕ) (hab : B < A) (hb : 0 ≤ B)
    (hp : 1 < p) (ha : a < p) (res : p%3=1 ∨ p%3=2) :
    let G := (A^p-B^p)/(A-B)
    let F := (A^(3*p)-B^(3*p))/(A^3-B^3)
    let V := u*weight A B (3*p) a-u*weight A B (3*p) (a+p)
    ∃ H : ℤ, q A B p = q A B 1*H ∧ F = G*H ∧ G ∣ V := by
  dsimp only
  obtain ⟨H,hH⟩ := q_base_factor A B p res
  obtain ⟨hv,hd,_⟩ := opposite_pair A B u p a hp ha
  have nz : A-B ≠ 0 := sub_ne_zero.mpr hab.ne'
  have nz₃ : A^3-B^3 ≠ 0 := sub_ne_zero.mpr
    (pow_lt_pow_left₀ hab hb (by decide : (3:ℕ) ≠ 0)).ne'
  have cube : A^3-B^3 = (A-B)*q A B 1 := by unfold q; ring
  have den : A^(3*p)-B^(3*p) = (A^3-B^3)*(repetitionFactor A B p*H) := by
    rw [hd, repetition_denominator A B p, hH, cube]
    ring
  have geom : (A^p-B^p)/(A-B) = repetitionFactor A B p := by
    rw [repetition_denominator A B p, Int.mul_ediv_cancel _ nz]
  refine ⟨H,hH,?_,?_⟩
  · rw [den, Int.mul_ediv_cancel_left _ nz₃, geom]
  · rw [geom, hv, repetition_denominator A B p]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _

end Collatz.Wave7E.Pulses

namespace Collatz.Wave7E.Bridge

open Collatz.Wave5E Collatz.Wave6E Collatz.Wave7E.Pulses

local notation "K₇" => (11571718688839 : ℕ)
local notation "S₇" => (18340740190704 : ℕ)
private abbrev laps : ℕ := 3*1009*1013*1019

private def blockBase : ℤ :=
  ∑ a ∈ Finset.range K₇, (3:ℤ)^(K₇-1-a) * 2^(a*S₇/K₇)

private def coeff (a : ℕ) : ℤ := (3:ℤ)^(K₇-1-a) * 2^(a*S₇/K₇)

private theorem offset_split (j a : ℕ) (ha : a < K₇) :
    (3:ℤ)^(K₇-1-a) * 2^(a*S₇/K₇ + (shift (j*K₇+a)).val) =
      coeff a + (if a=1 then if (labels j).1 then coeff 1 else 0 else 0) +
      (if a=3 then if (labels j).2.1 then coeff 3 else 0 else 0) +
      (if a=5 then if (labels j).2.2 then coeff 5 else 0 else 0) := by
  have rem : (j*K₇+a)%K₇ = a := by
    rw [Nat.add_comm, Nat.mul_comm j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have idx : (j*K₇+a)/K₇ = j := by
    rw [Nat.add_comm, Nat.mul_comm j, Nat.add_mul_div_left _ _ (by decide : 0<K₇),
      Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [pow_add, ← mul_assoc]
  change coeff a * 2^(shift (j*K₇+a)).val = _
  simp only [shift, rem, idx]
  rcases eq_or_ne a 1 with h | h
  · subst a
    cases (labels j).1 <;> simp [mul_two]
  rcases eq_or_ne a 3 with g | g
  · subst a
    cases (labels j).2.1 <;> simp [mul_two]
  rcases eq_or_ne a 5 with u | u
  · subst a
    cases (labels j).2.2 <;> simp [mul_two]
  simp [h, g, u]

private theorem digits_sum (j : ℕ) :
    digits blockBase (coeff 1) (coeff 3) (coeff 5) j =
      ∑ a ∈ Finset.range K₇, (3:ℤ)^(K₇-1-a) * 2^(a*S₇/K₇+(shift (j*K₇+a)).val) := by
  rw [Finset.sum_congr rfl (fun a ha => offset_split j a (Finset.mem_range.mp ha))]
  simp only [Finset.sum_add_distrib, digits, blockBase, coeff, Finset.sum_ite_eq',
    Finset.mem_range, show 1 < K₇ by decide, show 3 < K₇ by decide, show 5 < K₇ by decide, ite_true]

private theorem weighted (A B : ℤ) (f : ℕ → ℤ) (r : ℕ) :
    blockTotal A B f r = ∑ j ∈ Finset.range r, B^(r-1-j)*(A^j*f j) := by
  induction r with
  | zero => simp [blockTotal]
  | succ r ih =>
    rw [blockTotal, ih, Finset.mul_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have jlt := Finset.mem_range.mp hj
    rw [show r-j = (r-1-j)+1 by omega, pow_succ]
    ring

private theorem regroup (s₀ k₀ r : ℕ) (hk : 0 < k₀) (sh : ℕ → Fin 10)
    (zero : (sh 0).val = 0) (f : ℕ → ℤ)
    (hf : ∀ j, f j = ∑ a ∈ Finset.range k₀, (3:ℤ)^(k₀-1-a)*2^(a*s₀/k₀+(sh (j*k₀+a)).val)) :
    blockTotal ((2^s₀ : ℕ) : ℤ) ((3^k₀ : ℕ) : ℤ) f r =
    (Compression.rotatedNumerator s₀ k₀ sh 0 r : ℤ) := by
  rw [weighted, Compression.rotatedNumerator]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hz : (j*k₀+a)*s₀/k₀ = j*s₀+a*s₀/k₀ := by
    rw [Nat.add_mul, mul_right_comm j k₀ s₀, Nat.add_comm (j*s₀*k₀),
      Nat.add_mul_div_right _ _ hk, Nat.add_comm]
  simp only [Compression.rotatedRank, Nat.zero_add, Nat.zero_mul, Nat.zero_div, zero,
    Nat.add_zero, Nat.sub_zero, hz, Nat.add_assoc, pow_add, Nat.mul_comm j s₀, pow_mul]
  ring

/-- The digit schedule used in the denominator calculation gives precisely
the chronological odd-position numerator used in the all-phase bound. -/
theorem numerator_identity (r : ℕ) :
    blockTotal ((2^S₇ : ℕ) : ℤ) ((3^K₇ : ℕ) : ℤ) (digits blockBase (coeff 1) (coeff 3) (coeff 5)) r =
    (Compression.rotatedNumerator S₇ K₇ shift 0 r : ℤ) :=
  regroup S₇ K₇ r (by decide) shift (by decide) _ digits_sum

/-- The old single-pulse cofactor at period 3p. -/
def oldFactor (A B p : ℕ) := (A^(3*p)-B^(3*p))/(A^3-B^3)

private theorem old_lower (A B n : ℕ) (h : B < A) :
    A^(3*n) ≤ oldFactor A B (n+1) := by
  have hab : B^3 < A^3 := Nat.pow_lt_pow_left h (by decide)
  rw [oldFactor, pow_mul, pow_mul, pow_mul, ← geom_sum₂_mul_of_ge hab.le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hab)]
  have term := Finset.single_le_sum (f := fun i => (A^3)^i * (B^3)^(n+1-1-i))
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  simpa only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] using term

private def qNat (A B p : ℕ) := (A^p)^2 + A^p*B^p + (B^p)^2

private theorem q_bound (A B p : ℕ) (ha : 1 < A) (h : B ≤ A) :
    qNat A B p ≤ A^(2*p+2) := by
  have he := Nat.pow_le_pow_left h p
  have h₁ : A^p*B^p ≤ (A^p)^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ he
  have h₂ := Nat.pow_le_pow_left he 2
  have h₃ : 3 ≤ A^2 := by nlinarith
  calc
    _ ≤ (A^p)^2 * 3 := by unfold qNat; omega
    _ ≤ (A^p)^2 * A^2 := Nat.mul_le_mul_left _ h₃
    _ = _ := by rw [← pow_mul, Nat.mul_comm p 2, ← pow_add]

private theorem compare_powers (A d D a b m n : ℕ) (ha : 1 < A)
    (small : d ≤ A^a) (large : A^b ≤ D) (exps : a*m < b*n) : d^m < D^n := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_left small m)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left large n)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_lt_pow_right ha exps

private theorem below_product (A d L a b : ℕ) (ha : 1 < A) (hd : d ≤ A^a)
    (exps : a < b) (hl : A^b ≤ L) : d < L :=
  hd.trans_lt ((Nat.pow_lt_pow_right ha exps).trans_le hl)

private theorem magnitude (A B N : ℕ) (ha : 1 < A) (hab : B < A)
    (clears : A^laps-B^laps ∣ ((A^3-B^3)*qNat A B 1009*qNat A B 1013*qNat A B 1019)*N) :
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d < oldFactor A B 1009 * oldFactor A B 1013 * oldFactor A B 1019 ∧
      d^20000000 < D^39 := by
  let D := A^laps-B^laps
  let L := (A^3-B^3)*qNat A B 1009*qNat A B 1013*qNat A B 1019
  have hD : 0 < D := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by decide))
  have posQ (p : ℕ) : 0 < qNat A B p := by unfold qNat; positivity
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by decide))) (posQ _)) (posQ _)) (posQ _)
  have hd : D/D.gcd N ∣ L := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_pos_of_pos_left _ hD), Nat.mul_comm]
    exact Nat.dvd_mul_gcd_iff_dvd_mul.mpr clears
  have upper : D/D.gcd N ≤ A^6091 := calc
    _ ≤ L := Nat.le_of_dvd hL hd
    _ ≤ A^3*A^(2*1009+2)*A^(2*1013+2)*A^(2*1019+2) := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le ..) (q_bound _ _ _ ha hab.le))
      (q_bound _ _ _ ha hab.le)) (q_bound _ _ _ ha hab.le)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  constructor
  · apply below_product A (D/D.gcd N) _ 6091 9114 ha upper (by decide)
    have bounds := Nat.mul_le_mul (Nat.mul_le_mul (old_lower A B 1008 hab)
      (old_lower A B 1012 hab)) (old_lower A B 1018 hab)
    rw [← pow_add, ← pow_add] at bounds
    simp only [Nat.reduceAdd, Nat.reduceMul] at bounds
    exact bounds
  · have raw : A^(laps-1) ≤ D := by
      change A^(laps-1) ≤ A^((laps-1)+1)-B^((laps-1)+1)
      rw [pow_succ, pow_succ]
      apply Nat.le_sub_of_add_le
      have hh := Nat.mul_le_mul_right B (Nat.pow_le_pow_left hab.le (laps-1))
      calc
        _ ≤ A^(laps-1)+A^(laps-1)*B := Nat.add_le_add_left hh _
        _ = A^(laps-1)*(B+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hab
    dsimp only [D] at upper raw
    exact compare_powers A ((A^laps-B^laps)/(A^laps-B^laps).gcd N) (A^laps-B^laps)
      6091 (laps-1) 20000000 39 ha upper raw (by decide)

private theorem transfer (A B N : ℕ) (ha : 1 < A) (hab : B < A)
    (C u v w : ℤ) (he : blockTotal A B (digits C u v w) laps = (N:ℤ)) :
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d < oldFactor A B 1009 * oldFactor A B 1013 * oldFactor A B 1019 ∧
      d^20000000 < D^39 := by
  apply magnitude A B N ha hab
  have cert := clearing (A:ℤ) B C u v w (by exact_mod_cast hab) (by exact_mod_cast Nat.zero_le B)
  rw [he] at cert
  exact_mod_cast (show ((A^laps-B^laps : ℕ) : ℤ) ∣
      (((A^3-B^3)*qNat A B 1009*qNat A B 1013*qNat A B 1019*N : ℕ):ℤ) by
    simpa only [Nat.cast_sub (Nat.pow_le_pow_left hab.le _), qNat, q, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_add] using cert)

private theorem on_signature (S K Y : ℕ) (hS : S ≠ 0) (gap : 3^K < (2:ℕ)^S)
    (C u v w : ℤ) (he : blockTotal ((2^S:ℕ):ℤ) ((3^K:ℕ):ℤ) (digits C u v w) laps = (Y:ℤ)) :
    let A := (2:ℕ)^S
    let B := (3:ℕ)^K
    let D := A^laps-B^laps
    let d := D / D.gcd Y
    d < oldFactor A B 1009 * oldFactor A B 1013 * oldFactor A B 1019 ∧ d^20000000 < D^39 :=
  transfer (2^S) (3^K) Y (Nat.one_lt_pow hS (by decide)) gap C u v w he

/-- For this one explicit high-floor orbit, the actual reduced denominator is
strictly below the old product and cancels over 99.999805 percent in log size. -/
theorem dual_denominator_witness :
    let A := (2:ℕ)^18340740190704
    let B := (3:ℕ)^11571718688839
    let N := Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 laps
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d < oldFactor A B 1009 * oldFactor A B 1013 * oldFactor A B 1019 ∧
      d^20000000 < D^39 :=
  on_signature 18340740190704 11571718688839 (Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 laps) (by decide) Slope.target_gap.1
    blockBase (coeff 1) (coeff 3) (coeff 5) (numerator_identity laps)

end Collatz.Wave7E.Bridge

#print axioms Collatz.Wave7E.terminal_iff
#print axioms Collatz.Wave7E.two_ended_iff
#print axioms Collatz.Wave7E.minPrefix_iff
#print axioms Collatz.Wave7E.odd_run
#print axioms Collatz.Wave7E.main_two_ended
#print axioms Collatz.Wave7E.long_two_ended
#print axioms Collatz.Wave7E.prescribed_carry_119
#print axioms Collatz.Wave7E.prescribed_carry_79
#print axioms Collatz.Wave7E.first_floor_drops
#print axioms Collatz.Wave7E.extended_two_ended
#print axioms Collatz.Wave7E.Pulses.dual_pulse_criterion
#print axioms Collatz.Wave7E.Pulses.same_period_cofactor
#print axioms Collatz.Wave7E.Pulses.opposite_pair
#print axioms Collatz.Wave7E.Pulses.labels_period_iff
#print axioms Collatz.Wave7E.Pulses.rank_order
#print axioms Collatz.Wave7E.Pulses.primitive_positions
#print axioms Collatz.Wave7E.Pulses.floor_witness
#print axioms Collatz.Wave7E.Pulses.clearing
#print axioms Collatz.Wave7E.Bridge.numerator_identity
#print axioms Collatz.Wave7E.Bridge.dual_denominator_witness
