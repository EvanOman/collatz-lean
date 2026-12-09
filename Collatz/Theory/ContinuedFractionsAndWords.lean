import Std

/-!
# Continued fractions and combinatorics on words

Exact arithmetic for finite convergents, mechanical words and finite dictionaries
of factors of one-sided infinite words. All indices begin at zero.
-/

namespace Collatz.Theory

/-! ## Convergents of a simple continued fraction

Indices start at zero, so the zeroth convergent is `a 0 / 1`.
The algebraic identities allow zero partial quotients. Order results assume
positive partial quotients after index zero.
-/

/-- Numerator of the convergent `[a 0; …, a n]`. -/
def cfNum (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | 1 => a 1 * a 0 + 1
  | n+2 => a (n+2) * cfNum a (n+1) + cfNum a n

/-- Denominator of the convergent `[a 0; …, a n]`. -/
def cfDen (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | 1 => a 1
  | n+2 => a (n+2) * cfDen a (n+1) + cfDen a n

theorem cfNum_recurrence (a : Nat → Nat) (n : Nat) :
    cfNum a (n+2) = a (n+2) * cfNum a (n+1) + cfNum a n := by rw [cfNum]

theorem cfDen_recurrence (a : Nat → Nat) (n : Nat) :
    cfDen a (n+2) = a (n+2) * cfDen a (n+1) + cfDen a n := by rw [cfDen]

/-- Consecutive convergents form a unimodular basis of the integer lattice. -/
theorem cf_determinant (a : Nat → Nat) (n : Nat) :
    (cfNum a (n+1) : Int) * cfDen a n - (cfNum a n : Int) * cfDen a (n+1) =
      (-1 : Int)^n := by
  induction n with
  | zero => simp [cfNum, cfDen]; grind only
  | succ n ih =>
    rw [cfNum_recurrence, cfDen_recurrence, Int.pow_succ]
    push_cast
    grind only

/-- The odd successor lies one cross-product unit above its even predecessor. -/
theorem cf_det_even (a : Nat → Nat) (k : Nat) :
    cfNum a (2*k+1) * cfDen a (2*k) = cfNum a (2*k) * cfDen a (2*k+1) + 1 := by
  have h := cf_determinant a (2*k)
  rw [Int.pow_mul] at h
  simp [Int.one_pow] at h
  omega

/-- The even successor lies one cross-product unit below its odd predecessor. -/
theorem cf_det_odd (a : Nat → Nat) (k : Nat) :
    cfNum a (2*k+1) * cfDen a (2*k+2) = cfNum a (2*k+2) * cfDen a (2*k+1) + 1 := by
  have h := cf_determinant a (2*k+1)
  rw [Int.pow_succ, Int.pow_mul] at h
  simp [Int.one_pow, Nat.add_assoc] at h
  omega

/-- Coprimality requires no positivity assumption on the coefficient stream. -/
theorem cf_coprime (a : Nat → Nat) (n : Nat) : Nat.gcd (cfNum a n) (cfDen a n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  · apply Nat.eq_one_of_dvd_one
    apply (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _)).mp
    rw [← cf_det_even]
    exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _
  · apply Nat.eq_one_of_dvd_one
    apply (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)).mp
    rw [← cf_det_odd]
    exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _

theorem cfDen_pos {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) (n : Nat) :
    0 < cfDen a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Nat.zero_lt_one
    | succ n =>
      cases n with
      | zero => exact ha 0
      | succ n =>
        rw [cfDen_recurrence]
        exact Nat.add_pos_right _ (ih n (by omega))

/-- Strict growth starts at index one. The first two denominators can both be one. -/
theorem cfDen_lt_succ {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) (n : Nat) :
    cfDen a (n+1) < cfDen a (n+2) := by
  have h := Nat.mul_le_mul_right (cfDen a (n+1)) (ha (n+1))
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  rw [cfDen_recurrence]
  have hp := cfDen_pos ha n
  omega

/-- Characterize the potentially exceptional comparison at index zero. -/
theorem cfDen_first_lt_iff (a : Nat → Nat) : cfDen a 0 < cfDen a 1 ↔ 1 < a 1 := by
  simp [cfDen]

theorem cfDen_le_succ {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) (n : Nat) :
    cfDen a n ≤ cfDen a (n+1) := by
  cases n with
  | zero => exact ha 0
  | succ n => exact Nat.le_of_lt (cfDen_lt_succ ha n)

/-- Strict denominator comparison for arbitrary indices, including index zero
when the first partial quotient after the integer part is at least two. -/
theorem cfDen_lt_of_lt {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) {i j : Nat}
    (hij : i < j) (hi : 0 < i ∨ 1 < a 1) : cfDen a i < cfDen a j := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hij
  clear hij
  induction d with
  | zero =>
    cases i with
    | zero => exact (cfDen_first_lt_iff a).mpr (hi.resolve_left (by decide))
    | succ i => exact cfDen_lt_succ ha i
  | succ d ih =>
    exact Nat.lt_of_lt_of_le ih (cfDen_le_succ ha _)

private theorem cf_two_step_det (a : Nat → Nat) (n : Nat) :
    (cfNum a (n+2) : Int) * cfDen a n - (cfNum a n : Int) * cfDen a (n+2) =
      a (n+2) * (-1 : Int)^n := by
  rw [← cf_determinant a n, cfNum_recurrence, cfDen_recurrence]
  push_cast
  grind only

theorem cf_even_increases {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) (k : Nat) :
    cfNum a (2*k) * cfDen a (2*k+2) < cfNum a (2*k+2) * cfDen a (2*k) := by
  have h := cf_two_step_det a (2*k)
  rw [Int.pow_mul] at h
  simp [Int.one_pow] at h
  have hp := ha (2*k+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hp
  omega

theorem cf_odd_decreases {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) (k : Nat) :
    cfNum a (2*k+3) * cfDen a (2*k+1) < cfNum a (2*k+1) * cfDen a (2*k+3) := by
  have h := cf_two_step_det a (2*k+1)
  rw [Int.pow_succ, Int.pow_mul] at h
  simp [Int.one_pow, Nat.add_assoc] at h
  have hp := ha (2*k+2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hp
  omega

private theorem cf_cross_trans {p q r s u v : Nat} (hq : 0 < q) (hv : 0 < v)
    (h₁ : p * s < r * q) (h₂ : r * v < u * s) : p * v < u * q := by
  apply Nat.lt_of_mul_lt_mul_right (a := s)
  calc
    p * v * s = (p*s) * v := by grind only
    _ < (r*q) * v := Nat.mul_lt_mul_of_pos_right h₁ hv
    _ = (r*v) * q := by grind only
    _ < (u*s) * q := Nat.mul_lt_mul_of_pos_right h₂ hq
    _ = (u*q) * s := by grind only

private def cfBefore (a : Nat → Nat) (i j : Nat) : Prop :=
  cfNum a i * cfDen a j < cfNum a j * cfDen a i

private theorem cfBefore_trans {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) {i j l : Nat}
    (h₁ : cfBefore a i j) (h₂ : cfBefore a j l) : cfBefore a i l :=
  cf_cross_trans (cfDen_pos ha i) (cfDen_pos ha l) h₁ h₂

/-- Every lower convergent lies below every upper convergent, independently of index order. -/
theorem cf_even_lt_odd {a : Nat → Nat} (ha : ∀ n, 0 < a (n+1)) (k l : Nat) :
    cfNum a (2*k) * cfDen a (2*l+1) < cfNum a (2*l+1) * cfDen a (2*k) := by
  change cfBefore a (2*k) (2*l+1)
  have adjacent (i : Nat) : cfBefore a (2*i) (2*i+1) := by
    unfold cfBefore
    rw [cf_det_even]
    omega
  by_cases h : k ≤ l
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    clear h
    induction d generalizing k with
    | zero => exact adjacent k
    | succ d ih =>
      apply cfBefore_trans ha (cf_even_increases ha k)
      have h₁ : 2*(k+1) = 2*k+2 := by omega
      have h₂ : k+1+d = k+(d+1) := by omega
      simpa only [h₁, h₂] using ih (k+1)
  · obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_lt (Nat.lt_of_not_ge h))
    clear h
    induction d generalizing l with
    | zero => exact adjacent l
    | succ d ih =>
      apply cfBefore_trans ha _ (cf_odd_decreases ha l)
      have h₁ : 2*(l+1)+1 = 2*l+3 := by omega
      have h₂ : l+1+d = l+(d+1) := by omega
      simpa only [h₁, h₂] using ih (l+1)

/-- First ten partial quotients of `log₂ 3`, starting with its integer part. -/
def log23Prefix : List Nat := [1, 1, 1, 2, 2, 3, 1, 5, 2, 23]

/-- Evaluate the finite prefix using the general continuants. The default is
outside the certified range and has no interpretation as a further digit. -/
def log23Convergent (i : Nat) : Nat × Nat :=
  let a := fun j => log23Prefix[j]?.getD 0
  (cfNum a i, cfDen a i)

/-- Exact values in order, including the convergent using the final digit 23. -/
theorem log23_convergents :
    (List.range 10).map log23Convergent =
      [(1,1), (2,1), (3,2), (8,5), (19,12), (65,41), (84,53), (485,306),
       (1054,665), (24727,15601)] := by decide

section
set_option exponentiation.threshold 26000

/-- Alternating power comparisons, accessible by the zero-based index. -/
theorem log23_convergent_brackets : ∀ i : Fin 10,
    let (p,q) := log23Convergent i
    if i.val % 2 = 0 then 2^p < 3^q else 3^q < 2^p := by decide

/-- The target lies inside each continued-fraction cylinder: the other endpoint
is the mediant with the predecessor, using the formal predecessor `1/0` at zero.
This also certifies the last digit of the finite prefix. -/
theorem log23_mediant_brackets : ∀ i : Fin 10,
    let (p,q) := log23Convergent i
    let (r,s) := if i.val = 0 then (1,0) else log23Convergent (i.val-1)
    if i.val % 2 = 0 then 3^(q+s) < 2^(p+r) else 2^(p+r) < 3^(q+s) := by decide

theorem log23_bracket_665_306 : 2^1054 < 3^665 ∧ 3^306 < 2^485 := by decide

end

/-! ## Unimodular brackets and best approximation of the second kind -/

/-- Every rational strictly inside a unimodular bracket has denominator at least the
sum of the endpoint denominators. -/
theorem farey_denominator_minimal {p q P Q A B : Nat}
    (hdet : P*q = p*Q + 1) (h₁ : p*B < A*q) (h₂ : A*Q < P*B) :
    q + Q ≤ B := by
  have h : (P*B - A*Q) * q + (A*q - p*B) * Q = B := by
    have e : (P*B*q + A*q*Q) = (A*Q*q + p*B*Q) + B := by
      calc
        P*B*q + A*q*Q = (P*q)*B + A*Q*q := by ac_rfl
        _ = _ := by rw [hdet, Nat.add_mul]; simp; ac_rfl
    have e₁ := Nat.sub_add_cancel (Nat.le_of_lt h₁)
    have e₂ := Nat.sub_add_cancel (Nat.le_of_lt h₂)
    have f := congrArg (· * q) e₂
    have g := congrArg (· * Q) e₁
    simp only [Nat.add_mul] at f g
    omega
  have l := Nat.mul_le_mul_right q (show 1 ≤ P*B - A*Q by omega)
  have r := Nat.mul_le_mul_right Q (show 1 ≤ A*q - p*B by omega)
  simpa using (h ▸ Nat.add_le_add l r : 1*q + 1*Q ≤ B)

/-- The mediant is inside the bracket, so the denominator bound is attained. -/
theorem farey_mediant_inside {p q P Q : Nat} (hdet : P*q = p*Q + 1) :
    p*(q+Q) < (p+P)*q ∧ (p+P)*Q < P*(q+Q) := by
  simp only [Nat.mul_add, Nat.add_mul, hdet]
  omega

/-- Integer coordinates of a competitor in a pair of determinant ±1.
For a positive denominator below the second denominator, its first coordinate
is nonzero and the second is zero or has the opposite sign. -/
private theorem bracket_coordinates {p q P Q A B : Int}
    (hd : P*q - p*Q = 1 ∨ P*q - p*Q = -1)
    (hq : 0 < q) (hb : 0 < B) (hlt : B < Q) :
    ∃ u v : Int, A = u*p + v*P ∧ B = u*q + v*Q ∧
      ((1 ≤ u ∧ v ≤ 0) ∨ (u ≤ -1 ∧ 0 ≤ v)) := by
  have basis : ∃ u v : Int, A = u*p + v*P ∧ B = u*q + v*Q := by
    rcases hd with hd | hd
    · refine ⟨P*B-A*Q, A*q-p*B, ?_, ?_⟩
      · calc A = A*(P*q-p*Q) := by rw [hd]; simp
             _ = _ := by grind only [Int.sub_mul, Int.mul_sub]
      · calc B = B*(P*q-p*Q) := by rw [hd]; simp
             _ = _ := by grind only [Int.sub_mul, Int.mul_sub]
    · refine ⟨A*Q-P*B, p*B-A*q, ?_, ?_⟩
      · calc A = -(A*(P*q-p*Q)) := by rw [hd]; simp
             _ = _ := by grind only [Int.sub_mul, Int.mul_sub]
      · calc B = -(B*(P*q-p*Q)) := by rw [hd]; simp
             _ = _ := by grind only [Int.sub_mul, Int.mul_sub]
  obtain ⟨u,v,hA,hB⟩ := basis
  refine ⟨u,v,hA,hB,?_⟩
  by_cases hu : 0 < u
  · left
    refine ⟨by omega, ?_⟩
    apply Classical.byContradiction
    intro hv
    have h₁ := Int.mul_nonneg (Int.le_of_lt hu) (Int.le_of_lt hq)
    have h₂ := Int.mul_le_mul_of_nonneg_right (show 1 ≤ v by omega) (show 0 ≤ Q by omega)
    simp only [Int.one_mul] at h₂
    omega
  · have hv : 0 < v := by
      apply Classical.byContradiction
      intro hv
      have h₁ := Int.mul_nonpos_of_nonpos_of_nonneg (show u ≤ 0 by omega) (by omega : 0 ≤ q)
      have h₂ := Int.mul_nonpos_of_nonpos_of_nonneg (show v ≤ 0 by omega) (by omega : 0 ≤ Q)
      omega
    have h₂ := Int.mul_le_mul_of_nonneg_right (show 1 ≤ v by omega) (show 0 ≤ Q by omega)
    simp only [Int.one_mul] at h₂
    right
    by_cases hh : u = 0
    · simp [hh] at hB; omega
    · omega

/-- Best approximation for any closed half-plane specified by an additive
positive cone. For the cone `qx - p ≥ 0`, the conclusion says that
`|B*x - A| ≥ |q*x - p|` when the first endpoint is on the positive side.
Reflect the cone to handle the other orientation. -/
theorem unimodular_best_approximation (C : Int → Int → Prop)
    (zero : C 0 0)
    (add : ∀ {a b c d}, C a b → C c d → C (a+c) (b+d))
    {p q P Q A B : Int} (hd : P*q - p*Q = 1 ∨ P*q - p*Q = -1)
    (hq : 0 < q) (hb : 0 < B) (hlt : B < Q)
    (h₁ : C p q) (h₂ : C (-P) (-Q)) :
    C (A-p) (B-q) ∨ C (-A-p) (-B-q) := by
  have scale {x y : Int} (h : C x y) (k : Nat) : C (k*x) (k*y) := by
    induction k with
    | zero => simpa using zero
    | succ k ih => simpa [Int.add_mul] using add ih h
  have combine (c d : Nat) := add (scale h₁ c) (scale h₂ d)
  obtain ⟨u,v,hA,hB,hs⟩ := bracket_coordinates hd hq hb hlt (A := A)
  rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · left
    have h := combine (u-1).toNat (-v).toNat
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
    grind only
  · right
    have h := combine (-u-1).toNat v.toNat
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
    grind only

/-- For the rational target `r/s`, compare the (commonly scaled) absolute
second-kind errors `|q*r-p*s|` exactly in the integers. -/
theorem rational_bracket_best_approximation {p q P Q A B r s : Int}
    (hd : P*q-p*Q = 1 ∨ P*q-p*Q = -1) (hq : 0 < q) (hb : 0 < B) (hlt : B < Q)
    (bracket : (p*s ≤ q*r ∧ Q*r ≤ P*s) ∨ (q*r ≤ p*s ∧ P*s ≤ Q*r)) :
    (q*r-p*s).natAbs ≤ (B*r-A*s).natAbs := by
  have lower (x y : Int) (hl : p*y ≤ q*x) (hu : Q*x ≤ P*y) :
      (q*x-p*y).natAbs ≤ (B*x-A*y).natAbs := by
    have h := unimodular_best_approximation (fun a b => a*y ≤ b*x)
      (by simp) (fun h h' => by simp only [Int.add_mul]; omega)
      (A := A) hd hq hb hlt hl (by simp only [Int.neg_mul]; omega)
    simp only [Int.sub_mul, Int.neg_mul] at h
    omega
  rcases bracket with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · exact lower r s hl hu
  · have hh := lower (-r) (-s) (by simp only [Int.mul_neg]; omega)
        (by simp only [Int.mul_neg]; omega)
    simp only [Int.mul_neg] at hh
    omega

-- Clearing the denominators of a signed power comparison recovers a natural inequality.
private theorem powerCut_diff {n d : Nat} (hn : 0 < n) (hd : 0 < d)
    (a b i j : Nat) :
    (n : Rat)^((a : Int)-i) ≤ (d : Rat)^((b : Int)-j) ↔ n^a*d^j ≤ d^b*n^i := by
  have hn' : 0 < (n : Rat) := Rat.natCast_lt_natCast.mpr hn
  have hd' : 0 < (d : Rat) := Rat.natCast_lt_natCast.mpr hd
  let M := (n : Rat)^(i : Int) * (d : Rat)^(j : Int)
  have hp : 0 < M := Rat.mul_pos (Rat.zpow_pos hn') (Rat.zpow_pos hd')
  have cancel {x y : Rat} : x ≤ y ↔ x*M ≤ y*M :=
    ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp),
     fun h => Rat.le_of_mul_le_mul_right h hp⟩
  rw [cancel, ← Rat.natCast_le_natCast]
  simp only [Rat.natCast_mul, Rat.natCast_pow]
  have oneSide {z : Rat} (hz : 0 < z) (a i : Nat) :
      z^((a : Int)-i) * z^(i : Int) = z^a := by
    rw [← Rat.zpow_add (Rat.ne_of_gt hz), Int.sub_add_cancel, Rat.zpow_natCast]
  dsimp only [M]
  rw [← Rat.mul_assoc, oneSide hn', Rat.mul_comm ((n : Rat)^(i : Int)),
    ← Rat.mul_assoc, oneSide hd']
  rfl

private theorem powerCut_add {n d : Nat} (hn : 0 < (n : Rat)) (hd : 0 < (d : Rat))
    {a b c e : Int} (h : (n : Rat)^a ≤ (d : Rat)^b) (h' : (n : Rat)^c ≤ (d : Rat)^e) :
    (n : Rat)^(a+c) ≤ (d : Rat)^(b+e) := by
  rw [Rat.zpow_add (Rat.ne_of_gt hn), Rat.zpow_add (Rat.ne_of_gt hd)]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.zpow_pos hn)))
    (Rat.mul_le_mul_of_nonneg_left h' (Rat.le_of_lt (Rat.zpow_pos hd)))

/-- Opposite weak power inequalities at the two endpoints of a bracket. -/
def PowerBracket (n d p q P Q : Nat) : Prop :=
  (n^p ≤ d^q ∧ d^Q ≤ n^P) ∨ (d^q ≤ n^p ∧ n^P ≤ d^Q)

/-- Compare absolute logarithmic errors using only natural products. The four
arguments are positive in the approximation API. This compares
`max(a,b)/min(a,b)` with `max(x,y)/min(x,y)`. -/
def MultiplicativeErrorLE (a b x y : Nat) : Prop :=
  max a b * min x y ≤ min a b * max x y

private theorem ratioBound {lo hi x y : Nat} (h : lo ≤ hi)
    (e : hi*x ≤ lo*y ∨ hi*y ≤ lo*x) : MultiplicativeErrorLE lo hi x y := by
  unfold MultiplicativeErrorLE
  rw [Nat.max_eq_right h, Nat.min_eq_left h]
  rcases e with e | e
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left ..))
      (Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.le_max_right ..)))
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right ..))
      (Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))

/-- Best approximation of the second kind for `log_n d`, using just powers.
Either endpoint may be the lower one. A competitor of positive denominator
strictly below `Q` has multiplicative error at least that of `p/q`. -/
theorem power_bracket_best_approximation {n d p q P Q A B : Nat}
    (hn : 0 < n) (hd : 0 < d)
    (det : (P : Int)*q - (p : Int)*Q = 1 ∨ (P : Int)*q - (p : Int)*Q = -1)
    (hq : 0 < q) (hb : 0 < B) (hlt : B < Q)
    (bracket : PowerBracket n d p q P Q) :
    MultiplicativeErrorLE (n^p) (d^q) (n^A) (d^B) := by
  let C (a b : Int) := (n : Rat)^a ≤ (d : Rat)^b
  have hz : C 0 0 := by simp [C]
  have add {a b c e} : C a b → C c e → C (a+c) (b+e) :=
    powerCut_add (Rat.natCast_lt_natCast.mpr hn) (Rat.natCast_lt_natCast.mpr hd)
  have pos (a b : Nat) : C a b ↔ n^a ≤ d^b := by
    simpa [C] using powerCut_diff hn hd a b 0 0
  have neg (a b : Nat) : C (-a) (-b) ↔ d^b ≤ n^a := by
    simpa [C] using powerCut_diff hn hd 0 0 a b
  have den := unimodular_best_approximation (p := (p : Int)) (q := (q : Int))
    (P := (P : Int)) (Q := (Q : Int)) (A := (A : Int)) (B := (B : Int))
  rcases bracket with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · apply ratioBound hl
    have h := den C hz (@add) det (by omega) (by omega) (by omega)
      ((pos ..).mpr hl) ((neg ..).mpr hr)
    rcases h with h | h
    · left
      simpa [Nat.mul_comm] using (powerCut_diff hn hd A B p q).mp h
    · right
      have hh : C (-(↑(A+p) : Int)) (-(↑(B+q) : Int)) := by
        simpa [Int.neg_add, Int.sub_eq_add_neg] using h
      simpa [Nat.pow_add, Nat.mul_comm] using (neg ..).mp hh
  · rw [MultiplicativeErrorLE, Nat.max_comm, Nat.min_comm (n^p)]
    apply ratioBound hl
    have h := den (fun a b => C (-a) (-b)) (by simpa using hz)
      (fun h h' => by simpa [Int.neg_add] using add h h')
      det (by omega) (by omega) (by omega) ((neg ..).mpr hl) (by simpa using (pos ..).mpr hr)
    rcases h with h | h
    · right
      simp only [Int.neg_sub] at h
      simpa [Nat.mul_comm] using (powerCut_diff hn hd p q A B).mp h
    · left
      have hh : C (↑(A+p) : Int) (↑(B+q) : Int) := by
        simpa [Int.sub_eq_add_neg, Int.neg_add] using h
      simpa [Nat.pow_add, Nat.mul_comm] using (pos ..).mp hh

/-- Apply the power criterion directly to two successive convergents. The competitor bounds
imply positivity of the second denominator. -/
theorem cf_power_best_approximation (a : Nat → Nat) (i : Nat) {n d A B : Nat}
    (hn : 0 < n) (hd : 0 < d) (hq : 0 < cfDen a i) (hb : 0 < B) (hlt : B < cfDen a (i+1))
    (bracket : PowerBracket n d (cfNum a i) (cfDen a i) (cfNum a (i+1)) (cfDen a (i+1))) :
    MultiplicativeErrorLE (n^cfNum a i) (d^cfDen a i) (n^A) (d^B) := by
  apply power_bracket_best_approximation hn hd _ hq hb hlt bracket
  rw [cf_determinant]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
  · simp [Int.pow_mul, Int.one_pow]
  · simp [Int.pow_succ, Int.pow_mul, Int.one_pow]

/-- Every certified adjacent pair supplies a best approximation to `log₂ 3`.
The restriction `i+1 < 10` keeps both endpoints within the given prefix. -/
theorem log23_best_approximation (i : Nat) (hi : i+1 < 10) {A B : Nat}
    (hb : 0 < B) (hlt : B < (log23Convergent (i+1)).2) :
    MultiplicativeErrorLE (2^(log23Convergent i).1) (3^(log23Convergent i).2) (2^A) (3^B) := by
  let a (j : Nat) := log23Prefix[j]?.getD 0
  have pos : ∀ j : Fin 10, 0 < (log23Convergent j).2 := by decide
  apply cf_power_best_approximation a i (by decide) (by decide) (pos ⟨i, by omega⟩) hb hlt
  have left := log23_convergent_brackets ⟨i, by omega⟩
  have right := log23_convergent_brackets ⟨i+1,hi⟩
  change PowerBracket 2 3 (log23Convergent i).1 (log23Convergent i).2
    (log23Convergent (i+1)).1 (log23Convergent (i+1)).2
  by_cases he : i % 2 = 0
  · simp only [he, ite_true, show (i+1) % 2 ≠ 0 by omega, ite_false] at left right
    exact Or.inl ⟨Nat.le_of_lt left, Nat.le_of_lt right⟩
  · simp only [he, ite_false, show (i+1) % 2 = 0 by omega, ite_true] at left right
    exact Or.inr ⟨Nat.le_of_lt left, Nat.le_of_lt right⟩

/-! ## Factors of a one-sided infinite word -/

/-- The `n` letters beginning at offset `i`, in reading order. -/
def factor (w : Nat → α) (i n : Nat) : List α :=
  List.ofFn fun j : Fin n => w (i + j.val)

@[simp] theorem factor_length (w : Nat → α) (i n : Nat) :
    (factor w i n).length = n := List.length_ofFn

@[simp] theorem factor_getElem (w : Nat → α) (i n j : Nat) (hj : j < (factor w i n).length) :
    (factor w i n)[j] = w (i + j) := List.getElem_ofFn hj

/-- Enumerate the letters of a factor by their offsets from its start. -/
theorem factor_eq_range_map (w : Nat → α) (i n : Nat) :
    factor w i n = (List.range n).map (fun j => w (i+j)) := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp

theorem factor_eq_iff {w : Nat → α} {i j n : Nat} :
    factor w i n = factor w j n ↔ ∀ k < n, w (i + k) = w (j + k) := by
  constructor
  · intro h k hk
    have h₁ : k < (factor w i n).length := by simpa using hk
    simpa using List.getElem_of_eq h h₁
  · intro h
    apply List.ext_getElem (by simp)
    intro k hi _
    simpa using h k (by simpa using hi)

theorem factor_succ (w : Nat → α) (i n : Nat) :
    factor w i (n+1) = w i :: factor w (i+1) n := by
  simp [factor, List.ofFn_succ, Nat.add_assoc, Nat.add_comm 1]

theorem factor_take (w : Nat → α) (i : Nat) {m n : Nat} (hm : m ≤ n) :
    (factor w i n).take m = factor w i m := by
  apply List.ext_getElem (by simp [Nat.min_eq_left hm])
  intro j _ _
  simp [List.getElem_take]

/-- A covering dictionary; duplicates and unused entries are allowed. -/
def HasFactorBound (w : Nat → α) (n B : Nat) : Prop :=
  ∃ D : List (List α), D.length ≤ B ∧ ∀ i, factor w i n ∈ D

/-- Convert a dictionary of indexed factors, as used by parity-trajectory words. -/
theorem hasFactorBound_of_fin_dictionary {w : Nat → α} {n B : Nat}
    (D : List (Fin n → α)) (hlen : D.length ≤ B)
    (hcover : ∀ i, (fun j : Fin n => w (i+j.val)) ∈ D) : HasFactorBound w n B := by
  refine ⟨D.map List.ofFn, by simpa using hlen, fun i => ?_⟩
  exact List.mem_map.mpr ⟨_, hcover i, rfl⟩

/-- A period of the suffix beginning at `s`. -/
def PeriodicFrom (w : Nat → α) (s p : Nat) : Prop :=
  ∀ j, w (s+j+p) = w (s+j)

/-- Periodicity from the first letter with a positive period. -/
def IsPeriodic (w : Nat → α) : Prop := ∃ p, 0 < p ∧ PeriodicFrom w 0 p

/-- Periodicity after a finite prefix, with a positive period. -/
def EventuallyPeriodic (w : Nat → α) : Prop := ∃ s p, 0 < p ∧ PeriodicFrom w s p

/-- Among the first `B+1` starts, two factors coincide when a dictionary has size `B`. -/
theorem pigeonhole_repeated_factor {w : Nat → α} {n B : Nat} (h : HasFactorBound w n B) :
    ∃ i j, i < j ∧ j ≤ B ∧ factor w i n = factor w j n := by
  obtain ⟨D, hlen, hcov⟩ := h
  apply Classical.byContradiction
  intro hn
  let fs := List.ofFn fun i : Fin (B+1) => factor w i.val n
  have nd : fs.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have hj' : j < B+1 := by simpa [fs] using hj
    exact hn ⟨i, j, hij, by omega, by simpa only [fs, List.getElem_ofFn] using he⟩
  have sub : fs ⊆ D := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hcov _
  have hbig : B+1 ≤ D.length := by simpa [fs] using nd.length_le_of_subset sub
  omega

/-- The list dictionary and a fixed-length function dictionary have the same size bound.
The latter can be passed directly to a factor-counting lower bound indexed by `Fin n`. -/
theorem hasFactorBound_iff_fin_dictionary {w : Nat → α} {n B : Nat} :
    HasFactorBound w n B ↔ ∃ D : List (Fin n → α), D.length ≤ B ∧
      ∀ i, (fun j : Fin n => w (i+j.val)) ∈ D := by
  constructor
  · rintro ⟨D, hlen, hcov⟩
    let read (xs : List α) (j : Fin n) := xs[j.val]?.getD (w 0)
    refine ⟨D.map read, by simpa using hlen, fun i => List.mem_map.mpr ⟨_, hcov i, ?_⟩⟩
    funext j
    simp [read]
  · rintro ⟨D, hlen, hcov⟩
    exact hasFactorBound_of_fin_dictionary D hlen hcov

/-- A right-special factor lets us shorten a dictionary and discard one entry:
the two distinct extensions have the same prefix. -/
private theorem shrink_factor_dictionary {w : Nat → α} {n B i j : Nat}
    (h : HasFactorBound w (n+1) (B+1)) (hpref : factor w i n = factor w j n)
    (hdiff : factor w i (n+1) ≠ factor w j (n+1)) : HasFactorBound w n B := by
  classical
  obtain ⟨D, hlen, hcov⟩ := h
  let deleted := factor w i (n+1)
  have hdel : deleted ∈ D := hcov i
  refine ⟨(D.erase deleted).map (List.take n), ?_, fun k => ?_⟩
  · simp only [List.length_map, List.length_erase_of_mem hdel]
    omega
  · by_cases hk : factor w k (n+1) = deleted
    · refine List.mem_map.mpr ⟨_, (List.mem_erase_of_ne (Ne.symm hdiff)).mpr (hcov j), ?_⟩
      have hki := congrArg (List.take n) hk
      simp only [deleted, factor_take _ _ (Nat.le_succ n)] at hki ⊢
      exact hpref.symm.trans hki.symm
    · exact List.mem_map.mpr ⟨_, (List.mem_erase_of_ne hk).mpr (hcov k),
        factor_take w k (Nat.le_succ n)⟩

/-- A repeated factor whose prefix has deterministic right extension propagates forever. -/
private theorem periodicFrom_of_unique_extension {w : Nat → α} {n i j : Nat}
    (hstep : ∀ i j, factor w i n = factor w j n → factor w i (n+1) = factor w j (n+1))
    (hrep : factor w i (n+1) = factor w j (n+1)) (hij : i ≤ j) :
    PeriodicFrom w i (j-i) := by
  have hall (t : Nat) : factor w (i+t) (n+1) = factor w (j+t) (n+1) := by
    induction t with
    | zero => simpa using hrep
    | succ t ih =>
      rw [factor_succ, factor_succ] at ih
      exact hstep _ _ (List.cons.inj ih).2
  intro t
  have he := (factor_eq_iff.mp (hall t)) 0 (Nat.zero_lt_succ n)
  simpa [show i+t+(j-i) = j+t by omega] using he.symm

/-- Quantitative one-sided Morse–Hedlund. A dictionary of at most `n` length-`n`
factors yields a positive period whose sum with the preperiod is at most `n`. -/
theorem morse_hedlund {w : Nat → α} {n : Nat} (h : HasFactorBound w n n) :
    ∃ s p, 0 < p ∧ s+p ≤ n ∧ PeriodicFrom w s p := by
  induction n with
  | zero =>
    obtain ⟨D, hlen, hcov⟩ := h
    have : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [this] using hcov 0
  | succ n ih =>
    classical
    by_cases step : ∀ i j, factor w i n = factor w j n → factor w i (n+1) = factor w j (n+1)
    · obtain ⟨i, j, hij, hj, he⟩ := pigeonhole_repeated_factor h
      exact ⟨i, j-i, by omega, by omega, periodicFrom_of_unique_extension step he (by omega)⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp step
      obtain ⟨j, hj⟩ := Classical.not_forall.mp hi
      obtain ⟨hpref, hdiff⟩ := Classical.not_imp.mp hj
      obtain ⟨s, p, hp, hsp, hper⟩ := ih (shrink_factor_dictionary h hpref hdiff)
      exact ⟨s, p, hp, by omega, hper⟩

theorem eventuallyPeriodic_of_factor_bound {w : Nat → α} {n : Nat}
    (h : HasFactorBound w n n) : EventuallyPeriodic w := by
  obtain ⟨s, p, hp, _, hper⟩ := morse_hedlund h
  exact ⟨s, p, hp, hper⟩

/-- A suffix with preperiod `s` and period `p` gives at most `s+p` factors at
every length: the starts before `s+p` form a covering dictionary. -/
theorem PeriodicFrom.hasFactorBound {w : Nat → α} {s p : Nat}
    (hper : PeriodicFrom w s p) (hp : 0 < p) (n : Nat) : HasFactorBound w n (s+p) := by
  let D := List.ofFn fun j : Fin (s+p) => factor w j.val n
  refine ⟨D, by simp [D], fun i => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < s+p
    · exact List.mem_ofFn.mpr ⟨⟨i,hi⟩, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      have he : factor w (s+p+j) n = factor w (s+j) n := by
        apply factor_eq_iff.mpr
        intro k _
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hper (j+k)
      rw [he]
      exact ih _ (by omega)

/-- The classical one-sided Morse–Hedlund equivalence, with positive factor length. -/
theorem morse_hedlund_iff {w : Nat → α} :
    EventuallyPeriodic w ↔ ∃ n, 0 < n ∧ HasFactorBound w n n := by
  constructor
  · rintro ⟨s, p, hp, hper⟩
    exact ⟨s+p, by omega, hper.hasFactorBound hp (s+p)⟩
  · rintro ⟨n, _, hbound⟩
    exact eventuallyPeriodic_of_factor_bound hbound

/-! ## Rational mechanical and Christoffel words -/

/-- Lower mechanical height of the line with rise `S` and run `k`. -/
def mechCum (k S j : Nat) : Nat := (j * S) / k

/-- Successive differences of the lower mechanical height. -/
def mechGap (k S j : Nat) : Nat := mechCum k S (j + 1) - mechCum k S j

theorem mechCum_discrepancy {k : Nat} (hk : 0 < k) (S j : Nat) :
    k * mechCum k S j ≤ j * S ∧ j * S < k * (mechCum k S j + 1) := by
  unfold mechCum
  have := Nat.div_add_mod (j * S) k
  have := Nat.mod_lt (j * S) hk
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The intercept after shifting the origin to position `i` is `(i * S) % k`,
in units of `1/k`. -/
theorem mechCum_add {k : Nat} (hk : 0 < k) (S i t : Nat) :
    mechCum k S (i + t) = mechCum k S i + ((i * S) % k + t * S) / k := by
  unfold mechCum
  rw [Nat.add_mul]
  conv => lhs; rw [← Nat.div_add_mod (i * S) k, Nat.add_assoc, Nat.mul_add_div hk]

/-- A carry determines both the height of a factor and its deviation from the floor. -/
theorem mechCum_factor_height {k : Nat} (hk : 0 < k) (S i t : Nat) :
    mechCum k S (i + t) - mechCum k S i =
      mechCum k S t + if k ≤ (i * S) % k + (t * S) % k then 1 else 0 := by
  simp only [mechCum, Nat.add_mul, Nat.add_div hk, Nat.add_assoc, Nat.add_sub_cancel_left]

theorem mechGap_at_residue {k : Nat} (hk : 0 < k) (S j : Nat) :
    mechGap k S j = S / k + if k ≤ (j * S) % k + S % k then 1 else 0 := by
  simpa [mechGap, mechCum] using mechCum_factor_height hk S j 1

theorem mechGap_two_values {k : Nat} (hk : 0 < k) (S j : Nat) :
    mechGap k S j = S / k ∨ mechGap k S j = S / k + 1 := by
  rw [mechGap_at_residue hk]
  split <;> simp

theorem mechGap_period {k : Nat} (hk : 0 < k) (S j : Nat) :
    mechGap k S (j + k) = mechGap k S j := by
  simp [mechGap_at_residue hk, Nat.add_mul]

/-- The window sum telescopes even when the window crosses a period boundary. -/
theorem mechGap_sum {k : Nat} (hk : 0 < k) (S i t : Nat) :
    ((List.range t).map (fun j => mechGap k S (i + j))).sum =
      mechCum k S (i + t) - mechCum k S i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      mechGap, Nat.add_assoc]
    have h₁ : mechCum k S i ≤ mechCum k S (i + t) := by
      rw [mechCum_add hk]
      exact Nat.le_add_right _ _
    have h₂ : mechCum k S (i + t) ≤ mechCum k S (i + (t + 1)) := by
      rw [← Nat.add_assoc, mechCum_add hk S (i + t) 1]
      exact Nat.le_add_right _ _
    omega

/-- Any two windows of a given length have sums differing by at most one.
Swapping the two origins gives the reverse bound. -/
theorem mechGap_balanced {k : Nat} (hk : 0 < k) (S i j t : Nat) :
    ((List.range t).map (fun u => mechGap k S (i + u))).sum ≤
      ((List.range t).map (fun u => mechGap k S (j + u))).sum + 1 := by
  rw [mechGap_sum hk, mechGap_sum hk, mechCum_factor_height hk, mechCum_factor_height hk]
  split <;> split <;> omega

/-- Balance expressed using the same factors as the complexity API. -/
theorem mechGap_factor_balanced {k : Nat} (hk : 0 < k) (S i j t : Nat) :
    (factor (mechGap k S) i t).sum ≤ (factor (mechGap k S) j t).sum + 1 := by
  simpa only [factor_eq_range_map] using mechGap_balanced hk S i j t

/-- Lower Christoffel letters for the fractional part of the slope `S/k`.
One full period has `k` letters and `S % k` ones. -/
def christoffelBit (k S j : Nat) : Nat := mechGap k (S % k) j

def christoffelWord (k S : Nat) : List Nat := (List.range k).map (christoffelBit k S)

theorem christoffelBit_binary {k : Nat} (hk : 0 < k) (S j : Nat) :
    christoffelBit k S j = 0 ∨ christoffelBit k S j = 1 := by
  simpa [christoffelBit, Nat.div_eq_of_lt (Nat.mod_lt S hk)] using
    mechGap_two_values hk (S % k) j

theorem mechGap_eq_quotient_add_bit {k : Nat} (hk : 0 < k) (S j : Nat) :
    mechGap k S j = S / k + christoffelBit k S j := by
  simp [christoffelBit, mechGap_at_residue hk, Nat.div_eq_of_lt (Nat.mod_lt S hk)]

@[simp] theorem christoffelWord_length (k S : Nat) : (christoffelWord k S).length = k := by
  simp [christoffelWord]

theorem christoffelWord_sum {k : Nat} (hk : 0 < k) (S : Nat) :
    (christoffelWord k S).sum = S % k := by
  change ((List.range k).map (fun j => mechGap k (S % k) j)).sum = S % k
  simpa [mechCum, Nat.mul_div_cancel_left _ hk] using
    mechGap_sum hk (S % k) 0 k

/-- Multiplication by a coprime numerator permutes the possible intercepts. -/
theorem mechResidue_unique {k S i j : Nat} (hc : k.Coprime S) (hi : i < k) (hj : j < k)
    (he : (i * S) % k = (j * S) % k) : i = j := by
  have aux (x y : Nat) (hx : x < k) (h : (x * S) % k = (y * S) % k) : x ≤ y := by
    have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    rw [← Nat.sub_mul] at hd
    have hd' := hc.dvd_of_dvd_mul_right hd
    by_cases hxy : y < x
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd'
      omega
    · omega
  exact Nat.le_antisymm (aux i j hi he) (aux j i hj he.symm)

theorem mechResidue_exists {k S : Nat} (hc : k.Coprime S) {r : Nat} (hr : r < k) :
    ∃ i, i < k ∧ (i * S) % k = r := by
  let residues := (List.range k).map (fun i => i * S % k)
  have hlen : residues.length = k := by simp [residues]
  have hnd : residues.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj hij
    apply mechResidue_unique hc (by omega : i < k) (by omega : j < k)
    simpa [residues] using hij
  have hrmem : r ∈ residues := by
    apply Classical.byContradiction
    intro h
    have nd : (r :: residues).Nodup := List.nodup_cons.mpr ⟨h, hnd⟩
    have sub : r :: residues ⊆ List.range k := by
      intro x hx
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact Nat.mod_lt _ (by omega)
    have bad := nd.length_le_of_subset sub
    simp [hlen] at bad
    omega
  simpa [residues] using hrmem

/-- Moving the intercept from zero to one residue unit changes a height precisely
when its old residue was the last one before the wrap. -/
theorem mechCum_intercept_one {k : Nat} (hk : 1 < k) (S j : Nat) :
    (j * S + 1) / k = mechCum k S j + if (j * S) % k = k - 1 then 1 else 0 := by
  have h := Nat.mod_lt (j * S) (by omega : 0 < k)
  rw [Nat.add_div (by omega : 0 < k)]
  simp only [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.add_zero, mechCum]
  split <;> split <;> omega

/-- Any inverse shift realizes the intercept `1/k` on every cumulative height. -/
theorem mechCum_inverse_shift {k S d : Nat} (hk : 0 < k) (hd : (d * S) % k = 1) (j : Nat) :
    mechCum k S (d + j) - mechCum k S d = (j * S + 1) / k := by
  rw [mechCum_add hk, hd, Nat.add_sub_cancel_left, Nat.add_comm 1]

theorem mechGap_inverse_shift {k S d : Nat} (hk : 0 < k) (hd : (d * S) % k = 1) (j : Nat) :
    mechGap k S (d + j) = ((j + 1) * S + 1) / k - (j * S + 1) / k := by
  simp only [mechGap, Nat.add_assoc, mechCum_add hk S d, hd, Nat.add_comm 1,
    Nat.add_sub_add_left]

/-- An inverse `d` rotates the period so that exactly one internal height rises.
The exceptional index is `k - d`; the initial and final heights agree as well. -/
theorem mechCum_one_unit_shift {k S : Nat} (hk : 1 < k) (hc : k.Coprime S) :
    ∃ d, 0 < d ∧ d < k ∧ (d * S) % k = 1 ∧
      0 < k - d ∧ k - d < k ∧
      ∀ j, j ≤ k → mechCum k S (d + j) - mechCum k S d =
        mechCum k S j + if j = k - d then 1 else 0 := by
  obtain ⟨d, hd, hinv⟩ := mechResidue_exists hc hk
  have hpos : 0 < d := by
    cases d with
    | zero => simp at hinv
    | succ => omega
  have hres : ((k - d) * S) % k = k - 1 := by
    have htotal : ((k - d) * S + d * S) % k = 0 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hd), Nat.mul_mod_right]
    rw [Nat.add_mod, hinv] at htotal
    have hb := Nat.mod_lt ((k - d) * S) (by omega : 0 < k)
    by_cases he : ((k - d) * S) % k + 1 < k
    · rw [Nat.mod_eq_of_lt he] at htotal
      omega
    · omega
  refine ⟨d, hpos, hd, hinv, by omega, by omega, ?_⟩
  intro j hj
  rw [mechCum_inverse_shift (by omega) hinv, mechCum_intercept_one hk]
  have he : (j * S) % k = k - 1 ↔ j = k - d := by
    constructor
    · intro h
      by_cases hj' : j = k
      · subst j
        simp at h
        omega
      · exact mechResidue_unique hc (by omega) (by omega) (h.trans hres.symm)
    · rintro rfl
      exact hres
  simp only [he]

/-! ## Factor complexity of a rational mechanical word -/

/-- Lower mechanical gap at slope `S/k` and intercept `h/k`. -/
def mechGapWithIntercept (k S h j : Nat) : Nat :=
  (h + (j+1)*S) / k - (h + j*S) / k

@[simp] theorem mechGapWithIntercept_zero (k S : Nat) : mechGapWithIntercept k S 0 = mechGap k S := by
  funext j
  simp [mechGapWithIntercept, mechGap, mechCum]

/-- Normalized mechanical height at intercept `r/k`. Only residues `r < k` are
needed for the threshold description. -/
private def phaseHeight (k S r j : Nat) : Nat := (r + j * S) / k

private theorem phaseHeight_cut {k S r : Nat} (hr : r < k) (j : Nat) :
    phaseHeight k S r j = mechCum k S j + if k - (j * S % k) ≤ r then 1 else 0 := by
  have hmod := Nat.mod_lt (j * S) (by omega : 0 < k)
  simp only [phaseHeight, mechCum, Nat.add_div (by omega : 0 < k),
    Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.zero_add]
  split <;> split <;> omega

private def phaseFactor (k S r t : Nat) : List Nat :=
  List.ofFn fun j : Fin t => phaseHeight k S r (j.val + 1) - phaseHeight k S r j.val

/-- There are at most `t+1` factors of length `t` for every rational mechanical
word, including nonreduced slopes and windows longer than a period.
Each of the `t` noninitial prefix heights has a single threshold in the intercept. -/
theorem mechanical_factor_complexity_le_with_intercept {k : Nat} (hk : 0 < k) (S h t : Nat) :
    HasFactorBound (mechGapWithIntercept k S h) t (t + 1) := by
  let cut (j : Nat) := k - j * S % k
  let cuts := 0 :: (List.range t).map (fun j => cut (j + 1))
  refine ⟨cuts.map (fun r => phaseFactor k S r t), by simp [cuts], fun i => ?_⟩
  let r := (h + i * S) % k
  have hr : r < k := Nat.mod_lt _ hk
  let eligible := cuts.filter (fun c => decide (c ≤ r))
  have hne : eligible ≠ [] := List.ne_nil_of_mem (a := 0) (by simp [eligible, cuts])
  let s := eligible.max hne
  have hs : s ∈ cuts ∧ s ≤ r := by simpa [eligible] using List.max_mem hne
  refine List.mem_map.mpr ⟨s, hs.1, ?_⟩
  have heights (j : Nat) (hj : j ≤ t) : phaseHeight k S s j = phaseHeight k S r j := by
    cases j with
    | zero => simp [phaseHeight, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hs.2 hr)]
    | succ j =>
      have hcut : cut (j+1) ∈ cuts := List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
      have same : cut (j+1) ≤ s ↔ cut (j+1) ≤ r :=
        ⟨fun h => Nat.le_trans h hs.2, fun h =>
          List.le_max_of_mem (l := eligible) (by simp [eligible, hcut, h])⟩
      rw [phaseHeight_cut (Nat.lt_of_le_of_lt hs.2 hr), phaseHeight_cut hr]
      change mechCum k S (j+1) + (if cut (j+1) ≤ s then 1 else 0) =
        mechCum k S (j+1) + (if cut (j+1) ≤ r then 1 else 0)
      simp only [same]
  unfold phaseFactor factor
  congr 1
  funext j
  rw [heights (j.val+1) (by omega), heights j.val (by omega)]
  have offset (u : Nat) : (h + (i+u)*S) / k = (h+i*S) / k + phaseHeight k S r u := by
    unfold phaseHeight r
    rw [Nat.add_mul, ← Nat.add_assoc]
    conv => lhs; rw [← Nat.div_add_mod (h+i*S) k, Nat.add_assoc, Nat.mul_add_div hk]
  simp only [mechGapWithIntercept, Nat.add_assoc, offset, Nat.add_sub_add_left]

/-- The lower word at intercept zero has at most `t+1` distinct length-`t` factors. -/
theorem mechanical_factor_complexity_le {k : Nat} (hk : 0 < k) (S t : Nat) :
    HasFactorBound (mechGap k S) t (t + 1) := by
  simpa using mechanical_factor_complexity_le_with_intercept hk S 0 t

theorem christoffel_factor_complexity_le {k : Nat} (hk : 0 < k) (S t : Nat) :
    HasFactorBound (christoffelBit k S) t (t + 1) :=
  mechanical_factor_complexity_le hk (S % k) t

/-! ## Rotations, primitivity and Lyndon words -/

/-- Cyclic left rotation of a finite word. -/
def rot (xs : List α) (r : Nat) : List α := xs.rotateLeft r

@[simp] theorem rot_length (xs : List α) (r : Nat) : (rot xs r).length = xs.length := by
  by_cases h : xs.length ≤ 1
  · simp [rot, List.rotateLeft, h]
  · simp [rot, List.rotateLeft, h, Nat.min_comm, Nat.sub_add_min_cancel]

@[simp] theorem rot_zero (xs : List α) : rot xs 0 = xs := List.rotateLeft_zero

theorem rot_mod (xs : List α) (r : Nat) : rot xs (r % xs.length) = rot xs r := by
  simp [rot, List.rotateLeft]

@[simp] theorem rot_getElem (xs : List α) (r j : Nat) (hj : j < (rot xs r).length) :
    (rot xs r)[j] = xs[(r+j) % xs.length]'(Nat.mod_lt _ (by simpa using Nat.zero_lt_of_lt hj)) := by
  have hj' : j < xs.length := by simpa using hj
  by_cases hlen : xs.length ≤ 1
  · have hlen' : xs.length = 1 := by omega
    have hj0 : j = 0 := by omega
    simp [rot, List.rotateLeft, hlen', hj0, Nat.mod_one]
  · have hm := Nat.mod_lt r (show 0 < xs.length by omega)
    have hrot : rot xs r = xs.drop (r % xs.length) ++ xs.take (r % xs.length) := by
      simp [rot, List.rotateLeft, hlen]
    rw [List.getElem_of_eq hrot hj]
    by_cases h : j < (xs.drop (r % xs.length)).length
    · rw [List.getElem_append_left h, List.getElem_drop]
      congr 1
      exact (Nat.mod_eq_of_lt (show r % xs.length + j < xs.length by simp at h; omega)).symm.trans
        (Nat.mod_add_mod r xs.length j)
    · rw [List.getElem_append_right (Nat.le_of_not_gt h), List.getElem_take]
      congr 1
      simp at h ⊢
      calc
        _ = r % xs.length + j - xs.length := by omega
        _ = (r % xs.length + j - xs.length) % xs.length := (Nat.mod_eq_of_lt (by omega)).symm
        _ = (r % xs.length + j) % xs.length := (Nat.mod_eq_sub_mod (by omega)).symm
        _ = _ := Nat.mod_add_mod r xs.length j

/-- Left rotation of the finite Christoffel word reads the periodic mechanical
sequence starting at the rotation offset. -/
theorem rot_christoffelWord (k S d : Nat) :
    rot (christoffelWord k S) d = factor (christoffelBit k S) d k := by
  apply List.ext_getElem (by simp)
  intro j hj _
  have hk : 0 < k := by simpa using Nat.zero_lt_of_lt hj
  simp only [rot_getElem, christoffelWord_length, factor_getElem]
  simp only [christoffelWord, List.getElem_map, List.getElem_range]
  simp [christoffelBit, mechGap_at_residue hk, Nat.mod_mul_mod]

/-- Composition of left rotations adds their offsets. -/
theorem rot_add (xs : List α) (r s : Nat) : rot (rot xs r) s = rot xs (r+s) := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [rot_getElem, rot_length, Nat.add_mod_mod, Nat.add_assoc]

/-- Primitivity via the rotation characterization: a nonempty word has no proper
positive shift fixing it. -/
def IsPrimitive (xs : List α) : Prop :=
  xs ≠ [] ∧ ∀ r, 0 < r → r < xs.length → rot xs r ≠ xs

/-- Nonstrict lexicographic minimality within the cyclic conjugacy class. -/
def IsMinimalRotation [LT α] (xs : List α) : Prop := ∀ r, xs ≤ rot xs r

/-- The strict lexicographic rotation characterization of a Lyndon word. -/
def IsLyndon [LT α] (xs : List α) : Prop :=
  xs ≠ [] ∧ ∀ r, 0 < r → r < xs.length → xs < rot xs r

/-- Splitting at a cut gives the usual conjugate by swapping the two pieces. -/
theorem rot_append_length (u v : List α) : rot (u ++ v) u.length = v ++ u := by
  by_cases hu : u = []
  · simp [hu]
  by_cases hv : v = []
  · simp [hv, ← rot_mod u u.length, Nat.mod_self]
  have hup := List.length_pos_iff.mpr hu
  have hvp := List.length_pos_iff.mpr hv
  simp [rot, List.rotateLeft, show ¬ u.length + v.length ≤ 1 by omega,
    Nat.mod_eq_of_lt (show u.length < u.length + v.length by omega)]

/-- A primitive word cannot be a concatenation of two or more copies of a block. -/
theorem IsPrimitive.ne_power {xs : List α} (hp : IsPrimitive xs) (u : List α)
    {m : Nat} (hm : 2 ≤ m) : xs ≠ (List.replicate m u).flatten := by
  rintro rfl
  by_cases hu : u = []
  · exact hp.1 (by simp [hu])
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  let v := (List.replicate (d+1) u).flatten
  have huv : (List.replicate (2+d) u).flatten = u ++ v := by
    change (List.replicate (2+d) u).flatten = u ++ (List.replicate (d+1) u).flatten
    rw [show 2+d = (d+1)+1 by omega, List.replicate_succ, List.flatten_cons]
  have hvu : (List.replicate (2+d) u).flatten = v ++ u := by
    change (List.replicate (2+d) u).flatten = (List.replicate (d+1) u).flatten ++ u
    rw [show 2+d = (d+1)+1 by omega, List.replicate_succ', List.flatten_append]
    simp
  have hv : v ≠ [] := by
    simp [v, List.replicate_succ, hu]
  have hvp := List.length_pos_iff.mpr hv
  apply hp.2 u.length (List.length_pos_iff.mpr hu)
  · rw [huv, List.length_append]
    omega
  · calc
      _ = rot (u ++ v) u.length := congrArg (fun w => rot w u.length) huv
      _ = v ++ u := rot_append_length u v
      _ = _ := hvu.symm

/-- Rotate back by the complementary residue. -/
theorem rot_undo (xs : List α) (r : Nat) :
    rot (rot xs r) (xs.length - r % xs.length) = xs := by
  by_cases hn : xs = []
  · simp [hn, rot]
  have hm := Nat.mod_lt r (List.length_pos_iff.mpr hn)
  rw [rot_add, ← rot_mod xs (r + _)]
  have hz : (r + (xs.length - r % xs.length)) % xs.length = 0 := by
    calc
      _ = (r % xs.length + (xs.length - r % xs.length)) % xs.length :=
        (Nat.mod_add_mod ..).symm
      _ = 0 := by rw [Nat.add_sub_of_le (by omega), Nat.mod_self]
  rw [hz, rot_zero]

theorem IsPrimitive.rotate {xs : List α} (hp : IsPrimitive xs) (r : Nat) :
    IsPrimitive (rot xs r) := by
  refine ⟨List.length_pos_iff.mp (by simpa using List.length_pos_iff.mpr hp.1), ?_⟩
  intro s hs hs' he
  apply hp.2 s hs (by simpa using hs')
  let back := xs.length - r % xs.length
  calc
    rot xs s = rot (rot (rot xs r) back) s := congrArg (fun ys => rot ys s) (rot_undo xs r).symm
    _ = rot (rot (rot xs r) s) back := by rw [rot_add, Nat.add_comm back s, ← rot_add]
    _ = xs := by rw [he, rot_undo]

section LexOrder

variable [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]

private theorem prefix_min_index {β : Type u} [LE β] [Std.IsLinearOrder β]
    (f : Nat → β) (n : Nat) : ∃ r ≤ n, ∀ j ≤ n, f r ≤ f j := by
  induction n with
  | zero =>
    refine ⟨0, by omega, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact Std.le_refl _
  | succ n ih =>
    obtain ⟨r, hr, hmin⟩ := ih
    rcases Std.le_total (a := f r) (b := f (n+1)) with h | h
    · exact ⟨r, by omega, fun j hj => by
        by_cases h' : j = n+1
        · simpa [h'] using h
        · exact hmin j (by omega)⟩
    · exact ⟨n+1, by omega, fun j hj => by
        by_cases h' : j = n+1
        · simp [h', Std.le_refl]
        · exact Std.le_trans h (hmin j (by omega))⟩

/-- Each nonempty word has a lexicographically least cyclic conjugate. -/
theorem exists_minimal_rotation {xs : List α} (hne : xs ≠ []) :
    ∃ r < xs.length, IsMinimalRotation (rot xs r) := by
  have hlen := List.length_pos_iff.mpr hne
  obtain ⟨r, hr, hmin⟩ := prefix_min_index (rot xs) (xs.length - 1)
  refine ⟨r, by omega, fun s => ?_⟩
  rw [rot_add, ← rot_mod xs (r+s)]
  exact hmin _ (by have := Nat.mod_lt (r+s) hlen; omega)

theorem isLyndon_iff {xs : List α} : IsLyndon xs ↔ IsPrimitive xs ∧ IsMinimalRotation xs := by
  constructor
  · rintro ⟨hne, hlt⟩
    refine ⟨⟨hne, fun r hr hn he => ?_⟩, fun r => ?_⟩
    · have h := hlt r hr hn
      rw [he] at h
      exact Std.lt_irrefl h
    · rw [← rot_mod xs r]
      by_cases hz : r % xs.length = 0
      · rw [hz, rot_zero]
        exact Std.le_refl _
      · exact Std.le_of_lt (hlt _ (by omega) (Nat.mod_lt _ (List.length_pos_iff.mpr hne)))
  · rintro ⟨hp, hm⟩
    exact ⟨hp.1, fun r hr hn => Std.lt_of_le_of_ne (hm r) (Ne.symm (hp.2 r hr hn))⟩

/-- Every primitive necklace has a Lyndon representative. -/
theorem IsPrimitive.exists_lyndon_rotation {xs : List α} (hp : IsPrimitive xs) :
    ∃ r < xs.length, IsLyndon (rot xs r) := by
  obtain ⟨r, hr, hm⟩ := exists_minimal_rotation hp.1
  exact ⟨r, hr, isLyndon_iff.mpr ⟨hp.rotate r, hm⟩⟩

/-- Lexicographically minimal representatives of the same cyclic orbit coincide. -/
theorem IsMinimalRotation.eq_of_rot {xs : List α} (hm : IsMinimalRotation xs) {r : Nat}
    (hr : IsMinimalRotation (rot xs r)) : xs = rot xs r := by
  apply Std.le_antisymm (hm r)
  simpa only [rot_undo] using hr (xs.length - r % xs.length)

end LexOrder

/-! ## Axiom audit -/

#print axioms cfNum_recurrence
#print axioms cfDen_recurrence
#print axioms cf_determinant
#print axioms cf_det_even
#print axioms cf_det_odd
#print axioms cf_coprime
#print axioms cfDen_pos
#print axioms cfDen_lt_succ
#print axioms cfDen_first_lt_iff
#print axioms cfDen_le_succ
#print axioms cfDen_lt_of_lt
#print axioms cf_even_increases
#print axioms cf_odd_decreases
#print axioms cf_even_lt_odd
#print axioms log23_convergents
#print axioms log23_convergent_brackets
#print axioms log23_mediant_brackets
#print axioms log23_bracket_665_306

#print axioms farey_denominator_minimal
#print axioms farey_mediant_inside
#print axioms unimodular_best_approximation
#print axioms rational_bracket_best_approximation
#print axioms power_bracket_best_approximation
#print axioms cf_power_best_approximation
#print axioms log23_best_approximation

#print axioms factor_length
#print axioms factor_getElem
#print axioms factor_eq_range_map
#print axioms factor_eq_iff
#print axioms factor_succ
#print axioms factor_take
#print axioms hasFactorBound_of_fin_dictionary
#print axioms pigeonhole_repeated_factor
#print axioms hasFactorBound_iff_fin_dictionary
#print axioms morse_hedlund
#print axioms eventuallyPeriodic_of_factor_bound
#print axioms PeriodicFrom.hasFactorBound
#print axioms morse_hedlund_iff

#print axioms mechCum_discrepancy
#print axioms mechCum_add
#print axioms mechCum_factor_height
#print axioms mechGap_at_residue
#print axioms mechGap_two_values
#print axioms mechGap_period
#print axioms mechGap_sum
#print axioms mechGap_balanced
#print axioms mechGap_factor_balanced
#print axioms christoffelBit_binary
#print axioms mechGap_eq_quotient_add_bit
#print axioms christoffelWord_length
#print axioms christoffelWord_sum
#print axioms mechResidue_unique
#print axioms mechResidue_exists
#print axioms mechCum_intercept_one
#print axioms mechCum_inverse_shift
#print axioms mechGap_inverse_shift
#print axioms mechCum_one_unit_shift

#print axioms mechGapWithIntercept_zero
#print axioms mechanical_factor_complexity_le_with_intercept
#print axioms mechanical_factor_complexity_le
#print axioms christoffel_factor_complexity_le

#print axioms rot_length
#print axioms rot_zero
#print axioms rot_mod
#print axioms rot_getElem
#print axioms rot_christoffelWord
#print axioms rot_add
#print axioms rot_append_length
#print axioms IsPrimitive.ne_power
#print axioms rot_undo
#print axioms IsPrimitive.rotate
#print axioms exists_minimal_rotation
#print axioms isLyndon_iff
#print axioms IsPrimitive.exists_lyndon_rotation
#print axioms IsMinimalRotation.eq_of_rot

end Collatz.Theory
