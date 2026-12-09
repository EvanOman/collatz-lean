import Std

/-!
# Valuations, lifting exponents, orders and odd-denominator localization

This module imports only `Std`. In `Collatz.Theory`, `padicVal` and `padicValInt`
use the finite convention at zero. The LTE theorems expose the nonzero hypotheses
that this convention requires. The order and generator theorems use natural residues.

`DyadicRat` is the quotient of odd-denominator fractions by cross multiplication.
It carries a commutative ring structure, exact halving on its even elements, and
reduction modulo every power of two. For other moduli use `DyadicRat.Admissible`.
`crtTwoThree` combines residues with a unique bounded result.
-/

namespace Collatz.Theory

/-! ## Finite valuations

For a base at least two, repeated exact division counts the maximal power dividing a nonzero
input. The function returns zero on input zero and for the degenerate bases zero and one.
Primality is needed only for multiplicativity, not for the divisibility or addition laws.
-/

/-- A natural prime, expressed by its positive lower bound and its divisors. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 2)
  omega

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h := Nat.le_of_dvd (by decide : 0 < 3) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 3)
  have : d ≠ 2 := by rintro rfl; exact (by decide : ¬2 ∣ 3) hd
  omega

theorem IsPrime.coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (h : ¬p ∣ n) :
    Nat.Coprime p n := by
  rcases hp.2 _ (Nat.gcd_dvd_left p n) with h₁ | h₂
  · exact h₁
  · exact False.elim (h (h₂ ▸ Nat.gcd_dvd_right p n))

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

/-- The finite valuation at base `p`. Evaluation needs no primality witness. -/
def padicVal (p n : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then padicVal p (n / p) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.2.1 h.1

@[simp] theorem padicVal_zero (p : Nat) : padicVal p 0 = 0 := by
  rw [padicVal]; simp

@[simp] theorem padicVal_one (p : Nat) : padicVal p 1 = 0 := by
  rw [padicVal]; split
  · rename_i h
    have := Nat.eq_one_of_dvd_one h.2.2
    omega
  · rfl

/-- Separate the full base power from a cofactor indivisible by the base. -/
theorem padicVal_factor {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ∃ u, n = p ^ padicVal p n * u ∧ ¬p ∣ u := by
  by_cases hd : p ∣ n
  · have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
    obtain ⟨u, hu, hunit⟩ := padicVal_factor hp hq
    refine ⟨u, ?_, hunit⟩
    rw [padicVal.eq_def p n, dite_eq_left ⟨hp, hn, hd⟩, Nat.pow_succ, Nat.mul_right_comm, ← hu,
      Nat.div_mul_cancel hd]
  · exact ⟨n, by rw [padicVal]; simp [hd], hd⟩
termination_by n
decreasing_by exact Nat.div_lt_self hn hp

theorem pow_padicVal_dvd {p : Nat} (hp : 2 ≤ p) (n : Nat) : p ^ padicVal p n ∣ n := by
  by_cases hn : 0 < n
  · obtain ⟨u, hu, _⟩ := padicVal_factor hp hn
    exact ⟨u, hu⟩
  · have : n = 0 := by omega
    simp [this]

theorem not_pow_succ_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬p ^ (padicVal p n + 1) ∣ n := by
  obtain ⟨u, hu, hunit⟩ := padicVal_factor hp hn
  intro h
  rw [Nat.pow_succ] at h
  have h' : p ^ padicVal p n * p ∣ p ^ padicVal p n * u := hu ▸ h
  -- Keep the exponent at the original input while cancelling its power.
  exact hunit ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0 < p))).1 h')

theorem padicVal_dvd_iff {p n k : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ k ∣ n ↔ k ≤ padicVal p n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hle
    exact not_pow_succ_padicVal_dvd hp hn
      (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : padicVal p n + 1 ≤ k)) h)
  · intro h
    exact Nat.dvd_trans (Nat.pow_dvd_pow p h) (pow_padicVal_dvd hp n)

theorem padicVal_eq_iff {p n k : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    padicVal p n = k ↔ p ^ k ∣ n ∧ ¬p ^ (k+1) ∣ n := by
  rw [padicVal_dvd_iff hp hn, padicVal_dvd_iff hp hn]
  omega

theorem padicVal_self_pow {p : Nat} (hp : 2 ≤ p) (k : Nat) : padicVal p (p ^ k) = k := by
  apply (padicVal_eq_iff hp (Nat.pow_pos (by omega))).2
  exact ⟨Nat.dvd_refl _, fun h => by
    have := (Nat.pow_dvd_pow_iff_le_right hp).1 h
    omega⟩

@[simp] theorem padicVal_self {p : Nat} (hp : 2 ≤ p) : padicVal p p = 1 := by
  simpa using padicVal_self_pow hp 1

/-- Evaluate a valuation from an exact power times an indivisible cofactor. -/
theorem padicVal_eq_of_factor {p n k u : Nat} (hp : 2 ≤ p) (hn : 0 < n)
    (hf : n = p ^ k * u) (hu : ¬p ∣ u) : padicVal p n = k := by
  apply (padicVal_eq_iff hp hn).2
  refine ⟨⟨u, hf⟩, ?_⟩
  rw [hf, Nat.pow_succ]
  exact fun h => hu ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0 < p))).1 h)

theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a*b) = padicVal p a + padicVal p b := by
  obtain ⟨u, hu, hpu⟩ := padicVal_factor hp.1 ha
  obtain ⟨v, hv, hpv⟩ := padicVal_factor hp.1 hb
  apply padicVal_eq_of_factor hp.1 (Nat.mul_pos ha hb) (u := u*v)
  · rw [Nat.pow_add]
    calc a*b = (p^padicVal p a * u) * b := congrArg (· * b) hu
      _ = (p^padicVal p a * u) * (p^padicVal p b * v) := congrArg (_ * ·) hv
      _ = _ := by ac_rfl
  · exact fun h => (hp.dvd_mul h).elim hpu hpv

theorem padicVal_pow {p : Nat} (hp : IsPrime p) (a k : Nat) :
    padicVal p (a ^ k) = k * padicVal p a := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [Nat.pow_succ, padicVal_mul hp (Nat.pow_pos (Nat.pos_of_ne_zero ha))
        (Nat.pos_of_ne_zero ha), ih, Nat.succ_mul]

/-- The signed valuation ignores the sign and uses the same finite convention at zero. -/
def padicValInt (p : Nat) (z : Int) : Nat := padicVal p z.natAbs

@[simp] theorem padicValInt_natCast (p n : Nat) : padicValInt p (n : Int) = padicVal p n := rfl

@[simp] theorem padicValInt_neg (p : Nat) (z : Int) :
    padicValInt p (-z) = padicValInt p z := by simp [padicValInt]

@[simp] theorem padicValInt_zero (p : Nat) : padicValInt p 0 = 0 := padicVal_zero p

theorem pow_padicValInt_dvd {p : Nat} (hp : 2 ≤ p) (z : Int) :
    (p : Int) ^ padicValInt p z ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact pow_padicVal_dvd hp _

theorem padicValInt_dvd_iff {p : Nat} {z : Int} {k : Nat} (hp : 2 ≤ p) (hz : z ≠ 0) :
    (p : Int) ^ k ∣ z ↔ k ≤ padicValInt p z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact padicVal_dvd_iff hp (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hz))

theorem padicValInt_eq_iff {p : Nat} {z : Int} {k : Nat} (hp : 2 ≤ p) (hz : z ≠ 0) :
    padicValInt p z = k ↔ (p : Int) ^ k ∣ z ∧ ¬(p : Int) ^ (k+1) ∣ z := by
  rw [padicValInt_dvd_iff hp hz, padicValInt_dvd_iff hp hz]
  omega

theorem not_pow_succ_padicValInt_dvd {p : Nat} {z : Int} (hp : 2 ≤ p) (hz : z ≠ 0) :
    ¬(p : Int) ^ (padicValInt p z + 1) ∣ z := ((padicValInt_eq_iff hp hz).1 rfl).2

theorem padicValInt_mul {p : Nat} {a b : Int} (hp : IsPrime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a*b) = padicValInt p a + padicValInt p b := by
  simpa only [padicValInt, Int.natAbs_mul] using
    padicVal_mul hp (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 ha))
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hb))

theorem padicValInt_pow {p : Nat} (hp : IsPrime p) (a : Int) (k : Nat) :
    padicValInt p (a ^ k) = k * padicValInt p a := by
  simpa [padicValInt] using padicVal_pow hp a.natAbs k

/-- Ultrametric inequality on integers. A zero sum requires a separate case because
`padicValInt p 0 = 0`. Either summand may vanish. -/
theorem min_padicValInt_le_add {p : Nat} {a b : Int} (hp : 2 ≤ p) (hs : a+b ≠ 0) :
    min (padicValInt p a) (padicValInt p b) ≤ padicValInt p (a+b) := by
  apply (padicValInt_dvd_iff hp hs).1
  apply Int.dvd_add
  · by_cases ha : a = 0
    · simp [ha]
    · exact (padicValInt_dvd_iff hp ha).2 (Nat.min_le_left _ _)
  · by_cases hb : b = 0
    · simp [hb]
    · exact (padicValInt_dvd_iff hp hb).2 (Nat.min_le_right _ _)

private theorem padicValInt_add_of_lt {p : Nat} {a b : Int} (hp : 2 ≤ p) (ha : a ≠ 0)
    (hlt : padicValInt p a < padicValInt p b) : padicValInt p (a+b) = padicValInt p a := by
  have hb : b ≠ 0 := by rintro rfl; simp at hlt
  have hs : a+b ≠ 0 := by
    intro h
    have hneg : b = -a := by omega
    simp [hneg] at hlt
  apply (padicValInt_eq_iff hp hs).2
  constructor
  · exact Int.dvd_add (pow_padicValInt_dvd hp a)
      ((padicValInt_dvd_iff hp hb).2 (Nat.le_of_lt hlt))
  · intro hd
    exact not_pow_succ_padicValInt_dvd hp ha ((Int.dvd_add_left
      ((padicValInt_dvd_iff hp hb).2 hlt)).1 hd)

/-- At different finite valuations, the smaller exponent survives addition. -/
theorem padicValInt_add_eq_min {p : Nat} {a b : Int} (hp : 2 ≤ p) (ha : a ≠ 0)
    (hb : b ≠ 0) (h : padicValInt p a ≠ padicValInt p b) :
    padicValInt p (a+b) = min (padicValInt p a) (padicValInt p b) := by
  by_cases hlt : padicValInt p a < padicValInt p b
  · rw [Nat.min_eq_left (by omega), padicValInt_add_of_lt hp ha hlt]
  · rw [Int.add_comm, Nat.min_eq_right (by omega), padicValInt_add_of_lt hp hb (by omega)]

/-- The ultrametric inequality on naturals includes zero inputs. -/
theorem min_padicVal_le_add {p : Nat} (hp : 2 ≤ p) (a b : Nat) :
    min (padicVal p a) (padicVal p b) ≤ padicVal p (a+b) := by
  by_cases hs : a+b = 0
  · have : a = 0 := by omega
    simp [this]
  · have hz : (a : Int) + b ≠ 0 := by omega
    simpa only [← Int.natCast_add, padicValInt_natCast] using min_padicValInt_le_add hp hz

theorem padicVal_add_eq_min {p a b : Nat} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b)
    (h : padicVal p a ≠ padicVal p b) :
    padicVal p (a+b) = min (padicVal p a) (padicVal p b) := by
  simpa only [← Int.natCast_add, padicValInt_natCast] using
    padicValInt_add_eq_min (a := (a : Int)) (b := (b : Int)) hp (by omega) (by omega) h

/-! ## Lifting the exponent

The proof factors a difference of powers by its homogeneous geometric sum.
The first-order expansion handles exponents coprime to the prime. The second-order
expansion isolates the single additional prime factor when the exponent is the prime.
-/

private def lteGeom (a b : Int) : Nat → Int
  | 0 => 0
  | n+1 => a * lteGeom a b n + b^n

private theorem lte_factor (a b : Int) (n : Nat) :
    a^n - b^n = (a-b) * lteGeom a b n := by
  induction n with
  | zero => simp [lteGeom]
  | succ n ih =>
    simp only [lteGeom, Int.pow_succ]
    grind only

private theorem lte_first (a b : Int) (n : Nat) :
    ∃ r : Int, lteGeom a b (n+1) = (n+1 : Nat) * b^n + (a-b)*r := by
  induction n with
  | zero => exact ⟨0, by simp [lteGeom]⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨a*r + (n+1 : Nat)*b^n, ?_⟩
    rw [lteGeom, hr, Int.pow_succ]
    push_cast
    grind only

private theorem lte_second (a b : Int) (n : Nat) :
    ∃ r : Int, 2*lteGeom a b (n+2) =
      2*(n+2 : Nat)*b^(n+1) + (n+2 : Nat)*(n+1 : Nat)*b^n*(a-b) + (a-b)^2*r := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [lteGeom]
    grind only
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨a*r + (n+2 : Nat)*(n+1 : Nat)*b^n, ?_⟩
    change 2*(a*lteGeom a b (n+2) + b^(n+2)) = _
    rw [show 2*(a*lteGeom a b (n+2) + b^(n+2)) =
          a*(2*lteGeom a b (n+2)) + 2*b^(n+2) by grind only, hr]
    simp only [Int.pow_succ, Int.natCast_succ]
    grind only

private theorem lte_unit_mul {p : Nat} (hp : IsPrime p) {a b : Int}
    (ha : ¬ (p : Int) ∣ a) (hb : ¬ (p : Int) ∣ b) : ¬ (p : Int) ∣ a*b := by
  intro h
  have h' := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at h'
  exact (hp.dvd_mul h').elim (fun h => ha (Int.ofNat_dvd_left.mpr h))
    (fun h => hb (Int.ofNat_dvd_left.mpr h))

private theorem lte_unit_pow {p : Nat} (hp : IsPrime p) {b : Int}
    (hb : ¬ (p : Int) ∣ b) (n : Nat) : ¬ (p : Int) ∣ b^n := by
  induction n with
  | zero =>
    simp only [Int.pow_zero]
    intro h
    have := Nat.eq_one_of_dvd_one ((Int.ofNat_dvd (n := 1)).mp h)
    have := hp.1
    omega
  | succ n ih => rw [Int.pow_succ]; exact lte_unit_mul hp ih hb

private theorem lte_geom_unit {p : Nat} (hp : IsPrime p) {a b : Int} {n : Nat}
    (hn : 0 < n) (hpn : ¬ p ∣ n) (hd : (p : Int) ∣ a-b) (hb : ¬ (p : Int) ∣ b) :
    ¬ (p : Int) ∣ lteGeom a b n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨r, hr⟩ := lte_first a b m
  rw [hr, Int.dvd_add_left (Int.dvd_mul_of_dvd_left (c := r) hd)]
  exact lte_unit_mul hp (fun h => hpn (Int.ofNat_dvd.mp h)) (lte_unit_pow hp hb m)

private theorem lte_clear (p u x y s v : Int)
    (h : 2*(p*(p*u)) = 2*p*x + p*y*(p*s) + (p*s)^2*v) :
    p*(2*x) = p*(p*(2*u - y*s - s^2*v)) := by grind only

/-- The prime-th geometric factor is the prime times a unit. At two, the
extra hypothesis on the initial difference supplies the missing factor of two. -/
private theorem lte_geom_prime {p : Nat} (hp : IsPrime p) {a b : Int}
    (hd : (p : Int) ∣ a-b) (hb : ¬ (p : Int) ∣ b)
    (hcase : 3 ≤ p ∨ (p : Int)^2 ∣ a-b) :
    ∃ q : Int, lteGeom a b p = p*q ∧ ¬ (p : Int) ∣ q := by
  by_cases ho : 3 ≤ p
  · let m := p-2
    have hm : m+2 = p := by dsimp [m]; omega
    obtain ⟨s, hs⟩ := hd
    obtain ⟨r, hr⟩ := lte_first a b (m+1)
    rw [show m+1+1 = p by omega] at hr
    let q := b^(m+1)+s*r
    have hq : lteGeom a b p = p*q := by rw [hr, hs]; dsimp [q]; grind only
    refine ⟨q, hq, ?_⟩
    obtain ⟨v, hv⟩ := lte_second a b m
    rw [hm, hq, hs] at hv
    intro ⟨u, hu⟩
    have hcancel : (p : Int)*(2*b^(m+1)) =
        p * (p*(2*u - (m+1 : Nat)*b^m*s - s^2*v)) := by
      rw [hu] at hv
      apply lte_clear (y := (m+1 : Nat)*b^m)
      simpa [Int.mul_assoc] using hv
    have hne : (p : Int) ≠ 0 := by omega
    have hbad : (p : Int) ∣ 2*b^(m+1) := ⟨_, Int.eq_of_mul_eq_mul_left hne hcancel⟩
    have htwo : ¬ (p : Int) ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) ((Int.ofNat_dvd (n := 2)).mp h)
      omega
    exact lte_unit_mul hp htwo (lte_unit_pow hp hb _) hbad
  · have hp2 := hp.1
    have he : p = 2 := by omega
    subst p
    obtain ⟨s, hs⟩ := hcase.resolve_left ho
    refine ⟨b + 2*s, ?_, ?_⟩
    · simp [lteGeom]
      grind only
    · intro ⟨k,hk⟩
      exact hb ⟨k-s, by grind only⟩

private theorem lte_val_unit {p : Nat} (hp : IsPrime p) {z : Int}
    (hz : ¬ (p : Int) ∣ z) : padicValInt p z = 0 := by
  have hne : z ≠ 0 := fun h => hz (h ▸ Int.dvd_zero _)
  exact (padicValInt_eq_iff hp.1 hne).2 (by simpa [Int.pow_one] using hz)

private theorem lte_val_sub {p : Nat} (hp : IsPrime p) {a b : Int} (hab : a ≠ b)
    (hd : (p : Int) ∣ a-b) (hb : ¬ (p : Int) ∣ b)
    (hcase : 3 ≤ p ∨ (p : Int)^2 ∣ a-b) {n : Nat} (hn : 0 < n) :
    a^n - b^n ≠ 0 ∧ padicValInt p (a^n-b^n) = padicValInt p (a-b) + padicVal p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hd0 : a-b ≠ 0 := fun h => hab (Int.sub_eq_zero.mp h)
    by_cases hpn : p ∣ n
    · obtain ⟨m, hm⟩ := hpn
      have hp2 := hp.1
      have hmpos : 0 < m := by cases m <;> simp_all
      have hmlt : m < n := by rw [hm]; simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hmpos
      obtain ⟨h0, hv⟩ := ih m hmlt hmpos
      have hdm : (a-b) ∣ a^m-b^m := ⟨_, lte_factor ..⟩
      obtain ⟨q, hq, hu⟩ := lte_geom_prime hp (Int.dvd_trans hd hdm)
        (lte_unit_pow hp hb m) (hcase.imp_right (fun h => Int.dvd_trans h hdm))
      have hq0 : q ≠ 0 := fun h => hu (h ▸ Int.dvd_zero _)
      have hp0 : (p : Int) ≠ 0 := by omega
      have he : a^n - b^n = (a^m-b^m)*((p : Int)*q) := by
        rw [hm, Nat.mul_comm p m, Int.pow_mul, Int.pow_mul, lte_factor (a^m) (b^m) p, hq]
      rw [he]
      have hpq := Int.mul_ne_zero hp0 hq0
      refine ⟨Int.mul_ne_zero h0 hpq, ?_⟩
      rw [padicValInt_mul hp h0 hpq, padicValInt_mul hp hp0 hq0, lte_val_unit hp hu,
        hv, hm, padicVal_mul hp (by omega) hmpos]
      change _ + (padicVal p p + 0) = _
      omega
    · have hu := lte_geom_unit hp hn hpn hd hb
      have h0 : lteGeom a b n ≠ 0 := fun h => hu (h ▸ Int.dvd_zero _)
      have hv : padicVal p n = 0 := (padicVal_eq_iff hp.1 hn).2 (by simpa [Nat.pow_one] using hpn)
      rw [lte_factor]
      exact ⟨Int.mul_ne_zero hd0 h0,
        by rw [padicValInt_mul hp hd0 h0, lte_val_unit hp hu, hv]⟩

private theorem lte_unit_right {p a b : Int} (hd : p ∣ a-b) (ha : ¬ p ∣ a) :
    ¬ p ∣ b := by
  intro hb
  exact ha (by simpa using Int.dvd_add hd hb)

/-- Odd-prime difference LTE on signed bases with nonzero initial difference. -/
theorem lte_odd_prime_sub_int {p n : Nat} {a b : Int} (hp : IsPrime p) (ho : 3 ≤ p)
    (hab : a ≠ b) (hn : 0 < n) (hd : (p : Int) ∣ a-b) (ha : ¬ (p : Int) ∣ a) :
    padicValInt p (a^n-b^n) = padicValInt p (a-b) + padicVal p n :=
  (lte_val_sub hp hab hd (lte_unit_right hd ha) (.inl ho) hn).2

/-- Odd-prime sum LTE for odd exponents. The nonzero sum accounts for the finite
valuation convention at zero. -/
theorem lte_odd_prime_add_int {p n : Nat} {a b : Int} (hp : IsPrime p) (ho : 3 ≤ p)
    (hab : a+b ≠ 0) (hn : 0 < n) (hodd : n%2 = 1) (hd : (p : Int) ∣ a+b)
    (ha : ¬ (p : Int) ∣ a) :
    padicValInt p (a^n+b^n) = padicValInt p (a+b) + padicVal p n := by
  have hv := lte_odd_prime_sub_int (a := a) (b := -b) hp ho (by omega) hn
    (by simpa using hd) ha
  simpa [Int.neg_pow, hodd, Int.pow_one] using hv

/-- With initial congruence modulo four, difference LTE holds at two for every
positive exponent. Oddness of the second base follows from the other hypotheses. -/
theorem lte_two_sub_of_four_dvd_int {a b : Int} {n : Nat} (hab : a ≠ b) (hn : 0 < n)
    (hd : (4 : Int) ∣ a-b) (ha : ¬ (2 : Int) ∣ a) :
    padicValInt 2 (a^n-b^n) = padicValInt 2 (a-b) + padicVal 2 n := by
  have h₂ := Int.dvd_trans (by decide : (2 : Int) ∣ 4) hd
  exact (lte_val_sub isPrime_two hab h₂ (lte_unit_right h₂ ha) (.inr hd) hn).2

/-- Natural-number form of odd-prime difference LTE. -/
theorem lte_odd_prime_sub {p a b n : Nat} (hp : IsPrime p) (ho : 3 ≤ p)
    (hab : b < a) (hn : 0 < n) (hd : p ∣ a-b) (ha : ¬ p ∣ a) :
    padicVal p (a^n-b^n) = padicVal p (a-b) + padicVal p n := by
  have he := Int.natCast_sub (Nat.le_of_lt hab)
  have hpow := Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_of_lt hab) n)
  have hv := lte_odd_prime_sub_int (a := (a : Int)) (b := (b : Int)) hp ho
    (by omega) hn (he ▸ Int.ofNat_dvd.mpr hd) (fun h => ha (Int.ofNat_dvd.mp h))
  rw [← Int.natCast_pow, ← Int.natCast_pow, ← hpow, ← he] at hv
  exact hv

/-- Natural-number form of odd-prime sum LTE. -/
theorem lte_odd_prime_add {p a b n : Nat} (hp : IsPrime p) (ho : 3 ≤ p)
    (hn : 0 < n) (hodd : n%2 = 1) (hd : p ∣ a+b) (ha : ¬p ∣ a) :
    padicVal p (a^n+b^n) = padicVal p (a+b) + padicVal p n := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ Nat.dvd_zero p)
  exact lte_odd_prime_add_int (a := (a : Int)) (b := (b : Int)) hp ho (by omega) hn
    hodd (Int.ofNat_dvd.mpr hd) (fun h => ha (Int.ofNat_dvd.mp h))

/-- Natural-number form of two-adic LTE with the bases congruent modulo four. -/
theorem lte_two_sub_of_four_dvd {a b n : Nat} (hab : b < a) (hn : 0 < n)
    (hd : 4 ∣ a-b) (ha : ¬ 2 ∣ a) :
    padicVal 2 (a^n-b^n) = padicVal 2 (a-b) + padicVal 2 n := by
  have he := Int.natCast_sub (Nat.le_of_lt hab)
  have hpow := Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_of_lt hab) n)
  have hv := lte_two_sub_of_four_dvd_int (a := (a : Int)) (b := (b : Int))
    (by omega) hn (he ▸ Int.ofNat_dvd.mpr hd) (fun h => ha (Int.ofNat_dvd.mp h))
  rw [← Int.natCast_pow, ← Int.natCast_pow, ← hpow, ← he] at hv
  exact hv

/-- For even exponents the two base factors both contribute. Over the integers
the base pair must avoid both ways its squares can coincide. -/
theorem lte_two_sub_of_even_int {a b : Int} {n : Nat} (hab : a ≠ b) (hs : a+b ≠ 0)
    (hn : 0 < n) (he : 2 ∣ n) (ha : ¬(2 : Int) ∣ a) (hb : ¬(2 : Int) ∣ b) :
    padicValInt 2 (a^n-b^n) =
      padicValInt 2 (a-b) + padicValInt 2 (a+b) + padicVal 2 n - 1 := by
  obtain ⟨t, rfl⟩ := he
  have ht : 0 < t := by omega
  have hd : a-b ≠ 0 := by omega
  have hfactor : a^2 - b^2 = (a-b)*(a+b) := by grind
  have hsq : a^2 ≠ b^2 := by
    intro h
    exact Int.mul_ne_zero hd hs (hfactor ▸ Int.sub_eq_zero.2 h)
  have hfour : (4 : Int) ∣ a^2-b^2 := by
    rw [hfactor]
    exact Int.mul_dvd_mul (by omega : (2 : Int) ∣ a-b) (by omega : (2 : Int) ∣ a+b)
  have hodd : ¬(2 : Int) ∣ a^2 := lte_unit_pow isPrime_two ha 2
  rw [Int.pow_mul, Int.pow_mul, lte_two_sub_of_four_dvd_int hsq ht hfour hodd, hfactor,
    padicValInt_mul isPrime_two hd hs, padicVal_mul isPrime_two (by decide) ht,
    padicVal_self (by decide : 2 ≤ 2)]
  omega

/-- Natural-number form of the even-exponent formula for two-adic valuations. -/
theorem lte_two_sub_of_even {a b n : Nat} (hab : b < a) (hn : 0 < n) (he : 2 ∣ n)
    (ha : ¬2 ∣ a) (hb : ¬2 ∣ b) :
    padicVal 2 (a^n-b^n) = padicVal 2 (a-b) + padicVal 2 (a+b) + padicVal 2 n - 1 := by
  have hv := lte_two_sub_of_even_int (a := (a : Int)) (b := (b : Int)) (by omega) (by omega)
    hn he (fun h => ha (Int.ofNat_dvd.mp h)) (fun h => hb (Int.ofNat_dvd.mp h))
  rw [← Int.natCast_pow, ← Int.natCast_pow,
    ← Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_of_lt hab) n),
    ← Int.natCast_sub (Nat.le_of_lt hab), ← Int.natCast_add] at hv
  exact hv

/-! ## Powers of two modulo powers of three -/

private theorem val_three_at_three : padicVal 3 3 = 1 :=
  (padicVal_eq_iff (by decide) (by decide)).2 (by decide)

private theorem val_four_pow_sub_one {n : Nat} (hn : 0 < n) :
    padicVal 3 (4^n - 1) = 1 + padicVal 3 n := by
  have h := lte_odd_prime_sub (a := 4) (b := 1) isPrime_three (by decide)
    (by decide) hn (by decide) (by decide)
  simpa only [Nat.one_pow, show 4-1 = 3 by decide, val_three_at_three] using h

/-- The exact power of three gained by repeated cubing of four. -/
theorem padicVal_three_two_pow_even_sub_one (k : Nat) :
    padicVal 3 (2 ^ (2 * 3^k) - 1) = k + 1 := by
  rw [Nat.pow_mul, show 2^2 = 4 by decide, val_four_pow_sub_one (Nat.pow_pos (by decide)),
    padicVal_self_pow (by decide)]
  omega

/-- The odd-exponent companion for the powers of two. -/
theorem padicVal_three_two_pow_add_one (k : Nat) :
    padicVal 3 (2 ^ (3^k) + 1) = k + 1 := by
  have ho : 3^k % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h := lte_odd_prime_add (a := 2) (b := 1) isPrime_three (by decide)
    (Nat.pow_pos (by decide)) ho (by decide) (by decide)
  simpa only [Nat.one_pow, show 2+1 = 3 by decide, val_three_at_three,
    padicVal_self_pow (p := 3) (by decide), Nat.add_comm 1] using h

private theorem mod_eq_one_iff_dvd_pred {a m : Nat} (ha : 0 < a) (hm : 1 < m) :
    a % m = 1 ↔ m ∣ a - 1 := by
  rw [Nat.mod_eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, k, hk⟩)
    · omega
    · exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact Or.inr ⟨hm, k, by omega⟩

private theorem two_pow_mod_three (n : Nat) : 2^n % 3 = 1 + n%2 := by
  have hn : n = 2 * (n/2) + n%2 := by omega
  have h4 : 4^(n/2) % 3 = 1 := by rw [Nat.pow_mod]; simp
  conv => lhs; rw [hn, Nat.pow_add, Nat.pow_mul, show 2^2 = 4 by decide, Nat.mul_mod, h4]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

/-- The full exponent criterion, including exponent zero. -/
theorem two_pow_mod_pow_three_eq_one_iff {k n : Nat} (hk : 0 < k) :
    2^n % 3^k = 1 ↔ 2 * 3^(k-1) ∣ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one]
  have hm : 1 < 3^(j+1) := Nat.one_lt_pow (by omega) (by decide)
  by_cases hn : n = 0
  · simp [hn, Nat.mod_eq_of_lt hm]
  have hthree : 3 ∣ 3^(j+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have heven (h : 2^n % 3^(j+1) = 1) : 2 ∣ n := by
    have h' := congrArg (· % 3) h
    rw [Nat.mod_mod_of_dvd _ hthree, two_pow_mod_three] at h'
    omega
  have hequiv (t : Nat) (ht : 0 < t) :
      2^(2*t) % 3^(j+1) = 1 ↔ 3^j ∣ t := by
    have h4 : 1 < 4^t := Nat.one_lt_pow (by omega) (by decide)
    rw [Nat.pow_mul, show 2^2 = 4 by decide, mod_eq_one_iff_dvd_pred (by omega) hm,
      padicVal_dvd_iff (by decide) (by omega), val_four_pow_sub_one ht,
      padicVal_dvd_iff (by decide) ht]
    omega
  constructor
  · intro h
    obtain ⟨t, ht⟩ := heven h
    rw [ht] at h ⊢
    exact Nat.mul_dvd_mul_left 2 ((hequiv t (by omega)).1 h)
  · rintro ⟨t, ht⟩
    rw [Nat.mul_assoc] at ht
    rw [ht]
    exact (hequiv _ (by omega)).2 (Nat.dvd_mul_right ..)

/-- The least positive exponent giving the identity, found by modular powering.
Returns zero if no exponent in `[1,m]` works, including the case `m = 0`. -/
def multiplicativeOrder (a m : Nat) : Nat :=
  (((List.range m).findIdx? (fun i => Nat.powMod a (i+1) m == 1 % m)).map Nat.succ).getD 0

/-- A positive period with the full divisibility criterion is the computed order. -/
theorem multiplicativeOrder_of_iff {a m d : Nat} (hd : 0 < d) (hdm : d ≤ m)
    (period : ∀ n, a^n % m = 1 % m ↔ d ∣ n) : multiplicativeOrder a m = d := by
  let p := fun i => Nat.powMod a (i+1) m == 1 % m
  have hi : d-1 < (List.range m).length := by simp; omega
  have hs : (List.range m).findIdx? p = some (d-1) := by
    apply List.findIdx?_eq_some_iff_findIdx_eq.2
    refine ⟨hi, (List.findIdx_eq hi).2 ⟨?_, ?_⟩⟩
    · simp only [p, List.getElem_range, Nat.powMod_def, beq_iff_eq]
      rw [show d - 1 + 1 = d by omega]
      exact (period d).2 (Nat.dvd_refl d)
    · intro j hj
      simp only [p, List.getElem_range, Nat.powMod_def, beq_eq_false_iff_ne]
      intro h
      have := Nat.le_of_dvd (Nat.succ_pos j) ((period _).1 h)
      omega
  change ((List.findIdx? p (List.range m)).map Nat.succ).getD 0 = d
  rw [hs]
  simp; omega

/-- Two is a primitive root modulo every positive power of three. -/
theorem ord_two_mod_pow_three {k : Nat} (hk : 0 < k) :
    multiplicativeOrder 2 (3^k) = 2 * 3^(k-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one]
  have hpos : 0 < 3^j := Nat.pow_pos (by decide)
  apply multiplicativeOrder_of_iff (by omega) (by rw [Nat.pow_succ]; omega)
  intro n
  rw [Nat.mod_eq_of_lt (a := 1) (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))]
  simpa using (two_pow_mod_pow_three_eq_one_iff (n := n) hk)

private theorem two_pow_injective_on_period {k i j : Nat} (hk : 0 < k)
    (hij : i < j) (hj : j < 2 * 3^(k-1)) : 2^i % 3^k ≠ 2^j % 3^k := by
  intro h
  let d := 2 * 3^(k-1)
  have hper : 2^d % 3^k = 1 := (two_pow_mod_pow_three_eq_one_iff hk).2 (Nat.dvd_refl _)
  have hr : (2^i * 2^(d-i)) % 3^k = (2^j * 2^(d-i)) % 3^k := by
    rw [Nat.mul_mod, h, ← Nat.mul_mod]
  rw [← Nat.pow_add, ← Nat.pow_add,
    show i + (d-i) = d by dsimp [d]; omega,
    show j + (d-i) = d + (j-i) by dsimp [d]; omega,
    hper, Nat.pow_add, Nat.mul_mod, hper, Nat.one_mul, Nat.mod_mod] at hr
  have hdvd := (two_pow_mod_pow_three_eq_one_iff hk).1 hr.symm
  have := Nat.le_of_dvd (by omega : 0 < j-i) hdvd
  omega

/-- Every class coprime to three occurs at an exponent below the order of two. -/
theorem two_generates_mod_pow_three {k c : Nat} (hk : 0 < k) (hc : Nat.gcd c 3 = 1) :
    ∃ e < 2 * 3^(k-1), 2^e % 3^k = c % 3^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one]
  let m := 3^(j+1)
  let d := 2 * 3^j
  let powers := (List.range d).map (fun i => 2^i % m)
  -- Enumerate exactly the residues 3q+1 and 3q+2, interleaved by increasing q.
  let units := (List.range d).map (fun i => 3*(i/2) + i%2 + 1)
  have h3 : 3 ∣ m := by dsimp [m]; rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have hm : 0 < m := Nat.pow_pos (by decide)
  have hmem (r : Nat) (hr : r < m) (hunit : r % 3 ≠ 0) : r ∈ units := by
    apply List.mem_map.2
    refine ⟨2 * (r/3) + (r%3 - 1), List.mem_range.2 ?_, ?_⟩
    · dsimp [m] at hr
      rw [Nat.pow_succ] at hr
      dsimp [d]; omega
    · omega
  have hsub : powers ⊆ units := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
    exact hmem _ (Nat.mod_lt _ hm) (by rw [Nat.mod_mod_of_dvd _ h3, two_pow_mod_three]; omega)
  have hd : powers.Nodup := by
    apply List.pairwise_map.2
    apply List.pairwise_lt_range.imp_of_mem
    intro i l _ hl hil
    exact two_pow_injective_on_period hk hil (by simpa [d] using List.mem_range.1 hl)
  have hcu : c % m ∈ units := by
    apply hmem _ (Nat.mod_lt _ hm)
    rw [Nat.mod_mod_of_dvd _ h3]
    intro h
    have := Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
      (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_refl 3)
    exact this hc
  have hcp : c % m ∈ powers := by
    apply Classical.byContradiction
    intro h
    have hn : (c % m :: powers).Nodup := List.nodup_cons.2 ⟨h, hd⟩
    have hle := hn.length_le_of_subset (l₂ := units) (by
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hcu
      · exact hsub hr)
    simp [powers, units] at hle
    omega
  obtain ⟨i, hi, hi'⟩ := List.mem_map.1 hcp
  exact ⟨i, List.mem_range.1 hi, hi'⟩

/-! ## The signed Collatz denominator -/

/-- Write `g = gcd k S`. An odd prime dividing the primitive difference gains
exactly `v_p(g)` in the full Collatz denominator, with either sign allowed. -/
theorem padicVal_collatz_denominator {p k S : Nat} (hp : IsPrime p) (h3 : 3 ≤ p)
    (hd : (p : Int) ∣ (2 : Int)^(S / Nat.gcd k S) - 3^(k / Nat.gcd k S)) :
    padicValInt p ((2 : Int)^S - 3^k) =
      padicValInt p ((2 : Int)^(S / Nat.gcd k S) - 3^(k / Nat.gcd k S)) +
      padicVal p (Nat.gcd k S) := by
  by_cases hk0 : k = 0
  · subst k
    by_cases hS : S = 0
    · simp [hS]
    · have h : (p : Int) ∣ 1 := by simpa [Nat.div_self (Nat.pos_of_ne_zero hS)] using hd
      have := Nat.le_of_dvd (by decide : 0 < 1) (Int.ofNat_dvd.1 h)
      omega
  let g := Nat.gcd k S
  let a := 2^(S/g)
  let b := 3^(k/g)
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have hg : 0 < g := Nat.gcd_pos_of_pos_left S hk
  have hk' : 0 < k/g := Nat.div_gcd_pos_of_pos_left S hk
  have hb3 : b % 3 = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk')
    simp [b, ht, Nat.pow_succ]
  have hab : a ≠ b := by
    intro h
    have h' := congrArg (· % 3) h
    rw [hb3, show a % 3 = 1 + (S/g)%2 from two_pow_mod_three _] at h'
    omega
  have hc : Nat.Coprime p 2 := hp.coprime_of_not_dvd fun h =>
    (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h)
  have ha : ¬(p : Int) ∣ (a : Int) := by
    intro h
    have := (hc.pow_right (S/g)).eq_one_of_dvd (Int.ofNat_dvd.1 h)
    omega
  have h := lte_odd_prime_sub_int (a := (a : Int)) (b := (b : Int))
    hp h3 (by omega) hg hd ha
  have hS : S/g * g = S := Nat.div_mul_cancel (Nat.gcd_dvd_right k S)
  have hk'' : k/g * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k S)
  change padicValInt p (((2 : Int)^(S/g))^g - ((3 : Int)^(k/g))^g) = _ at h
  rw [← Int.pow_mul, ← Int.pow_mul, hS, hk''] at h
  exact h

/-! ## Bézout coefficients and modular inverses -/

/-- Extended Euclidean coefficients. The first coefficient is an inverse of a modulo b
whenever a and b are coprime. -/
def bezoutCoeffs (a b : Nat) : Int × Int :=
  if _h : a = 0 then (0, 1) else
    let (u, v) := bezoutCoeffs (b % a) a
    (v - (b / a : Nat) * u, u)
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

theorem bezout_spec (a b : Nat) :
    (bezoutCoeffs a b).1 * (a : Int) + (bezoutCoeffs a b).2 * (b : Int) = (a.gcd b : Int) := by
  rw [bezoutCoeffs]
  split
  · subst a
    simp
  · have ih := bezout_spec (b % a) a
    rw [Nat.gcd_rec]
    have e : ((b % a : Nat) : Int) + (a : Int) * ((b / a : Nat) : Int) = (b : Int) := by
      exact_mod_cast Nat.mod_add_div b a
    dsimp only
    grind only
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

open Fin.IntCast Fin.NatCast in
open Lean.Grind in
theorem bezout_inverse {d M : Nat} [NeZero M] (h : d.gcd M = 1) :
    (d : Fin M) * ((bezoutCoeffs d M).1 : Fin M) = 1 := by
  have e := congrArg (fun z : Int => (z : Fin M)) (bezout_spec d M)
  simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, h] at e
  have hM : (M : Fin M) = 0 := Fin.ext (Nat.mod_self _)
  rw [hM] at e
  grind only

/-! ## The odd-denominator localization -/

/-- An integral numerator and a positive odd denominator, before identifying fractions. -/
structure OddFraction where
  num : Int
  den : Nat
  odd_den : den % 2 = 1
deriving Repr

namespace OddFraction

/-- Equality after clearing denominators. -/
def Equiv (x y : OddFraction) : Prop := x.num * y.den = y.num * x.den

instance setoid : Setoid OddFraction where
  r := Equiv
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => Eq.symm h
    trans := by
      intro x y z h₁ h₂
      change x.num * (y.den : Int) = _ at h₁
      change y.num * (z.den : Int) = _ at h₂
      change x.num * (z.den : Int) = _
      have hy := y.odd_den
      have hy' : (y.den : Int) ≠ 0 := by omega
      apply Int.eq_of_mul_eq_mul_right hy'
      calc
        x.num * (z.den : Int) * y.den = (x.num * y.den) * z.den := by ac_rfl
        _ = (y.num * z.den) * x.den := by rw [h₁]; ac_rfl
        _ = _ := by rw [h₂]; ac_rfl }

def ofInt (z : Int) : OddFraction := ⟨z, 1, rfl⟩

def add (x y : OddFraction) : OddFraction :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den,
   by rw [Nat.mul_mod, x.odd_den, y.odd_den]⟩

def mul (x y : OddFraction) : OddFraction :=
  ⟨x.num * y.num, x.den * y.den, by rw [Nat.mul_mod, x.odd_den, y.odd_den]⟩

def neg (x : OddFraction) : OddFraction := ⟨-x.num, x.den, x.odd_den⟩

theorem add_equiv {x y u v : OddFraction} (h : x.Equiv u) (k : y.Equiv v) :
    (x.add y).Equiv (u.add v) := by
  simp only [Equiv, add, Int.natCast_mul] at *
  grind only

theorem mul_equiv {x y u v : OddFraction} (h : x.Equiv u) (k : y.Equiv v) :
    (x.mul y).Equiv (u.mul v) := by
  simp only [Equiv, mul, Int.natCast_mul] at *
  grind only

theorem neg_equiv {x y : OddFraction} (h : x.Equiv y) : x.neg.Equiv y.neg := by
  simp only [Equiv, neg] at *
  grind only

end OddFraction

/-- The localization of the integers at (2), with one quotient element for each fraction. -/
def DyadicRat := Quotient OddFraction.setoid

namespace DyadicRat

def mk (x : OddFraction) : DyadicRat := Quotient.mk _ x

theorem mk_eq {x y : OddFraction} : mk x = mk y ↔ x.Equiv y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := OddFraction.setoid) h⟩

def ofInt (z : Int) : DyadicRat := mk (.ofInt z)

def add (x y : DyadicRat) : DyadicRat :=
  Quotient.liftOn₂ x y (fun r s => mk (r.add s)) fun _ _ _ _ h k =>
    Quotient.sound (OddFraction.add_equiv h k)

def mul (x y : DyadicRat) : DyadicRat :=
  Quotient.liftOn₂ x y (fun r s => mk (r.mul s)) fun _ _ _ _ h k =>
    Quotient.sound (OddFraction.mul_equiv h k)

def neg (x : DyadicRat) : DyadicRat :=
  Quotient.liftOn x (fun r => mk r.neg) fun _ _ h => Quotient.sound (OddFraction.neg_equiv h)

def sub (x y : DyadicRat) : DyadicRat := add x (neg y)

instance : Add DyadicRat := ⟨add⟩
instance : Mul DyadicRat := ⟨mul⟩
instance : Neg DyadicRat := ⟨neg⟩
instance : Sub DyadicRat := ⟨sub⟩
instance (n : Nat) : OfNat DyadicRat n := ⟨ofInt n⟩
instance : NatCast DyadicRat := ⟨fun n => ofInt n⟩
instance : IntCast DyadicRat := ⟨ofInt⟩

private def pow (x : DyadicRat) : Nat → DyadicRat
  | 0 => 1
  | n+1 => pow x n * x

instance : HPow DyadicRat Nat DyadicRat := ⟨pow⟩
instance : SMul Nat DyadicRat := ⟨fun n x => ofInt n * x⟩
instance : SMul Int DyadicRat := ⟨fun z x => ofInt z * x⟩

-- Reduce a polynomial identity on the quotient to an integer identity after clearing denominators.
local macro "fraction_ring" : tactic => `(tactic|
  (apply Quotient.sound (s := OddFraction.setoid)
   change OddFraction.Equiv _ _
   simp only [OddFraction.Equiv, OddFraction.add, OddFraction.mul, OddFraction.neg,
     OddFraction.ofInt, Int.natCast_mul, Int.natCast_one]
   all_goals grind only))

instance commRing : Lean.Grind.CommRing DyadicRat where
  add_zero x := by induction x using Quotient.ind with | _ x => fraction_ring
  add_comm x y := by induction x, y using Quotient.ind₂ with | _ x y => fraction_ring
  add_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ x y z => fraction_ring
  mul_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ x y z => fraction_ring
  mul_one x := by induction x using Quotient.ind with | _ x => fraction_ring
  one_mul x := by induction x using Quotient.ind with | _ x => fraction_ring
  mul_zero x := by induction x using Quotient.ind with | _ x => fraction_ring
  zero_mul x := by induction x using Quotient.ind with | _ x => fraction_ring
  mul_comm x y := by induction x, y using Quotient.ind₂ with | _ x y => fraction_ring
  left_distrib x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ x y z => fraction_ring
  right_distrib x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ x y z => fraction_ring
  neg_add_cancel x := by induction x using Quotient.ind with | _ x => fraction_ring
  sub_eq_add_neg _ _ := rfl
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by fraction_ring
  intCast_neg _ := by fraction_ring
  neg_zsmul i x := by induction x using Quotient.ind with | _ x => fraction_ring

private theorem den_int_odd (r : OddFraction) : (r.den : Int) % 2 = 1 := by
  have := r.odd_den
  omega

private theorem parity_equiv {r s : OddFraction} (h : r.Equiv s) : r.num % 2 = s.num % 2 := by
  have e := congrArg (fun z : Int => z % 2) h
  change (r.num * (s.den : Int)) % 2 = (s.num * (r.den : Int)) % 2 at e
  simpa only [Int.mul_emod _ _ 2, den_int_odd, Int.mul_one, Int.emod_emod] using e

/-- The low bit of a fraction is the low bit of its numerator. -/
def parity (x : DyadicRat) : Int :=
  Quotient.liftOn x (fun r => r.num % 2) fun _ _ h => parity_equiv h

def isOdd (x : DyadicRat) : Prop := parity x = 1

instance (x : DyadicRat) : Decidable (isOdd x) := inferInstanceAs (Decidable (parity x = 1))

theorem parity_mk (r : OddFraction) : parity (mk r) = r.num % 2 := rfl

private def halfRep (r : OddFraction) : OddFraction :=
  ⟨if r.num % 2 = 0 then r.num / 2 else 0, r.den, r.odd_den⟩

private theorem halfRep_equiv {r s : OddFraction} (h : r.Equiv s) :
    (halfRep r).Equiv (halfRep s) := by
  have e := parity_equiv h
  simp only [halfRep, OddFraction.Equiv] at *
  by_cases hr : r.num % 2 = 0
  · have hs : s.num % 2 = 0 := e ▸ hr
    simp only [ite_eq_left hr, ite_eq_left hs]
    have h₁ : r.num / 2 * 2 = r.num := by omega
    have h₂ : s.num / 2 * 2 = s.num := by omega
    grind only
  · have hs : s.num % 2 ≠ 0 := e ▸ hr
    simp [hr, hs]

/-- Exact division by two on the even elements. -/
def half (x : DyadicRat) (_ : ¬ isOdd x) : DyadicRat :=
  Quotient.liftOn x (fun r => mk (halfRep r))
    fun _ _ h => Quotient.sound (s := OddFraction.setoid) (halfRep_equiv h)

theorem two_mul_half (x : DyadicRat) (h : ¬ isOdd x) : 2 * half x h = x := by
  induction x using Quotient.ind with
  | _ r =>
    change r.num % 2 ≠ 1 at h
    have h₀ : r.num % 2 = 0 := by omega
    have h₂ : 2 * (r.num / 2) = r.num := by omega
    apply Quotient.sound (s := OddFraction.setoid)
    change (OddFraction.mul (.ofInt 2) (halfRep r)).Equiv r
    simp [OddFraction.Equiv, OddFraction.mul, OddFraction.ofInt, halfRep, h₀, h₂]

theorem odd_affine_even (q d : Int) (hq : q % 2 = 1) (hd : d % 2 = 1)
    {x : DyadicRat} (hx : isOdd x) : ¬ isOdd (ofInt q * x + ofInt d) := by
  induction x using Quotient.ind with
  | _ r =>
    change r.num % 2 = 1 at hx
    change (q * r.num * 1 + d * ((1 * r.den : Nat) : Int)) % 2 ≠ 1
    simp only [Int.mul_one, Nat.one_mul]
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod d, hq, hd, hx, den_int_odd]
    decide

/-- Accelerated generalized Collatz map. Its odd branch is (q*x+d)/2. -/
def affineStep (q d : Int) (hq : q % 2 = 1) (hd : d % 2 = 1) (x : DyadicRat) : DyadicRat :=
  if h : isOdd x then half _ (odd_affine_even q d hq hd h) else half x h

theorem two_mul_affineStep (q d : Int) (hq : q % 2 = 1) (hd : d % 2 = 1) (x : DyadicRat) :
    2 * affineStep q d hq hd x = if isOdd x then ofInt q * x + ofInt d else x := by
  by_cases h : isOdd x <;> simp [affineStep, h, two_mul_half]

@[simp] theorem mk_add (r s : OddFraction) : mk (r.add s) = mk r + mk s := rfl
@[simp] theorem mk_mul (r s : OddFraction) : mk (r.mul s) = mk r * mk s := rfl
@[simp] theorem mk_neg (r : OddFraction) : mk r.neg = -mk r := rfl

theorem ofInt_inj {a b : Int} : ofInt a = ofInt b ↔ a = b := by
  change mk (OddFraction.ofInt a) = mk (OddFraction.ofInt b) ↔ _
  simp [mk_eq, OddFraction.Equiv, OddFraction.ofInt]

/-- Multiplying by two is injective even though two has no inverse in this ring. -/
theorem two_mul_inj {x y : DyadicRat} : (2 : DyadicRat) * x = 2 * y ↔ x = y := by
  induction x, y using Quotient.ind₂ with
  | _ r s =>
    change mk ((OddFraction.ofInt 2).mul r) = mk ((OddFraction.ofInt 2).mul s) ↔ mk r = mk s
    simp only [mk_eq, OddFraction.Equiv, OddFraction.mul, OddFraction.ofInt, Nat.one_mul]
    constructor <;> intro h <;> grind only

theorem half_eq_iff {x y : DyadicRat} (h : ¬ isOdd x) : half x h = y ↔ 2 * y = x := by
  rw [← two_mul_inj, two_mul_half, eq_comm]

theorem half_mk (r : OddFraction) (h : ¬ isOdd (mk r)) :
    half (mk r) h = mk ⟨r.num / 2, r.den, r.odd_den⟩ := by
  change r.num % 2 ≠ 1 at h
  change mk (halfRep r) = _
  simp [halfRep, show r.num % 2 = 0 by omega]

/-! ### Modular reduction -/

open Fin.IntCast Fin.NatCast

/-- Evaluation of a representative in the residue ring, using its Bézout inverse.
The correctness and uniqueness lemmas require an invertible denominator. -/
def reduceRep (M : Nat) [NeZero M] (r : OddFraction) : Fin M :=
  (r.num : Fin M) * ((bezoutCoeffs r.den M).1 : Fin M)

theorem reduceRep_spec {M : Nat} [NeZero M] (r : OddFraction) (h : r.den.gcd M = 1) :
    reduceRep M r * (r.den : Fin M) = (r.num : Fin M) := by
  have := bezout_inverse h
  unfold reduceRep
  grind only

private theorem reduceRep_unique {M : Nat} [NeZero M] {r : OddFraction} (h : r.den.gcd M = 1)
    {z : Fin M} (e : z * (r.den : Fin M) = (r.num : Fin M)) : z = reduceRep M r := by
  have := bezout_inverse h
  unfold reduceRep
  grind only

open Lean.Grind in
theorem reduceRep_equiv {M : Nat} [NeZero M] {r s : OddFraction} (h : r.Equiv s)
    (hr : r.den.gcd M = 1) (hs : s.den.gcd M = 1) : reduceRep M r = reduceRep M s := by
  have e := congrArg (fun z : Int => (z : Fin M)) h
  change ((r.num * s.den : Int) : Fin M) = ((s.num * r.den : Int) : Fin M) at e
  simp only [Ring.intCast_mul, Ring.intCast_natCast] at e
  have := bezout_inverse hr
  have := bezout_inverse hs
  unfold reduceRep
  grind only

private theorem gcd_den_mul {M : Nat} {r s : OddFraction} (hr : r.den.gcd M = 1)
    (hs : s.den.gcd M = 1) : (r.den * s.den).gcd M = 1 := by
  rwa [Nat.gcd_mul_right_left_of_gcd_eq_one hr]

open Lean.Grind in
private theorem reduceRep_add {M : Nat} [NeZero M] {r s : OddFraction}
    (hr : r.den.gcd M = 1) (hs : s.den.gcd M = 1) :
    reduceRep M (r.add s) = reduceRep M r + reduceRep M s := by
  apply Eq.symm
  apply reduceRep_unique (r := r.add s) (gcd_den_mul hr hs)
  simp only [OddFraction.add, Semiring.natCast_mul, Ring.intCast_add, Ring.intCast_mul,
    Ring.intCast_natCast]
  have := reduceRep_spec r hr
  have := reduceRep_spec s hs
  grind only

open Lean.Grind in
private theorem reduceRep_mul {M : Nat} [NeZero M] {r s : OddFraction}
    (hr : r.den.gcd M = 1) (hs : s.den.gcd M = 1) :
    reduceRep M (r.mul s) = reduceRep M r * reduceRep M s := by
  apply Eq.symm
  apply reduceRep_unique (r := r.mul s) (gcd_den_mul hr hs)
  simp only [OddFraction.mul, Semiring.natCast_mul, Ring.intCast_mul]
  have := reduceRep_spec r hr
  have := reduceRep_spec s hs
  grind only

open Lean.Grind in
private theorem reduceRep_ofInt (M : Nat) [NeZero M] (z : Int) :
    reduceRep M (.ofInt z) = (z : Fin M) := by
  apply Eq.symm
  apply reduceRep_unique (r := .ofInt z) (Nat.gcd_one_left M)
  change (z : Fin M) * 1 = (z : Fin M)
  grind only

private theorem den_coprime_pow_two (r : OddFraction) (m : Nat) : r.den.gcd (2 ^ m) = 1 := by
  apply Nat.gcd_pow_right_of_gcd_eq_one
  rw [Nat.gcd_comm, Nat.gcd_rec, r.odd_den]
  decide

/-- Ring-valued modular reduction, including the one-element ring at m = 0. -/
def reducePowTwo (m : Nat) (x : DyadicRat) : Fin (2 ^ m) :=
  Quotient.liftOn x (reduceRep (2 ^ m)) fun r s h =>
    reduceRep_equiv h (den_coprime_pow_two r m) (den_coprime_pow_two s m)

/-- Least nonnegative residue modulo 2^m. -/
def modPowTwo (m : Nat) (x : DyadicRat) : Nat := (reducePowTwo m x).val

theorem modPowTwo_lt (m : Nat) (x : DyadicRat) : modPowTwo m x < 2 ^ m :=
  (reducePowTwo m x).isLt

theorem reducePowTwo_ofInt (m : Nat) (z : Int) : reducePowTwo m (ofInt z) = (z : Fin (2^m)) :=
  reduceRep_ofInt _ _

theorem modPowTwo_add (m : Nat) (x y : DyadicRat) :
    modPowTwo m (x + y) = (modPowTwo m x + modPowTwo m y) % (2 ^ m) := by
  induction x, y using Quotient.ind₂ with
  | _ r s => exact congrArg Fin.val (reduceRep_add (den_coprime_pow_two r m) (den_coprime_pow_two s m))

theorem modPowTwo_mul (m : Nat) (x y : DyadicRat) :
    modPowTwo m (x * y) = (modPowTwo m x * modPowTwo m y) % (2 ^ m) := by
  induction x, y using Quotient.ind₂ with
  | _ r s => exact congrArg Fin.val (reduceRep_mul (den_coprime_pow_two r m) (den_coprime_pow_two s m))

/-- Fin-valued versions expose the usual unital ring homomorphism laws directly. -/
theorem reducePowTwo_add (m : Nat) (x y : DyadicRat) :
    reducePowTwo m (x + y) = reducePowTwo m x + reducePowTwo m y :=
  Fin.ext (modPowTwo_add m x y)

theorem reducePowTwo_mul (m : Nat) (x y : DyadicRat) :
    reducePowTwo m (x * y) = reducePowTwo m x * reducePowTwo m y :=
  Fin.ext (modPowTwo_mul m x y)

theorem reducePowTwo_neg (m : Nat) (x : DyadicRat) :
    reducePowTwo m (-x) = -reducePowTwo m x := by
  have h := reducePowTwo_add m (-x) x
  rw [Lean.Grind.Ring.neg_add_cancel] at h
  have h₀ := reducePowTwo_ofInt m 0
  change reducePowTwo m 0 = _ at h₀
  rw [h₀] at h
  grind only

theorem reducePowTwo_sub (m : Nat) (x y : DyadicRat) :
    reducePowTwo m (x - y) = reducePowTwo m x - reducePowTwo m y := by
  change reducePowTwo m (x + -y) = _
  rw [reducePowTwo_add, reducePowTwo_neg]
  grind only

private theorem val_fin_intCast {M : Nat} [NeZero M] (z : Int) :
    (z : Fin M).val = (z % (M : Int)).toNat := by
  have hp : 0 < M := Nat.pos_of_neZero M
  have h₀ : 0 ≤ z % (M : Int) := Int.emod_nonneg _ (by omega)
  have hlt := Int.emod_lt_of_pos z (show (0 : Int) < M by omega)
  rw [← Lean.Grind.IsCharP.intCast_emod M z, ← Int.toNat_of_nonneg h₀,
    Lean.Grind.Ring.intCast_natCast]
  change (z % (M : Int)).toNat % M = _
  rw [Nat.mod_eq_of_lt (show (z % (M : Int)).toNat < M by omega), Int.toNat_natCast]

theorem modPowTwo_ofInt (m : Nat) (z : Int) :
    modPowTwo m (ofInt z) = (z % ((2^m : Nat) : Int)).toNat := by
  unfold modPowTwo
  rw [reducePowTwo_ofInt, val_fin_intCast]

/-- Clearing the denominator characterizes the residue of a fraction. -/
theorem modPowTwo_spec (m : Nat) (r : OddFraction) :
    (modPowTwo m (mk r) * r.den) % (2^m) = (r.num % ((2^m : Nat) : Int)).toNat := by
  have h := congrArg Fin.val (reduceRep_spec r (den_coprime_pow_two r m))
  rw [Fin.val_mul, val_fin_intCast] at h
  change (modPowTwo m (mk r) * (r.den % (2^m))) % (2^m) = _ at h
  simpa only [Nat.mul_mod_mod] using h

theorem isOdd_iff_modPowTwo_one (x : DyadicRat) : isOdd x ↔ modPowTwo 1 x = 1 := by
  induction x using Quotient.ind with
  | _ r =>
    have h := modPowTwo_spec 1 r
    change (modPowTwo 1 (mk r) * r.den) % 2 = (r.num % 2).toNat at h
    rw [Nat.mul_mod, r.odd_den, Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt (modPowTwo_lt 1 (mk r))] at h
    change r.num % 2 = 1 ↔ modPowTwo 1 (mk r) = 1
    omega

/-- The subring on which reduction modulo M exists. A fraction may have both
admissible and inadmissible representatives, so the condition is existential. -/
def Admissible (M : Nat) (x : DyadicRat) : Prop := ∃ r : OddFraction, mk r = x ∧ r.den.gcd M = 1

theorem admissible_mk {M : Nat} {r : OddFraction} (h : r.den.gcd M = 1) : Admissible M (mk r) :=
  ⟨r, rfl, h⟩

theorem admissible_ofInt (M : Nat) (z : Int) : Admissible M (ofInt z) :=
  admissible_mk (r := .ofInt z) (Nat.gcd_one_left M)

theorem Admissible.add {M : Nat} {x y : DyadicRat} (hx : Admissible M x) (hy : Admissible M y) :
    Admissible M (x + y) := by
  obtain ⟨r, rfl, hr⟩ := hx
  obtain ⟨s, rfl, hs⟩ := hy
  exact admissible_mk (r := r.add s) (gcd_den_mul hr hs)

theorem Admissible.mul {M : Nat} {x y : DyadicRat} (hx : Admissible M x) (hy : Admissible M y) :
    Admissible M (x * y) := by
  obtain ⟨r, rfl, hr⟩ := hx
  obtain ⟨s, rfl, hs⟩ := hy
  exact admissible_mk (r := r.mul s) (gcd_den_mul hr hs)

theorem Admissible.neg {M : Nat} {x : DyadicRat} (hx : Admissible M x) : Admissible M (-x) := by
  obtain ⟨r, rfl, hr⟩ := hx
  exact admissible_mk (r := r.neg) hr

theorem Admissible.sub {M : Nat} {x y : DyadicRat} (hx : Admissible M x) (hy : Admissible M y) :
    Admissible M (x - y) := hx.add hy.neg

/-- Reduction on the admissible subring. This works for every positive modulus,
in particular for odd M. On a supplied fraction use `modOddCoprime_mk` to compute. -/
noncomputable def modOddCoprime (M : Nat) [NeZero M] (x : DyadicRat) (h : Admissible M x) : Nat :=
  (reduceRep M h.choose).val

theorem modOddCoprime_mk {M : Nat} [NeZero M] (r : OddFraction) (hr : r.den.gcd M = 1) :
    modOddCoprime M (mk r) (admissible_mk hr) = (reduceRep M r).val := by
  let h := admissible_mk hr
  exact congrArg Fin.val (reduceRep_equiv (mk_eq.mp h.choose_spec.1) h.choose_spec.2 hr)

theorem modOddCoprime_ofInt (M : Nat) [NeZero M] (z : Int) :
    modOddCoprime M (ofInt z) (admissible_ofInt M z) = (z : Fin M).val := by
  exact (modOddCoprime_mk (.ofInt z) (Nat.gcd_one_left M)).trans (congrArg Fin.val (reduceRep_ofInt M z))

theorem modOddCoprime_lt (M : Nat) [NeZero M] (x : DyadicRat) (h : Admissible M x) :
    modOddCoprime M x h < M := (reduceRep M h.choose).isLt

theorem modOddCoprime_add {M : Nat} [NeZero M] {x y : DyadicRat}
    (hx : Admissible M x) (hy : Admissible M y) :
    modOddCoprime M (x + y) (hx.add hy) = (modOddCoprime M x hx + modOddCoprime M y hy) % M := by
  obtain ⟨r, rfl, hr⟩ := hx
  obtain ⟨s, rfl, hs⟩ := hy
  change modOddCoprime M (mk (r.add s)) _ = _
  rw [modOddCoprime_mk (r.add s) (gcd_den_mul hr hs), modOddCoprime_mk r hr, modOddCoprime_mk s hs]
  exact congrArg Fin.val (reduceRep_add hr hs)

theorem modOddCoprime_mul {M : Nat} [NeZero M] {x y : DyadicRat}
    (hx : Admissible M x) (hy : Admissible M y) :
    modOddCoprime M (x * y) (hx.mul hy) = (modOddCoprime M x hx * modOddCoprime M y hy) % M := by
  obtain ⟨r, rfl, hr⟩ := hx
  obtain ⟨s, rfl, hs⟩ := hy
  change modOddCoprime M (mk (r.mul s)) _ = _
  rw [modOddCoprime_mk (r.mul s) (gcd_den_mul hr hs), modOddCoprime_mk r hr, modOddCoprime_mk s hs]
  exact congrArg Fin.val (reduceRep_mul hr hs)

/-- A residue at an admissible representative solves den * residue ≡ num. -/
theorem modOddCoprime_spec {M : Nat} [NeZero M] (r : OddFraction) (hr : r.den.gcd M = 1) :
    (modOddCoprime M (mk r) (admissible_mk hr) * r.den) % M = (r.num % (M : Int)).toNat := by
  rw [modOddCoprime_mk r hr]
  have h := congrArg Fin.val (reduceRep_spec r hr)
  rw [Fin.val_mul, val_fin_intCast] at h
  change ((reduceRep M r).val * (r.den % M)) % M = _ at h
  simpa only [Nat.mul_mod_mod] using h

theorem modOddCoprime_neg {M : Nat} [NeZero M] {x : DyadicRat} (hx : Admissible M x) :
    modOddCoprime M (-x) hx.neg = (M - modOddCoprime M x hx) % M := by
  obtain ⟨r, rfl, hr⟩ := hx
  change modOddCoprime M (mk r.neg) _ = _
  rw [modOddCoprime_mk r.neg hr, modOddCoprime_mk r hr]
  change (reduceRep M r.neg).val = (-(reduceRep M r)).val
  apply congrArg Fin.val
  apply Eq.symm
  apply reduceRep_unique (r := r.neg) hr
  change -(reduceRep M r) * (r.den : Fin M) = ((-r.num : Int) : Fin M)
  rw [Lean.Grind.Ring.intCast_neg]
  have := reduceRep_spec r hr
  grind only

theorem admissible_powTwo (m : Nat) (x : DyadicRat) : Admissible (2^m) x := by
  induction x using Quotient.ind with
  | _ r => exact admissible_mk (den_coprime_pow_two r m)

theorem modOddCoprime_powTwo (m : Nat) (x : DyadicRat) :
    modOddCoprime (2^m) x (admissible_powTwo m x) = modPowTwo m x := by
  induction x using Quotient.ind with
  | _ r => exact modOddCoprime_mk r (den_coprime_pow_two r m)

end DyadicRat

/-! ## Chinese remainders -/

/-- The representative in `[0, m*n)` combining residues `r mod m` and `s mod n`
when the moduli are positive and coprime. The coefficients come from Euclid's algorithm. -/
def crt (m n r s : Nat) : Nat :=
  let u := (bezoutCoeffs m n).1
  (((r : Int) + m * u * ((s : Int) - r)) % (m * n : Nat)).toNat

private theorem int_mod_eq_iff_dvd_delta {a b M : Int} : a % M = b % M ↔ M ∣ a - b := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

theorem crt_spec {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n) (r s : Nat) :
    crt m n r s < m*n ∧ crt m n r s % m = r % m ∧ crt m n r s % n = s % n := by
  let u := (bezoutCoeffs m n).1
  let v := (bezoutCoeffs m n).2
  let x := (r : Int) + m * u * ((s : Int) - r)
  have hmn : 0 < (↑(m*n) : Int) := Int.ofNat_lt.mpr (Nat.mul_pos hm hn)
  have hx : 0 ≤ x % (m*n : Nat) := Int.emod_nonneg _ (by omega)
  have hxcast : (crt m n r s : Int) = x % (m*n : Nat) := Int.toNat_of_nonneg hx
  have hbez : u * (m : Int) + v * (n : Int) = 1 := by
    simpa only [hc.gcd_eq_one, Int.natCast_one] using bezout_spec m n
  refine ⟨(Int.toNat_lt hx).2 (Int.emod_lt_of_pos _ hmn), ?_, ?_⟩
  · apply Int.natCast_inj.1
    rw [Int.natCast_emod, Int.natCast_emod, hxcast, Int.emod_emod_of_dvd _
      (Int.ofNat_dvd.2 (Nat.dvd_mul_right m n)), int_mod_eq_iff_dvd_delta]
    exact ⟨u * ((s : Int) - r), by dsimp [x]; grind⟩
  · apply Int.natCast_inj.1
    rw [Int.natCast_emod, Int.natCast_emod, hxcast, Int.emod_emod_of_dvd _
      (Int.ofNat_dvd.2 (Nat.dvd_mul_left n m)), int_mod_eq_iff_dvd_delta]
    refine ⟨v * ((r : Int) - s), ?_⟩
    dsimp [x]
    have := congrArg (· * ((s : Int) - r)) hbez
    grind

private theorem nat_mod_eq_iff_int_dvd_delta (a b m : Nat) :
    a%m = b%m ↔ (m : Int) ∣ (a : Int) - b := by
  rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod, int_mod_eq_iff_dvd_delta]

/-- Two residues agree modulo a coprime product precisely when both projections agree. -/
theorem mod_mul_eq_iff {m n : Nat} (hc : Nat.Coprime m n) (x y : Nat) :
    x % (m*n) = y % (m*n) ↔ x%m = y%m ∧ x%n = y%n := by
  simp only [nat_mod_eq_iff_int_dvd_delta, Int.ofNat_dvd_left]
  exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right m n) h,
    Nat.dvd_trans (Nat.dvd_mul_left n m) h⟩, fun ⟨hm, hn⟩ => hc.mul_dvd_of_dvd_of_dvd hm hn⟩

theorem crt_unique {m n r s x : Nat} (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n)
    (hx : x < m*n) (hr : x%m = r%m) (hs : x%n = s%n) : x = crt m n r s := by
  obtain ⟨hlt, hm', hn'⟩ := crt_spec hm hn hc r s
  have h := (mod_mul_eq_iff hc x (crt m n r s)).2 ⟨hr.trans hm'.symm, hs.trans hn'.symm⟩
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hlt] using h

/-- Combine a residue at `2^a` and one at `3^b`, including either exponent zero. -/
def crtTwoThree (a b r s : Nat) : Nat := crt (2^a) (3^b) r s

theorem crtTwoThree_spec (a b r s : Nat) :
    crtTwoThree a b r s < 2^a * 3^b ∧
    crtTwoThree a b r s % 2^a = r % 2^a ∧ crtTwoThree a b r s % 3^b = s % 3^b :=
  crt_spec (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (Nat.Coprime.pow a b (by decide)) r s

theorem crtTwoThree_unique {a b r s x : Nat} (hx : x < 2^a * 3^b)
    (hr : x % 2^a = r % 2^a) (hs : x % 3^b = s % 3^b) : x = crtTwoThree a b r s :=
  crt_unique (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (Nat.Coprime.pow a b (by decide)) hx hr hs

/-! ## Axiom inventory -/

#print axioms isPrime_two
#print axioms isPrime_three
#print axioms IsPrime.coprime_of_not_dvd
#print axioms IsPrime.dvd_mul
#print axioms padicVal_zero
#print axioms padicVal_one
#print axioms padicVal_factor
#print axioms pow_padicVal_dvd
#print axioms not_pow_succ_padicVal_dvd
#print axioms padicVal_dvd_iff
#print axioms padicVal_eq_iff
#print axioms padicVal_self_pow
#print axioms padicVal_self
#print axioms padicVal_eq_of_factor
#print axioms padicVal_mul
#print axioms padicVal_pow
#print axioms padicValInt_natCast
#print axioms padicValInt_neg
#print axioms padicValInt_zero
#print axioms pow_padicValInt_dvd
#print axioms padicValInt_dvd_iff
#print axioms padicValInt_eq_iff
#print axioms not_pow_succ_padicValInt_dvd
#print axioms padicValInt_mul
#print axioms padicValInt_pow
#print axioms min_padicValInt_le_add
#print axioms padicValInt_add_eq_min
#print axioms min_padicVal_le_add
#print axioms padicVal_add_eq_min
#print axioms lte_odd_prime_sub_int
#print axioms lte_odd_prime_add_int
#print axioms lte_two_sub_of_four_dvd_int
#print axioms lte_odd_prime_sub
#print axioms lte_odd_prime_add
#print axioms lte_two_sub_of_four_dvd
#print axioms lte_two_sub_of_even_int
#print axioms lte_two_sub_of_even
#print axioms padicVal_three_two_pow_even_sub_one
#print axioms padicVal_three_two_pow_add_one
#print axioms two_pow_mod_pow_three_eq_one_iff
#print axioms multiplicativeOrder_of_iff
#print axioms ord_two_mod_pow_three
#print axioms two_generates_mod_pow_three
#print axioms padicVal_collatz_denominator
#print axioms bezout_spec
#print axioms bezout_inverse
#print axioms OddFraction.add_equiv
#print axioms OddFraction.mul_equiv
#print axioms OddFraction.neg_equiv
#print axioms DyadicRat.mk_eq
#print axioms DyadicRat.parity_mk
#print axioms DyadicRat.two_mul_half
#print axioms DyadicRat.odd_affine_even
#print axioms DyadicRat.two_mul_affineStep
#print axioms DyadicRat.mk_add
#print axioms DyadicRat.mk_mul
#print axioms DyadicRat.mk_neg
#print axioms DyadicRat.ofInt_inj
#print axioms DyadicRat.two_mul_inj
#print axioms DyadicRat.half_eq_iff
#print axioms DyadicRat.half_mk
#print axioms DyadicRat.reduceRep_spec
#print axioms DyadicRat.reduceRep_equiv
#print axioms DyadicRat.modPowTwo_lt
#print axioms DyadicRat.reducePowTwo_ofInt
#print axioms DyadicRat.modPowTwo_add
#print axioms DyadicRat.modPowTwo_mul
#print axioms DyadicRat.reducePowTwo_add
#print axioms DyadicRat.reducePowTwo_mul
#print axioms DyadicRat.reducePowTwo_neg
#print axioms DyadicRat.reducePowTwo_sub
#print axioms DyadicRat.modPowTwo_ofInt
#print axioms DyadicRat.modPowTwo_spec
#print axioms DyadicRat.isOdd_iff_modPowTwo_one
#print axioms DyadicRat.admissible_mk
#print axioms DyadicRat.admissible_ofInt
#print axioms DyadicRat.Admissible.add
#print axioms DyadicRat.Admissible.mul
#print axioms DyadicRat.Admissible.neg
#print axioms DyadicRat.Admissible.sub
#print axioms DyadicRat.modOddCoprime_mk
#print axioms DyadicRat.modOddCoprime_ofInt
#print axioms DyadicRat.modOddCoprime_lt
#print axioms DyadicRat.modOddCoprime_add
#print axioms DyadicRat.modOddCoprime_mul
#print axioms DyadicRat.modOddCoprime_spec
#print axioms DyadicRat.modOddCoprime_neg
#print axioms DyadicRat.admissible_powTwo
#print axioms DyadicRat.modOddCoprime_powTwo
#print axioms crt_spec
#print axioms mod_mul_eq_iff
#print axioms crt_unique
#print axioms crtTwoThree_spec
#print axioms crtTwoThree_unique
#print axioms OddFraction.setoid
#print axioms DyadicRat.commRing

end Collatz.Theory
