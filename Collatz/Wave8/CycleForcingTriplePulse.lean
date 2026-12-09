import Collatz.Wave7.CycleForcingTwoEnded

/-! Reverse-constrained finite rays, alternating block carries and cyclotomic pulse schedules. -/

namespace Collatz.Wave8E.Schedule

open Collatz.Wave5E Collatz.Wave6E

private abbrev s : ℕ := 18340740190704
private abbrev k : ℕ := 11571718688839
private abbrev laps : ℕ := 3*1009*1013*1019

/-- The period-three marker uses its own movable odd rank. -/
def clock (a : ℕ) : ℕ :=
  if a = 1 then 1009 else if a = 3 then 1013 else if a = 5 then 1019
  else if a = 8 then 3 else 1

private def bump (a j : ℕ) : Fin 10 :=
  if clock a ≠ 1 ∧ j % clock a = 0 then 1 else 0

def shift (i : ℕ) := bump (i%k) (i/k)
def position (i : ℕ) := i*s/k + (shift i).val

private theorem lap_add (i c : ℕ) : (i+c*k)*s/k = i*s/k+c*s := by
  rw [Nat.add_mul, mul_right_comm c k s, Nat.add_mul_div_right _ _ (by decide : 0 < k)]

private theorem local_shift (j a : ℕ) (ha : a < k) : shift (j*k+a) = bump a j := by
  rw [shift, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem rank_order (i : ℕ) : position i < position (i+1) := by
  have inc : i*s/k < (i+1)*s/k := by dsimp [s,k]; omega
  by_cases hm : i%k = 1 ∨ i%k = 3 ∨ i%k = 5 ∨ i%k = 8
  · have skip : i*s/k+1 < (i+1)*s/k := by dsimp [s,k] at *; omega
    have bound : (shift i).val ≤ 1 := by unfold shift bump; split <;> decide
    unfold position
    omega
  · have zero : (shift i).val = 0 := by
      simp only [not_or] at hm
      simp [shift, bump, clock, hm]
    unfold position
    omega

private theorem clock_dvd (a : ℕ) : clock a ∣ laps := by
  unfold clock
  split_ifs <;> decide

/-- Even a repetition starting inside a block must induce a whole-block period.
Each of the four periods is recoverable at its particular odd rank. -/
theorem primitive_positions :
    (∀ i, position (i+laps*k) = position i+laps*s) ∧
    ∀ e t n : ℕ, 0 < e → e*t=laps*s → e*n=laps*k →
      (∀ i, position (i+n) = position i+t) → e=1 := by
  constructor
  · intro i
    have sh : shift (i+laps*k) = shift i := by
      simp only [shift, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide : 0 < k)]
      simp [bump, Nat.add_mod, Nat.mod_eq_zero_of_dvd (clock_dvd (i%k))]
    rw [position, position, lap_add, sh]
    omega
  · intro e t n he ht hn rep
    have de : e ∣ Nat.gcd (laps*s) (laps*k) := Nat.dvd_gcd ⟨t, ht.symm⟩ ⟨n, hn.symm⟩
    rw [show Nat.gcd (laps*s) (laps*k) = laps by decide] at de
    obtain ⟨c, hc⟩ := de
    have et : t = c*s := Nat.eq_of_mul_eq_mul_left he (by rw [ht,hc,Nat.mul_assoc])
    have en : n = c*k := Nat.eq_of_mul_eq_mul_left he (by rw [hn,hc,Nat.mul_assoc])
    have fixed (a : ℕ) (ha : a < k) (h : clock a ≠ 1) : clock a ∣ c := by
      have eqn := rep a
      rw [position, position, en, et, lap_add, Nat.add_comm a (c*k), local_shift c a ha] at eqn
      have orig : shift a = bump a 0 := by simpa using local_shift 0 a ha
      rw [orig] at eqn
      by_contra no
      simp [bump, h, Nat.mod_eq_zero_of_dvd, Nat.dvd_iff_mod_eq_zero.not.mp no] at eqn
    have per : laps ∣ c := by
      exact (show Nat.lcm (Nat.lcm (Nat.lcm 1009 1013) 1019) 3 = laps by decide) ▸
        Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (fixed 1 (by decide) (by decide))
          (fixed 3 (by decide) (by decide))) (fixed 5 (by decide) (by decide)))
          (fixed 8 (by decide) (by decide))
    have pos : 0 < c := by by_contra! hz; simp_all
    have le := Nat.le_of_dvd pos per
    exact le_antisymm (Nat.le_of_mul_le_mul_right (c := c)
      (by simpa only [one_mul, ← hc] using le : e*c ≤ 1*c) pos) he

private theorem floor_aux {s₀ k₀ F b : ℕ} (hk : 0 < k₀) (hb : 3^k₀ ≤ 2^s₀)
    (gap : (2^s₀-3^k₀)*b ≤ 3^k₀) (budget : F*3072 ≤ k₀*b)
    (sh : ℕ → Fin 10) (o r e : ℕ) :
    F*((2^s₀)^r-(3^k₀)^r) ≤ 2^e * Compression.rotatedNumerator s₀ k₀ sh o r := by
  apply Compression.rotated_floor hk hb
  calc
    _ ≤ (k₀*b)*(2^s₀-3^k₀) := Nat.mul_le_mul_right _ budget
    _ = k₀*((2^s₀-3^k₀)*b) := by ac_rfl
    _ ≤ k₀*3^k₀ := Nat.mul_le_mul_left _ gap

/-- A whole extra unit certifies a strict floor at every rational phase. -/
theorem all_phase_floor (o e : ℕ) :
    (2^77+1)*(((2:ℕ)^18340740190704)^laps-(3^11571718688839)^laps) ≤
      2^e * Compression.rotatedNumerator 18340740190704 11571718688839 shift o laps :=
  floor_aux (s₀:=18340740190704) (k₀:=11571718688839) (F:=2^77+1) (b:=2^46)
    (by decide) Slope.target_gap.1.le Slope.target_gap.2.le (by decide +kernel) shift o laps e

end Collatz.Wave8E.Schedule

namespace Collatz.Wave8E.Spectrum

open Polynomial
open Collatz.Wave5E Collatz.Wave7E.Pulses

/-- A cyclic shift by t fixes the coefficient vector in the group algebra
of a clock of length n. Multiplication by X shifts one block forward. -/
def ShiftPeriod (n t : ℕ) (f : ℚ[X]) : Prop := X^n - 1 ∣ (X^t - 1) * f

private theorem shift_iff (n t : ℕ) (ht : 0 < t) (S f : ℚ[X])
    (hs : X^n - 1 = (X^t - 1)*S) : ShiftPeriod n t f ↔ S ∣ f := by
  unfold ShiftPeriod
  rw [hs]
  exact mul_dvd_mul_iff_left (X_pow_sub_C_ne_zero ht (1 : ℚ))

private theorem rep_factors {p : ℕ} (hp : Nat.Prime p) (hn : p ≠ 3) :
    (X^(3*p)-1 : ℚ[X]) =
      (X^p-1)*(cyclotomic (3*p) ℚ * cyclotomic 3 ℚ) ∧
    (X^(3*p)-1 : ℚ[X]) =
      (X^3-1)*(cyclotomic (3*p) ℚ * cyclotomic p ℚ) := by
  have h₁ := cyclotomic_expand_eq_cyclotomic_mul hp
    (fun h => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)) ℚ (n:=3)
  have h₂ := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_three
    (fun h => hn ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm) ℚ
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rw [← h₁, cyclotomic_three]
    simp only [map_add, map_pow, expand_X, map_one, Nat.mul_comm 3 p, pow_mul]
    ring
  · rw [Nat.mul_comm p 3] at h₂
    have ident := congrArg (expand ℚ 3) (cyclotomic_prime_mul_X_sub_one ℚ p)
    rw [← h₂, mul_comm (X^3-1)]
    simpa only [map_sub, map_mul, map_one, map_pow, expand_X, ← pow_mul] using ident.symm

private theorem two_shifts {p : ℕ} (hp : Nat.Prime p) (hn : p ≠ 3) (f : ℚ[X]) :
    (ShiftPeriod (3*p) p f ↔ cyclotomic (3*p) ℚ * cyclotomic 3 ℚ ∣ f) ∧
    (ShiftPeriod (3*p) 3 f ↔ cyclotomic (3*p) ℚ * cyclotomic p ℚ ∣ f) :=
  ⟨shift_iff _ _ hp.pos _ _ (rep_factors hp hn).1,
   shift_iff _ _ (by decide) _ _ (rep_factors hp hn).2⟩

/-- The entire symbolic cancellation kernel, allowing any number of signed
offsets: exactly the sum of the two proper-period subspaces. -/
theorem mixed_period_iff {p : ℕ} (hp : Nat.Prime p) (hn : p ≠ 3) (f : ℚ[X]) :
    cyclotomic (3*p) ℚ ∣ f ↔
      ∃ u v : ℚ[X], f = u+v ∧ ShiftPeriod (3*p) p u ∧ ShiftPeriod (3*p) 3 v := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a,b,hab⟩ := cyclotomic.isCoprime_rat hn.symm
    refine ⟨cyclotomic (3*p) ℚ * cyclotomic 3 ℚ * (a*w),
      cyclotomic (3*p) ℚ * cyclotomic p ℚ * (b*w), ?_,
      ((two_shifts hp hn _).1).mpr ⟨_, rfl⟩, ((two_shifts hp hn _).2).mpr ⟨_, rfl⟩⟩
    rw [hw]
    linear_combination -(cyclotomic (3*p) ℚ * w)*hab
  · rintro ⟨u,v,rfl,hu,hv⟩
    exact dvd_add (dvd_trans (dvd_mul_right ..) (((two_shifts hp hn _).1).mp hu))
      (dvd_trans (dvd_mul_right ..) (((two_shifts hp hn _).2).mp hv))

/-- A clock cancels both p-dependent cyclotomics exactly when the remaining
digit vector is invariant under a shift by three blocks. -/
theorem simultaneous_iff_period_three {p : ℕ} (hp : Nat.Prime p) (hn : p ≠ 3) (f : ℚ[X]) :
    (cyclotomic (3*p) ℚ ∣ f ∧ cyclotomic p ℚ ∣ f) ↔ ShiftPeriod (3*p) 3 f := by
  rw [(two_shifts hp hn _).2]
  have hne : 3*p ≠ p := by have := hp.pos; omega
  exact ⟨fun h => (cyclotomic.isCoprime_rat hne).mul_dvd h.1 h.2, fun h =>
    ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩⟩

private theorem triple_poly_factor (R : Type*) [CommRing R] {p : ℕ}
    (hp : p.Prime) (hn : p ≠ 3) :
    (X^(2*p) + X^p + 1 : R[X]) = cyclotomic (3*p) R * cyclotomic 3 R := by
  have h := cyclotomic_expand_eq_cyclotomic_mul hp
    (fun h => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)) R (n:=3)
  conv at h => lhs; rw [cyclotomic_three]
  simpa only [map_add, map_pow, expand_X, map_one, ← pow_mul, Nat.mul_comm p 2] using h

private theorem triple_hom (p : ℕ) (hp : 0 < p) (A B : ℤ) :
    let f : ℤ[X] := X^(2*p)+X^p+1
    MvPolynomial.eval ![A,B] (f.homogenize f.natDegree) = q A B p := by
  dsimp only
  have deg : (X^(2*p)+X^p+1 : ℤ[X]).natDegree = 2*p := by
    rw [natDegree_add_one, natDegree_add_eq_left_of_natDegree_lt] <;> simp
    omega
  rw [deg, homogenize_add, homogenize_add, homogenize_X_pow le_rfl,
    homogenize_X_pow (by omega : p ≤ 2*p), show (1 : ℤ[X]) = C 1 from rfl, homogenize_C]
  simp [q, show p*2-p = p by omega, Nat.mul_comm 2 p, pow_mul]

/-- Exact homogeneous factorization, without evaluating its enormous integers. -/
theorem homogeneous_triple_factor {p : ℕ} (hp : p.Prime) (hn : p ≠ 3) (A B : ℤ) :
    q A B p = homogeneousPhi (3*p) A B * q A B 1 := by
  have h := triple_poly_factor ℤ hp hn
  have h₃ : cyclotomic 3 ℤ = X^(2*1)+X^1+1 := by simp
  rw [← triple_hom p hp.pos, h, natDegree_mul (cyclotomic_ne_zero (3*p) ℤ) (cyclotomic_ne_zero 3 ℤ),
    homogenize_mul _ _ le_rfl le_rfl, map_mul, h₃, triple_hom 1 (by decide)]
  rfl

/-- Equal chronological pulses inherit the p-periodic profile and cancel the
entire homogeneous cyclotomic factor, including at nonzero offsets. -/
theorem equal_triple {p a : ℕ} (hp : p.Prime) (hn : p ≠ 3) (ha : a < p) (A B u : ℤ) :
    let V := u*(weight A B (3*p) a + weight A B (3*p) (a+p) + weight A B (3*p) (a+2*p))
    V = u*A^a*B^(p-1-a)*q A B p ∧ homogeneousPhi (3*p) A B ∣ V := by
  dsimp only
  have hv : u*(weight A B (3*p) a + weight A B (3*p) (a+p) + weight A B (3*p) (a+2*p))
      = u*A^a*B^(p-1-a)*q A B p := by
    simp only [weight, q, show 3*p-1-a = (p-1-a)+(p+p) by omega,
      show 3*p-1-(a+p) = (p-1-a)+p by omega,
      show 3*p-1-(a+2*p) = p-1-a by omega]
    simp only [two_mul p, pow_add]
    ring
  exact ⟨hv, hv ▸ dvd_mul_of_dvd_right
    (homogeneous_triple_factor hp hn A B ▸ dvd_mul_right ..) _⟩


/-- The polynomial for three amplitudes at offsets a, a+p and a+2p. -/
noncomputable def triple (p a : ℕ) (u v w : ℚ) : ℚ[X] :=
  X^a * expand ℚ p (C w * X^2 + C v * X + C u)

private theorem amplitude_test (u v w : ℚ) :
    cyclotomic 3 ℚ ∣ C w * X^2 + C v * X + C u ↔ u=v ∧ v=w := by
  have eqn : (C w * X^2 + C v * X + C u : ℚ[X]) =
      (C (v-w)*X+C (u-w)) + C w * cyclotomic 3 ℚ := by
    rw [cyclotomic_three, map_sub, map_sub]
    ring
  rw [eqn, dvd_add_left (dvd_mul_left ..)]
  constructor
  · intro h
    have hzero := eq_zero_of_dvd_of_natDegree_lt h (by
      rw [natDegree_cyclotomic, Nat.totient_prime Nat.prime_three, natDegree_add_C]
      exact lt_of_le_of_lt (by simpa only [pow_one] using natDegree_C_mul_X_pow_le (v-w) 1)
        (by decide : 1 < 3-1))
    have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) hzero
    have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) hzero
    simp [coeff_C] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- At one offset a, cancellation at the primitive polynomial is equivalent
to equality of all three pulse amplitudes. This holds for every positive p. -/
theorem single_triple_iff {p : ℕ} (hp : 0 < p) (a : ℕ) (u v w : ℚ) :
    cyclotomic (3*p) ℚ ∣ triple p a u v w ↔ u=v ∧ v=w := by
  have hn : 0 < 3*p := by omega
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (3*p) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hn.ne'⟩
  have hω : IsPrimitiveRoot (z^p) 3 := IsPrimitiveRoot.pow hn hz (Nat.mul_comm ..)
  rw [← amplitude_test, cyclotomic_eq_minpoly_rat hz hn,
    cyclotomic_eq_minpoly_rat hω (by decide), minpoly.dvd_iff, minpoly.dvd_iff]
  simp [triple, pow_ne_zero a (hz.ne_zero hn.ne')]

/-- For a single triple, cancelling the primitive polynomial and collapsing to
a p-periodic word are exactly the same condition. -/
theorem single_triple_period_iff {p : ℕ} (hp : p.Prime) (hn : p ≠ 3)
    (a : ℕ) (u v w : ℚ) :
    ShiftPeriod (3*p) p (triple p a u v w) ↔ u=v ∧ v=w := by
  rw [(two_shifts hp hn _).1]
  constructor
  · intro h
    exact (single_triple_iff hp.pos ..).mp ((dvd_mul_right ..).trans h)
  · rintro ⟨rfl,rfl⟩
    refine ⟨X^a*C u, ?_⟩
    rw [← triple_poly_factor ℚ hp hn]
    simp only [triple, map_add, map_mul, map_pow, expand_C, expand_X,
      show 2*p = p*2 by omega, pow_mul]
    ring

/-- At particular integers the exact converse uses a congruence on the two
remaining amplitudes. It can have exceptional solutions after specialization. -/
theorem evaluated_remainder_iff {p : ℕ} (hp : p.Prime) (hn : p ≠ 3) (A B u v w : ℤ) :
    let H := homogeneousPhi (3*p) A B
    H ∣ u*(B^p)^2 + v*A^p*B^p + w*(A^p)^2 ↔
      H ∣ (u-w)*(B^p)^2 + (v-w)*A^p*B^p := by
  dsimp only
  have eqn : u*(B^p)^2 + v*A^p*B^p + w*(A^p)^2 =
      (u-w)*(B^p)^2 + (v-w)*A^p*B^p + w*q A B p := by unfold q; ring
  rw [eqn, homogeneous_triple_factor hp hn]
  exact dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

end Collatz.Wave8E.Spectrum

namespace Collatz.Wave8E.Schedule

open Collatz.Wave5E Collatz.Wave6E

private def component (s₀ k₀ a j : ℕ) : ℤ :=
  (3:ℤ)^(k₀-1-a)*2^(a*s₀/k₀+(bump a j).val)

private def clearingProduct (A B : ℤ) :=
  (A^3-B^3)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019)

private theorem clock_factor (A B : ℤ) (a : ℕ) : A^(clock a)-B^(clock a) ∣ clearingProduct A B := by
  unfold clock clearingProduct
  split_ifs
  · exact ⟨(A^3-B^3)*(A^1013-B^1013)*(A^1019-B^1019), by ring⟩
  · exact ⟨(A^3-B^3)*(A^1009-B^1009)*(A^1019-B^1019), by ring⟩
  · exact dvd_mul_left .. 
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · simp only [pow_one]
    apply dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left _ _) _) _
    exact ⟨A^2+A*B+B^2, by ring⟩

private theorem total_over_ranks (A B : ℤ) (f : ℕ → ℕ → ℤ) (k₀ n : ℕ) :
    blockTotal A B (fun j => ∑ a ∈ Finset.range k₀, f a j) n =
      ∑ a ∈ Finset.range k₀, blockTotal A B (f a) n := by
  induction n with
  | zero => simp [blockTotal]
  | succ n ih =>
    simp only [blockTotal, ih, Finset.mul_sum, Finset.sum_add_distrib]

private theorem clears (A B : ℤ) (s₀ k₀ : ℕ) :
    A^laps-B^laps ∣ clearingProduct A B *
      blockTotal A B (fun j => ∑ a ∈ Finset.range k₀, component s₀ k₀ a j) laps := by
  rw [total_over_ranks, Finset.mul_sum]
  apply Finset.dvd_sum
  intro a _
  exact periodic_component_clears A B (component s₀ k₀ a) (clock a) laps
    (by intro i; simp [component, bump]) (clock_dvd a) _ (clock_factor A B a)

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

private theorem regroup (s₀ k₀ r : ℕ) (sh : ℕ → Fin 10)
    (pos : ∀ j a, a < k₀ → Compression.rotatedRank s₀ k₀ sh 0 (j*k₀+a) =
      j*s₀+(a*s₀/k₀+(bump a j).val)) :
    blockTotal ((2^s₀:ℕ):ℤ) ((3^k₀:ℕ):ℤ)
      (fun j => ∑ a ∈ Finset.range k₀, component s₀ k₀ a j) r =
      (Compression.rotatedNumerator s₀ k₀ sh 0 r : ℤ) := by
  rw [weighted, Compression.rotatedNumerator]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [pos j a (Finset.mem_range.mp ha), pow_add, Nat.mul_comm j s₀, pow_mul]
  unfold component
  ring

private theorem actual_regroup (r : ℕ) :
    blockTotal ((2^18340740190704:ℕ):ℤ) ((3^11571718688839:ℕ):ℤ)
      (fun j => ∑ a ∈ Finset.range 11571718688839, component 18340740190704 11571718688839 a j) r =
      (Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 r : ℤ) := by
  apply regroup
  intro j a ha
  have hz : (shift 0).val = 0 := by decide
  rw [Compression.rotatedRank, Nat.zero_add, Nat.zero_mul, Nat.zero_div, hz, Nat.sub_zero,
    local_shift j a ha, Nat.add_comm (j*k) a, lap_add]
  dsimp only [s,k]
  omega

private theorem power_compare (A d D a b m n : ℕ) (ha : 1 < A)
    (hu : d ≤ A^a) (hl : A^b ≤ D) (ex : a*m < b*n) : d^m < D^n := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hu _)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hl _)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_lt_pow_right ha ex

private theorem reduced_bound (A B N : ℕ) (ha : 1 < A) (hab : B < A)
    (cert : A^laps-B^laps ∣ ((A^3-B^3)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019))*N) :
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d ∣ (A^3-B^3)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019) ∧
      d^100000000 < D^98 := by
  let D := A^laps-B^laps
  let L := (A^3-B^3)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019)
  have hD : 0 < D := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by decide))
  have hp {n : ℕ} (hn : n ≠ 0) : 0 < A^n-B^n := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab hn)
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hp (by decide)) (hp (by decide)))
    (hp (by decide))) (hp (by decide))
  have hd : D/D.gcd N ∣ L := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_pos_of_pos_left _ hD), Nat.mul_comm]
    exact Nat.dvd_mul_gcd_iff_dvd_mul.mpr cert
  refine ⟨hd, ?_⟩
  have upper : D/D.gcd N ≤ A^3044 := calc
    _ ≤ L := Nat.le_of_dvd hL hd
    _ ≤ A^3*A^1009*A^1013*A^1019 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
        (Nat.sub_le ..)) (Nat.sub_le ..)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  have raw : A^(laps-1) ≤ D := by
    change A^(laps-1) ≤ A^((laps-1)+1)-B^((laps-1)+1)
    rw [pow_succ, pow_succ]
    apply Nat.le_sub_of_add_le
    calc
      _ ≤ A^(laps-1)+A^(laps-1)*B :=
        Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.pow_le_pow_left hab.le _)) _
      _ = A^(laps-1)*(B+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hab
  dsimp only [D] at upper raw
  exact power_compare A ((A^laps-B^laps)/(A^laps-B^laps).gcd N) (A^laps-B^laps)
    3044 (laps-1) 100000000 98 ha upper raw (by decide)

private theorem nat_clears (A B N : ℕ) (hab : B < A)
    (h : (A:ℤ)^laps-(B:ℤ)^laps ∣ clearingProduct A B * (N:ℤ)) :
    A^laps-B^laps ∣ ((A^3-B^3)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019))*N := by
  have castDiff (n : ℕ) : ((A^n-B^n:ℕ):ℤ) = (A:ℤ)^n-(B:ℤ)^n := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hab.le n), Nat.cast_pow, Nat.cast_pow]
  rw [← Int.natCast_dvd_natCast]
  simp only [Nat.cast_mul, castDiff]
  exact h

private theorem transfer_bound (S K N : ℕ) (hS : S ≠ 0) (gap : 3^K < (2:ℕ)^S)
    (eqn : blockTotal ((2^S:ℕ):ℤ) ((3^K:ℕ):ℤ)
      (fun j => ∑ a ∈ Finset.range K, component S K a j) laps = (N:ℤ)) :
    let A := (2:ℕ)^S
    let B := (3:ℕ)^K
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d ∣ (A^3-B^3)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019) ∧
      d^100000000 < D^98 := by
  apply reduced_bound (2^S) (3^K) N (Nat.one_lt_pow hS (by decide)) gap
  have h := clears ((2^S:ℕ):ℤ) ((3^K:ℕ):ℤ) S K
  rw [eqn] at h
  exact nat_clears _ _ _ gap h

/-- Reduced denominator of the actual primitive parity schedule. This power
comparison beats 99.999902 percent logarithmic cancellation. -/
theorem triple_denominator_witness :
    let A := (2:ℕ)^18340740190704
    let B := (3:ℕ)^11571718688839
    let N := Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 laps
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d ∣ (A^3-B^3)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019) ∧
      d^100000000 < D^98 :=
  transfer_bound 18340740190704 11571718688839
    (Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 laps) (by decide) Slope.target_gap.1 (actual_regroup laps)

end Collatz.Wave8E.Schedule

namespace Collatz.Wave8E.Carries

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E Collatz.Wave6E

private theorem append_sum (u v : List Bool) :
    ghostSum (u ++ v) = ghostMul v * ghostSum u + 2^u.length * ghostSum v := by
  induction u with
  | nil => simp [ghostSum]
  | cons h u ih =>
    have hm : ghostMul (u ++ v) = ghostMul u * ghostMul v := by
      simp only [ghostMul_eq, List.count_append, pow_add]
    cases h <;> simp only [List.cons_append, ghostSum, List.length_cons, pow_succ, ih, hm] <;> ring

/-- Affine composition in chronological order for a low-weight half followed by
a high-weight half. Both the weight and the offset are preserved. -/
theorem paired_digit {s k : ℕ} {u v : List Bool} (hk : 0 < k)
    (hu : u.length = s) (hv : v.length = s)
    (wu : u.count true = k-1) (wv : v.count true = k+1) :
    (u++v).length = 2*s ∧ ghostMul (u++v) = 3^(2*k) ∧
      ghostSum (u++v) = 3^(k+1) * ghostSum u + 2^s * ghostSum v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, hu, hv, two_mul]
  · rw [ghostMul_eq, List.count_append, wu, wv, show k-1+(k+1) = 2*k by omega]
  · rw [append_sum, ghostMul_eq, wv, hu]

/-- For a prescribed factorization of the pair gap, the exact rational
closure equation is equivalent to an integral zero-to-zero carry excursion.
Its first edge recovers the prescribed multiple b*x. -/
theorem prescribed_paired_carry_iff (s k r : ℕ) (hr : 0 < r) (b d x : ℤ)
    (hd : d ≠ 0) (gap : (2:ℤ)^(2*s) - 3^(2*k) = b*d)
    (lo hi : ℕ → List Bool) :
    let A := (2:ℤ)^(2*s)
    let B := (3:ℤ)^(2*k)
    let C := fun i => (3:ℤ)^(k+1) * ghostSum (lo i) + 2^s * ghostSum (hi i)
    d * blockTotal A B C r = (A^r-B^r)*x ↔
      ∃ c : ℕ → ℤ, c 0 = 0 ∧ c r = 0 ∧ C 0 - A*c 1 = b*x ∧
        ∀ i < r, A*c (i+1) = B*c i + (C i-b*x) := by
  dsimp only
  let A := (2:ℤ)^(2*s)
  let B := (3:ℤ)^(2*k)
  let C := fun i => (3:ℤ)^(k+1)*ghostSum (lo i) + 2^s*ghostSum (hi i)
  change d * blockTotal A B C r = (A^r-B^r)*x ↔ ∃ c : ℕ → ℤ, _
  have cop : IsCoprime A B := (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow
  have nz : B ≠ 0 := by dsimp [B]; positivity
  have hgap : A-B=b*d := gap
  rw [repetition_denominator, hgap, show repetitionFactor A B r*(b*d)*x =
    d*(repetitionFactor A B r*(b*x)) by ring, mul_right_inj' hd, repetition_carry_iff cop nz]
  constructor
  · rintro ⟨c,h0,he,edges⟩
    have first := edges 0 hr
    rw [h0, mul_zero, zero_add] at first
    exact ⟨c,h0,he,by change C 0-A*c 1 = b*x; omega,edges⟩
  · rintro ⟨c,h0,he,_,edges⟩
    exact ⟨c,h0,he,edges⟩

/-- A primitive one-pair calibration with reduced denominator seven. -/
theorem one_pair_seven :
    (orbitWord 7 2 20).count true = 0 ∧ (orbitWord 7 2 5).count true = 2 ∧
    (ghostStep 7)^[2] 20 = 5 ∧ (ghostStep 7)^[2] 5 = 20 ∧
    ghostSum (orbitWord 7 4 20) = 20 ∧ Nat.Coprime 20 7 ∧
    (∀ i : Fin 4, i.val = 0 ∨ (ghostStep 7)^[i.val] 20 ≠ 20) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
/-- Three distinct pair digits with a genuine primitive return, as a positive
control for the search. The reduced denominator here is 16187. -/
theorem three_pair_control :
    let A := (2:ℤ)^90
    let B := (3:ℤ)^46
    let b : ℤ := 76476875044619795045285
    let C := fun i : ℕ => [8251372656817881461827510079,63958621247031275917281524585,
      823280411261497534876872356].getD i (0:ℤ)
    let c := fun i : ℕ => [0,6,51,0].getD i (0:ℤ)
    let starts : List ℕ := [10771,104323,107893,39575,836308,7201]
    A-B=b*16187 ∧ C 0-A*c 1=b*10771 ∧
    (∀ i : Fin 3, A*c (i.val+1) = B*c i.val + (C i.val-b*10771)) ∧
    16187*blockTotal A B C 3 = (A^3-B^3)*10771 ∧ Nat.Coprime 10771 16187 ∧
    starts.map (fun x => (orbitWord 16187 45 x).count true) = [22,24,22,24,22,24] ∧
    starts.map (fun x => (ghostStep 16187)^[45] x) = [104323,107893,39575,836308,7201,10771] ∧
    (∀ i : Fin 3, (ghostSum (orbitWord 16187 90 (starts.getD (2*i.val) 0)) : ℤ) = C i.val) ∧
    C 0 ≠ C 1 ∧ C 1 ≠ C 2 ∧ C 0 ≠ C 2 ∧
    (ghostStep 16187)^[270] 10771 = 10771 ∧
    (∀ i : Fin 270, i.val = 0 ∨ (ghostStep 16187)^[i.val] 10771 ≠ 10771) := by decide +kernel

private theorem orbit_minimum_product (d m n x : ℕ)
    (lower : ∀ i < n, m ≤ (ghostStep d)^[i] x) :
    let h := (orbitWord d n x).count true
    2^n * m^h * (ghostStep d)^[n] x ≤ (3*m+d)^h * x := by
  induction n generalizing x with
  | zero => simp [orbitWord]
  | succ n ih =>
    let y := ghostStep d x
    let h := (orbitWord d n y).count true
    have tail : 2^n*m^h*(ghostStep d)^[n] y ≤ (3*m+d)^h*y :=
      ih y (fun i hi => lower (i+1) (by omega))
    have hm : m ≤ x := lower 0 (by omega)
    by_cases odd : x%2=1
    · have edge : 2*y ≤ 3*x+d := by dsimp [y, ghostStep]; split <;> omega
      have factor : (2*m)*y ≤ (3*m+d)*x := by
        calc (2*m)*y = m*(2*y) := by ring
             _ ≤ m*(3*x+d) := Nat.mul_le_mul_left _ edge
             _ ≤ (3*m+d)*x := by nlinarith [Nat.mul_le_mul_left d hm]
      have weight : (orbitWord d (n+1) x).count true = h+1 := by simp [orbitWord, odd, h, y]
      dsimp only
      rw [weight, Function.iterate_succ_apply, pow_succ, pow_succ, pow_succ]
      change 2^n*2*(m^h*m)*(ghostStep d)^[n] y ≤ (3*m+d)^h*(3*m+d)*x
      calc _ = (2*m)*(2^n*m^h*(ghostStep d)^[n] y) := by ring
           _ ≤ (2*m)*((3*m+d)^h*y) := Nat.mul_le_mul_left _ tail
           _ = (3*m+d)^h*((2*m)*y) := by ring
           _ ≤ (3*m+d)^h*((3*m+d)*x) := Nat.mul_le_mul_left _ factor
           _ = _ := by ring
    · have even : x%2=0 := by omega
      have edge : 2*y ≤ x := by dsimp [y, ghostStep]; simp [even]; omega
      have weight : (orbitWord d (n+1) x).count true = h := by simp [orbitWord, odd, h, y]
      dsimp only
      rw [weight, Function.iterate_succ_apply, pow_succ]
      change 2^n*2*m^h*(ghostStep d)^[n] y ≤ (3*m+d)^h*x
      calc _ = 2*(2^n*m^h*(ghostStep d)^[n] y) := by ring
           _ ≤ 2*((3*m+d)^h*y) := Nat.mul_le_mul_left _ tail
           _ = (3*m+d)^h*(2*y) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ edge

/-- Every positive cycle with R copies of the slope (s,k) has this
integer upper test on its global minimum, independent of its period R. -/
theorem minimum_bound (d m s k R : ℕ) (hm : 0 < m) (hR : R ≠ 0)
    (lower : ∀ i < s*R, m ≤ (ghostStep d)^[i] m)
    (closed : (ghostStep d)^[s*R] m = m)
    (weight : (orbitWord d (s*R) m).count true = k*R) :
    2^s * m^k ≤ (3*m+d)^k := by
  have h := orbit_minimum_product d m (s*R) m lower
  dsimp only at h
  rw [weight, closed, Nat.mul_le_mul_right_iff hm, pow_mul, pow_mul, ← mul_pow, pow_mul] at h
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hR).mp h

/-- Uniform upper bounds on global minima for each denominator in widths 18 through 28.
All entries are certified by the finite signature test below. -/
private def historicalCap : ℕ → ℕ
  | 1 => 146 | 5 => 733 | 7 => 222 | 11 => 101 | 13 => 413 | 17 => 46
  | 19 => 604 | 23 => 81 | 25 => 391 | 29 => 70 | 31 => 177 | 35 => 414
  | 37 => 280 | 41 => 234 | 43 => 89 | 47 => 129 | 49 => 1558 | 53 => 94
  | 55 => 314 | 59 => 337 | 61 => 216 | 65 => 178 | 67 => 2131 | 71 => 10420
  | 73 => 259 | 77 => 211 | 79 => 643 | 83 => 295 | 85 => 233 | 89 => 509
  | 91 => 2895 | 95 => 261 | 97 => 155 | 101 => 49 | 103 => 366
  | 107 => 171 | 109 => 335 | 113 => 22 | 115 => 408 | _ => 0

private def allUpTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && allUpTo f n

private theorem allUpTo_sound {f : ℕ → Bool} {n i : ℕ}
    (all : allUpTo f n = true) (hi : i ≤ n) : f i = true := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact all
  | succ n ih =>
    simp only [allUpTo, Bool.and_eq_true] at all
    obtain ⟨last,rest⟩ := all
    rcases lt_or_eq_of_le hi with h | rfl
    · exact ih rest (by omega)
    · exact last

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
private theorem cap_table : ∀ a : Fin 11, ∀ b : Fin 29, ∀ c : Fin 119,
    let s := a.val+18
    let k := b.val
    let d := c.val
    0 < d → 3^k < 2^s → d ∣ 4^s-9^k →
      (3*(historicalCap d+1)+d)^k < 2^s*(historicalCap d+1)^k := by
  let test (a k d : ℕ) := decide (0 < d → 3^k < 2^(a+18) → d ∣ 4^(a+18)-9^k →
    (3*(historicalCap d+1)+d)^k < 2^(a+18)*(historicalCap d+1)^k)
  have all : allUpTo (fun a => allUpTo (fun k => allUpTo (test a k) 118) 28) 10 = true := by
    decide +kernel
  intro a b c
  have aa := allUpTo_sound all (i:=a.val) (by omega)
  have bb := allUpTo_sound aa (i:=b.val) (by omega)
  exact of_decide_eq_true (allUpTo_sound bb (i:=c.val) (by omega))

private theorem transfer_cap {s k d m c : ℕ} (hm : 0 < m)
    (h : 2^s*m^k ≤ (3*m+d)^k) (bad : (3*c+d)^k < 2^s*c^k) : m < c := by
  by_contra! hc
  have fac : (3*m+d)*c ≤ (3*c+d)*m := by nlinarith [Nat.mul_le_mul_left d hc]
  have cross := Nat.pow_le_pow_left fac k
  rw [mul_pow, mul_pow] at cross
  have := calc
    2^s*c^k*m^k = (2^s*m^k)*c^k := by ring
    _ ≤ (3*m+d)^k*c^k := Nat.mul_le_mul_right _ h
    _ ≤ (3*c+d)^k*m^k := cross
    _ < (2^s*c^k)*m^k := Nat.mul_lt_mul_of_pos_right bad (Nat.pow_pos hm)
  omega

private def shortReturn (d y : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => let z := ghostStep d x; z == y || shortReturn d y n z

private def historicalWalk (d m : ℕ) : ℕ → ℕ → Bool
  | 0, x => shortReturn d x 106 x
  | n+1, x => decide (x < m) || historicalWalk d m n (ghostStep d x)

private theorem short_sound {d y n x : ℕ} (ok : shortReturn d y n x = true) :
    ∃ i, 0 < i ∧ i ≤ n ∧ (ghostStep d)^[i] x = y := by
  induction n generalizing x with
  | zero => cases ok
  | succ n ih =>
    simp only [shortReturn, Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with stop | later
    · exact ⟨1,by omega,by omega,stop⟩
    · obtain ⟨i,hi,hn,he⟩ := ih later
      exact ⟨i+1,by omega,by omega,he⟩

private theorem walk_sound {d m n x : ℕ} (ok : historicalWalk d m n x = true)
    (low : ∀ i, m ≤ (ghostStep d)^[i] x) (per : x ∈ Function.periodicPts (ghostStep d)) :
    Function.minimalPeriod (ghostStep d) x ≤ 106 := by
  induction n generalizing x with
  | zero =>
    obtain ⟨i,hi,hsmall,he⟩ := short_sound ok
    exact (Function.IsPeriodicPt.minimalPeriod_le hi he).trans hsmall
  | succ n ih =>
    have hx : m ≤ x := low 0
    have next : historicalWalk d m n (ghostStep d x) = true := by
      simpa [historicalWalk, Nat.not_lt_of_ge hx] using ok
    obtain ⟨p,hp,hper⟩ := per
    rw [← Function.minimalPeriod_apply (Function.mk_mem_periodicPts hp hper)]
    exact ih next (fun i => low (i+1)) (Function.mk_mem_periodicPts hp (hper.apply_iterate 1))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
private theorem walk_table : ∀ d : Fin 119, 1 < d.val →
    ∀ m : Fin (historicalCap d.val+1), 0 < m.val → Nat.Coprime m.val d.val →
      historicalWalk d.val m.val 144 m.val = true := by
  let test (d m : ℕ) := decide (m=0 ∨ ¬Nat.Coprime m d) || historicalWalk d m 144 m
  have all : allUpTo (fun d => decide (d ≤ 1) || allUpTo (test d) (historicalCap d)) 118 = true := by
    decide +kernel
  intro d hd m hm cop
  have row := allUpTo_sound all (i:=d.val) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  have h := allUpTo_sound (row.resolve_left (by omega)) (i:=m.val) (by omega)
  simpa [test, Nat.ne_of_gt hm, cop] using h

/-- For every reduced positive control at the historical widths, the primitive
period is at most 106. Three pairs already occupy at least 108 shortcut steps.
The denominator-one case uses the stipulated floor at the global minimum. -/
theorem historical_period_bound {s k d m r : ℕ} (hs : 18 ≤ s) (hu : s ≤ 28) (hk : k ≤ s)
    (hd : 0 < d) (small : d < 119) (hm : 0 < m) (cop : Nat.Coprime m d)
    (floor : d = 1 → 2^71 ≤ m) (hr : 0 < r) (contract : 3^k < 2^s)
    (prescribed : d ∣ 4^s-9^k) (low : ∀ i < s*(2*r), m ≤ (ghostStep d)^[i] m)
    (closed : (ghostStep d)^[s*(2*r)] m = m)
    (weight : (orbitWord d (s*(2*r)) m).count true = k*(2*r)) :
    Function.minimalPeriod (ghostStep d) m ≤ 106 := by
  have bound := minimum_bound d m s k (2*r) hm (by omega) low closed weight
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  have cap := cap_table ⟨a,by omega⟩ ⟨k,by omega⟩ ⟨d,small⟩
  simp only [show a+18=s by omega] at cap
  have lim := transfer_cap hm bound (cap hd contract prescribed)
  by_cases one : d=1
  · subst d
    have leaf := floor rfl
    change m < 147 at lim
    omega
  · have per : Function.IsPeriodicPt (ghostStep d) (s*(2*r)) m := closed
    have pos : 0 < s*(2*r) := by positivity
    apply walk_sound (walk_table ⟨d,small⟩ (by change 1 < d; omega) ⟨m,lim⟩ hm cop) _ (Function.mk_mem_periodicPts pos per)
    intro i
    rw [← per.iterate_mod_apply i]
    exact low _ (Nat.mod_lt _ pos)

end Collatz.Wave8E.Carries

namespace Collatz.Wave8E.Rays

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E Collatz.Wave6E Collatz.Wave7E

private theorem orbit_trace (x n : ℕ) :
    ghostTrace 1 (orbitWord 1 n x) x ((ghostStep 1)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine ⟨?_, ih _⟩
    by_cases h : x % 2 = 1
    · simp [h]
    · simp [h]; omega

private theorem recorded_mask {n x y mask : ℕ} (hw : maskWord n mask = orbitWord 1 n x)
    (hy : (ghostStep 1)^[n] x = y) : ghostTrace 1 (maskWord n mask) x y :=
  hw ▸ hy ▸ orbit_trace x n

private theorem first_drop {R n y : ℕ} (hs : 2^71 ≤ minPrefix n R)
    (he : (ghostStep 1)^[n+1] R = y) (hy : y < 2^71) :
    (∀ i < n+1, 2^71 ≤ (ghostStep 1)^[i] R) ∧ (ghostStep 1)^[n+1] R = y ∧ y < 2^71 :=
  ⟨fun i hi => (minPrefix_iff ..).mp hs i (by omega), he, hy⟩

/-- Distance between successive mechanical odd inputs, counting backwards from the seam. -/
def mechanicalGap (j : ℕ) :=
  (11571718688839 + 1 - j)*18340740190704/11571718688839 -
  (11571718688839 - j)*18340740190704/11571718688839

/-- Chronological parity word generated by odd-to-odd inverse gaps listed nearest the seam first. -/
def fromGaps (gs : List ℕ) : List Bool :=
  gs.reverse.flatMap (fun g => true :: List.replicate (g-1) false)

end Collatz.Wave8E.Rays

namespace Collatz.Wave8E.Rays

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E Collatz.Wave6E Collatz.Wave7E

private abbrev origin : ℕ := 265018359932733518646446239
private abbrev prefixBits : ℕ := 0xe1c33ded3f4f22feeaf39947ca63e7e7d337f5092f787dddebf4d70fbec3e5f3fd6cc44c4ee5a8ff2e6e29b5cd5f375d5073fbc5fef966bde7ddde948edbee37bc32efdf23934c96b63ffbaf8b7debf9dfbcdaff5f1fe7fc25b203c7afcf8fcedfaaabd1e768b2b1e12f9debe8debcd85fec89843bff705df7a9b3afdf
private abbrev freeGaps : List ℕ := [4, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 4, 2, 3, 3, 3, 3, 3, 2, 2, 5, 4, 2, 2, 4, 2, 3, 4, 4, 2, 2, 2, 4, 2, 5, 2, 3, 4, 4, 2, 4, 2, 3, 4, 2, 4, 4, 2, 5, 2, 4, 2, 6, 4, 5, 2, 6, 7, 4, 2, 5, 4, 4, 4]
private def ending := fromGaps (freeGaps ++ (List.range 7).map (fun j => mechanicalGap (65+j)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- Both independent integer traces include a minimum over all phases. The
seven constrained gaps are computed from the original mechanical ranks. -/
theorem original_cap_ends :
    let u := maskWord 1000 prefixBits
    2^71 ≤ origin ∧ origin ≤ 598175459583703669648434071 ∧ origin % 2 = 1 ∧
      u.count true = 625 ∧ ghostTrace 1 u origin 392703252108539078879963 ∧
      minPrefix 1000 origin = 4404743204817999183359 ∧ 2^71 ≤ 4404743204817999183359 ∧
      freeGaps.length = 64 ∧ freeGaps.sum = 209 ∧
      (List.range 7).map (fun j => mechanicalGap (65+j)) = [2,1,2,1,2,1,2] ∧
      ending.length = 220 ∧ ending.count true = 71 ∧
      ghostTrace 1 ending 59465616127238954353680561449316573124213655127139374919673 origin ∧
      minPrefix 220 59465616127238954353680561449316573124213655127139374919673 = origin := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide +kernel,
    recorded_mask (by decide +kernel) (by decide +kernel), by decide +kernel, by decide,
    by decide, by decide, by decide, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  have word : ending = maskWord 220 0x114a514a29249508a8a4455142911452288a1450442820450888b6d := by decide +kernel
  rw [word]
  exact recorded_mask (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- The exact first failure of the verified floor, in the shortcut clock. -/
theorem original_cap_first_drop :
    (∀ i < 1035, 2^71 ≤ (ghostStep 1)^[i] origin) ∧
      (ghostStep 1)^[1035] origin = 1475964730719768859517 ∧
      1475964730719768859517 < 2^71 :=
  first_drop (n:=1034) (by decide +kernel) (by decide +kernel) (by decide)

end Collatz.Wave8E.Rays

namespace Collatz.Wave8E.Rays

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E Collatz.Wave6E

private def continued (free : List ℕ) :=
  fromGaps (free ++ (List.range 10).map (fun j => mechanicalGap (65+j)))

private abbrev free0 : List ℕ := [4, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 4, 2, 3, 3, 3, 3, 3, 2, 2, 5, 4, 2, 2, 4, 2, 3, 4, 4, 2, 2, 2, 4, 2, 5, 2, 3, 4, 4, 2, 4, 2, 3, 4, 2, 4, 4, 2, 5, 2, 4, 2, 6, 2, 2, 3, 2, 7, 7, 4, 6, 5, 4, 5]

private abbrev free1 : List ℕ := [4, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 4, 2, 3, 3, 3, 3, 3, 2, 2, 5, 4, 2, 2, 4, 2, 3, 4, 4, 2, 2, 2, 4, 2, 5, 2, 3, 4, 4, 2, 4, 2, 3, 4, 2, 4, 4, 2, 5, 4, 7, 2, 3, 5, 5, 7, 6, 2, 3, 3, 6, 3, 4, 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- Every safe forward step precedes the first drop. Both surviving terminal
words use the unedited mechanical spacings at inverse odd ranks 65 through 74. -/
theorem full_ray_and_continuations :
    let u := maskWord 1034 0x12720af3be1c33ded3f4f22feeaf39947ca63e7e7d337f5092f787dddebf4d70fbec3e5f3fd6cc44c4ee5a8ff2e6e29b5cd5f375d5073fbc5fef966bde7ddde948edbee37bc32efdf23934c96b63ffbaf8b7debf9dfbcdaff5f1fe7fc25b203c7afcf8fcedfaaabd1e768b2b1e12f9debe8debcd85fec89843bff705df7a9b3afdf
    u.count true = 642 ∧ ghostTrace 1 u origin 2951929461439537719034 ∧
    minPrefix 1034 origin = 2951929461439537719034 ∧
    (List.range 10).map (fun j => mechanicalGap (65+j)) = [2, 1, 2, 1, 2, 1, 2, 2, 1, 2] ∧
    free0.length = 64 ∧ free1.length = 64 ∧
    (continued free0).length = 225 ∧ (continued free0).count true = 74 ∧
    ghostTrace 1 (continued free0) 70477767261912834789547332088078901480549517187720309603129 origin ∧
    minPrefix 225 70477767261912834789547332088078901480549517187720309603129 = origin ∧
    (continued free1).length = 227 ∧ (continued free1).count true = 74 ∧
    ghostTrace 1 (continued free1) 281911069047651339158189328352315605922198068751074528557881 origin ∧
    minPrefix 227 281911069047651339158189328352315605922198068751074528557881 = origin := by
  dsimp only
  refine ⟨by decide +kernel, recorded_mask (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  · rw [show continued free0 = maskWord 225 0x2294a29452492a1151488aa2852228a4511428a0a940811042216dad by decide +kernel]
    exact recorded_mask (by decide +kernel) (by decide +kernel)
  · rw [show continued free1 = maskWord 227 0x8a528a514924a84545222a8a1488a291445088148420414904896dad by decide +kernel]
    exact recorded_mask (by decide +kernel) (by decide +kernel)

end Collatz.Wave8E.Rays

#print axioms Collatz.Wave8E.Schedule.rank_order
#print axioms Collatz.Wave8E.Schedule.primitive_positions
#print axioms Collatz.Wave8E.Schedule.all_phase_floor
#print axioms Collatz.Wave8E.Spectrum.mixed_period_iff
#print axioms Collatz.Wave8E.Spectrum.simultaneous_iff_period_three
#print axioms Collatz.Wave8E.Spectrum.homogeneous_triple_factor
#print axioms Collatz.Wave8E.Spectrum.equal_triple
#print axioms Collatz.Wave8E.Spectrum.single_triple_iff
#print axioms Collatz.Wave8E.Spectrum.single_triple_period_iff
#print axioms Collatz.Wave8E.Spectrum.evaluated_remainder_iff
#print axioms Collatz.Wave8E.Schedule.triple_denominator_witness
#print axioms Collatz.Wave8E.Carries.paired_digit
#print axioms Collatz.Wave8E.Carries.prescribed_paired_carry_iff
#print axioms Collatz.Wave8E.Carries.one_pair_seven
#print axioms Collatz.Wave8E.Carries.three_pair_control
#print axioms Collatz.Wave8E.Carries.minimum_bound
#print axioms Collatz.Wave8E.Carries.historical_period_bound
#print axioms Collatz.Wave8E.Rays.original_cap_ends
#print axioms Collatz.Wave8E.Rays.original_cap_first_drop
#print axioms Collatz.Wave8E.Rays.full_ray_and_continuations
