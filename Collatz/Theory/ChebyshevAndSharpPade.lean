import Collatz.Theory.PadeSmoothSeparation
import Collatz.Theory.SmoothPartsAndSUnits
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Chebyshev bounds and cancellation in integer Padé rows

A finite Sylvester decomposition gives `Nat.lcmUpto n ≤ 3^n`. A
complementary factorial quotient on blocks of thirty gives an effective
lower bound. Together they produce a common divisor growing at least as
`(51/40)^r/16` for both adjacent Padé rows at `1/9`.

This yields exponent fourteen for moving shifts and the explicit
per-circuit base `√2.4704`. The prime number theorem gives exponent
nine with a uniform leading constant. The signed Laurent moments give
the independent all-denominator two-log bound `log(4/3) / K^18`.

The Sylvester argument follows Hanson, *On the Product of the Primes*.
The Padé rows are those of Bennett, Filaseta and Trifonov,
*On the factorization of consecutive integers*, §§3 and 5.
-/

namespace Collatz.Theory.ChebyshevAndSharpPade

/-! ## Carries and a common polynomial divisor -/

section Cancellation

open Finset Polynomial PadeSmoothSeparation

/-- The trinomial written as two successive choices. -/
def trinomial (a b c : ℕ) : ℕ := (a+b+c).choose c * (a+b).choose b

theorem trinomial_mul_factorials (a b c : ℕ) :
    trinomial a b c * a.factorial * b.factorial * c.factorial = (a+b+c).factorial := by
  unfold trinomial
  calc
    _ = (a+b+c).choose c * ((a+b).choose b * a.factorial * b.factorial) * c.factorial := by ring
    _ = _ := by rw [Nat.add_choose_mul_factorial_mul_factorial,
      Nat.add_choose_mul_factorial_mul_factorial]

/-- T7's factorial normalization contains an extra factor of `b+1`
relative to the trinomial with parts `n,n,b+1`. -/
theorem padeScale_eq_trinomial (n b : ℕ) :
    padeScale n b = (b+1:ℕ) * (trinomial n n (b+1) : ℝ) := by
  unfold padeScale
  apply (div_eq_iff (by positivity)).mpr
  have h := trinomial_mul_factorials n n (b+1)
  rw [show n+n+(b+1) = 2*n+b+1 by omega, Nat.factorial_succ] at h
  exact_mod_cast (show (2*n+b+1).factorial =
    (b+1)*trinomial n n (b+1)*(n.factorial*b.factorial*n.factorial) by
      rw [← h]; ring)

/-- Kummer's two-stage carry count for the trinomial, including simultaneous carries. -/
theorem trinomial_factorization {p : ℕ} (hp : p.Prime) (a b c : ℕ) {B : ℕ}
    (hB : p.log (a+b+c) < B) :
    (trinomial a b c).factorization p =
      ((Ico 1 B).filter (fun i => p^i ≤ c % p^i + (a+b) % p^i)).card +
      ((Ico 1 B).filter (fun i => p^i ≤ b % p^i + a % p^i)).card := by
  rw [trinomial, Nat.factorization_mul (Nat.choose_pos (by omega)).ne'
    (Nat.choose_pos (by omega)).ne', Finsupp.add_apply,
    Nat.factorization_choose' hp hB,
    Nat.factorization_choose' hp ((Nat.log_mono_right (show a+b ≤ a+b+c by omega)).trans_lt hB)]

/-- Legendre's formula for the same multinomial, with subtraction-free floor sums. -/
theorem trinomial_legendre {p : ℕ} (hp : p.Prime) (a b c : ℕ) {B : ℕ}
    (hB : p.log (a+b+c) < B) :
    (trinomial a b c).factorization p +
      (∑ i ∈ Ico 1 B, a / p^i) + (∑ i ∈ Ico 1 B, b / p^i) +
      (∑ i ∈ Ico 1 B, c / p^i) = ∑ i ∈ Ico 1 B, (a+b+c) / p^i := by
  have h := congrArg (fun x : ℕ => x.factorization p) (trinomial_mul_factorials a b c)
  have hpos : 0 < trinomial a b c := mul_pos (Nat.choose_pos (by omega))
      (Nat.choose_pos (by omega))
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply] at h
  rw [Nat.factorization_factorial hp hB] at h
  have hf (x : ℕ) (hx : x ≤ a+b+c) := @Nat.factorization_factorial p hp x B
    ((Nat.log_mono_right hx).trans_lt hB)
  simpa only [hf a (by omega), hf b (by omega), hf c (by omega)] using h

/-- The new prime-power levels between the order and the lower of the two
adjacent rows' half-trinomial degrees. -/
def padeRowDivisor (r : ℕ) : ℕ := Nat.lcmUpto (r + (r-2)/2) / Nat.lcmUpto r

theorem padeRowDivisor_mul_lcm (r : ℕ) :
    padeRowDivisor r * Nat.lcmUpto r = Nat.lcmUpto (r + (r-2)/2) :=
  Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto (by omega))

theorem padeRowDivisor_pos (r : ℕ) : 0 < padeRowDivisor r := by
  have h := padeRowDivisor_mul_lcm r
  by_contra! hn
  rw [Nat.le_zero.mp hn, zero_mul] at h
  exact (Nat.lcmUpto_ne_zero _) h.symm

/-- The exponent removed at each prime is the number of its powers in the
half-open interval defining the common divisor. -/
theorem factorization_padeRowDivisor {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (padeRowDivisor r).factorization p = p.log (r+(r-2)/2) - p.log r := by
  rw [padeRowDivisor, Nat.factorization_div (Nat.lcmUpto_dvd_lcmUpto (by omega)),
    Finsupp.coe_tsub, Pi.sub_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]

theorem prime_dvd_padeRowDivisor_iff {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    p ∣ padeRowDivisor r ↔ ∃ i : ℕ, r < p^i ∧ p^i ≤ r+(r-2)/2 := by
  rw [hp.dvd_iff_one_le_factorization (padeRowDivisor_pos r).ne', factorization_padeRowDivisor hp]
  constructor
  · intro h
    refine ⟨p.log r+1, Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_succ_self _),
      Nat.pow_le_of_le_log (by omega) (by omega)⟩
  · rintro ⟨i,lo,hi⟩
    have h₁ := Nat.log_lt_of_lt_pow hr.ne' lo
    have h₂ := Nat.le_log_of_pow_le hp.one_lt hi
    omega

/-- Every prime-power level above both addends and below their sum contributes
to the binomial. The quotient retains just these levels. -/
theorem lcmQuotient_dvd_choose {x y l u : ℕ} (hx : x ≤ l) (hy : y ≤ l)
    (hlu : l ≤ u) (hu : u ≤ x+y) :
    Nat.lcmUpto u / Nat.lcmUpto l ∣ (x+y).choose y := by
  have step {v w : ℕ} (hw : w ≤ v) (hv : v ≤ l) :
      Nat.lcmUpto (v+w) ∣ Nat.lcmUpto l * (v+w).choose w :=
    (EffectiveIrrationality.lcmUpto_add_dvd hw).trans
      (mul_dvd_mul_right (Nat.lcmUpto_dvd_lcmUpto hv) _)
  have h : Nat.lcmUpto (x+y) ∣ Nat.lcmUpto l * (x+y).choose y := by
    rcases le_total y x with h | h
    · exact step h hx
    · rw [← Nat.choose_symm_add, add_comm x y]
      exact step h hy
  have h' := (Nat.lcmUpto_dvd_lcmUpto hu).trans h
  have hcancel := Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hlu)
  rw [← hcancel, mul_comm (_ / _)] at h'
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.lcmUpto_pos _) h'

/-- Every unsigned coefficient of the Padé denominator is divisible by the
interval quotient. One of its two upper binomial arguments reaches the upper endpoint. -/
theorem padeRowDivisor_dvd_Q_term {r n b j : ℕ} (hn : n ≤ r) (hb : b ≤ r)
    (hs : n+b+1 = 2*r) (hj : j ≤ n) :
    padeRowDivisor r ∣ (b+j).choose j * (2*n-j).choose n := by
  by_cases hr : r ≤ 1
  · simp [padeRowDivisor, show r-2=0 by omega, Nat.div_self (Nat.lcmUpto_pos r)]
  have hu : 2*(r+(r-2)/2) ≤ 2*n+b := by omega
  by_cases h : r+(r-2)/2 ≤ b+j
  · exact dvd_mul_of_dvd_left (lcmQuotient_dvd_choose hb (hj.trans hn) (by omega) h) _
  · rw [show 2*n-j = (n-j)+n by omega]
    exact dvd_mul_of_dvd_right
      (lcmQuotient_dvd_choose (by omega : n-j ≤ r) hn (by omega) (by omega)) _

/-- The same integer divides all coefficients of the numerator, denominator and
remainder of either Padé row at order `r`. -/
theorem padeRowDivisor_dvd_polynomials {r n b : ℕ} (hn : n ≤ r) (hb : b ≤ r)
    (hs : n+b+1 = 2*r) :
    C (padeRowDivisor r : ℤ) ∣ padePolyP n b ∧
    C (padeRowDivisor r : ℤ) ∣ padePolyQ n b ∧
    C (padeRowDivisor r : ℤ) ∣ padePolyE n b := by
  let G : ℤ := padeRowDivisor r
  have hQ : C G ∣ padePolyQ n b := by
    change C G ∣ ∑ j ∈ range (n+1), monomial j
      ((-1:ℤ)^n * (b+j).choose j * (2*n-j).choose n)
    apply Finset.dvd_sum
    intro j hj
    have h := padeRowDivisor_dvd_Q_term hn hb hs (by simpa using hj : j ≤ n)
    have hd : G ∣ ((b+j).choose j : ℤ) * ((2*n-j).choose n : ℤ) := by
      dsimp only [G]
      exact_mod_cast h
    rw [mul_assoc]
    obtain ⟨k, hk⟩ := dvd_mul_of_dvd_right hd ((-1:ℤ)^n)
    exact ⟨monomial j k, by rw [hk, C_mul_monomial]⟩
  let F : ℤ[X] := (1-X)^(b+n+1)*padePolyQ n b
  have hF := (C_dvd_iff_dvd_coeff G F).mp (dvd_mul_of_dvd_right hQ _)
  have id : padePolyP n b - F = X^(2*n+1)*padePolyE n b := pade_poly_remainder n b
  refine ⟨(C_dvd_iff_dvd_coeff ..).mpr (fun j => ?_), hQ, (C_dvd_iff_dvd_coeff ..).mpr
    (fun j => ?_)⟩
  · by_cases hj : j ≤ n
    · have h := congrArg (fun f : ℤ[X] => f.coeff j) id
      simp only [coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega : ¬2*n+1 ≤ j), sub_eq_zero] at h
      exact h ▸ hF j
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [padePolyP_natDegree]; omega)]
      exact dvd_zero _
  · have h := congrArg (fun f : ℤ[X] => f.coeff (j+(2*n+1))) id
    simp only [coeff_sub, coeff_X_pow_mul, coeff_eq_zero_of_natDegree_lt
      (show (padePolyP n b).natDegree < j+(2*n+1) by rw [padePolyP_natDegree]; omega),
      zero_sub] at h
    rw [← h]
    exact dvd_neg.mpr (hF _)

/-- Clearing a rational evaluation preserves an integer polynomial's common coefficient divisor. -/
theorem cleared_eval_divisor {G : ℤ} {f : ℤ[X]} {n : ℕ} (hd : C G ∣ f)
    (hdeg : f.natDegree ≤ n) {d : ℕ} (hd0 : 0 < d) :
    ∃ v : ℤ, (G : ℝ)*v = (d:ℝ)^n * f.eval₂ (Int.castRingHom ℝ) (1/(d:ℝ)) := by
  classical
  choose k hk using (C_dvd_iff_dvd_coeff G f).mp hd
  refine ⟨∑ i ∈ range (n+1), k i * (d:ℤ)^(n-i), ?_⟩
  rw [eval₂_eq_sum_range' _ (by omega : f.natDegree < n+1)]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  change (G:ℝ) * ((k i:ℝ) * d^(n-i)) = (d:ℝ)^n * ((f.coeff i:ℝ) * (1/(d:ℝ))^i)
  have hp : (d:ℝ)^n = (d:ℝ)^(n-i) * (d:ℝ)^i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ n)]
  rw [hk, Int.cast_mul, hp, div_pow, one_pow]
  field_simp

private theorem divided_ninth_row {s n b : ℕ} (hn : s ≤ n) (hn' : n ≤ s+1)
    (hb : s ≤ b) (hb' : b ≤ s+1) (hscale : padeScale n b ≤ 27^(s+1))
    (hsum : b+n+1 = 2*(s+1)) :
    ∃ P Q E : ℤ,
      (padeRowDivisor (s+1) : ℝ)*P = 9^n*padeP n b (1/9) ∧
      (padeRowDivisor (s+1) : ℝ)*Q = 9^n*padeQ n b (1/9) ∧
      81^(s+1)*P - 64^(s+1)*Q = E ∧
      (padeRowDivisor (s+1):ℤ)*|Q| ≤ 8*40^(s+1) ∧
      (padeRowDivisor (s+1):ℤ)*|E| ≤ 8*58^(s+1) := by
  obtain ⟨dp,dq,_⟩ := padeRowDivisor_dvd_polynomials hn' hb' (by omega)
  obtain ⟨P,hP⟩ := cleared_eval_divisor dp (padePolyP_natDegree n b).le (by decide : 0 < 9)
  obtain ⟨Q,hQ⟩ := cleared_eval_divisor dq (padePolyQ_natDegree n b).le (by decide : 0 < 9)
  simp only [padePolyP_eval, padePolyQ_eval, Int.cast_natCast, Nat.cast_ofNat] at hP hQ
  let E : ℤ := 81^(s+1)*P-64^(s+1)*Q
  have id := pade_ninth_identity n b
  rw [hsum, pow_mul, pow_mul, ← hP, ← hQ] at id
  have hE : (padeRowDivisor (s+1):ℝ) * E = 9^b * padeE n b (1/9) := by
    dsimp [E]
    push_cast
    norm_num at id
    linear_combination id
  have ⟨qb,eb⟩ := pade_row_bounds hn hn' hb hb' hscale
  have hpos : (0:ℝ) ≤ padeRowDivisor (s+1) := by positivity
  rw [← hQ, abs_mul, abs_of_nonneg hpos] at qb
  rw [← hE, abs_mul, abs_of_nonneg hpos] at eb
  refine ⟨P,Q,E,hP,hQ,rfl,?_,?_⟩
  · exact_mod_cast qb.trans (show (243:ℝ)*40^s ≤ 8*40^(s+1) by
      rw [pow_succ]; linarith only [show (0:ℝ) ≤ 40^s by positivity])
  · exact_mod_cast eb.trans (show (243:ℝ)*58^s ≤ 8*58^(s+1) by
      rw [pow_succ]; linarith only [show (0:ℝ) ≤ 58^s by positivity])

/-- At each positive order the two reduced rows still separate every positive
rational, while their denominator and residual are both smaller by the interval divisor. -/
theorem pade_row_separation_divisor (r a b : ℕ) (hr : 0 < r) (_ha : 0 < a) (hb : 0 < b) :
    ∃ P Q E : ℤ, (a:ℤ)*Q ≠ (b:ℤ)*P ∧ (81:ℤ)^r*P - 64^r*Q = E ∧
      (padeRowDivisor r : ℤ)*|Q| ≤ 8*40^r ∧ (padeRowDivisor r : ℤ)*|E| ≤ 8*58^r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have scales := padeScale_row_le s
  obtain ⟨p,q,e,hp,hq,he,cq,ce⟩ := divided_ninth_row (s:=s) (n:=s) (b:=s+1)
    le_rfl (by omega) (by omega) le_rfl scales.1 (by omega)
  obtain ⟨p',q',e',hp',hq',he',cq',ce'⟩ := divided_ninth_row (s:=s) (n:=s+1) (b:=s)
    (by omega) le_rfl le_rfl (by omega) scales.2 (by omega)
  by_cases h : (a:ℤ)*q = b*p
  · refine ⟨p',q',e',?_,he',cq',ce'⟩
    intro h'
    have hdet : (p:ℤ)*q' - p'*q = 0 := by
      apply (mul_eq_zero.mp (show (b:ℤ)*(p*q'-p'*q) = 0 by
        linear_combination -q'*h+q*h')).resolve_left (by exact_mod_cast hb.ne')
    have hdet' : (p:ℝ)*q'-p'*q=0 := by exact_mod_cast hdet
    let G : ℝ := padeRowDivisor (s+1)
    have hd : (G*p)*(G*q') - (G*p')*(G*q) = 0 := by linear_combination G^2*hdet'
    dsimp only [G] at hd
    rw [hp,hq',hp',hq] at hd
    apply pade_det_ne_zero s s (by norm_num : (1/9:ℝ) ≠ 0)
    apply (mul_eq_zero.mp (show ((9:ℝ)^s*9^(s+1))*_ = 0 by
      linear_combination hd)).resolve_left (by positivity)
  · exact ⟨p,q,e,h,he,cq,ce⟩

end Cancellation

/-! ## Elementary upper and lower estimates for the LCM -/

section Hanson

open Finset

/-- The unused factorial arguments in the Egyptian fraction decomposition of one. -/
private def rest (n : ℕ) : ℕ := n - (n/2 + n/3 + n/7 + n/43 + n/1806)

private theorem floor_cover (n : ℕ) :
    n/2 + n/3 + n/7 + n/43 + n/1806 ≤ n ∧ rest n ≤ 4 := by
  unfold rest
  omega

private def counts (n : ℕ) : Fin 6 → ℕ :=
  ![n/2, n/3, n/7, n/43, n/1806, rest n]

private theorem sum_counts (n : ℕ) : ∑ i, counts n i = n := by
  simp [Fin.sum_univ_succ, counts, rest]
  have := (floor_cover n).1
  omega

private def hansonRatio (n : ℕ) : ℕ :=
  Nat.multinomial univ (counts n) * (rest n).factorial

private theorem hansonRatio_pos (n : ℕ) : 0 < hansonRatio n :=
  Nat.mul_pos (Nat.multinomial_pos _ _) (Nat.factorial_pos _)

private theorem hansonRatio_spec (n : ℕ) :
    hansonRatio n * (n/2).factorial * (n/3).factorial * (n/7).factorial *
      (n/43).factorial * (n/1806).factorial = n.factorial := by
  have h := Nat.multinomial_spec (s := univ) (f := counts n)
  rw [sum_counts] at h
  simpa [hansonRatio, counts, Fin.prod_univ_succ, mul_comm, mul_assoc, mul_left_comm] using h

/-- A prime power above the last Sylvester cutoff contributes at least one carry.
The strict inequality follows from the positive last fractional part. -/
private theorem sylvester_carry (k : ℕ) :
    k/2 + k/3 + k/7 + k/43 + k/1806 + (if 0 < k ∧ k < 1806 then 1 else 0) ≤ k := by
  split_ifs with h
  · omega
  · exact (Nat.add_zero _).le.trans (floor_cover k).1

private theorem hanson_dvd {n : ℕ} (hn : 1806 ≤ n) :
    Nat.lcmUpto n ∣ Nat.lcmUpto (n/1806) * hansonRatio n := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
      (mul_ne_zero (Nat.lcmUpto_ne_zero _) (hansonRatio_pos _).ne')).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (hansonRatio_pos _).ne',
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  let s := Ico 1 (p.log n + 1)
  have hf (u : ℕ) (hu : u ≤ n) :
      u.factorial.factorization p = ∑ i ∈ s, u / p^i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hu).trans_lt (by omega))
  have h := congrArg (fun k : ℕ ↦ k.factorization p) (hansonRatio_spec n)
  have hpos := hansonRatio_pos n
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply] at h
  simp (disch := omega) only [hf] at h
  have carry (q : ℕ) (hq : 0 < q) (hle : q ≤ n) :
      n/2/q + n/3/q + n/7/q + n/43/q + n/1806/q + (if n/1806 < q then 1 else 0) ≤ n/q := by
    have swap (d : ℕ) : n/d/q = n/q/d := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    simp only [swap]
    have hk := Nat.div_pos hle hq
    have he : n/1806 < q ↔ n/q < 1806 := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.div_lt_iff_lt_mul hq, Nat.mul_comm]
    simpa only [he, hk, true_and] using sylvester_carry (n/q)
  have hs := sum_le_sum (s := s) (fun i hi ↦ carry (p^i) (pow_pos hp.pos _)
    (Nat.pow_le_of_le_log (by omega : n ≠ 0) (show i ≤ p.log n by
      have := (mem_Ico.mp hi).2
      omega)))
  simp only [sum_add_distrib, sum_boole] at hs
  have hh : s.filter (fun i ↦ n/1806 < p^i) = Ioc (p.log (n/1806)) (p.log n) := by
    ext i
    have hm : n/1806 ≠ 0 := by omega
    simp [s, ← Nat.log_lt_iff_lt_pow hp.one_lt hm]
    omega
  rw [hh, Nat.card_Ioc, Nat.cast_id] at hs
  omega

private def den : Fin 6 → ℚ := ![2, 3, 7, 43, 1806, 1806]

private theorem hanson_weighted (n : ℕ) :
    (Nat.multinomial univ (counts n) : ℚ) ≤ (1807/1806 : ℚ)^n *
      (2^(n/2) * 3^(n/3) * 7^(n/7) * 43^(n/43) * 1806^(n/1806) * 1806^(rest n)) := by
  have hw (i : Fin 6) : 0 < den i := by fin_cases i <;> norm_num [den]
  have hsum : ∑ i, (den i)⁻¹ = (1807/1806 : ℚ) := by
    norm_num [Fin.sum_univ_succ, den]
  have hmem : counts n ∈ piAntidiag univ n := mem_piAntidiag.mpr ⟨sum_counts n, by simp⟩
  have h := single_le_sum
    (f := fun f : Fin 6 → ℕ ↦ (Nat.multinomial univ f : ℚ) * ∏ i, (den i)⁻¹ ^ f i)
    (fun _ _ ↦ mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ pow_nonneg (inv_nonneg.mpr (hw i).le) _)) hmem
  rw [← sum_pow_eq_sum_piAntidiag univ (fun i ↦ (den i)⁻¹) n, hsum] at h
  simp only [inv_pow, prod_inv_distrib, ← div_eq_mul_inv] at h
  have hpos : 0 < ∏ i, den i ^ counts n i := prod_pos fun i _ ↦ pow_pos (hw i) _
  have := (div_le_iff₀ hpos).mp h
  simpa [counts, den, Fin.prod_univ_succ, mul_assoc] using this

private def growth (n : ℕ) : ℚ :=
  (1807/1806 : ℚ)^n * 2^(n/2) * 3^(n/3) * 7^(n/7) * 43^(n/43) * 5418^(n/1806)

private theorem growth_le (n : ℕ) : growth n ≤ (74/25 : ℚ)^n := by
  have fp (b : ℚ) (hb : 1 ≤ b) (d k : ℕ) (hk : d*k = 1806) :
      (b^(n/d))^1806 ≤ (b^k)^n := by
    rw [← pow_mul, ← pow_mul, ← hk, ← Nat.mul_assoc, Nat.mul_comm k n]
    exact pow_le_pow_right₀ hb (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..))
  have const :
      (1807/1806 : ℚ)^1806 * 2^903 * 3^602 * 7^258 * 43^42 * 5418^1 ≤ (74/25 : ℚ)^1806 := by
    decide +kernel
  apply (pow_le_pow_iff_left₀ (a := growth n) (b := (74/25 : ℚ)^n) (by unfold growth; positivity) (by positivity) (by decide : 1806 ≠ 0)).mp
  calc
    (growth n)^1806 =
        ((1807/1806 : ℚ)^1806)^n * (2^(n/2))^1806 * (3^(n/3))^1806 *
          (7^(n/7))^1806 * (43^(n/43))^1806 * (5418^(n/1806))^1806 := by
      simp only [growth, mul_pow, ← pow_mul, Nat.mul_comm n 1806]
    _ ≤ ((1807/1806 : ℚ)^1806)^n * (2^903)^n * (3^602)^n * (7^258)^n *
          (43^42)^n * (5418^1)^n := by
      gcongr
      all_goals apply fp <;> norm_num
    _ ≤ ((74/25 : ℚ)^1806)^n := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) const n
    _ = ((74/25 : ℚ)^n)^1806 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem hanson_step (n : ℕ) :
    3^(n/1806) * (hansonRatio n : ℚ) ≤ (24 * 1806^4 : ℚ) * (74/25 : ℚ)^n := by
  have r := (floor_cover n).2
  have fac : ((rest n).factorial : ℚ) ≤ 24 := by
    exact_mod_cast (Nat.factorial_le r : (rest n).factorial ≤ (4 : ℕ).factorial)
  have hp : (1806 : ℚ)^(rest n) ≤ 1806^4 := pow_le_pow_right₀ (by decide) r
  simp only [hansonRatio, Nat.cast_mul]
  calc
    _ ≤ 3^(n/1806) * (((1807/1806 : ℚ)^n *
          (2^(n/2) * 3^(n/3) * 7^(n/7) * 43^(n/43) * 1806^(n/1806) * 1806^4)) * 24) := by
      gcongr
      exact (hanson_weighted n).trans (by gcongr)
    _ = (24 * 1806^4 : ℚ) * growth n := by
      unfold growth
      rw [show (5418 : ℚ) = 3 * 1806 by norm_num, mul_pow]
      ring
    _ ≤ _ := by gcongr; exact growth_le n

private theorem lcmUpto_succ (n : ℕ) : Nat.lcmUpto (n+1) = (n+1).lcm (Nat.lcmUpto n) := by
  unfold Nat.lcmUpto
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [he, lcm_insert]
  rfl

/-- The finite base case computes each successive LCM once. -/
private def smallCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, l, b => decide (l ≤ b) && smallCheck k (n+1) ((n+1).lcm l) (b*3)

private theorem smallCheck_sound (k n : ℕ) (h : smallCheck k n (Nat.lcmUpto n) (3^n) = true)
    {j : ℕ} (h₁ : n ≤ j) (h₂ : j < n+k) : Nat.lcmUpto j ≤ 3^j := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [smallCheck, Bool.and_eq_true, decide_eq_true_eq, ← lcmUpto_succ, ← pow_succ] at h
    rcases eq_or_lt_of_le h₁ with rfl | hj
    · exact h.1
    · exact ih _ h.2 hj (by omega)

set_option maxRecDepth 20000 in
private theorem hanson_small {n : ℕ} (hn : n ≤ 2500) : Nat.lcmUpto n ≤ 3^n := by
  have h : smallCheck 2501 0 1 1 = true := by decide +kernel
  apply smallCheck_sound 2501 0 _ (Nat.zero_le _) (by omega)
  simpa [Nat.lcmUpto] using h

/-- Hanson's uniform elementary LCM bound, including the empty interval at zero. -/
theorem lcmUpto_le_three_pow (n : ℕ) : Nat.lcmUpto n ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 2500
    · exact hanson_small hn
    have hstep := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (hansonRatio_pos n))
      (hanson_dvd (by omega : 1806 ≤ n))
    have hi := ih (n/1806) (by omega)
    have hstart : (24 * 1806^4 : ℚ) ≤ (75/74 : ℚ)^2500 := by decide +kernel
    have hround : (24 * 1806^4 : ℚ) ≤ (75/74 : ℚ)^n :=
      hstart.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact_mod_cast (calc
      (Nat.lcmUpto n : ℚ) ≤ (Nat.lcmUpto (n/1806) : ℚ) * hansonRatio n := by exact_mod_cast hstep
      _ ≤ 3^(n/1806) * (hansonRatio n : ℚ) := by gcongr; exact_mod_cast hi
      _ ≤ _ := hanson_step n
      _ ≤ (75/74 : ℚ)^n * (74/25 : ℚ)^n := by gcongr
      _ = (3 : ℚ)^n := by rw [← mul_pow]; norm_num)

/-- The primorial counts each prime only once. -/
theorem primorial_le_three_pow (n : ℕ) : primorial n ≤ 3^n :=
  (Nat.le_of_dvd (Nat.lcmUpto_pos n) (Nat.primorial_dvd_lcmUpto n)).trans (lcmUpto_le_three_pow n)

theorem psi_le_log_three {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ x * Real.log 3 := by
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  calc
    _ ≤ Real.log ((3 : ℝ)^⌊x⌋₊) := by
      apply Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos _)
      exact_mod_cast lcmUpto_le_three_pow ⌊x⌋₊
    _ ≤ _ := by rw [Real.log_pow]; gcongr; exact Nat.floor_le hx

theorem theta_le_log_three {x : ℝ} (hx : 0 ≤ x) : Chebyshev.theta x ≤ x * Real.log 3 :=
  (Chebyshev.theta_le_psi x).trans (psi_le_log_three hx)

/-- Chebyshev's factorial quotient has at most one carry per prime power.
This denominator-cleared statement also covers the empty block. -/
theorem chebyshev_factorial_dvd (m : ℕ) :
    (30*m).factorial * m.factorial ∣
      ((15*m).factorial * (10*m).factorial * (6*m).factorial) * Nat.lcmUpto (30*m) := by
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (mul_ne_zero (by positivity) (Nat.lcmUpto_ne_zero _))).mp
  intro p hp
  let s := Ico 1 (p.log (30*m) + 1)
  have hf (u : ℕ) (hu : u ≤ 30*m) :
      u.factorial.factorization p = ∑ i ∈ s, u / p^i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hu).trans_lt (by omega))
  have hl := Nat.lcmUpto_ne_zero (30*m)
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp]
  simp (disch := omega) only [hf]
  have cv (q u d : ℕ) (hd : 0 < d) (he : u*d=30) :
      u*m/q = (30*m/q)/d := by
    rw [Nat.div_div_eq_div_mul, mul_comm q d, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [← he, mul_right_comm, Nat.mul_div_cancel _ hd]
  have hc (q : ℕ) : 30*m/q + m/q ≤ 15*m/q + 10*m/q + 6*m/q + 1 := by
    have h := cv q 1 30 (by decide) (by decide)
    rw [one_mul] at h
    rw [h, cv q 15 2 (by decide) (by decide), cv q 10 3 (by decide) (by decide),
      cv q 6 5 (by decide) (by decide)]
    omega
  have H := sum_le_sum (s := s) (fun i _ ↦ hc (p^i))
  simpa [sum_add_distrib, s] using H

private def chebyshevRatio (m : ℕ) : ℚ :=
  ((30*m).factorial : ℚ) * m.factorial /
    ((15*m).factorial * (10*m).factorial * (6*m).factorial)

private theorem chebyshevRatio_le_lcm (m : ℕ) :
    chebyshevRatio m ≤ Nat.lcmUpto (30*m) := by
  rw [chebyshevRatio, div_le_iff₀ (by positivity), mul_comm (Nat.lcmUpto _ : ℚ)]
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by positivity) (Nat.lcmUpto_pos _))
    (chebyshev_factorial_dvd m)

private def stepFactor (m k : ℕ) : ℚ := ((k*m+1).ascFactorial k : ℚ)

private theorem chebyshevRatio_step {m : ℕ} (hm : 50 ≤ m) :
    (49/20 : ℚ)^30 * chebyshevRatio m ≤ chebyshevRatio (m+1) := by
  have positive (k : ℕ) : 0 < stepFactor m k := by
    unfold stepFactor
    exact_mod_cast Nat.ascFactorial_pos (k*m) k
  have lower (k : ℕ) : ((k : ℚ)*m)^k ≤ stepFactor m k := by
    unfold stepFactor
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ (k*m)) k).trans
      (Nat.pow_succ_le_ascFactorial (k*m+1) k)
  have upper (k : ℕ) : stepFactor m k ≤ ((k : ℚ)*(m+1))^k := by
    unfold stepFactor
    exact_mod_cast (show (k*m+1).ascFactorial k ≤ (k*(m+1))^k by
      simpa [Nat.mul_add] using Nat.ascFactorial_le_pow_add (k*m) k)
  have hscale : ((m : ℚ)+1) ≤ (51/50 : ℚ) * m := by
    have : (50 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have upper' (k : ℕ) : stepFactor m k ≤ ((k : ℚ)*(51/50*m))^k := by
    exact (upper k).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hscale (by positivity)) k)
  have numeric : (49/20 : ℚ)^30 * (15 * (51/50))^15 * (10 * (51/50))^10 *
      (6 * (51/50))^6 ≤ 30^30 := by decide +kernel
  have ratio : (49/20 : ℚ)^30 * (stepFactor m 15 * stepFactor m 10 * stepFactor m 6) ≤
      stepFactor m 30 * stepFactor m 1 := by
    calc
      _ ≤ (49/20 : ℚ)^30 * ((15 * (51/50 * m))^15 * (10 * (51/50 * m))^10 *
              (6 * (51/50 * m))^6) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul (upper' 15) (upper' 10) (positive 10).le (by positivity))
            (upper' 6) (positive 6).le (by positivity)) (by positivity)
      _ = ((49/20 : ℚ)^30 * (15 * (51/50))^15 * (10 * (51/50))^10 *
            (6 * (51/50))^6) * (m : ℚ)^31 := by ring
      _ ≤ 30^30 * (m : ℚ)^31 := mul_le_mul_of_nonneg_right numeric (by positivity)
      _ = ((30 : ℚ)*m)^30 * ((1 : ℚ)*m)^1 := by ring
      _ ≤ _ := mul_le_mul (lower 30) (lower 1) (by positivity) (positive 30).le
  have fs (k : ℕ) : ((k*(m+1)).factorial : ℚ) = (k*m).factorial * stepFactor m k := by
    unfold stepFactor
    exact_mod_cast (show (k*(m+1)).factorial = (k*m).factorial * (k*m+1).ascFactorial k by
      rw [Nat.factorial_mul_ascFactorial, Nat.mul_add, Nat.mul_one])
  have fs1 : ((m+1).factorial : ℚ) = m.factorial * stepFactor m 1 := by
    simpa only [one_mul] using fs 1
  have hratio : chebyshevRatio (m+1) =
      chebyshevRatio m * (stepFactor m 30 * stepFactor m 1 /
        (stepFactor m 15 * stepFactor m 10 * stepFactor m 6)) := by
    simp only [chebyshevRatio, fs, fs1, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hratio, mul_comm _ (chebyshevRatio m)]
  apply mul_le_mul_of_nonneg_left _ (by unfold chebyshevRatio; positivity)
  exact (le_div_iff₀ (mul_pos (mul_pos (positive _) (positive _)) (positive _))).mpr ratio

private theorem chebyshevRatio_lower {m : ℕ} (h : 50 ≤ m) :
    (49/20 : ℚ)^(30*m+29) ≤ chebyshevRatio m := by
  induction m, h using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [show 30*(m+1)+29 = 30+(30*m+29) by omega, pow_add]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (chebyshevRatio_step hm)

private def lowerCheck : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, n, l, a, b => decide (a ≤ b*l) && lowerCheck k (n+1) ((n+1).lcm l) (a*49) (b*20)

private theorem lowerCheck_sound (k n : ℕ)
    (h : lowerCheck k n (Nat.lcmUpto n) (49^n) (4*20^n) = true)
    {j : ℕ} (hn : n ≤ j) (hk : j < n+k) : 49^j ≤ (4*20^j)*Nat.lcmUpto j := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [lowerCheck, Bool.and_eq_true, decide_eq_true_eq, ← lcmUpto_succ, mul_assoc 4,
      ← pow_succ] at h
    rcases eq_or_lt_of_le hn with rfl | hj
    · simpa only [mul_assoc] using h.1
    · exact ih _ h.2 hj (by omega)

set_option maxRecDepth 20000 in
private theorem lower_small {n : ℕ} (hn : n < 1500) : 49^n ≤ (4*20^n)*Nat.lcmUpto n := by
  have h : lowerCheck 1500 0 1 1 4 = true := by decide +kernel
  apply lowerCheck_sound 1500 0 _ (Nat.zero_le _) (by omega)
  simpa [Nat.lcmUpto] using h

/-- Effective elementary lower bound from the factorial quotient on blocks of thirty.
The factor four absorbs the initial segment, including the extremal index six. -/
theorem lcmUpto_lower_effective (n : ℕ) :
    (49/20 : ℝ)^n ≤ 4 * Nat.lcmUpto n := by
  by_cases h : n < 1500
  · rw [div_pow, div_le_iff₀ (by positivity)]
    calc
      (49 : ℝ)^n ≤ (4*20^n)*Nat.lcmUpto n := by exact_mod_cast lower_small h
      _ = _ := by ring
  let m := n/30
  have hm : 50 ≤ m := by dsimp [m]; omega
  have hn : n ≤ 30*m + 29 := by dsimp [m]; omega
  have hmn : 30*m ≤ n := by dsimp [m]; omega
  have H := (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 49/20) hn).trans
    ((chebyshevRatio_lower hm).trans (chebyshevRatio_le_lcm m))
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hmn)
  calc
    _ ≤ (Nat.lcmUpto (30*m) : ℝ) := by
      simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr H
    _ ≤ (Nat.lcmUpto n : ℝ) := by exact_mod_cast hl
    _ ≤ _ := by linarith [show (0 : ℝ) ≤ Nat.lcmUpto n by positivity]

end Hanson

/-! ## Effective and asymptotic moving-shift estimates -/

section Separation

open Filter PadeSmoothSeparation
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth

/-- A single interval of prime powers already has exponential LCM quotient.
The cutoff is uniform in the row; this use of the prime number theorem gives
no numerical value for it. -/
theorem eventually_interval_lcm_growth :
    ∀ᶠ r : ℕ in atTop, (8/5 : ℝ)^r ≤
      (Nat.lcmUpto (r + (r-2)/2) : ℝ) / Nat.lcmUpto r := by
  have h := Nat.tendsto_log_lcmUpto_div_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h.eventually_const_lt (by norm_num : (999/1000 : ℝ) < 1)).and
     (h.eventually_lt_const (by norm_num : (1 : ℝ) < 1001/1000)))
  have hlog : Real.log (8/5) < 48/100 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    linarith only [Real.log_two_lt_d9, Real.log_five_gt_d9]
  filter_upwards [eventually_ge_atTop (max N 200)] with r hr
  let m := r + (r-2)/2
  have h₁ : 0 < r := by omega
  have h₂ : 0 < m := by dsimp [m]; omega
  have low := (lt_div_iff₀ (by exact_mod_cast h₂ : (0:ℝ) < m)).mp
    (hN m (by dsimp [m]; omega)).1
  have high := (div_lt_iff₀ (by exact_mod_cast h₁ : (0:ℝ) < r)).mp (hN r (by omega)).2
  have pm : (0:ℝ) < Nat.lcmUpto m := by exact_mod_cast Nat.lcmUpto_pos m
  have pr : (0:ℝ) < Nat.lcmUpto r := by exact_mod_cast Nat.lcmUpto_pos r
  change _ ≤ (Nat.lcmUpto m : ℝ) / Nat.lcmUpto r
  apply (Real.log_le_log_iff (by positivity) (div_pos pm pr)).mp
  rw [Real.log_pow, Real.log_div pm.ne' pr.ne']
  have size : 3 * (r:ℝ) ≤ 2 * m + 3 := by
    exact_mod_cast (show 3*r ≤ 2*m+3 by dsimp [m]; omega)
  have large : (200:ℝ) ≤ r := by exact_mod_cast (show 200 ≤ r by omega)
  linarith only [mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg r), low, high, size, large]

/-- A geometric estimate for the first nonzero determinant of a pair of
reduced Padé rows. Both row bounds retain the same common divisor. -/
private theorem reduced_row_gap {r a b D g : ℕ} {P Q E : ℤ}
    (hn : (a : ℤ)*Q ≠ b*P) (hE : (81:ℤ)^r*P - 64^r*Q = E)
    (hQ : (g:ℤ)*|Q| ≤ 8*40^r) (he : (g:ℤ)*|E| ≤ 8*58^r)
    (hz : 81^r*a + D = 64^r*b) :
    (g:ℝ)*81^r ≤ 8*((D:ℝ)*40^r+b*58^r) := by
  have hz' : (81:ℤ)^r*a + D = 64^r*b := by exact_mod_cast hz
  have id : (81:ℤ)^r*((b:ℤ)*P-a*Q) = E*b + D*Q := by
    linear_combination (b:ℤ)*hE - Q*hz'
  have lower : (1 : ℤ) ≤ |(b:ℤ)*P-a*Q| := by
    have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
    omega
  have h := congrArg abs id
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (81:ℤ)^r by positivity)] at h
  have first : (81:ℤ)^r ≤ |E| * b + D*|Q| := calc
    (81:ℤ)^r = (81:ℤ)^r * 1 := (mul_one _).symm
    _ ≤ (81:ℤ)^r * |(b:ℤ)*P-a*Q| := mul_le_mul_of_nonneg_left lower (by positivity)
    _ = _ := h
    _ ≤ |E*b| + |(D:ℤ)*Q| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg b),
                    abs_of_nonneg (Int.natCast_nonneg D)]
  have bound : (g:ℤ)*81^r ≤ 8*((D:ℤ)*40^r+b*58^r) := calc
    _ ≤ (g:ℤ)*(|E| * b + D*|Q|) := by gcongr
    _ = (g*|E|)*b+D*(g*|Q|) := by ring
    _ ≤ (8*58^r)*b+D*(8*40^r) := by gcongr
    _ = _ := by ring
  exact_mod_cast bound

/-- Extract all complete blocks of four ternary or six binary exponents. At
least one cofactor has fewer than a full block left over. -/
private theorem factor_blocks {t D k m d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ht : t = 3^k*d) (hV : t+D = 2^m*e) :
    ∃ r a b : ℕ, 0 < a ∧ 0 < b ∧ t = 81^r*a ∧ t+D = 64^r*b ∧
      t ≤ 81^r*(32*max d e) := by
  let r := min (k/4) (m/6)
  let W := max d e
  let a := 3^(k-4*r)*d
  let b := 2^(m-6*r)*e
  have ha : 0 < a := Nat.mul_pos (by positivity) hd
  have hb : 0 < b := Nat.mul_pos (by positivity) he
  have rk : r ≤ k/4 := min_le_left _ _
  have rm : r ≤ m/6 := min_le_right _ _
  have ht' : t = 81^r*a := by
    calc
      _ = 3^k*d := ht
      _ = (3^4)^r*(3^(k-4*r)*d) := by rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by rfl
  have hV' : t+D = 64^r*b := by
    calc
      _ = 2^m*e := hV
      _ = (2^6)^r*(2^(m-6*r)*e) := by rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by rfl
  have hsize : t ≤ 81^r*(32*W) := by
    rcases le_total (k/4) (m/6) with hk | hm
    · have r' : r = k/4 := min_eq_left hk
      rw [ht']
      have ha' : a ≤ 32*W := Nat.mul_le_mul
        ((Nat.pow_le_pow_right (n:=3) (by decide) (show k-4*r ≤ 3 by omega)).trans (by decide))
        (le_max_left _ _)
      exact Nat.mul_le_mul_left _ ha'
    · have r' : r = m/6 := min_eq_right hm
      have hb' : b ≤ 32*W := Nat.mul_le_mul
        ((Nat.pow_le_pow_right (n:=2) (by decide) (show m-6*r ≤ 5 by omega)).trans (by decide))
        (le_max_right _ _)
      calc
        _ ≤ t+D := Nat.le_add_right _ _
        _ = _ := hV'
        _ ≤ 81^r*(32*W) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hb'

  exact ⟨r,a,b,ha,hb,ht',hV',hsize⟩

/-- Transfer a common row divisor of size at least `L^r/2^N` to a
uniform bound with exponent `J+1`. The auxiliary number `u` is a
common lower bound for the two improved growth ratios. -/
theorem moving_shift_of_divisor_growth {G : ℕ → ℕ} {L u : ℝ} {J N : ℕ}
    (hL : 0 < L) (hu : 0 ≤ u) (h₁ : u*40 ≤ L*81) (h₂ : u*58 ≤ L*64)
    (hJ : 81 ≤ u^J) (growth : ∀ r, L^r ≤ (2:ℝ)^N * G r)
    (rows : ∀ (r a b : ℕ), 0 < r → 0 < a → 0 < b → ∃ P Q E : ℤ,
      (a:ℤ)*Q ≠ b*P ∧ (81:ℤ)^r*P - 64^r*Q = E ∧
      (G r:ℤ)*|Q| ≤ 8*40^r ∧ (G r:ℤ)*|E| ≤ 8*58^r)
    {t D k m d e : ℕ} (hD : 0 < D) (hd : 0 < d) (he : 0 < e)
    (ht : t = 3^k*d) (hV : t+D = 2^m*e) :
    t ≤ 2^(5+(9+N)*J) * (max D (max d e))^(J+1) := by
  obtain ⟨r,a,b,ha,hb,ht',hV',hsize⟩ := factor_blocks hd he ht hV
  let M := max D (max d e)
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M from hD.trans_le (le_max_left ..))
  have hDM : (D:ℝ) ≤ M := by exact_mod_cast (le_max_left D (max d e))
  have hsize' : (t:ℝ) ≤ 81^r * (32*(M:ℝ)) := by
    exact_mod_cast hsize.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 32 (le_max_right D (max d e))))
  have shift : (t:ℝ) + D = 64^r*b := by exact_mod_cast hV'
  have cap : u^r ≤ (2:ℝ)^(9+N) * M := by
    by_cases hr : r = 0
    · rw [hr, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hm
    obtain ⟨P,Q,E,hn,hE,hQ,he'⟩ := rows r a b (by omega) ha hb
    have gap := reduced_row_gap hn hE hQ he' (ht' ▸ hV')
    have q := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h₁ r
    have e' := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h₂ r
    rw [mul_pow, mul_pow] at q e'
    have main : L^r * (81^r * u^r) ≤ L^r * ((2:ℝ)^N * 8 * (D*81^r + (t+D))) := calc
      _ ≤ ((2:ℝ)^N * G r) * (81^r*u^r) :=
        mul_le_mul_of_nonneg_right (growth r) (by positivity)
      _ = (2:ℝ)^N * u^r * ((G r:ℝ)*81^r) := by ring
      _ ≤ (2:ℝ)^N * u^r * (8*(D*40^r+b*58^r)) := by gcongr
      _ = (2:ℝ)^N * 8 * (D*(u^r*40^r)+b*(u^r*58^r)) := by ring
      _ ≤ (2:ℝ)^N * 8 * (D*(L^r*81^r)+b*(L^r*64^r)) := by gcongr
      _ = _ := by rw [shift]; ring
    have small := le_of_mul_le_mul_left main (pow_pos hL r)
    have dcap : (D:ℝ) ≤ M*81^r := hDM.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
    apply le_of_mul_le_mul_left (a := (81:ℝ)^r) _ (by positivity)
    calc
      _ ≤ _ := small
      _ ≤ (2:ℝ)^N * 8 * (M*81^r + (81^r*(32*M)+M*81^r)) := by gcongr
      _ ≤ _ := by
        rw [pow_add]
        have h : (0:ℝ) ≤ 2^N * M * 81^r := by positivity
        norm_num
        nlinarith only [h]
  have capJ := pow_le_pow_left₀ (pow_nonneg hu _) cap J
  have rowJ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 81) hJ r
  rw [← pow_mul, Nat.mul_comm J r, pow_mul] at rowJ
  have res : (t:ℝ) ≤ 2^(5+(9+N)*J) * (M:ℝ)^(J+1) := calc
    _ ≤ 81^r * (32*(M:ℝ)) := hsize'
    _ ≤ ((2:ℝ)^(9+N)*M)^J * (2^5*(M:ℝ)) :=
      mul_le_mul (rowJ.trans capJ) (by gcongr; norm_num) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add 2 5, pow_succ]; ring
  exact_mod_cast res

/-- A single prefactor makes the interval estimate valid at every order,
including the orders with trivial common divisor. -/
theorem exists_uniform_pade_divisor_growth :
    ∃ N : ℕ, ∀ r : ℕ, (8/5:ℝ)^r ≤ 2^N * padeRowDivisor r := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_interval_lcm_growth
  refine ⟨N, fun r => ?_⟩
  have hpos : (1:ℝ) ≤ padeRowDivisor r := by exact_mod_cast padeRowDivisor_pos r
  by_cases h : N ≤ r
  · have pr : (0:ℝ) < Nat.lcmUpto r := by exact_mod_cast Nat.lcmUpto_pos r
    have heq : (Nat.lcmUpto (r+(r-2)/2):ℝ) / Nat.lcmUpto r = padeRowDivisor r := by
      apply (div_eq_iff pr.ne').2
      exact_mod_cast (padeRowDivisor_mul_lcm r).symm
    exact (hN r h).trans (heq.le.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))))
  · calc
      _ ≤ (2:ℝ)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 2^N := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpos

/-- Uniform exponent nine for arbitrary positive shifts and arbitrary
positive cofactors. The leading constant is independent of all six inputs. -/
theorem moving_shift_sharp_pow :
    ∃ A : ℕ, ∀ {t D k m d e : ℕ}, 0 < D → 0 < d → 0 < e →
      t = 3^k*d → t+D = 2^m*e → t ≤ 2^A * (max D (max d e))^9 := by
  obtain ⟨N,growth⟩ := exists_uniform_pade_divisor_growth
  refine ⟨5+(9+N)*8, fun hD hd he ht hV => ?_⟩
  exact moving_shift_of_divisor_growth (L:=8/5) (u:=7/4) (J:=8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    growth pade_row_separation_divisor hD hd he ht hV

/-- Transfer a uniform elementary lower LCM estimate to an effective
simultaneous common-divisor estimate. The factor four pays for rounding the
right endpoint of the prime-power interval. -/
theorem pade_divisor_growth_of_lcm_lower {B : ℕ}
    (lower : ∀ n : ℕ, (49/20:ℝ)^n ≤ 2^B * Nat.lcmUpto n) (r : ℕ) :
    (51/40:ℝ)^r ≤ 2^(B+2) * padeRowDivisor r := by
  let m := r+(r-2)/2
  have deg : 3*r ≤ 2*m+3 := by dsimp [m]; omega
  have comp : ((153/40:ℝ)^r)^2 ≤ (4*(49/20:ℝ)^m)^2 := calc
    _ = ((153/40:ℝ)^2)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((49/20:ℝ)^3)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (49/20:ℝ)^(2*m+3) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) deg
    _ = ((49/20:ℝ)^m)^2*(49/20)^3 := by
      rw [pow_add, Nat.mul_comm 2 m, pow_mul]
    _ ≤ _ := by rw [mul_pow]; nlinarith only [sq_nonneg ((49/20:ℝ)^m)]
  have c := (sq_le_sq₀ (by positivity) (by positivity)).mp comp
  have upper : (Nat.lcmUpto r : ℝ) ≤ 3^r := by exact_mod_cast lcmUpto_le_three_pow r
  have pr : 0 < (Nat.lcmUpto r : ℝ) := by exact_mod_cast Nat.lcmUpto_pos r
  apply le_of_mul_le_mul_right (a := (Nat.lcmUpto r : ℝ)) _ pr
  calc
    _ ≤ (51/40:ℝ)^r * 3^r := by gcongr
    _ = (153/40:ℝ)^r := by rw [← mul_pow]; norm_num
    _ ≤ 4*(49/20:ℝ)^m := c
    _ ≤ 4*(2^B * (Nat.lcmUpto m:ℝ)) := by gcongr; exact lower m
    _ = _ := by
      have h : (Nat.lcmUpto m:ℝ) = padeRowDivisor r * (Nat.lcmUpto r:ℝ) := by
        exact_mod_cast (padeRowDivisor_mul_lcm r).symm
      rw [h, pow_add]
      ring

private theorem logb_of_product {A J t d : ℕ} (ht : 0 < t) (hd : 0 < d)
    (bound : t ≤ 2^A*d^J) : Real.logb 2 t ≤ A + J*Real.logb 2 d := by
  have base : (1:ℝ) < 2 := by norm_num
  have cap := Real.logb_le_logb_of_le base (by exact_mod_cast ht : 0 < (t:ℝ))
    (show (t:ℝ) ≤ (2:ℝ)^A * (d:ℝ)^J by exact_mod_cast bound)
  rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one base, mul_one] at cap

/-- Transport a maximum power estimate to two consecutive maximal circuits. -/
theorem twoCircuit_of_max_pow {A J : ℕ} (hJ : 0 < J)
    (sep : ∀ {t D k m d e : ℕ}, 0 < D → 0 < d → 0 < e →
      t = 3^k*d → t+D = 2^m*e → t ≤ 2^A*(max D (max d e))^J)
    {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight z ≤ (delta^2-(delta-1)/J)*bitHeight x + delta+(delta-1)*A/J := by
  apply twoCircuit_of_separation_window (A:=(A:ℝ)) (L:=(J:ℝ)) (by exact_mod_cast hJ) f g
  refine circuitWindow_of_movingShift (Nat.cast_nonneg J) ?_ f g
  intro t D k m d e ht hD _ _ hd he hT hV
  have h := sep hD hd he hT hV
  rcases le_total (max d e) D with h₁ | h₁
  · rw [max_eq_left h₁] at h
    exact Or.inl (logb_of_product ht hD h)
  · rw [max_eq_right h₁] at h
    right
    rcases le_total d e with h₂ | h₂
    · rw [max_eq_right h₂] at h
      exact (logb_of_product ht he h).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg J)))
    · rw [max_eq_left h₂] at h
      exact (logb_of_product ht hd h).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg J)))

private theorem delta_bounds : 158496/100000 < delta ∧ delta < 158497/100000 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold delta
  constructor
  · apply (lt_div_iff₀ htwo).mpr
    linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · apply (div_lt_iff₀ htwo).mpr
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- Fully numerical common-divisor gain at every order. -/
theorem pade_divisor_growth_effective (r : ℕ) :
    (51/40:ℝ)^r ≤ 16 * padeRowDivisor r := by
  rw [show (16:ℝ) = 2^(2+2:ℕ) by norm_num]
  exact pade_divisor_growth_of_lcm_lower (B:=2) (by
    intro n
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using lcmUpto_lower_effective n) r

/-- The elementary, fully numerical version of moving-shift separation. -/
theorem moving_shift_effective_pow {t D k m d e : ℕ}
    (hD : 0 < D) (hd : 0 < d) (he : 0 < e) (ht : t = 3^k*d) (hV : t+D = 2^m*e) :
    t ≤ 2^174 * (max D (max d e))^14 :=
  moving_shift_of_divisor_growth (G:=padeRowDivisor) (L:=51/40) (u:=45/32) (N:=4) (J:=13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2:ℝ)^4 = 16 by norm_num]; exact pade_divisor_growth_effective)
    pade_row_separation_divisor hD hd he ht hV

/-- If the shift is too small to account for the size of `t`, one of
the two original cofactors is at least its fifteenth root. -/
theorem moving_shift_effective_window {t D k m d e : ℕ}
    (hD : 0 < D) (hd : 0 < d) (he : 0 < e) (ht : t = 3^k*d) (hV : t+D = 2^m*e) :
    t ≤ 2^2610 * D^14 ∨ t ≤ (max d e)^15 := by
  let W := max d e
  have bound := moving_shift_effective_pow hD hd he ht hV
  have dcap : D ≤ 2^174 * D := Nat.le_mul_of_pos_left _ (by positivity)
  by_cases h : W ≤ 2^174*D
  · left
    calc
      _ ≤ 2^174*(max D W)^14 := bound
      _ ≤ 2^174*(2^174*D)^14 := by gcongr; exact max_le dcap h
      _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  · right
    have wcap : 2^174*D ≤ W := by omega
    have hw : 2^174 ≤ W := (Nat.le_mul_of_pos_right _ hD).trans wcap
    calc
      _ ≤ 2^174*W^14 := by simpa only [W, max_eq_right (dcap.trans wcap)] using bound
      _ ≤ W*W^14 := by gcongr
      _ = _ := by rw [pow_succ' W 14]

private theorem bitHeight_nonneg' (v : ℕ) : 0 ≤ bitHeight v := Real.logb_nonneg (by norm_num)
  (by linarith only [Nat.cast_nonneg (α := ℝ) v] : 1 ≤ (v:ℝ)+1)

/-- A numerical affine pair bound, including pairs with arbitrarily long first fall. -/
theorem twoCircuit_effective_sub_delta {x y z : ℕ} {a b : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight z ≤ (24704/10000:ℝ)*bitHeight x+9 := by
  have cap := twoCircuit_of_max_pow (by norm_num : 0 < 14) (A:=174)
    (@moving_shift_effective_pow) f g
  have ⟨lo,hi⟩ := delta_bounds
  have hs : delta^2-(delta-1)/14 ≤ 24704/10000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  push_cast at cap
  linarith only [cap, mul_le_mul_of_nonneg_right hs (bitHeight_nonneg' x),hi]

/-- The fully numerical path bound has prefactor twelve. -/
theorem multiCircuit_effective_sub_delta {x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (hx : 0 < x) :
    (circuitOdds cs:ℝ) ≤ 12 * cs.length * bitHeight x *
      (Real.sqrt (24704/10000))^cs.length := by
  have cap := affine_pair_odd_ceiling (by norm_num) (by norm_num)
    (@twoCircuit_effective_sub_delta) p hx
  have h : delta*(1+9/(24704/10000-1)) ≤ 12 := by linarith only [delta_bounds.2]
  exact cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
      (bitHeight_nonneg' x)) (pow_nonneg (Real.sqrt_nonneg _) _))

/-- The uniform pair slope is `24472/10000` for arbitrary first fall. -/
theorem twoCircuit_sharp_sub_delta_unconditional :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y z : ℕ} {a b : Circuit},
      a.Fits x y → b.Fits y z → bitHeight z ≤ (24472/10000:ℝ)*bitHeight x+C := by
  obtain ⟨A, sep⟩ := moving_shift_sharp_pow
  have ⟨lo,hi⟩ := delta_bounds
  have hd : 0 < delta := by linarith only [lo]
  have hδ : 0 ≤ delta-1 := by linarith only [lo]
  refine ⟨delta+(delta-1)*A/9, by positivity, ?_⟩
  intro x y z a b f g
  have cap := twoCircuit_of_max_pow (by norm_num : 0 < 9) (A:=A) (@sep) f g
  have hs : delta^2-(delta-1)/9 ≤ 24472/10000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  push_cast at cap
  linarith only [cap, mul_le_mul_of_nonneg_right hs (bitHeight_nonneg' x)]

/-- The new per-circuit base is below both the T7 base and `δ`. -/
theorem sharp_circuit_base_lt :
    Real.sqrt (24472/10000) < Real.sqrt (5/2) ∧ Real.sqrt (24472/10000) < delta := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 24472/10000)
    (by norm_num : (24472/10000:ℝ) < 5/2)
  exact ⟨h,h.trans sub_delta_constants.2⟩

/-- A single constant bounds the odd steps of every positive open circuit
path, with per-circuit base below 1.565. -/
theorem multiCircuit_sharp_sub_delta_unconditional :
    ∃ B : ℝ, 0 < B ∧ ∀ {x z : ℕ} {cs : List Circuit}, CircuitPath x cs z → 0 < x →
      (circuitOdds cs:ℝ) ≤ B * cs.length * bitHeight x *
        (Real.sqrt (24472/10000))^cs.length := by
  obtain ⟨C,hC,h⟩ := twoCircuit_sharp_sub_delta_unconditional
  have hd : 0 < delta := by linarith only [delta_bounds.1]
  refine ⟨delta*(1+C/(24472/10000-1)), by positivity, fun p hx => ?_⟩
  exact affine_pair_odd_ceiling (by norm_num) hC (@h) p hx

end Separation

/-! ## Weighted Laurent coefficients and the two-logarithm bound -/

section Laurent
open Collatz.Theory.EffectiveIrrationality
open Polynomial MeasureTheory Set
open scoped Interval

private theorem weighted_coeff_mul_root (P : ℤ[X]) {M w : ℤ} (hw : 0 ≤ w)
    (h : ∀ j, |P.coeff j| * w^j ≤ M) (a : ℤ) (j : ℕ) :
    |(P * (X-C a)).coeff j| * w^j ≤ M * (w + |a|) := by
  rw [mul_sub, coeff_sub, coeff_mul_C, mul_add]
  have hM : 0 ≤ M := (mul_nonneg (abs_nonneg _) (pow_nonneg hw 0)).trans (h 0)
  cases j with
  | zero =>
    simp only [coeff_mul_X_zero, zero_sub, abs_neg, abs_mul, pow_zero, mul_one]
    have h0 := h 0
    simp only [pow_zero, mul_one] at h0
    exact (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hM hw))
  | succ j =>
    rw [coeff_mul_X]
    calc
      _ ≤ (|P.coeff j| + |P.coeff (j+1)*a|)*w^(j+1) :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hw _)
      _ = (|P.coeff j| * w^j)*w + (|P.coeff (j+1)| * w^(j+1))*|a| := by
        rw [abs_mul, pow_succ]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (h j) hw)
        (mul_le_mul_of_nonneg_right (h (j+1)) (abs_nonneg a))

/-- Multiplication by a power of a linear factor costs at most
`(w + |a|)^k` in a radius-`w` weighted coefficient bound. -/
theorem weighted_coeff_mul_root_pow (P : ℤ[X]) {M w : ℤ} (hw : 0 ≤ w)
    (h : ∀ j, |P.coeff j| * w^j ≤ M) (a : ℤ) (k j : ℕ) :
    |(P * (X - C a)^k).coeff j| * w^j ≤ M * (w + |a|)^k := by
  induction k generalizing j with
  | zero => simpa using h j
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ (w + |a|), ← mul_assoc]
    exact weighted_coeff_mul_root _ hw ih a j

/-- Weighting the coefficients at radius five bounds the coefficient that
survives Laurent integration without paying for the other degrees. -/
theorem twoLogPolynomial_weighted (i j : ℕ) :
    |(twoLogPolynomial i).coeff j| * (5:ℤ)^j ≤ 13 * 1666076248925088^(2*i) := by
  have h₆ : (5 + |6| : ℤ) = 11 := by norm_num
  have h₈ : (5 + |8| : ℤ) = 13 := by norm_num
  have h₉ : (5 + |9| : ℤ) = 14 := by norm_num
  have h₇ : (5 + |7| : ℤ) = 12 := by norm_num
  have H (k j : ℕ) : |(twoLogNumerator^k).coeff j| * (5:ℤ)^j ≤ 1666076248925088^k := by
    induction k generalizing j with
    | zero =>
      by_cases hj : j = 0 <;> simp [coeff_one, hj]
    | succ k ih =>
      have h₁ := weighted_coeff_mul_root_pow _ (by decide : (0:ℤ) ≤ 5) ih 6 6
      have h₂ := weighted_coeff_mul_root_pow _ (by decide : (0:ℤ) ≤ 5) h₁ 8 4
      have h₃ := weighted_coeff_mul_root_pow _ (by decide : (0:ℤ) ≤ 5) h₂ 9 3
      have h₄ := weighted_coeff_mul_root_pow _ (by decide : (0:ℤ) ≤ 5) h₃ 7 1 j
      rw [pow_succ twoLogNumerator, pow_succ (1666076248925088:ℤ)]
      simpa only [twoLogNumerator, pow_one, h₆, h₈, h₉, h₇,
        Int.reducePow, mul_assoc, Int.reduceMul] using h₄
  have h := weighted_coeff_mul_root_pow _ (by decide : (0:ℤ) ≤ 5) (H (2*i)) 8 1 j
  simpa only [twoLogPolynomial, pow_one, h₈,
    mul_comm (1666076248925088^(2*i) : ℤ)] using h

private theorem right_integrable (i : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (twoLogMomentIntegrand i) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hn (x : ℝ) (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hp : Continuous (fun x : ℝ => (x-6)^6*(x-8)^4*(x-9)^3*(x-7)) := by fun_prop
  have hc : ContinuousOn twoLogKernel (Icc a b) :=
    hp.continuousOn.div (continuousOn_id.pow 6) (fun x hx => pow_ne_zero _ (hn x hx))
  exact ((hc.pow _).mul (continuousOn_id.sub continuousOn_const)).div continuousOn_id hn

/-- On `[8.60, 8.65]` the Laurent kernel has absolute value at least
`1/160000`. The positive moment retains this entire contribution. -/
theorem twoLogMomentRight_sharp_lower (i : ℕ) :
    (1/1000:ℝ)*(1/160000:ℝ)^(2*i) ≤ twoLogMomentRight i := by
  let g := (1/160000:ℝ)^(2*i)
  have hker {x : ℝ} (hx : x ∈ Icc (43/5:ℝ) (173/20)) : 1/160000 ≤ |twoLogKernel x| := by
    have h₁ : 13/5 ≤ |x-6| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    have h₂ : 3/5 ≤ |x-8| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    have h₃ : 7/20 ≤ |x-9| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    have h₄ : 8/5 ≤ |x-7| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    have h₅ : |x| ≤ 173/20 := by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2
    simp only [twoLogKernel, abs_div, abs_mul, abs_pow]
    rw [le_div_iff₀ (pow_pos (abs_pos.mpr (by linarith [hx.1])) _)]
    calc
      _ ≤ (1/160000:ℝ)*(173/20)^6 := by gcongr
      _ ≤ (13/5:ℝ)^6*(3/5)^4*(7/20)^3*(8/5) := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ = ∫ _x in (43/5:ℝ)..173/20, g/50 := by simp [g]; ring
    _ ≤ ∫ x in (43/5:ℝ)..173/20, twoLogMomentIntegrand i x := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (right_integrable i (by norm_num) (by norm_num))
      intro x hx
      have h := pow_le_pow_left₀ (by norm_num) (hker hx) (2*i)
      rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)] at h
      have hx' : (1/50:ℝ) ≤ (x-8)/x := by
        rw [le_div_iff₀ (by linarith [hx.1])]; linarith [hx.1]
      calc
        _ = g*(1/50) := by ring
        _ ≤ twoLogKernel x^(2*i)*((x-8)/x) := mul_le_mul h hx' (by norm_num)
          (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        _ = _ := by unfold twoLogMomentIntegrand; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        unfold twoLogMomentIntegrand
        rw [pow_mul]
        exact div_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (by linarith [hx.1]))
          (by linarith [hx.1])
      · exact right_integrable i (by norm_num) (by norm_num)

private theorem laurent_estimates (i : ℕ)
    (hd : (Nat.lcmUpto (16*i+1) : ℝ) ≤ 3^(16*i+1)) :
    let d := (Nat.lcmUpto (16*i+1) : ℝ)
    |(twoLogCoeff i : ℝ)| ≤ 39*(5*(10:ℝ)^29)^i ∧
    d*|twoLogMomentLeft i| ≤ 6/(120:ℝ)^i ∧
    d*|twoLogMomentRight i| ≤ 6/(120:ℝ)^i ∧
    (1/1000:ℝ)/(400000:ℝ)^i ≤ d*twoLogMomentRight i := by
  let d := (Nat.lcmUpto (16*i+1) : ℝ)
  have hc : |((twoLogPolynomial i).coeff (12*i) : ℝ)| ≤
      13*((1666076248925088:ℝ)^2/5^12)^i := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul]
    exact_mod_cast twoLogPolynomial_weighted i (12*i)
  refine ⟨?_, ?_⟩
  · simp only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    calc
      _ ≤ 3^(16*i+1) * (13*((1666076248925088:ℝ)^2/5^12)^i) :=
        mul_le_mul hd hc (abs_nonneg _) (by positivity)
      _ = 39*((3^16*((1666076248925088:ℝ)^2/5^12))^i) := by
        rw [pow_succ', pow_mul, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)
  have upper {z : ℝ} (h : |z| ≤ 2*(((9/10)/4^8:ℝ)^(2*i))) :
      d*|z| ≤ 6/(120:ℝ)^i := by
    calc
      _ ≤ 3^(16*i+1) * (2*(((9/10)/4^8:ℝ)^(2*i))) :=
        mul_le_mul hd h (abs_nonneg _) (by positivity)
      _ = 6 * (3^16 * (((9/10)/4^8:ℝ)^2))^i := by
        rw [pow_succ', pow_mul, pow_mul, mul_pow]; ring
      _ ≤ 6 * ((120 : ℝ)⁻¹)^i := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)
      _ = _ := by rw [inv_pow, div_eq_mul_inv 6]
  have hz : 0 ≤ (((9/10)/4^8:ℝ)^(2*i)) := by positivity
  refine ⟨upper (twoLogMoment_abs_le i).1,
    upper ((twoLogMoment_abs_le i).2.trans (by linarith only [hz])), ?_⟩
  have hdlo : (65536:ℝ)^i ≤ d := by
    change _ ≤ (Nat.lcmUpto (16*i+1):ℝ)
    exact_mod_cast (show (65536:ℕ)^i ≤ Nat.lcmUpto (16*i+1) by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact Nat.lcmUpto_pos _
      · rw [show (65536:ℕ) = 2^16 by decide, ← pow_mul]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans
          (Chebyshev.two_pow_le_lcmUpto (by omega)))
  calc
    _ = (1/1000:ℝ)*((1/400000:ℝ)^i) := by
      rw [one_div (400000:ℝ), inv_pow, div_eq_mul_inv]
    _ ≤ (1/1000:ℝ)*(65536*(1/160000:ℝ)^2)^i := by
      gcongr; norm_num
    _ = (65536:ℝ)^i*((1/1000:ℝ)*(1/160000:ℝ)^(2*i)) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := mul_le_mul hdlo (twoLogMomentRight_sharp_lower i) (by positivity)
      (by dsimp [d]; positivity)

private theorem round_laurent_measure {K : ℕ} (hk : 0 < K) :
    let B := 5*(10:ℝ)^29*400000
    let μ := Real.log B / Real.log 120
    1 / ((10:ℝ)^69*(K:ℝ)^17) ≤
      min (1/2) (1/1000) / (39*B*(max 1 (8*(6:ℝ)))^μ) * (K:ℝ)^(-μ) := by
  let B := 5*(10:ℝ)^29*400000
  let μ := Real.log B / Real.log 120
  change _ ≤ min (1/2:ℝ) (1/1000) / (39*B*(max 1 (8*(6:ℝ)))^μ) * (K:ℝ)^(-μ)
  have hμ : μ ≤ 17 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 120))).mpr
    have hb : B ≤ (120:ℝ)^17 := by norm_num [B]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by dsimp [B]; positivity) hb
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hpow {x : ℝ} (hx : 1 ≤ x) : x^μ ≤ x^17 := by
    rw [← Real.rpow_natCast x 17]
    exact Real.rpow_le_rpow_of_exponent_le hx hμ
  have hc : 1000 * (39*B*(48:ℝ)^μ) ≤ 10^69 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow (by norm_num)) (by positivity))
      (by norm_num)).trans (by norm_num [B])
  rw [show min (1/2 : ℝ) (1/1000) = 1/1000 by norm_num,
    show max 1 (8*(6:ℝ)) = 48 by norm_num, Real.rpow_neg (Nat.cast_nonneg K),
    div_div, one_div, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul hc (hpow hk') (Real.rpow_nonneg (Nat.cast_nonneg K) _) (by positivity)

private theorem two_log_of_denominators
    (hden : ∀ n, Nat.lcmUpto n ≤ 3^n) (S K : ℕ) (hk : 0 < K) :
    1 / ((10:ℝ)^69 * (K:ℝ)^17) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  apply two_log_power_transfer (F := fun k => 1 / ((10:ℝ)^69 * (k:ℝ)^17)) _ _ S K hk
  · intro k hk'
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk'
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (100:ℝ) ≤ 10^69).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk₁))
  · intro m n k hm hn hmk hnk
    choose A B hA hB using twoLog_approximants
    have hest (i : ℕ) := laurent_estimates i (by exact_mod_cast hden (16*i+1))
    apply (round_laurent_measure (K := k) (by omega)).trans
    apply effective_two_log_of_simultaneous (q := twoLogCoeff) (a := A) (b := B)
      (c := 1/1000) (D := 39) (E := 6) (ρ := 120) (Q := 5*10^29) (T := 400000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ hm hn hmk hnk
    · exact fun i => (hest i).1
    · intro i
      rw [hA i, hB i, abs_mul, abs_mul, Nat.abs_cast]
      exact max_le (hest i).2.1 (hest i).2.2.1
    · intro i
      rw [hA i, hB i]
      obtain ⟨hl, hr⟩ := twoLogMoment_signs i
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)
        (mul_nonneg (by positivity) hr)
    · intro i
      rw [hB i, abs_of_nonneg (mul_nonneg (by positivity) (twoLogMoment_signs i).2)]
      exact (hest i).2.2.2.trans (le_max_right _ _)

private theorem gap_to_million {S K : ℕ} (hk : 0 < K) (hmax : K ≤ 10^6) :
    1/(10:ℝ)^8 ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  have h₂ := log_enclose_rational (u := 1/2) (n := 64)
    (lo := 69314718055994530/10^17) (hi := 69314718055994532/10^17)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h₃ := log_enclose_rational (u := 2/3) (n := 108)
    (lo := 109861228866810968/10^17) (hi := 109861228866810970/10^17)
    (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1-((1/2:ℚ):ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg] at h₂
  rw [show 1-((2/3:ℚ):ℝ) = (3:ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg] at h₃
  norm_num at h₂ h₃
  have herr : |(15577945:ℝ)*Real.log 2 - 9828589*Real.log 3| ≤ 1/2000000 := by
    rw [abs_le]
    constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]
  have h := finite_gap_of_coprime_approximant (P := 15577945) (Q := 9828589)
    (S := (S:ℤ)) (K := (K:ℤ)) (u := Real.log 2) (v := Real.log 3) (G := 1/10^8)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (by omega) (by omega)
    (Real.log_pos (by norm_num))
  norm_num only [Int.cast_ofNat, Int.cast_natCast] at h ⊢
  apply h
  have hb := mul_le_mul (by exact_mod_cast hmax : (K:ℝ) ≤ 10^6) herr (abs_nonneg _)
    (by norm_num)
  linarith [Real.log_two_gt_d9]

/-- The radius-five coefficient estimate and the positive right moment
give exponent 17 directly from the uniform base-three denominator bound. -/
theorem two_log_power_bound_seventeen (S K : ℕ) (hk : 0 < K) :
    1 / ((10:ℝ)^69 * (K:ℝ)^17) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| :=
  two_log_of_denominators lcmUpto_le_three_pow S K hk

/-- The unit prefactor holds from denominator two onward. -/
theorem two_log_power_bound_eighteen_of_two_le (S K : ℕ) (hk : 2 ≤ K) :
    1 / (K:ℝ)^18 ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  rcases eq_or_ne K 2 with rfl | h₂
  · have h := finite_gap_of_coprime_approximant (P := 8) (Q := 5) (S := (S:ℤ)) (K := 2)
      (u := Real.log 2) (v := Real.log 3) (G := 1/2^18)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (by decide) (by decide)
      (Real.log_pos (by norm_num))
    norm_num only [Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat] at h ⊢
    apply h
    have hh : |(8:ℝ)*Real.log 2 - 5*Real.log 3| ≤ 1/10 := by
      rw [abs_le]
      constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9,
        Real.log_three_lt_d9, Real.log_three_gt_d9]
    linarith [Real.log_two_gt_d9]
  by_cases hsmall : K ≤ 10^6
  · apply le_trans _ (gap_to_million (by omega) hsmall)
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (10:ℝ)^8 ≤ 3^18 := by norm_num
      _ ≤ _ := by gcongr; exact_mod_cast (show 3 ≤ K by omega)
  by_cases hmed : K ≤ 10^100
  · have h := log_two_log_three_finite_gap S K (by omega) (by exact_mod_cast hmed)
    push_cast at h
    apply le_trans _ h
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (10:ℝ)^101 ≤ ((10:ℝ)^6)^18 := by norm_num
      _ ≤ _ := by gcongr; exact_mod_cast (show 10^6 ≤ K by omega)
  apply le_trans _ (two_log_power_bound_seventeen S K (by omega))
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ' (K:ℝ) 17]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (by norm_num : (10:ℝ)^69 ≤ 10^100).trans
    (by exact_mod_cast (show 10^100 ≤ K by omega))

/-- The uniform exponent-18 estimate attains equality at `(S,K)=(2,1)`. -/
theorem two_log_power_bound_eighteen (S K : ℕ) (hk : 0 < K) :
    Real.log (4/3) / (K:ℝ)^18 ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  rcases eq_or_ne K 1 with rfl | h₁
  · simpa only [Nat.cast_one, one_pow, div_one] using
      SmoothPartsAndSUnits.two_log_power_bound_optimal S 1 (by decide)
  have hc : Real.log (4/3) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)).trans (by norm_num)
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans
    (two_log_power_bound_eighteen_of_two_le S K (by omega))

open Collatz.Wave3.TwoSidedCycles in
/-- The all-height exponent-18 gap for circuit-chain filters. -/
theorem sharp_linearFormBound :
    LinearFormBound (fun k => Real.log (4/3) / (k:ℝ)^18) := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S:ℝ)*Real.log 2 - K*Real.log 3 from hg)] using
    two_log_power_bound_eighteen S K hk

end Laurent

end Collatz.Theory.ChebyshevAndSharpPade

/-! ## Transitive dependencies -/

#print axioms Collatz.Theory.ChebyshevAndSharpPade.trinomial_mul_factorials
#print axioms Collatz.Theory.ChebyshevAndSharpPade.padeScale_eq_trinomial
#print axioms Collatz.Theory.ChebyshevAndSharpPade.trinomial_factorization
#print axioms Collatz.Theory.ChebyshevAndSharpPade.trinomial_legendre
#print axioms Collatz.Theory.ChebyshevAndSharpPade.padeRowDivisor_mul_lcm
#print axioms Collatz.Theory.ChebyshevAndSharpPade.padeRowDivisor_pos
#print axioms Collatz.Theory.ChebyshevAndSharpPade.factorization_padeRowDivisor
#print axioms Collatz.Theory.ChebyshevAndSharpPade.prime_dvd_padeRowDivisor_iff
#print axioms Collatz.Theory.ChebyshevAndSharpPade.lcmQuotient_dvd_choose
#print axioms Collatz.Theory.ChebyshevAndSharpPade.padeRowDivisor_dvd_Q_term
#print axioms Collatz.Theory.ChebyshevAndSharpPade.padeRowDivisor_dvd_polynomials
#print axioms Collatz.Theory.ChebyshevAndSharpPade.cleared_eval_divisor
#print axioms Collatz.Theory.ChebyshevAndSharpPade.pade_row_separation_divisor
#print axioms Collatz.Theory.ChebyshevAndSharpPade.lcmUpto_le_three_pow
#print axioms Collatz.Theory.ChebyshevAndSharpPade.primorial_le_three_pow
#print axioms Collatz.Theory.ChebyshevAndSharpPade.psi_le_log_three
#print axioms Collatz.Theory.ChebyshevAndSharpPade.theta_le_log_three
#print axioms Collatz.Theory.ChebyshevAndSharpPade.chebyshev_factorial_dvd
#print axioms Collatz.Theory.ChebyshevAndSharpPade.lcmUpto_lower_effective
#print axioms Collatz.Theory.ChebyshevAndSharpPade.eventually_interval_lcm_growth
#print axioms Collatz.Theory.ChebyshevAndSharpPade.moving_shift_of_divisor_growth
#print axioms Collatz.Theory.ChebyshevAndSharpPade.exists_uniform_pade_divisor_growth
#print axioms Collatz.Theory.ChebyshevAndSharpPade.moving_shift_sharp_pow
#print axioms Collatz.Theory.ChebyshevAndSharpPade.pade_divisor_growth_of_lcm_lower
#print axioms Collatz.Theory.ChebyshevAndSharpPade.twoCircuit_of_max_pow
#print axioms Collatz.Theory.ChebyshevAndSharpPade.pade_divisor_growth_effective
#print axioms Collatz.Theory.ChebyshevAndSharpPade.moving_shift_effective_pow
#print axioms Collatz.Theory.ChebyshevAndSharpPade.moving_shift_effective_window
#print axioms Collatz.Theory.ChebyshevAndSharpPade.twoCircuit_effective_sub_delta
#print axioms Collatz.Theory.ChebyshevAndSharpPade.multiCircuit_effective_sub_delta
#print axioms Collatz.Theory.ChebyshevAndSharpPade.twoCircuit_sharp_sub_delta_unconditional
#print axioms Collatz.Theory.ChebyshevAndSharpPade.sharp_circuit_base_lt
#print axioms Collatz.Theory.ChebyshevAndSharpPade.multiCircuit_sharp_sub_delta_unconditional
#print axioms Collatz.Theory.ChebyshevAndSharpPade.weighted_coeff_mul_root_pow
#print axioms Collatz.Theory.ChebyshevAndSharpPade.twoLogPolynomial_weighted
#print axioms Collatz.Theory.ChebyshevAndSharpPade.twoLogMomentRight_sharp_lower
#print axioms Collatz.Theory.ChebyshevAndSharpPade.two_log_power_bound_seventeen
#print axioms Collatz.Theory.ChebyshevAndSharpPade.two_log_power_bound_eighteen_of_two_le
#print axioms Collatz.Theory.ChebyshevAndSharpPade.two_log_power_bound_eighteen
#print axioms Collatz.Theory.ChebyshevAndSharpPade.sharp_linearFormBound
