import Mathlib
import Collatz.Wave3.TwoSidedCycles

/-!
# Effective irrationality measures and linear forms in the logarithms of 2 and 3

The determinant criteria apply to arbitrary real numbers. Positive interval
integrals and explicit least-common-multiple bounds give all-height estimates
for individual logarithms and for integer combinations of log 2 and log 3.
The polynomial two-log bound supplies the Wave 3 linear-form interface and
implies unconditional exclusion for closed paths of up to five circuits.

The final mathematical sections contain an independent Gelfond interpolation
argument and a finite rational-approximation certificate. See
`research/theory/t5-effective-irrationality.md` for constants and provenance.
-/

/-! ## Criteria for effective irrationality -/

namespace Collatz.Theory.EffectiveIrrationality

/-- Consecutive independent rows cannot both have zero determinant with a rational
test vector whose denominator is nonzero. -/
theorem determinant_alternative {a b c d p q : ℤ} (hq : q ≠ 0)
    (hind : a * d - c * b ≠ 0) : a * q - p * b ≠ 0 ∨ c * q - p * d ≠ 0 := by
  by_contra! h
  apply mul_ne_zero hq hind
  linear_combination d * h.1 - b * h.2

/-- The nonzero integer determinant has absolute value at least one. -/
theorem determinant_unit_bound (α : ℝ) {a b p q : ℤ} (hq : 0 ≤ q)
    (hd : a * q - p * b ≠ 0) :
    1 ≤ (q : ℝ) * |(a : ℝ) - b * α| + |(b : ℝ)| * |(q : ℝ) * α - p| := by
  have hu : (1 : ℝ) ≤ |(a : ℝ) * q - p * b| := by exact_mod_cast Int.one_le_abs hd
  have he : (a : ℝ) * q - p * b =
      q * ((a : ℝ) - b * α) + b * ((q : ℝ) * α - p) := by ring
  rw [he] at hu
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ q by exact_mod_cast hq)]
    using hu.trans (abs_add_le _ _)

/-- A geometric error bound, a geometric coefficient bound and consecutive
independence give an explicit power bound for every integer test vector.
The exponent is for the linear form, so division by the denominator adds one
to the exponent for rational approximation. -/
theorem effective_irrationality_of_sequence {α C₁ C₂ ρ Q : ℝ} {a b : ℕ → ℤ}
    (hC₂ : 0 < C₂) (hρ : 1 < ρ) (hQ : 1 < Q)
    (herr : ∀ i, |(a i : ℝ) - b i * α| ≤ C₁ / ρ ^ i)
    (hcoef : ∀ i, |(b i : ℝ)| ≤ C₂ * Q ^ i)
    (hind : ∀ i, a i * b (i + 1) - a (i + 1) * b i ≠ 0)
    (p q : ℤ) (hq : 1 ≤ q) :
    let μ := Real.log Q / Real.log ρ
    1 / (2 * C₂ * Q ^ 2 * (max 1 (2 * C₁)) ^ μ) * (q : ℝ) ^ (-μ) ≤
      |(q : ℝ) * α - p| := by
  let μ := Real.log Q / Real.log ρ
  let D := max 1 (2 * C₁)
  change 1 / (2 * C₂ * Q ^ 2 * D ^ μ) * (q : ℝ) ^ (-μ) ≤ _
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : 2 * C₁ ≤ D := le_max_right _ _
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hDpos : 0 < D := by linarith
  have hρpos : 0 < ρ := by linarith
  have hQpos : 0 < Q := by linarith
  have hμ : 0 ≤ μ := (div_pos (Real.log_pos hQ) (Real.log_pos hρ)).le
  obtain ⟨n, hn, hnext⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hD hqr) hρ
  obtain ⟨i, hi₁, hi₂, hi⟩ : ∃ i, n + 1 ≤ i ∧ i ≤ n + 2 ∧ a i * q - p * b i ≠ 0 := by
    rcases determinant_alternative (p := p) (show q ≠ 0 by omega) (hind (n+1)) with h | h
    · exact ⟨n+1, by omega, by omega, h⟩
    · exact ⟨n+2, by omega, by omega, h⟩
  have hbound : 2 * C₁ * q ≤ ρ ^ i :=
    (mul_le_mul_of_nonneg_right hD' hqpos.le).trans
      (hnext.le.trans (pow_le_pow_right₀ hρ.le hi₁))
  have hsmall : (q : ℝ) * |(a i : ℝ) - b i * α| ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left (herr i) hqpos.le).trans
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hρpos i)]
    linarith
  have hscale : (ρ ^ n) ^ μ = Q ^ n := by
    rw [← Real.rpow_natCast_mul hρpos.le, mul_comm (n : ℝ) μ,
      Real.rpow_mul_natCast hρpos.le, show ρ ^ μ = Q from
        Real.rpow_logb hρpos hρ.ne' hQpos]
  have hQn : Q ^ n ≤ D ^ μ * (q : ℝ) ^ μ := by
    rw [← hscale, ← Real.mul_rpow hDpos.le hqpos.le]
    exact Real.rpow_le_rpow (pow_nonneg hρpos.le _) hn hμ
  have hb : |(b i : ℝ)| ≤ (C₂ * Q ^ 2 * D ^ μ) * (q : ℝ) ^ μ := calc
    _ ≤ C₂ * Q ^ i := hcoef i
    _ ≤ C₂ * Q ^ (n + 2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ.le hi₂) hC₂.le
    _ = (C₂ * Q ^ 2) * Q ^ n := by rw [pow_add]; ring
    _ ≤ (C₂ * Q ^ 2) * (D ^ μ * (q : ℝ) ^ μ) :=
      mul_le_mul_of_nonneg_left hQn (by positivity)
    _ = _ := by ring
  have hunit := determinant_unit_bound α (show 0 ≤ q by omega) hi
  have hprod := mul_le_mul_of_nonneg_right hb (abs_nonneg ((q : ℝ) * α - p))
  rw [Real.rpow_neg hqpos.le, one_div, ← mul_inv]
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  linarith


end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- Subtracting two residuals with opposite signs cannot cancel either one
when the multipliers are at least one. -/
theorem max_abs_le_abs_sub_of_opposite {r s m n : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hop : r * s ≤ 0) : max |r| |s| ≤ |m * r - n * s| := by
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  rcases mul_nonpos_iff.mp hop with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · rw [abs_of_nonneg hr, abs_of_nonpos hs, abs_of_nonneg (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hn₀ hs).trans (mul_nonneg hm₀ hr)))]
    apply max_le <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm) hr,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) hs, mul_nonneg hm₀ hr,
      mul_nonpos_of_nonneg_of_nonpos hn₀ hs]
  · rw [abs_of_nonpos hr, abs_of_nonneg hs, abs_of_nonpos (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hm₀ hr).trans (mul_nonneg hn₀ hs)))]
    apply max_le <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) hr,
      mul_nonneg (sub_nonneg.mpr hn) hs, mul_nonneg hn₀ hs,
      mul_nonpos_of_nonneg_of_nonpos hm₀ hr]

/-- Simultaneous rational approximations with opposite residuals and an
exponential lower bound on the larger residual yield an explicit power bound
for differences of integer multiples. The two target coefficients may range
independently from `1` through `2*K`. -/
theorem effective_two_log_of_simultaneous {x y c D E ρ Q T : ℝ} {q a b : ℕ → ℤ}
    (hc : 0 < c) (hD : 0 < D) (hρ : 1 < ρ) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hcoef : ∀ i, |(q i : ℝ)| ≤ D * Q ^ i)
    (hupper : ∀ i, max |(q i : ℝ) * x - a i| |(q i : ℝ) * y - b i| ≤ E / ρ ^ i)
    (hop : ∀ i, ((q i : ℝ) * x - a i) * ((q i : ℝ) * y - b i) ≤ 0)
    (hlower : ∀ i, c / T ^ i ≤ max |(q i : ℝ) * x - a i| |(q i : ℝ) * y - b i|)
    {m n K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmK : m ≤ 2*K) (hnK : n ≤ 2*K) :
    let B := Q*T
    let μ := Real.log B / Real.log ρ
    min (1/2) c / (D*B*(max 1 (8*E))^μ) * (K : ℝ)^(-μ) ≤ |m*x - n*y| := by
  let B := Q*T
  let μ := Real.log B / Real.log ρ
  let U := max 1 (8*E)
  let v := min (1/2) c
  change v / (D*B*U^μ) * (K:ℝ)^(-μ) ≤ _
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hQ hT
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hmn : (m:ℝ)+n ≤ 4*K := by exact_mod_cast (show m+n ≤ 4*K by omega)
  have hU : 1 ≤ U := le_max_left _ _
  have hE : 8*E ≤ U := le_max_right _ _
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hKpos : (0:ℝ) < K := zero_lt_one.trans_le hK
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hμ : 0 ≤ μ := div_nonneg (Real.log_nonneg hB) (Real.log_nonneg hρ.le)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hU hK) hρ
  let i := j+1
  let r : ℝ := q i*x - a i
  let s : ℝ := q i*y - b i
  let z : ℤ := m * a i - n * b i
  let w : ℝ := m*r - n*s
  let L : ℝ := m*x - n*y
  have he : (z:ℝ) + w = q i * L := by dsimp [z,w,r,s,L]; push_cast; ring
  have hub : max |r| |s| ≤ E / ρ^i := hupper i
  have hnonneg : 0 ≤ E / ρ^i := (abs_nonneg r).trans ((le_max_left _ _).trans hub)
  have hw : |w| ≤ 1/2 := calc
    _ ≤ |(m:ℝ)*r| + |(n:ℝ)*s| := abs_sub _ _
    _ = m*|r| + n*|s| := by simp only [abs_mul, Nat.abs_cast]
    _ ≤ m*(E/ρ^i) + n*(E/ρ^i) := add_le_add
      (mul_le_mul_of_nonneg_left ((le_max_left ..).trans hub) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hub) (Nat.cast_nonneg _))
    _ = ((m:ℝ)+n)*(E/ρ^i) := by ring
    _ ≤ (4*K)*(E/ρ^i) := mul_le_mul_of_nonneg_right hmn hnonneg
    _ ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ (pow_pos hρpos i)]
      have hb := (mul_le_mul_of_nonneg_right hE hKpos.le).trans hj'.le
      change 8*E*K ≤ ρ^i at hb
      linarith
  have hTi : 1 ≤ T^i := one_le_pow₀ hT
  have hTpos : 0 < T^i := zero_lt_one.trans_le hTi
  have hprod : v ≤ T^i * (|(q i : ℝ)| * |L|) := by
    rw [← abs_mul, ← he]
    by_cases hz : z = 0
    · rw [hz, Int.cast_zero, zero_add]
      have hlow := (hlower i).trans (max_abs_le_abs_sub_of_opposite hm' hn' (hop i))
      have hbig : c ≤ |w| * T ^ i := (div_le_iff₀ hTpos).mp hlow
      exact (min_le_right _ _).trans (by simpa only [mul_comm] using hbig)
    · have hunit : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have ht : |(z:ℝ)| ≤ |(z:ℝ)+w| + |w| := by
        simpa only [add_sub_cancel_right] using (abs_sub ((z:ℝ)+w) w)
      have hmarg : 1/2 ≤ |(z:ℝ)+w| := by linarith
      have hv : 0 ≤ v := le_min (by norm_num) hc.le
      exact (le_mul_of_one_le_left hv hTi).trans
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hmarg) hTpos.le)
  have hscale : (ρ ^ j) ^ μ = B ^ j := by
    rw [← Real.rpow_natCast_mul hρpos.le, mul_comm (j : ℝ) μ,
      Real.rpow_mul_natCast hρpos.le, show ρ ^ μ = B from
        Real.rpow_logb hρpos hρ.ne' hBpos]
  have hjB : B ^ j ≤ U ^ μ * (K:ℝ)^μ := by
    rw [← hscale, ← Real.mul_rpow hUpos.le hKpos.le]
    exact Real.rpow_le_rpow (pow_nonneg hρpos.le _) hj hμ
  have hb : T^i * |(q i:ℝ)| ≤ (D*B*U^μ)*(K:ℝ)^μ := calc
    _ ≤ T^i * (D*Q^i) := mul_le_mul_of_nonneg_left (hcoef i) hTpos.le
    _ = (D*B)*B^j := by rw [mul_left_comm, mul_comm (T^i), ← mul_pow]; simp [B,i,pow_succ]; ring
    _ ≤ (D*B)*(U^μ*(K:ℝ)^μ) := mul_le_mul_of_nonneg_left hjB (mul_nonneg hD.le hBpos.le)
    _ = _ := by ring
  have hfin := (mul_le_mul_of_nonneg_right hb (abs_nonneg L))
  rw [mul_assoc] at hfin
  rw [Real.rpow_neg hKpos.le, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  change v ≤ |L| * _
  linarith only [hprod, hfin]

end Collatz.Theory.EffectiveIrrationality

/-! ## Uniform least-common-multiple estimates -/

namespace Collatz.Theory.EffectiveIrrationality
open Finset

/-- Each prime power between `m` and `m+k` produces a carry in the sum `m+k`. -/
theorem lcmUpto_add_dvd {m k : ℕ} (hk : k ≤ m) :
    Nat.lcmUpto (m + k) ∣ Nat.lcmUpto m * (m + k).choose k := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp_all
  have hn : m + k ≠ 0 := by omega
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_pos (by omega)).ne')).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  have sub : Ioc (p.log m) (p.log (m+k)) ⊆
      {i ∈ Ico 1 (p.log (m+k)+1) | p^i ≤ k % p^i + m % p^i} := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
    have large := Nat.lt_pow_of_log_lt hp.one_lt hlo
    rw [mem_filter, mem_Ico, Nat.mod_eq_of_lt large, Nat.mod_eq_of_lt (hk.trans_lt large)]
    exact ⟨⟨by omega, by omega⟩, by simpa [add_comm] using Nat.pow_le_of_le_log hn hhi⟩
  have := card_le_card sub
  rw [Nat.card_Ioc] at this
  simp only [Nat.succ_eq_add_one] at *
  omega

/-- Elementary Chebyshev bound valid for every `n`, including `0`. -/
theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> decide
    rcases Nat.even_or_odd n with ⟨j,hj⟩ | ⟨j,hj⟩
    · have hj' : n = j + j := by omega
      have h := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (lcmUpto_add_dvd (le_refl j))
      rw [hj']
      calc
        _ ≤ _ := h
        _ ≤ 4^j * 4^j := by
          gcongr
          · apply ih j; omega
          · simpa [Nat.centralBinom, two_mul] using Nat.centralBinom_le_four_pow j
        _ = _ := (pow_add ..).symm
    · have hj' : n = (j+1)+j := by omega
      have h := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (lcmUpto_add_dvd (Nat.le_succ j))
      rw [hj']
      calc
        _ ≤ _ := h
        _ ≤ 4^(j+1) * 4^j := by
          gcongr
          · apply ih (j+1); omega
          · simpa [show j+1+j = 2*j+1 by omega] using Nat.choose_middle_le_pow j
        _ = _ := (pow_add ..).symm
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
open Finset

/-! The Egyptian-fraction identity
`1 = 1/2 + 1/3 + 1/7 + 1/43 + 1/1806` supplies a multinomial
whose prime powers clear the part of the least common multiple above `m`. -/

private def hansonBlock (m : ℕ) := (1806*m).choose (903*m) *
  (903*m).choose (602*m) * (301*m).choose (258*m) * (43*m).choose (42*m)

private theorem hansonBlock_pos (m : ℕ) : 0 < hansonBlock m := by
  unfold hansonBlock
  repeat' apply Nat.mul_pos
  all_goals (apply Nat.choose_pos; omega)

private theorem hansonBlock_factorial (m : ℕ) :
    hansonBlock m * (903*m).factorial * (602*m).factorial * (258*m).factorial *
      (42*m).factorial * m.factorial = (1806*m).factorial := by
  have step (t r s : ℕ) (h : t = r+s) :
      t.choose r * r.factorial * s.factorial = t.factorial := by
    simpa [h] using Nat.choose_mul_factorial_mul_factorial (show r ≤ t by omega)
  have h1 := step (1806*m) (903*m) (903*m) (by omega)
  have h2 := step (903*m) (602*m) (301*m) (by omega)
  have h3 := step (301*m) (258*m) (43*m) (by omega)
  have h4 := step (43*m) (42*m) m (by omega)
  rw [← h1, ← h2, ← h3, ← h4]
  unfold hansonBlock
  ring

private theorem hanson_quotient {m q : ℕ} (hq : q ≤ 1806*m) (hq0 : q ≠ 0) :
    903*m/q + 602*m/q + 258*m/q + 42*m/q + m/q + (if m < q then 1 else 0) ≤ 1806*m/q := by
  have cv (u d : ℕ) (hd : d ≠ 0) (he : u*d=1806) :
      u*m/q = (1806*m/q)/d := by
    rw [Nat.div_div_eq_div_mul, mul_comm q d, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [← he, mul_right_comm, Nat.mul_div_cancel _ (Nat.zero_lt_of_ne_zero hd)]
  rw [cv 903 2 (by decide) (by decide), cv 602 3 (by decide) (by decide),
    cv 258 7 (by decide) (by decide), cv 42 43 (by decide) (by decide)]
  have cv1 := cv 1 1806 (by decide) (by decide)
  rw [one_mul] at cv1
  rw [cv1]
  split_ifs with h
  · have hpos := Nat.div_pos hq (Nat.pos_of_ne_zero hq0)
    have hlt : 1806*m/q < 1806 := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hq0)).mpr
      (Nat.mul_lt_mul_of_pos_left h (by decide))
    omega
  · omega

private theorem hanson_lcm_dvd (m : ℕ) :
    Nat.lcmUpto (1806*m) ∣ Nat.lcmUpto m * hansonBlock m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hansonBlock]
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
      (mul_ne_zero (Nat.lcmUpto_ne_zero _) (hansonBlock_pos _).ne')).mp
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_mul (Nat.lcmUpto_ne_zero _)
    (hansonBlock_pos _).ne', Finsupp.add_apply, Nat.factorization_lcmUpto _ hp]
  let s := Ico 1 (p.log (1806*m)+1)
  have hf (u : ℕ) (hu : u ≤ 1806*m) :
      u.factorial.factorization p = ∑ i ∈ s, u / p^i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hu).trans_lt (by omega))
  have h := congrArg (fun k : ℕ ↦ k.factorization p) (hansonBlock_factorial m)
  have hpos := hansonBlock_pos m
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply] at h
  simp (disch := omega) only [hf] at h
  have hs := Finset.sum_le_sum (s := s) (fun i hi ↦ hanson_quotient
    (Nat.pow_le_of_le_log (mul_ne_zero (by decide) hm) (show i ≤ p.log (1806*m) by
      have := (mem_Ico.mp hi).2
      omega)) (pow_ne_zero _ hp.ne_zero))
  simp only [sum_add_distrib, sum_boole] at hs
  have hh : s.filter (fun i ↦ m < p^i) = Ioc (p.log m) (p.log (1806*m)) := by
    ext i
    simp [s, ← Nat.log_lt_iff_lt_pow hp.one_lt hm]
    omega
  rw [hh, Nat.card_Ioc, Nat.cast_id] at hs
  omega

private theorem choose_entropy_bound (r s m w : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hw : (r+s)^(r+s) ≤ 3^w * r^r * s^s) :
    ((r+s)*m).choose (r*m) ≤ 3^(w*m) := by
  have hterm : r^(r*m) * s^(s*m) * ((r+s)*m).choose (r*m) ≤ (r+s)^((r+s)*m) := by
    rw [add_pow]
    have h := Finset.single_le_sum (f := fun j : ℕ ↦
      r^j * s^((r+s)*m-j) * ((r+s)*m).choose j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (show r*m < (r+s)*m+1 by rw [add_mul]; omega))
    simpa only [add_mul, Nat.add_sub_cancel_left, Nat.cast_id] using h
  have hmax := Nat.pow_le_pow_left hw m
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hmax
  apply Nat.le_of_mul_le_mul_left (c := r^(r*m)*s^(s*m)) _ (by positivity)
  refine hterm.trans (hmax.trans_eq ?_)
  ring

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 4096 in
private theorem hansonBlock_le (m : ℕ) : hansonBlock m ≤ 3^(1782*m) := by
  have h1 := choose_entropy_bound 903 903 m 1140 (by decide) (by decide) (by decide)
  have h2 := choose_entropy_bound 602 301 m 524 (by decide) (by decide) (by decide)
  have h3 := choose_entropy_bound 258 43 m 113 (by decide) (by decide) (by decide)
  have h4 := choose_entropy_bound 42 1 m 5 (by decide) (by decide) (by decide)
  exact ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4).trans_eq
    (by simp only [← pow_add]; congr 1; omega))

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

set_option exponentiation.threshold 2000 in
/-- A one-block estimate below the induction cutoff reduces the uniform
prefactor in the base-three bound. -/
theorem lcmUpto_le_const_three_pow (n : ℕ) :
    Nat.lcmUpto n ≤ 4^2000 * 3^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let m := (n+1805)/1806
    have hm' : n ≤ 1806*m := by dsimp [m]; omega
    have step : Nat.lcmUpto n ≤ Nat.lcmUpto m * 3^(1782*m) :=
      (Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hm')).trans
        ((Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (hansonBlock_pos _))
          (hanson_lcm_dvd _)).trans (Nat.mul_le_mul_left _ (hansonBlock_le _)))
    by_cases small : n ≤ 150000
    · have hm : m ≤ 84 := by dsimp [m]; omega
      have he : 1782*m ≤ 1782+n := by dsimp [m]; omega
      have hc : 4^84 * 3^1782 ≤ (4:ℕ)^2000 := calc
        _ ≤ 4^84 * 4^1782 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 4^(84+1782) := (pow_add ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by decide)
      calc
        _ ≤ 4^84 * 3^(1782+n) := step.trans (Nat.mul_le_mul
          ((lcmUpto_le_four_pow m).trans (Nat.pow_le_pow_right (by decide) hm))
          (Nat.pow_le_pow_right (by decide) he))
        _ = (4^84 * 3^1782) * 3^n := by rw [pow_add, mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    · have hm : m < n := by dsimp [m]; omega
      have he : m + 1782*m ≤ n := by dsimp [m]; omega
      calc
        _ ≤ (4^2000 * 3^m) * 3^(1782*m) := step.trans
          (Nat.mul_le_mul_right _ (ih _ hm))
        _ ≤ _ := by rw [mul_assoc, ← pow_add]; gcongr

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

open Filter

/-- The prime number theorem supplies some uniform prefactor for every geometric
base strictly above `exp 1`. Its convergence theorem supplies no numerical cutoff. -/
theorem lcmUpto_geometric_of_exp_one_lt {B : ℝ} (hB : Real.exp 1 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ C * B ^ n := by
  have hlog : 1 < Real.log B :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hB)).mpr hB
  have h₁ : 1 ≤ B := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hB.le
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Nat.tendsto_log_lcmUpto_div_atTop.eventually_lt_const hlog)
  have hC : (1 : ℝ) ≤ Nat.lcmUpto N := by exact_mod_cast Nat.lcmUpto_pos N
  refine ⟨Nat.lcmUpto N, zero_lt_one.trans_le hC, fun n => ?_⟩
  by_cases h : N ≤ n ∧ 0 < n
  · have hn : (0 : ℝ) < n := by exact_mod_cast h.2
    have hlcm := (div_lt_iff₀ hn).mp (hN n h.1)
    have hu : (Nat.lcmUpto n : ℝ) ≤ B ^ n := by
      apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos n)
        (pow_pos (zero_lt_one.trans_le h₁) n)).mp
      rw [Real.log_pow]
      linarith
    exact hu.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans h₁) n) hC)
  · have hn : n ≤ N := by omega
    have hd := Nat.le_of_dvd (Nat.lcmUpto_pos N) (Nat.lcmUpto_dvd_lcmUpto hn)
    exact (show (Nat.lcmUpto n : ℝ) ≤ Nat.lcmUpto N by exact_mod_cast hd).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))

theorem lcmUpto_geometric_68_25 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ C * (68 / 25 : ℝ)^n :=
  lcmUpto_geometric_of_exp_one_lt (Real.exp_one_lt_d9.trans (by norm_num))

set_option maxRecDepth 8192 in
/-- Exact rational-power comparison for the linear-form exponent of the
single-log Padé parameters. -/
theorem log_two_pade_exponent_lt :
    Real.log ((68/25:ℝ)*(3 + 7/5 + 10/7)) /
      Real.log (1/((68/25:ℝ)*(429/2500))) < 363/100 := by
  let Q : ℝ := 68/25*(3 + 7/5 + 10/7)
  let ρ : ℝ := 1/(68/25*(429/2500))
  have hρ : 1 < ρ := by norm_num [ρ]
  have h : Q^100 < ρ^363 := by
    have hr : ((68/25:ℚ)*(3+7/5+10/7))^100 < (1/((68/25:ℚ)*(429/2500)))^363 := by decide +kernel
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_one, Q, ρ] using (Rat.cast_lt (K := ℝ)).mpr hr
  have hQ : 0 < Q := by norm_num [Q]
  have hc := Real.log_lt_log (pow_pos hQ 100) h
  rw [Real.log_pow, Real.log_pow] at hc
  change Real.log Q / Real.log ρ < 363/100
  apply (div_lt_iff₀ (Real.log_pos hρ)).mpr
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hc]

end Collatz.Theory.EffectiveIrrationality

/-! ## Integrals with affine and Laurent denominators -/

namespace Collatz.Theory.EffectiveIrrationality
open Finset Polynomial MeasureTheory
open scoped Interval

/-- Polynomial division under an integral. The constant term produces the logarithm
and each positive-degree coefficient contributes a power moment. -/
theorem polynomial_div_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (P : ℤ[X]) {n : ℕ} (hn : P.natDegree ≤ n) :
    (∫ x in a..b, aeval x P / x) = (P.coeff 0 : ℝ) * Real.log (b / a) +
      ∑ j ∈ range n, (P.coeff (j+1) : ℝ) * ((b^(j+1)-a^(j+1)) / (j+1)) := by
  have h0 : ∀ x ∈ Set.uIcc a b, x ≠ (0 : ℝ) :=
    fun x hx ↦ ne_of_gt <| lt_of_lt_of_le (lt_min ha hb) hx.1
  have hi : IntervalIntegrable (fun x : ℝ ↦ (P.coeff 0 : ℝ) * x⁻¹) volume a b :=
    ((continuous_const.continuousOn).mul (continuousOn_id.inv₀ h0)).intervalIntegrable
  have hj (j : ℕ) : Continuous (fun x : ℝ ↦ (P.coeff (j+1) : ℝ) * x^j) := by fun_prop
  calc
    _ = ∫ x in a..b, ((P.coeff 0 : ℝ) * x⁻¹ +
          ∑ j ∈ range n, (P.coeff (j+1) : ℝ) * x^j) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [aeval_eq_sum_range' (show P.natDegree < n+1 by omega) x, sum_range_succ', add_div]
      simp only [zsmul_eq_mul, pow_zero, mul_one, sum_div]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      field_simp [h0 x hx]
    _ = _ := by
      rw [intervalIntegral.integral_add hi ((continuous_finsetSum (range n) (fun j _ ↦ hj j)).intervalIntegrable ..),
        intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb,
        intervalIntegral.integral_finsetSum (fun j _ ↦ (hj j).intervalIntegrable ..)]
      simp_rw [intervalIntegral.integral_const_mul, integral_pow]

/-- Integer numerator of the rational part of the integral, after multiplication
by the least common multiple through the degree. -/
def integralCorrection (P : ℤ[X]) (n : ℕ) (a b : ℤ) : ℤ :=
  ∑ j ∈ range n, (Nat.lcmUpto n / (j+1) : ℕ) * P.coeff (j+1) *
    (b^(j+1)-a^(j+1))

/-- Clear every power-moment denominator simultaneously. -/
theorem polynomial_div_integral_cleared (P : ℤ[X]) {n : ℕ} (hn : P.natDegree ≤ n)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.lcmUpto n : ℝ) * (∫ x in (a : ℝ)..(b : ℝ), aeval x P / x) =
      ((Nat.lcmUpto n : ℤ) * P.coeff 0 : ℤ) * Real.log ((b : ℝ) / a) +
        (integralCorrection P n a b : ℝ) := by
  rw [polynomial_div_integral (by exact_mod_cast ha) (by exact_mod_cast hb) P hn,
    mul_add, Finset.mul_sum, integralCorrection]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_sub, Int.cast_pow]
  congr 1
  · ring
  · apply sum_congr rfl
    intro j hj
    have hd : j+1 ∣ Nat.lcmUpto n := Finset.dvd_lcm (f := id) (by
      apply mem_Icc.mpr
      exact ⟨by omega, by simpa [Nat.succ_le_iff] using mem_range.mp hj⟩)
    have he : (↑(Nat.lcmUpto n / (j+1)) : ℝ) * (↑j+1) = Nat.lcmUpto n := by
      exact_mod_cast Nat.div_mul_cancel hd
    field_simp
    linear_combination ((P.coeff (j+1) : ℝ) * ((b : ℝ)^(j+1)-(a : ℝ)^(j+1))) * he.symm

/-- The logarithmic residue is the value of the numerator at the pole `-a`.
All remaining terms have denominator dividing `Nat.lcmUpto n`. -/
theorem polynomial_shift_integral_cleared (P : ℤ[X]) {n : ℕ} (hn : P.natDegree ≤ n)
    {a : ℤ} (ha : 0 < a) :
    (Nat.lcmUpto n : ℝ) * (∫ x in (0 : ℝ)..1, aeval x P / (a+x)) =
      ((Nat.lcmUpto n : ℤ) * P.eval (-a) : ℤ) * Real.log (((a : ℝ)+1)/a) +
        (integralCorrection (taylor (-a) P) n a (a+1) : ℝ) := by
  have h := polynomial_div_integral_cleared (taylor (-a) P) (by simpa using hn) ha
    (show 0 < a+1 by omega)
  push_cast at h ⊢
  simp only [taylor_coeff_zero] at h
  rw [← h]
  congr 1
  convert intervalIntegral.integral_comp_add_left
      (fun x : ℝ ↦ aeval x (taylor (-a) P) / x) (a : ℝ) (a := 0) (b := 1) using 1
  · simp [taylor_apply, aeval_comp, add_comm]
  · simp

/-- Effective, exact Beukers-type logarithmic integral at every integer pole
outside the positive unit interval. The cases `a = 1, 2` give the two single logs. -/
theorem shiftedLegendre_integral_cleared (n : ℕ) {a : ℤ} (ha : 0 < a) :
    (Nat.lcmUpto n : ℝ) * (∫ x in (0 : ℝ)..1, aeval x (shiftedLegendre n) / (a+x)) =
      ((Nat.lcmUpto n : ℤ) * (shiftedLegendre n).eval (-a) : ℤ) *
        Real.log (((a : ℝ)+1)/a) +
      (integralCorrection (taylor (-a) (shiftedLegendre n)) n a (a+1) : ℝ) :=
  polynomial_shift_integral_cleared _ (by simp) ha

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
open Polynomial MeasureTheory
open scoped Interval

/-- Integer polynomial representing `b^n P((t-a)/b)` after clearing the
degree. Its coefficient at zero is the logarithmic residue in the affine integral. -/
noncomputable def affineNumerator (P : ℤ[X]) (n : ℕ) (a b : ℤ) : ℤ[X] :=
  taylor (-a) (C (b^(n-P.natDegree)) * P.scaleRoots b)

theorem affineNumerator_aeval (P : ℤ[X]) {n : ℕ} (hn : P.natDegree ≤ n)
    (a b : ℤ) (x : ℝ) :
    aeval ((a : ℝ)+b*x) (affineNumerator P n a b) = (b : ℝ)^n * aeval x P := by
  have h := scaleRoots_aeval_smul (p := P) x b
  simp only [zsmul_eq_mul, Int.cast_pow] at h
  simp only [affineNumerator, taylor_apply, aeval_comp, map_add, aeval_X, map_mul,
    eq_intCast, map_neg, map_intCast, map_pow]
  rw [show (a : ℝ)+b*x+ -a = b*x by ring, h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

/-- Exact integral for an arbitrary positive integer affine denominator, with both
integer coefficients given by polynomial operations and a finite sum. -/
theorem polynomial_affine_integral_cleared (P : ℤ[X]) {n : ℕ} (hn : P.natDegree ≤ n)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.lcmUpto n : ℝ) * (b : ℝ)^(n+1) *
      (∫ x in (0 : ℝ)..1, aeval x P / (a+b*x)) =
      ((Nat.lcmUpto n : ℤ) * (affineNumerator P n a b).coeff 0 : ℤ) *
        Real.log (1+(b : ℝ)/a) + (integralCorrection (affineNumerator P n a b) n a (a+b) : ℝ) := by
  let R := affineNumerator P n a b
  have deg : R.natDegree ≤ n := by
    change (taylor _ _).natDegree ≤ _
    rw [natDegree_taylor]
    exact (natDegree_C_mul_le _ _).trans (by simpa using hn)
  have h := polynomial_div_integral_cleared R deg ha (show 0 < a+b by omega)
  have hc := intervalIntegral.mul_integral_comp_add_mul (f := fun t : ℝ ↦ aeval t R / t)
    (c := (b : ℝ)) (d := (a : ℝ)) (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one] at hc
  change (b : ℝ) * (∫ x in (0 : ℝ)..1, aeval ((a : ℝ)+b*x) (affineNumerator P n a b) /
    (a+b*x)) = _ at hc
  simp_rw [affineNumerator_aeval P hn, mul_div_assoc, intervalIntegral.integral_const_mul] at hc
  rw [show 1+(b : ℝ)/a = ((a+b : ℤ) : ℝ)/a by
    push_cast
    field_simp [show (a : ℝ) ≠ 0 by exact_mod_cast ha.ne'] ]
  rw [← h, Int.cast_add, ← hc, pow_succ]
  ring

/-- Affine-denominator specialization to the shifted Legendre family. -/
theorem shiftedLegendre_affine_integral_cleared (n : ℕ) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.lcmUpto n : ℝ) * (b : ℝ)^(n+1) *
      (∫ x in (0 : ℝ)..1, aeval x (shiftedLegendre n) / (a+b*x)) =
      ((Nat.lcmUpto n : ℤ) * (affineNumerator (shiftedLegendre n) n a b).coeff 0 : ℤ) *
        Real.log (1+(b : ℝ)/a) +
        (integralCorrection (affineNumerator (shiftedLegendre n) n a b) n a (a+b) : ℝ) :=
  polynomial_affine_integral_cleared _ (by simp) ha hb

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
open Polynomial MeasureTheory
open scoped Interval

private noncomputable def poleMoment (a : ℝ) (k : ℕ) (P : ℤ[X]) : ℝ :=
  ∫ x in (0 : ℝ)..1, (a + x)^(-(k : ℤ)-1) * aeval x P

private theorem poleMoment_step {a : ℝ} (ha : 0 < a) (k : ℕ) (P : ℤ[X])
    (h0 : aeval (0 : ℝ) P = 0) (h1 : aeval (1 : ℝ) P = 0) :
    poleMoment a k P.derivative = (k+1 : ℝ) * poleMoment a (k+1) P := by
  let e : ℤ := -(k : ℤ)-1
  have hx {x : ℝ} (h : x ∈ Set.uIcc (0 : ℝ) 1) : a+x ≠ 0 := by
    rw [Set.uIcc_of_le zero_le_one] at h
    linarith [h.1]
  have hder (x : ℝ) (h : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ (a+t)^e) ((e : ℝ) * (a+x)^(e-1)) x := by
    simpa [Function.comp_def] using (hasDerivAt_zpow e (a+x) (Or.inl (hx h))).comp x
      ((hasDerivAt_id x).const_add a)
  have hc : ContinuousOn (fun x : ℝ ↦ (e : ℝ) * (a+x)^(e-1)) (Set.uIcc 0 1) :=
    continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.zpow₀ _
      (fun _ h ↦ Or.inl (hx h)))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hder
      (fun x _ ↦ P.hasDerivAt_aeval x) hc.intervalIntegrable
      ((P.derivative.continuous_aeval).intervalIntegrable ..)
  simp only [h1,h0,mul_zero,sub_zero,zero_sub] at h
  unfold poleMoment
  rw [h]
  rw [show -(↑(k+1) : ℤ)-1 = e-1 by simp [e]; ring]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  push_cast [e]
  ring

/-- Rodrigues' formula integrated by parts `n` times. Both endpoints vanish
at every earlier differentiation order. -/
theorem shiftedLegendre_integral_eq_remainder (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x in (0 : ℝ)..1, aeval x (shiftedLegendre n) / (a+x)) =
      ∫ x in (0 : ℝ)..1, x^n * (1-x)^n / (a+x)^(n+1) := by
  let F : ℤ[X] := X^n * (1-X)^n
  have van {j : ℕ} (hj : j < n) :
      aeval (0 : ℝ) (derivative^[j] F) = 0 ∧ aeval (1 : ℝ) (derivative^[j] F) = 0 := by
    obtain ⟨Q,hQ⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j
      (show (X : ℤ[X])^n ∣ F from dvd_mul_right ..)
    obtain ⟨R,hR⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j
      (show (1-X : ℤ[X])^n ∣ F from dvd_mul_left ..)
    exact ⟨by simp [hQ, zero_pow (by omega : n-j ≠ 0)],
      by simp [hR, zero_pow (by omega : n-j ≠ 0)]⟩
  have induct (k : ℕ) (hk : k ≤ n) :
      poleMoment a 0 (derivative^[n] F) =
        (k.factorial : ℝ) * poleMoment a k (derivative^[n-k] F) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (by omega), show n-k = (n-(k+1))+1 by omega,
        Function.iterate_succ_apply', poleMoment_step ha k _
          (van (j := n-(k+1)) (by omega)).1 (van (j := n-(k+1)) (by omega)).2]
      rw [Nat.factorial_succ]
      push_cast
      ring
  have h := induct n le_rfl
  rw [show derivative^[n] F = (n.factorial : ℤ[X]) * shiftedLegendre n from
      (factorial_mul_shiftedLegendre_eq n).symm] at h
  simp only [Nat.sub_self, Function.iterate_zero_apply, poleMoment, F, map_mul, map_pow,
    aeval_X, map_sub, map_one, map_natCast] at h
  simp_rw [show ∀ (x y : ℝ), x * ((n.factorial : ℝ) * y) = (n.factorial : ℝ) * (x * y) from fun x y ↦ mul_left_comm x _ y, intervalIntegral.integral_const_mul] at h
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have he : -(n : ℤ)-1 = -(↑(n+1) : ℤ) := by omega
  simpa only [Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one, he, zpow_neg, zpow_natCast, zpow_one, pow_one,
    div_eq_mul_inv, mul_comm (a := (a + _)⁻¹), mul_comm (a := ((a + _) ^ (n+1))⁻¹)] using
    (mul_left_cancel₀ hfac h)

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
open Finset Polynomial MeasureTheory
open scoped Interval

/-- At an integer endpoint, the divisibility of a negative Laurent coefficient
clears its reciprocal power. -/
private theorem scaled_power_integral_value (a c : ℤ) (m j : ℕ) (ha : 0 < a)
    (hc : a^(m-j) ∣ c) :
    ∃ u : ℤ, (c : ℝ) * (a : ℝ)^((j : ℤ)-m) = u := by
  by_cases h : m ≤ j
  · refine ⟨c * a^(j-m), ?_⟩
    rw [← Int.ofNat_sub h, zpow_natCast]
    norm_cast
  · obtain ⟨u,hu⟩ := hc
    refine ⟨u, ?_⟩
    have he : (j : ℤ)-m = -(↑(m-j) : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, hu]
    push_cast
    have hne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp

private theorem cleared_power_integral {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (D c : ℤ) (v : ℤ) (hd : v ≠ 0 → v ∣ D)
    (hc₁ : ∃ u : ℤ, (c : ℝ) * (a : ℝ)^v = u)
    (hc₂ : ∃ u : ℤ, (c : ℝ) * (b : ℝ)^v = u) :
    ∃ z : ℤ, (D : ℝ) * (∫ t in (a : ℝ)..b, (c : ℝ)*t^(v-1)) =
      (if v = 0 then (D : ℝ)*c*Real.log ((b : ℝ)/a) else 0) + z := by
  have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  rw [intervalIntegral.integral_const_mul]
  by_cases h : v = 0
  · refine ⟨0, ?_⟩
    simp [h, integral_inv_of_pos h₁ h₂, mul_assoc]
  obtain ⟨u,hu⟩ := hc₁
  obtain ⟨w,hw⟩ := hc₂
  obtain ⟨d,hd'⟩ := hd h
  refine ⟨d*(w-u), ?_⟩
  rw [integral_zpow (Or.inr ⟨by omega, Set.notMem_uIcc_of_lt h₁ h₂⟩), ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
    sub_add_cancel, zero_add, hd']
  push_cast
  have hv : (v : ℝ) ≠ 0 := by exact_mod_cast h
  rw [sub_add_cancel]
  field_simp
  linear_combination (d : ℝ)*hw - (d : ℝ)*hu

/-- Integrate an integer Laurent polynomial against `dx/x` between positive
integer endpoints. The logarithm coefficient is common to every interval.
The two endpoint divisibilities clear the negative powers. -/
theorem laurent_integral_cleared (P : ℤ[X]) {m n : ℕ} (hm : m ≤ n)
    (hdeg : P.natDegree ≤ m+n) {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (ca : ∀ j, a^(m-j) ∣ P.coeff j) (cb : ∀ j, b^(m-j) ∣ P.coeff j) :
    ∃ z : ℤ, (Nat.lcmUpto n : ℝ) *
      (∫ x in (a : ℝ)..b, aeval x P / x^(m+1)) =
      (Nat.lcmUpto n : ℝ) * (P.coeff m : ℝ) * Real.log ((b : ℝ)/a) + z := by
  let D : ℤ := Nat.lcmUpto n
  let I := range (m+n+1)
  let F (j : ℕ) (x : ℝ) := (P.coeff j : ℝ) * x^((j : ℤ)-m-1)
  have hax : (0 : ℝ) < a := by exact_mod_cast ha
  have hbx : (0 : ℝ) < b := by exact_mod_cast hb
  have hpos {x : ℝ} (hx : x ∈ [[(a : ℝ),b]]) : x ≠ 0 :=
    (lt_of_lt_of_le (lt_min hax hbx) hx.1).ne'
  have hsum : (∫ x in (a : ℝ)..b, aeval x P / x^(m+1)) =
      ∑ j ∈ I, ∫ x in (a : ℝ)..b, F j x := by
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [aeval_eq_sum_range' (show P.natDegree < m+n+1 by omega) x, sum_div]
      apply sum_congr rfl
      intro j _
      dsimp [F]
      rw [zpow_sub₀ (hpos hx), zpow_sub₀ (hpos hx)]
      simp only [zpow_one, zpow_natCast, zsmul_eq_mul, pow_succ]
      ring
    · intro j _
      exact (continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun x hx ↦
        Or.inl (hpos hx)))).intervalIntegrable
  rw [hsum, Finset.mul_sum]
  have pieces (j : ℕ) (hj : j ∈ I) :
      ∃ z : ℤ, (Nat.lcmUpto n : ℝ) * (∫ x in (a : ℝ)..b, F j x) =
      (if j = m then (Nat.lcmUpto n : ℝ) * (P.coeff j : ℝ) * Real.log ((b : ℝ)/a)
        else 0) + z := by
    have hbound : j < m+n+1 := mem_range.mp hj
    have hd (hv : (j : ℤ)-m ≠ 0) : ((j : ℤ)-m) ∣ D := by
      have hn : ((j : ℤ)-m).natAbs ∣ Nat.lcmUpto n := Finset.dvd_lcm (f := id) (by
        apply mem_Icc.mpr
        constructor
        · exact Int.natAbs_pos.mpr hv
        · have hle : |(j : ℤ)-m| ≤ n := abs_le.mpr ⟨by omega, by omega⟩
          rw [← Int.natCast_natAbs] at hle
          exact_mod_cast hle)
      apply Int.natAbs_dvd_natAbs.mp
      exact hn
    simpa [F, D, sub_eq_zero] using cleared_power_integral ha hb D (P.coeff j) ((j : ℤ)-m) hd
      (scaled_power_integral_value a _ m j ha (ca j)) (scaled_power_integral_value b _ m j hb (cb j))
  classical
  choose! z hz using pieces
  refine ⟨∑ j ∈ I, z j, ?_⟩
  rw [sum_congr rfl hz, sum_add_distrib]
  simp [I]
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
open Polynomial

/-- An integral change-of-variable witness propagates through powers and
arbitrary integer-polynomial factors. -/
theorem laurent_power_endpoint_dvd (P R T : ℤ[X]) {a : ℤ} (ha : a ≠ 0) {d : ℕ}
    (h : P.comp (C a * X) = C (a^d) * R) (k j : ℕ) :
    a^(d*k-j) ∣ (P^k*T).coeff j := by
  by_cases hj : j ≤ d*k
  · let U := R^k * T.comp (C a * X)
    have hpow : (P^k*T).comp (C a * X) = C (a^(d*k)) * U := by
      rw [mul_comp, pow_comp, h, mul_pow, ← C_pow, ← pow_mul, mul_assoc]
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff j) hpow
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at hc
    refine ⟨U.coeff j, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero j ha)
    rw [hc, show a^(d*k) = a^(d*k-j) * a^j by rw [← pow_add, Nat.sub_add_cancel hj] ]
    ring
  · simp [Nat.sub_eq_zero_of_le (by omega : d*k ≤ j)]

end Collatz.Theory.EffectiveIrrationality

/-! ## Individual logarithms -/

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- Base of the rational-power Padé integrand for `log ((a+1)/a)`. -/
def padeKernel (a t : ℝ) : ℝ := (2*a+1) - t - a*(a+1)/t

private def momentFn (a : ℕ) (n j k : ℕ) (t : ℝ) : ℝ :=
  padeKernel a t ^ n * (-t)^j * (-((a:ℝ)*(a+1)/t))^k / t

private def moment (a : ℕ) (n j k : ℕ) : ℝ :=
  ∫ t in (a:ℝ)..(a+1), momentFn a n j k t

/-- The logarithmic coefficient of a Laurent moment, computed using integer arithmetic. -/
def padeLogCoeff (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, j, k => if j = k then (a*(a+1))^k else 0
  | n+1, j, k => (2*a+1)*padeLogCoeff a n j k + padeLogCoeff a n (j+1) k +
    padeLogCoeff a n j (k+1)

private theorem moment_cont {a : ℕ} (ha : 0 < a) (n j k : ℕ) :
    ContinuousOn (momentFn a n j k) (Icc (a:ℝ) (a+1)) := by
  have hpos (x : ℝ) (hx : x ∈ Icc (a:ℝ) (a+1)) : x ≠ 0 :=
    (lt_of_lt_of_le (by exact_mod_cast ha) hx.1).ne'
  unfold momentFn padeKernel
  fun_prop (disch := assumption)

private theorem moment_int {a : ℕ} (ha : 0 < a) (n j k : ℕ) :
    IntervalIntegrable (momentFn a n j k) volume (a:ℝ) (a+1) := by
  apply ContinuousOn.intervalIntegrable
  simpa [uIcc_of_le (show (a:ℝ) ≤ a+1 by linarith)] using moment_cont ha n j k

private theorem moment_succ {a : ℕ} (ha : 0 < a) (n j k : ℕ) :
    moment a (n+1) j k = (2*a+1:ℝ)* moment a n j k +
      moment a n (j+1) k + moment a n j (k+1) := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((moment_int ha n j k).const_mul _) (moment_int ha n (j+1) k)]
  rw [← intervalIntegral.integral_add (((moment_int ha n j k).const_mul _).add
    (moment_int ha n (j+1) k)) (moment_int ha n j (k+1))]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [momentFn, pow_succ]
  unfold padeKernel
  ring

private theorem moment_base {a : ℕ} (ha : 0 < a) (j k : ℕ) (D : ℤ)
    (hD : ∀ v : ℤ, v ≠ 0 → v.natAbs ≤ j+k → v ∣ D) :
    ∃ b : ℤ, D * moment a 0 j k =
      (D : ℝ) * padeLogCoeff a 0 j k * Real.log (((a:ℝ)+1)/a) + b := by
  have hpos : (0:ℝ) < a := by exact_mod_cast ha
  have hb : (0:ℝ) < a+1 := by linarith
  have hc : (0:ℝ) ∉ [[(a:ℝ), a+1]] := by
    rw [uIcc_of_le (by linarith)]
    exact fun h => (not_le_of_gt hpos) h.1
  let s : ℤ := (-1)^(j+k)
  have heq : moment a 0 j k =
      ((s : ℝ) * ((a:ℝ)*(a+1))^k) *
      ∫ t in (a:ℝ)..(a+1), t ^ ((j:ℤ)-k-1) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : t ≠ 0 := fun h => hc (h ▸ ht)
    dsimp [momentFn, s]
    rw [zpow_sub₀ ht0, zpow_sub₀ ht0]
    simp only [pow_zero, one_mul, zpow_natCast, zpow_one, pow_add]
    push_cast
    rw [show -t = (-1)*t by ring,
      show -((a:ℝ)*(a+1)/t) = (-1)*((a:ℝ)*(a+1)/t) by ring]
    simp only [mul_pow, div_pow]
    ring
  rw [heq]
  by_cases h : j=k
  · subst k
    refine ⟨0, ?_⟩
    simp [s, padeLogCoeff, pow_add, ← mul_pow, integral_inv_of_pos hpos hb, mul_assoc]
  · let v : ℤ := (j:ℤ)-k
    have hv : v ≠ 0 := by dsimp [v]; omega
    have hvb : v.natAbs ≤ j+k := by dsimp [v]; omega
    obtain ⟨w, hw⟩ := hD v hv hvb
    let A : ℤ := (a:ℤ)^k * (a+1)^j - ((a:ℤ)+1)^k * a^j
    refine ⟨w*s*A, ?_⟩
    have ho : (j:ℤ)-k-1 ≠ -1 := by omega
    rw [integral_zpow (Or.inr ⟨ho, hc⟩)]
    simp only [sub_add_cancel, padeLogCoeff, ite_eq_right_iff.mpr (fun hj => (h hj).elim), Nat.cast_zero, mul_zero, zero_mul, zero_add]
    have h1 : ((a:ℝ)*(a+1))^k * ((a:ℝ)+1)^v = (a:ℝ)^k * (a+1)^j := by
      rw [show v = (j:ℤ)-k from rfl, zpow_sub₀ hb.ne', mul_pow]
      simp only [zpow_natCast]
      field_simp
    have h2 : ((a:ℝ)*(a+1))^k * (a:ℝ)^v = ((a:ℝ)+1)^k * a^j := by
      rw [show v = (j:ℤ)-k from rfl, zpow_sub₀ hpos.ne', mul_pow]
      simp only [zpow_natCast]
      field_simp
    have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
    have hden : ((j:ℤ):ℝ) - k - 1 + 1 = (v:ℝ) := by dsimp [v]; push_cast; ring
    dsimp [A]
    push_cast
    rw [show (j:ℝ) - k - 1 + 1 = (v:ℝ) by simpa using hden, hw]
    push_cast
    change (v:ℝ)*w*(s * ((a:ℝ)*(a+1))^k * (((a+1)^v - (a:ℝ)^v)/(v:ℝ))) = _
    field_simp [hv']
    linear_combination ((w:ℝ)*s)*h1 - ((w:ℝ)*s)*h2

private theorem moment_integral_form {a : ℕ} (ha : 0 < a) (n j k : ℕ) (D : ℤ)
    (hD : ∀ v : ℤ, v ≠ 0 → v.natAbs ≤ n+j+k → v ∣ D) :
    ∃ b : ℤ, D * moment a n j k =
      (D : ℝ) * padeLogCoeff a n j k * Real.log (((a:ℝ)+1)/a) + b := by
  induction n generalizing j k with
  | zero => exact moment_base ha j k D (by simpa using hD)
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih j k (fun v hv h => hD v hv (by omega))
    obtain ⟨c,hc⟩ := ih (j+1) k (fun v hv h => hD v hv (by omega))
    obtain ⟨d,hd⟩ := ih j (k+1) (fun v hv h => hD v hv (by omega))
    refine ⟨(2*a+1:ℤ)*b+c+d, ?_⟩
    rw [moment_succ ha, padeLogCoeff]
    push_cast
    linear_combination (2*(a:ℝ)+1)*hb + hc + hd

/-- The positive remainder in the Padé form for `log ((a+1)/a)`. -/
def padeRemainder (a n : ℕ) : ℝ := moment a n 0 0

/-- Clearing the first `n` denominators gives an integer linear form. -/
theorem padeRemainder_integer {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ∃ b : ℤ, (Nat.lcmUpto n:ℝ) * padeRemainder a n =
      (Nat.lcmUpto n:ℝ) * padeLogCoeff a n 0 0 * Real.log (((a:ℝ)+1)/a) - b := by
  obtain ⟨b,hb⟩ := moment_integral_form ha n 0 0 (Nat.lcmUpto n) (by
    intro v hv h
    apply Int.natAbs_dvd_natAbs.mp
    simp only [Int.natAbs_natCast]
    exact Finset.dvd_lcm (f := id) (b := v.natAbs)
      (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hv, by simpa using h⟩))
  exact ⟨-b, by simpa [padeRemainder] using hb⟩

theorem padeLogCoeff_le (a n j k : ℕ) :
    padeLogCoeff a n j k ≤ (a*(a+1))^k * (2*a+2+a*(a+1))^n := by
  induction n generalizing j k with
  | zero => simp [padeLogCoeff]; split <;> simp_all
  | succ n ih =>
    simp only [padeLogCoeff, pow_succ]
    calc
      _ ≤ (2*a+1)*((a*(a+1))^k * (2*a+2+a*(a+1))^n) +
          (a*(a+1))^k * (2*a+2+a*(a+1))^n +
          (a*(a+1))^(k+1) * (2*a+2+a*(a+1))^n := by
        gcongr <;> apply ih
      _ = _ := by ring

theorem padeLogCoeff_mono (a n : ℕ) :
    padeLogCoeff a n 0 0 ≤ padeLogCoeff a (n+1) 0 0 := by
  rw [padeLogCoeff]
  nlinarith only [Nat.zero_le (a*padeLogCoeff a n 0 0),
    Nat.zero_le (padeLogCoeff a n 1 0), Nat.zero_le (padeLogCoeff a n 0 1)]

theorem padeLogCoeff_pos (a n : ℕ) : 0 < padeLogCoeff a n 0 0 := by
  induction n with
  | zero => simp [padeLogCoeff]
  | succ n ih => exact ih.trans_le (padeLogCoeff_mono a n)

private theorem padeKernel_eq {a t : ℝ} (ht : t ≠ 0) :
    padeKernel a t = (t-a)*(a+1-t)/t := by
  unfold padeKernel
  field_simp
  ring

private theorem padeKernel_bounds {a t : ℝ} (ha : 1 ≤ a) (ht : t ∈ Icc a (a+1)) :
    0 ≤ padeKernel a t ∧ padeKernel a t ≤ 429/2500 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht.1
  rw [padeKernel_eq ht0.ne']
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)) ht0.le
  · rw [div_le_iff₀ ht0]
    nlinarith [sq_nonneg (5000*(t-a)-2071)]

private theorem padeRemainder_pos {a : ℕ} (ha : 0 < a) (n : ℕ) :
    0 < padeRemainder a n := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  apply intervalIntegral.integral_pos (by linarith : (a:ℝ) < a+1) (moment_cont ha n 0 0)
  · intro t ht
    simp only [momentFn, pow_zero, mul_one]
    exact div_nonneg (pow_nonneg (padeKernel_bounds h1 ⟨ht.1.le,ht.2⟩).1 _) (ha0.le.trans ht.1.le)
  · refine ⟨a+1/2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [momentFn, pow_zero, mul_one, padeKernel_eq (by linarith : (a:ℝ)+1/2 ≠ 0)]
    apply div_pos (pow_pos (div_pos (mul_pos ?_ ?_) (by linarith)) _) (by linarith)
    all_goals linarith

private theorem padeRemainder_succ_le {a : ℕ} (ha : 0 < a) (n : ℕ) :
    padeRemainder a (n+1) ≤ (429/2500)*padeRemainder a n := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  unfold padeRemainder moment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith) (moment_int ha _ _ _)
    ((moment_int ha _ _ _).const_mul _)
  intro t ht
  simp only [momentFn, pow_zero, mul_one, pow_succ]
  have ht0 : 0 < t := by linarith [ht.1]
  obtain ⟨h0, hb⟩ := padeKernel_bounds h1 ht
  calc
    _ ≤ (padeKernel a t ^ n * (429/2500)) / t := by gcongr
    _ = _ := by ring

theorem padeRemainder_le {a : ℕ} (ha : 0 < a) (n : ℕ) :
    padeRemainder a n ≤ (429/2500:ℝ)^n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    calc
      _ ≤ ∫ _t in (a:ℝ)..a+1, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on (by linarith) (moment_int ha 0 0 0) intervalIntegrable_const
        intro t ht
        simp only [momentFn, pow_zero, mul_one]
        rw [div_le_one (by linarith [ht.1])]
        exact h1.trans ht.1
      _ = _ := by simp
  | succ n ih => exact (padeRemainder_succ_le ha n).trans (by rw [pow_succ']; gcongr)

/-- A positive weight for each Laurent direction sharpens the constant-term bound. -/
theorem padeLogCoeff_le_weighted {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a : ℕ) (h : (a:ℝ)*(a+1) ≤ u*v) (n j k : ℕ) :
    (padeLogCoeff a n j k : ℝ) ≤ u^j * v^k * (2*a+1+u+v)^n := by
  induction n generalizing j k with
  | zero =>
    simp only [padeLogCoeff, pow_zero, mul_one]
    split_ifs with he
    · subst k
      push_cast
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h _
    · simp only [Nat.cast_zero]
      positivity
  | succ n ih =>
    rw [padeLogCoeff]
    push_cast
    calc
      _ ≤ (2*a+1) * (u^j * v^k * (2*a+1+u+v)^n) +
            u^(j+1) * v^k * (2*a+1+u+v)^n +
            u^j * v^(k+1) * (2*a+1+u+v)^n := by
        gcongr <;> apply ih
      _ = _ := by ring

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- Integral on the translated interval in the Alladi–Robinson construction. -/
theorem padeRemainder_eq_integral (a n : ℕ) :
    padeRemainder a n = ∫ t in (a:ℝ)..a+1, padeKernel a t^n/t := by
  simp [padeRemainder, moment, momentFn]

theorem padeRemainder_positive {a : ℕ} (ha : 0 < a) (n : ℕ) : 0 < padeRemainder a n :=
  padeRemainder_pos ha n

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- A uniform kernel bound supplies a geometric upper bound for the remainder. -/
theorem padeRemainder_le_of_kernel {a : ℕ} (ha : 0 < a) {η : ℝ}
    (hη : ∀ t ∈ Icc (a:ℝ) (a+1), padeKernel a t ≤ η) (n : ℕ) :
    padeRemainder a n ≤ η^n := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  calc
    _ ≤ ∫ _t in (a:ℝ)..a+1, η^n := by
      apply intervalIntegral.integral_mono_on (by linarith) (moment_int ha n 0 0) intervalIntegrable_const
      intro t ht
      have ht1 : 1 ≤ t := h1.trans ht.1
      have h0 := (padeKernel_bounds h1 ht).1
      simp only [momentFn, pow_zero, mul_one]
      exact (div_le_self (pow_nonneg h0 _) ht1).trans (pow_le_pow_left₀ h0 (hη t ht) n)
    _ = _ := by simp

/-- An exponential denominator bound and weighted Laurent coefficients give a
power bound for every integer linear form in one logarithm. -/
theorem pade_log_effective {a : ℕ} (ha : 0 < a) {C B u v η : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (huv : (a:ℝ)*(a+1) ≤ u*v)
    (hlcm : ∀ n : ℕ, (Nat.lcmUpto n:ℝ) ≤ C*B^n)
    (herr : ∀ n, padeRemainder a n ≤ η^n)
    (hrho : 1 < 1/(B*η)) (hQ : 1 < B*(2*a+1+u+v))
    (p q : ℤ) (hq : 1 ≤ q) :
    let Q := B*(2*a+1+u+v)
    let μ := Real.log Q / Real.log (1/(B*η))
    1 / (2*C*Q^2*(max 1 (2*C))^μ) * (q:ℝ)^(-μ) ≤
      |(q:ℝ)*Real.log (((a:ℝ)+1)/a)-p| := by
  choose P hP using padeRemainder_integer ha
  let W (n : ℕ) : ℤ := (Nat.lcmUpto n:ℤ) * padeLogCoeff a n 0 0
  apply effective_irrationality_of_sequence (a := P) (b := W) hC hrho hQ _ _ _ p q hq
  · intro n
    have hd : 0 < (Nat.lcmUpto n:ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
    have hpos := padeRemainder_pos ha n
    have he : (P n : ℝ) - (W n:ℝ) * Real.log (((a:ℝ)+1)/a) =
        -((Nat.lcmUpto n:ℝ)*padeRemainder a n) := by
      dsimp [W]
      push_cast
      linarith [hP n]
    rw [he, abs_neg, abs_of_pos (mul_pos hd hpos)]
    calc
      _ ≤ (C*B^n)*η^n := by
        gcongr
        · exact hlcm n
        · exact herr n
      _ = _ := by rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring
  · intro n
    have hh := padeLogCoeff_le_weighted hu hv a huv n 0 0
    simp only [pow_zero, one_mul] at hh
    dsimp [W]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (C*B^n)*(2*a+1+u+v)^n := by gcongr; exact hlcm n
      _ = _ := by rw [mul_pow]; ring
  · intro n he
    have hd (i : ℕ) : (Nat.lcmUpto i:ℝ) ≠ 0 :=
      (show (0:ℝ) < Nat.lcmUpto i by exact_mod_cast Nat.lcmUpto_pos i).ne'
    have hcf : (0:ℝ) < padeLogCoeff a n 0 0 := by exact_mod_cast padeLogCoeff_pos a n
    have hm : (padeLogCoeff a n 0 0:ℝ) ≤ padeLogCoeff a (n+1) 0 0 := by
      exact_mod_cast padeLogCoeff_mono a n
    have hpos := padeRemainder_pos ha n
    have hlt : padeRemainder a (n+1) < padeRemainder a n := by
      linarith [padeRemainder_succ_le ha n]
    have ht : padeRemainder a (n+1) * padeLogCoeff a n 0 0 <
        padeRemainder a n * padeLogCoeff a (n+1) 0 0 :=
      (mul_lt_mul_of_pos_right hlt hcf).trans_le (mul_le_mul_of_nonneg_left hm hpos.le)
    have he' : (P n:ℝ)*(W (n+1):ℝ) - (P (n+1):ℝ)*(W n:ℝ) = 0 := by exact_mod_cast he
    dsimp [W] at he'
    push_cast at he'
    apply (mul_ne_zero (mul_ne_zero (hd n) (hd (n+1))) (sub_ne_zero.mpr ht.ne))
    linear_combination he' - ((Nat.lcmUpto (n+1):ℝ)*padeLogCoeff a (n+1) 0 0)*(hP n)
      + ((Nat.lcmUpto n:ℝ)*padeLogCoeff a n 0 0)*(hP (n+1))

/-- An exponential denominator bound and weighted Laurent coefficients give a
power bound for every integer linear form in one logarithm. -/
theorem pade_log_effective_of_lcm {a : ℕ} (ha : 0 < a) {C B u v : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (huv : (a:ℝ)*(a+1) ≤ u*v)
    (hlcm : ∀ n : ℕ, (Nat.lcmUpto n:ℝ) ≤ C*B^n)
    (hrho : 1 < 1/(B*(429/2500))) (hQ : 1 < B*(2*a+1+u+v))
    (p q : ℤ) (hq : 1 ≤ q) :
    let Q := B*(2*a+1+u+v)
    let μ := Real.log Q / Real.log (1/(B*(429/2500)))
    1 / (2*C*Q^2*(max 1 (2*C))^μ) * (q:ℝ)^(-μ) ≤
      |(q:ℝ)*Real.log (((a:ℝ)+1)/a)-p| :=
  pade_log_effective ha hC hB hu hv huv hlcm (padeRemainder_le ha) hrho hQ p q hq

/-- Uniform, fully explicit power bound for the linear form in `log 2`. -/
theorem effective_log_two (p q : ℤ) (hq : 1 ≤ q) :
    let Q : ℝ := 4*(3+7/5+10/7)
    let μ := Real.log Q / Real.log (625/429)
    1/(2*Q^2*(2:ℝ)^μ)*(q:ℝ)^(-μ) ≤ |(q:ℝ)*Real.log 2-p| := by
  have h := pade_log_effective_of_lcm (a := 1) (C := 1) (B := 4)
    (u := 7/5) (v := 10/7) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => by simpa using (show (Nat.lcmUpto n:ℝ) ≤ (4:ℝ)^n by
      exact_mod_cast lcmUpto_le_four_pow n)) (by norm_num) (by norm_num) p q hq
  norm_num at h ⊢
  exact h

/-- Error bound for the unit interval giving the logarithm of 3/2. -/
theorem padeRemainder_three_halves_le (n : ℕ) :
    padeRemainder 2 n ≤ (1011/10000:ℝ)^n :=
  padeRemainder_le_of_kernel (a:=2) (by decide) (by
      intro t ht
      have ht0 : 0 < t := by norm_num at ht; linarith [ht.1]
      rw [padeKernel_eq ht0.ne', div_le_iff₀ ht0]
      norm_num at *
      nlinarith [sq_nonneg (20000*(t-2)-8989)]) n

/-- Uniform, fully explicit power bound for the linear form in `log (3/2)`. -/
theorem effective_log_three_halves (p q : ℤ) (hq : 1 ≤ q) :
    let Q : ℝ := 4*(5+5/2+12/5)
    let μ := Real.log Q / Real.log (2500/1011)
    1/(2*Q^2*(2:ℝ)^μ)*(q:ℝ)^(-μ) ≤ |(q:ℝ)*Real.log (3/2)-p| := by
  have h := pade_log_effective (a := 2) (η := 1011/10000) (C := 1) (B := 4)
    (u := 5/2) (v := 12/5) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => by simpa using (show (Nat.lcmUpto n:ℝ) ≤ (4:ℝ)^n by
      exact_mod_cast lcmUpto_le_four_pow n)) padeRemainder_three_halves_le (by norm_num) (by norm_num) p q hq
  norm_num at h ⊢
  exact h

/-- Dividing the integer linear form by its positive denominator gives the
rational-approximation convention for the exponent. -/
theorem rational_approximation_of_linear_form {α C μ : ℝ} (p q : ℤ) (hq : 1 ≤ q)
    (h : C*(q:ℝ)^(-μ) ≤ |(q:ℝ)*α-p|) :
    C*(q:ℝ)^(-(1+μ)) ≤ |α - (p:ℝ)/q| := by
  have hpos : (0:ℝ) < q := by exact_mod_cast (show (0:ℤ) < q by omega)
  rw [show α - (p:ℝ)/q = ((q:ℝ)*α-p)/q by field_simp, abs_div, abs_of_pos hpos,
    le_div_iff₀ hpos]
  calc
    _ = C*((q:ℝ)^(-(1+μ))*(q:ℝ)^((1:ℝ))) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hpos]; ring_nf
    _ ≤ _ := h

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- The classical rational-approximation exponent for `log 2` is below 4.63.
The exponent is explicit. The prefactor here uses the prime number theorem. -/
theorem log_two_irrationality_measure_lt_463_100 :
    let μ := Real.log ((68/25:ℝ)*(3+7/5+10/7)) /
      Real.log (1/((68/25:ℝ)*(429/2500)))
    1+μ < 463/100 ∧ ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, 1 ≤ q →
      c*(q:ℝ)^(-(1+μ)) ≤ |Real.log 2 - (p:ℝ)/q| := by
  dsimp only
  refine ⟨by linarith [log_two_pade_exponent_lt], ?_⟩
  obtain ⟨C, hC, hlcm⟩ := lcmUpto_geometric_68_25
  let Q : ℝ := (68/25)*(3+7/5+10/7)
  let ρ : ℝ := 1/((68/25)*(429/2500))
  let μ := Real.log Q/Real.log ρ
  let c := 1/(2*C*Q^2*(max 1 (2*C))^μ)
  have hQ : 0 < Q := by norm_num [Q]
  have hM : 0 < max 1 (2*C) := (by norm_num : (0:ℝ) < 1).trans_le (le_max_left _ _)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro p q hq
  apply rational_approximation_of_linear_form p q hq
  have h := pade_log_effective_of_lcm (a:=1) (C:=C) (B:=68/25)
    (u:=7/5) (v:=10/7) (by decide) hC (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlcm (by norm_num) (by norm_num) p q hq
  dsimp [c,μ,Q,ρ]
  norm_num at h ⊢
  exact h

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- Degree-ten auxiliary kernel for the sharper rational approximation of `log 2`. -/
noncomputable def sharpKernel (x : ℝ) : ℝ :=
  padeKernel 1 x ^ 9 * (6 * padeKernel 1 x - 1)

theorem sharpKernel_abs_le {x : ℝ} (hx : x ∈ Set.Icc (1:ℝ) 2) :
    |sharpKernel x| ≤ 1/260000000 := by
  let E := padeKernel 1 x
  obtain ⟨hE,hmax⟩ : 0 ≤ E ∧ E ≤ 429/2500 :=
    padeKernel_bounds le_rfl (by norm_num at hx ⊢; exact hx)
  rw [sharpKernel, abs_le]
  change -(1/260000000) ≤ E^9*(6*E-1) ∧ E^9*(6*E-1) ≤ 1/260000000
  constructor
  · -- At t = 1 the polynomial 1 - 10t⁹ + 9t¹⁰ has a double zero.
    let t := 20*E/3
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hp : 0 ≤ (t-1)^2 * (1+2*t+3*t^2+4*t^3+5*t^4+6*t^5+7*t^6+8*t^7+9*t^8) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    dsimp only [t] at hp
    linarith only [hp]
  · calc
      _ ≤ E^9*(6*(429/2500)-1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hE _)
      _ ≤ (429/2500:ℝ)^9*(6*(429/2500)-1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE hmax _) (by norm_num)
      _ ≤ _ := by norm_num

set_option maxRecDepth 8192 in
/-- Compare the growth and decay rates by exactly comparing rational powers. -/
theorem sharp_pade_exponent_lt :
    Real.log ((3:ℝ)^20*(3+7/5+10/7)^18*(17+6*(7/5)+6*(10/7))^2) /
      Real.log (1/((3:ℝ)^20*(1/260000000)^2)) < 363/100 := by
  let Q : ℝ := 3^20*(3+7/5+10/7)^18*(17+6*(7/5)+6*(10/7))^2
  let ρ : ℝ := 1/(3^20*(1/260000000)^2)
  have hρ : 1 < ρ := by norm_num [ρ]
  have h : Q^100 < ρ^363 := by
    have hr : ((3:ℚ)^20*(3+7/5+10/7)^18*(17+6*(7/5)+6*(10/7))^2)^100 <
        (1/((3:ℚ)^20*(1/260000000)^2))^363 := by decide +kernel
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_one, Q, ρ] using (Rat.cast_lt (K := ℝ)).mpr hr
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hc := Real.log_lt_log (pow_pos hQ 100) h
  rw [Real.log_pow, Real.log_pow] at hc
  change Real.log Q / Real.log ρ < 363/100
  apply (div_lt_iff₀ (Real.log_pos hρ)).mpr
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hc]

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-! ### A second factor in the integral for `log 2`

Write `E = 3 - x - 2/x`. In the signed Laurent variables `-x` and `-2/x`,
both `E` and `6E-1` have nonnegative integer coefficients. -/

private def twistFn (n m j k : ℕ) (x : ℝ) : ℝ :=
  (6*padeKernel 1 x-1)^m * momentFn 1 n j k x

private def twistMoment (n m j k : ℕ) : ℝ := ∫ x in (1:ℝ)..2, twistFn n m j k x

/-- The common logarithmic coefficient of a mixed Laurent moment. -/
def twistCoeff (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, j, k => padeLogCoeff 1 n j k
  | m+1, j, k => 17*twistCoeff n m j k + 6*twistCoeff n m (j+1) k +
    6*twistCoeff n m j (k+1)

private theorem twist_cont (n m j k : ℕ) : ContinuousOn (twistFn n m j k) (Icc (1:ℝ) 2) := by
  have hc : ContinuousOn (padeKernel 1) (Icc (1:ℝ) 2) := by
    unfold padeKernel
    fun_prop (disch := intro x hx; linarith [hx.1])
  have hm : ContinuousOn (momentFn 1 n j k) (Icc (1:ℝ) 2) := by
    simpa [show (1:ℝ)+1=2 by norm_num] using moment_cont (a:=1) (by decide) n j k
  exact (((continuousOn_const.mul hc).sub continuousOn_const).pow _).mul hm

private theorem twist_int (n m j k : ℕ) : IntervalIntegrable (twistFn n m j k) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  simpa [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] using twist_cont n m j k

private theorem twist_succ (n m j k : ℕ) :
    twistMoment n (m+1) j k = 17*twistMoment n m j k +
      6*twistMoment n m (j+1) k + 6*twistMoment n m j (k+1) := by
  unfold twistMoment
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((twist_int _ _ _ _).const_mul _)
    ((twist_int _ _ _ _).const_mul _)]
  rw [← intervalIntegral.integral_add (((twist_int _ _ _ _).const_mul _).add
    ((twist_int _ _ _ _).const_mul _)) ((twist_int _ _ _ _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [twistFn, momentFn, pow_succ, padeKernel, Nat.cast_one]
  ring

private theorem twist_form (n m j k : ℕ) (D : ℤ)
    (hD : ∀ v : ℤ, v ≠ 0 → v.natAbs ≤ n+m+j+k → v ∣ D) :
    ∃ b : ℤ, D*twistMoment n m j k = (D:ℝ)*twistCoeff n m j k*Real.log 2+b := by
  induction m generalizing j k with
  | zero =>
    obtain ⟨b,h⟩ := moment_integral_form (a:=1) (by decide) n j k D (by simpa using hD)
    exact ⟨b, by simpa [twistMoment, twistFn, moment, twistCoeff, show (1:ℝ)+1=2 by norm_num] using h⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih j k fun v hv h => hD v hv (by omega)
    obtain ⟨c,hc⟩ := ih (j+1) k fun v hv h => hD v hv (by omega)
    obtain ⟨d,hd⟩ := ih j (k+1) fun v hv h => hD v hv (by omega)
    refine ⟨17*b+6*c+6*d, ?_⟩
    rw [twist_succ, twistCoeff]
    push_cast
    linear_combination 17*hb+6*hc+6*hd

theorem twistCoeff_le_weighted (n m j k : ℕ) :
    (twistCoeff n m j k:ℝ) ≤ ((7/5)^j*(10/7)^k*(3+7/5+10/7)^n)*
      (17+6*(7/5)+6*(10/7))^m := by
  induction m generalizing j k with
  | zero =>
    have h := padeLogCoeff_le_weighted (u:=7/5) (v:=10/7) (by norm_num) (by norm_num) 1
      (by norm_num) n j k
    simpa only [twistCoeff, pow_zero, mul_one, Nat.cast_one, show (2:ℝ)+1 = 3 by norm_num] using h
  | succ m ih =>
    rw [twistCoeff]
    push_cast
    calc
      _ ≤ (17:ℝ)*((7/5)^j*(10/7)^k*(3+7/5+10/7)^n)*(17+6*(7/5)+6*(10/7))^m +
          6*((7/5)^(j+1)*(10/7)^k*(3+7/5+10/7)^n)*(17+6*(7/5)+6*(10/7))^m +
          6*((7/5)^j*(10/7)^(k+1)*(3+7/5+10/7)^n)*(17+6*(7/5)+6*(10/7))^m := by
        simp only [mul_assoc]
        gcongr <;> simpa only [mul_assoc] using ih _ _
      _ = _ := by ring

private theorem twistCoeff_mono_E (n m j k : ℕ) :
    twistCoeff n m j k ≤ twistCoeff (n+1) m j k := by
  induction m generalizing j k with
  | zero => simp only [twistCoeff, padeLogCoeff]; omega
  | succ m ih => simp only [twistCoeff]; gcongr <;> apply ih

private theorem twistCoeff_mono_F (n m j k : ℕ) :
    twistCoeff n m j k ≤ twistCoeff n (m+1) j k := by rw [twistCoeff]; omega

/-- Logarithmic coefficient for the even powers of the modified kernel. -/
def sharpCoeff (n : ℕ) : ℕ := twistCoeff (18*n) (2*n) 0 0

theorem sharpCoeff_mono (n : ℕ) : sharpCoeff n ≤ sharpCoeff (n+1) := by
  have he : Monotone fun r => twistCoeff r (2*n) 0 0 :=
    monotone_nat_of_le_succ fun r => twistCoeff_mono_E r (2*n) 0 0
  have hf : Monotone fun s => twistCoeff (18*(n+1)) s 0 0 :=
    monotone_nat_of_le_succ fun s => twistCoeff_mono_F (18*(n+1)) s 0 0
  exact (he (show 18*n ≤ 18*(n+1) by omega)).trans (hf (show 2*n ≤ 2*(n+1) by omega))

theorem sharpCoeff_pos (n : ℕ) : 0 < sharpCoeff n := by
  induction n with
  | zero => decide
  | succ n ih => exact ih.trans_le (sharpCoeff_mono n)

/-- The nonnegative remainder from the even powers of the modified kernel. -/
def sharpRemainder (n : ℕ) : ℝ := ∫ t in (1:ℝ)..2, sharpKernel t^(2*n)/t

private theorem sharpMoment_eq (n : ℕ) : twistMoment (18*n) (2*n) 0 0 = sharpRemainder n := by
  unfold twistMoment sharpRemainder
  apply intervalIntegral.integral_congr
  intro t _
  simp only [twistFn, momentFn, sharpKernel, pow_zero, mul_one, mul_pow, ← pow_mul]
  rw [show 9*(2*n)=18*n by omega]
  simp only [Nat.cast_one, div_eq_mul_inv, mul_comm, mul_assoc]

theorem sharpRemainder_integer (n : ℕ) :
    ∃ p : ℤ, (Nat.lcmUpto (20*n):ℝ)*sharpRemainder n =
      (Nat.lcmUpto (20*n):ℝ)*sharpCoeff n*Real.log 2-p := by
  obtain ⟨p,h⟩ := twist_form (18*n) (2*n) 0 0 (Nat.lcmUpto (20*n)) (by
    intro v hv h
    apply Int.natAbs_dvd_natAbs.mp
    simp only [Int.natAbs_natCast]
    exact Finset.dvd_lcm (f := id) (b := v.natAbs)
      (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hv, by omega⟩))
  rw [sharpMoment_eq] at h
  exact ⟨-p, by simpa [sharpCoeff] using h⟩

private theorem sharpContinuous (n : ℕ) :
    ContinuousOn (fun t : ℝ => sharpKernel t^(2*n)/t) (Icc 1 2) := by
  have hc : ContinuousOn (padeKernel 1) (Icc (1:ℝ) 2) := by
    unfold padeKernel
    fun_prop (disch := intro x hx; linarith [hx.1])
  have hF : ContinuousOn sharpKernel (Icc (1:ℝ) 2) :=
    (hc.pow 9).mul ((continuousOn_const.mul hc).sub continuousOn_const)
  exact (hF.pow _).div continuousOn_id (fun _ hx => by linarith [hx.1])

theorem sharpRemainder_positive (n : ℕ) : 0 < sharpRemainder n := by
  apply intervalIntegral.integral_pos (by norm_num) (sharpContinuous n)
  · intro x hx
    rw [pow_mul]
    exact div_nonneg (pow_nonneg (sq_nonneg _) _) (by linarith [hx.1])
  · refine ⟨5/4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [pow_mul]
    exact div_pos (pow_pos (by norm_num [sharpKernel,padeKernel]) _) (by norm_num)

private theorem sharpRemainder_step (n : ℕ) :
    sharpRemainder (n+1) ≤ ((1/260000000:ℝ)^2)*sharpRemainder n := by
  unfold sharpRemainder
  rw [← intervalIntegral.integral_const_mul]
  have hi (k : ℕ) : IntervalIntegrable (fun t : ℝ => sharpKernel t^(2*k)/t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] using sharpContinuous k
  apply intervalIntegral.integral_mono_on (by norm_num) (hi _) ((hi _).const_mul _)
  intro t ht
  have h : (sharpKernel t)^2 ≤ (1/260000000:ℝ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (sharpKernel_abs_le ht) 2
  rw [show 2*(n+1)=2*n+2 by omega, pow_add]
  calc
    _ ≤ sharpKernel t^(2*n)*(1/260000000:ℝ)^2/t := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)) (by linarith [ht.1])
    _ = _ := by ring

theorem sharpRemainder_bound (n : ℕ) :
    sharpRemainder n ≤ ((1/260000000:ℝ)^2)^n := by
  induction n with
  | zero =>
    simp only [sharpRemainder, Nat.mul_zero, pow_zero, one_div]
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]
    simpa [show (2:ℝ)-1=1 by norm_num] using (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
  | succ n ih => exact (sharpRemainder_step n).trans (by
      rw [pow_succ' _ n]
      exact mul_le_mul_of_nonneg_left ih (by positivity))

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- Weighted growth of the denominator-cleared logarithmic coefficient. -/
def sharpHeight : ℝ := 3^20*(3+7/5+10/7)^18*(17+6*(7/5)+6*(10/7))^2

/-- Geometric decay rate of the denominator-cleared positive remainder. -/
def sharpDecay : ℝ := 1/(3^20*(1/260000000)^2)

def sharpExponent : ℝ := Real.log sharpHeight / Real.log sharpDecay

/-- The all-index constant in the exponential lcm estimate. -/
@[irreducible] def sharpLcmFactor : ℝ := (4:ℝ)^(2000:ℕ)

private theorem sharpLcmFactor_pos : 0 < sharpLcmFactor := by
  unfold sharpLcmFactor
  positivity

/-- Positive numerical prefactor in the rational-approximation bound. -/
def sharpPrefactor : ℝ :=
  let A := sharpLcmFactor
  1/(2*A*sharpHeight^2*(max 1 (2*A))^sharpExponent)

theorem sharpExponent_lt : 1+sharpExponent < 463/100 := by
  have h : sharpExponent < 363/100 := sharp_pade_exponent_lt
  linarith only [h]

theorem sharpPrefactor_pos : 0 < sharpPrefactor := by
  have hQ : 0 < sharpHeight := by norm_num [sharpHeight]
  have hA := sharpLcmFactor_pos
  have hM : 0 < max 1 (2*sharpLcmFactor) :=
    lt_of_lt_of_le (zero_lt_one : (0:ℝ) < 1) (le_max_left (1:ℝ) (2*sharpLcmFactor))
  unfold sharpPrefactor
  positivity

/-- Effective uniform lower bound with a linear-form exponent below `3.63`. -/
theorem effective_log_two_sharp (p q : ℤ) (hq : 1 ≤ q) :
    sharpPrefactor*(q:ℝ)^(-sharpExponent) ≤ |(q:ℝ)*Real.log 2-p| := by
  choose P hP using sharpRemainder_integer
  let D (n : ℕ) : ℕ := Nat.lcmUpto (20*n)
  let W (n : ℕ) : ℤ := (D n:ℤ)*sharpCoeff n
  let A := sharpLcmFactor
  have hA : 0 < A := sharpLcmFactor_pos
  have hD (n : ℕ) : (D n:ℝ) ≤ A*((3:ℝ)^20)^n := by
    change (Nat.lcmUpto (20*n):ℝ) ≤ sharpLcmFactor * ((3:ℝ)^20)^n
    unfold sharpLcmFactor
    rw [← pow_mul]
    exact_mod_cast lcmUpto_le_const_three_pow (20*n)
  have hd (i : ℕ) : (0:ℝ) < D i := by exact_mod_cast Nat.lcmUpto_pos (20*i)
  apply effective_irrationality_of_sequence (a:=P) (b:=W) (C₁:=A) (C₂:=A)
    (ρ:=sharpDecay) (Q:=sharpHeight) hA (by norm_num [sharpDecay])
    (by norm_num [sharpHeight]) _ _ _ p q hq
  · intro n
    have hp := sharpRemainder_positive n
    have he : (P n : ℝ) - (W n : ℝ)*Real.log 2 = -(D n*sharpRemainder n) := by
      dsimp [W, D]
      push_cast
      linarith [hP n]
    rw [he, abs_neg, abs_of_pos (mul_pos (hd n) hp)]
    calc
      _ ≤ (A*((3:ℝ)^20)^n)*((1/260000000:ℝ)^2)^n := by
        gcongr
        · exact hD n
        · exact sharpRemainder_bound n
      _ = _ := by
        rw [show sharpDecay = ((3:ℝ)^20*(1/260000000)^2)⁻¹ from one_div _,
          inv_pow, div_inv_eq_mul, mul_pow, mul_assoc]
  · intro n
    have hc := twistCoeff_le_weighted (18*n) (2*n) 0 0
    simp only [pow_zero, one_mul, pow_mul] at hc
    dsimp [W]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (A*((3:ℝ)^20)^n)*(((3+7/5+10/7:ℝ)^18)^n*((17+6*(7/5)+6*(10/7):ℝ)^2)^n) := by
        apply mul_le_mul (hD n) hc (by positivity) (by positivity)
      _ = _ := by simp only [sharpHeight, mul_pow]; ring
  · intro n he
    have hcf : (0:ℝ) < sharpCoeff n := by exact_mod_cast sharpCoeff_pos n
    have hm : (sharpCoeff n:ℝ) ≤ sharpCoeff (n+1) := by exact_mod_cast sharpCoeff_mono n
    have hpos := sharpRemainder_positive n
    have hlt : sharpRemainder (n+1) < sharpRemainder n := by
      linarith [sharpRemainder_step n]
    have ht : sharpRemainder (n+1)*sharpCoeff n < sharpRemainder n*sharpCoeff (n+1) :=
      (mul_lt_mul_of_pos_right hlt hcf).trans_le (mul_le_mul_of_nonneg_left hm hpos.le)
    have he' : (P n:ℝ)*(W (n+1):ℝ) - (P (n+1):ℝ)*(W n:ℝ) = 0 := by exact_mod_cast he
    dsimp [W, D] at he'
    push_cast at he'
    apply mul_ne_zero (mul_ne_zero (hd n).ne' (hd (n+1)).ne') (sub_ne_zero.mpr ht.ne)
    dsimp [D]
    linear_combination he' - ((Nat.lcmUpto (20*(n+1)):ℝ)*sharpCoeff (n+1))*(hP n)
      + ((Nat.lcmUpto (20*n):ℝ)*sharpCoeff n)*(hP (n+1))

/-- Effective rational-approximation measure below `4.63`, with both `c` and
the exponent given by closed expressions. -/
theorem effective_log_two_rational (p q : ℤ) (hq : 1 ≤ q) :
    sharpPrefactor*(q:ℝ)^(-(1+sharpExponent)) ≤ |Real.log 2-(p:ℝ)/q| :=
  rational_approximation_of_linear_form p q hq (effective_log_two_sharp p q hq)

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- The base-three denominator estimate improves the conventional exponent for
log(3/2) below four, with a completely specified all-height prefactor. -/
theorem log_three_halves_effective_exponent_lt_four :
    let D : ℝ := 4^2000
    let Q : ℝ := 3*(5+5/2+12/5)
    let ρ : ℝ := 1/(3*(1011/10000))
    let μ := Real.log Q / Real.log ρ
    1+μ < 4 ∧ ∀ p q : ℤ, 1 ≤ q →
      1/(2*D*Q^2*(max 1 (2*D))^μ) * (q:ℝ)^(-(1+μ)) ≤ |Real.log (3/2) - (p:ℝ)/q| := by
  let Q : ℝ := 3*(5+5/2+12/5)
  let ρ : ℝ := 1/(3*(1011/10000))
  have hμ : Real.log Q / Real.log ρ < 3 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num [ρ]))]
    have hl := Real.log_lt_log (by norm_num [Q] : 0 < Q) (by norm_num [Q, ρ] : Q < ρ^3)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  refine ⟨by linarith, ?_⟩
  intro p q hq
  apply rational_approximation_of_linear_form p q hq
  have h := pade_log_effective (a:=2) (η:=1011/10000) (C:=(4:ℝ)^2000) (B:=3)
    (u:=5/2) (v:=12/5) (by decide) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun n => by exact_mod_cast lcmUpto_le_const_three_pow n)
    padeRemainder_three_halves_le (by norm_num) (by norm_num) p q hq
  simpa only [Nat.cast_ofNat, show (2+1:ℝ) = 3 by norm_num, show (2*2+1:ℝ)=5 by norm_num] using h

end Collatz.Theory.EffectiveIrrationality

/-! ## Simultaneous moments and the polynomial two-log bound -/

namespace Collatz.Theory.EffectiveIrrationality

open Polynomial
open scoped Polynomial

/-- Numerator of the Laurent kernel on the two adjacent intervals. -/
noncomputable def twoLogNumerator : ℤ[X] :=
  (X - C 6)^6 * (X - C 8)^4 * (X - C 9)^3 * (X - C 7)

/-- Multiplication by the sign-changing linear factor separates the two residuals. -/
noncomputable def twoLogPolynomial (n : ℕ) : ℤ[X] :=
  twoLogNumerator^(2*n) * (X - C 8)

theorem twoLogPolynomial_degree (n : ℕ) : (twoLogPolynomial n).natDegree ≤ 12*n + (16*n+1) := by
  have hn : twoLogNumerator.natDegree ≤ 14 := by
    unfold twoLogNumerator
    compute_degree
  unfold twoLogPolynomial
  refine natDegree_mul_le.trans ?_
  have hp := natDegree_pow_le (p := twoLogNumerator) (n := 2*n)
  rw [natDegree_X_sub_C]
  nlinarith only [hp, mul_le_mul_of_nonneg_left hn (Nat.zero_le (2*n))]

/-- Rescaling the variable at any of the three endpoints clears the negative powers. -/
theorem twoLogNumerator_rescale {a : ℤ} (ha : a = 6 ∨ a = 8 ∨ a = 9) :
    ∃ R : ℤ[X], twoLogNumerator.comp (C a * X) = C (a^6) * R := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨(X-1)^6 * (6*X-8)^4 * (6*X-9)^3 * (6*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring
  · refine ⟨(4*X-3)^6 * (X-1)^4 * (8*X-9)^3 * (8*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring
  · refine ⟨(3*X-2)^6 * (9*X-8)^4 * (X-1)^3 * (9*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring

private theorem coeff_mul_root_bound (P : ℤ[X]) {M a : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (ha : |a| ≤ 9) (j : ℕ) : |(P * (X-C a)).coeff j| ≤ M * 10 := by
  rw [mul_sub, coeff_sub, coeff_mul_C]
  have hj := mul_le_mul (h j) ha (abs_nonneg a) ((abs_nonneg _).trans (h j))
  rw [← abs_mul] at hj
  cases j with
  | zero =>
    rw [coeff_mul_X_zero, zero_sub, abs_neg]
    linarith [((abs_nonneg _).trans (h 0))]
  | succ i =>
    rw [coeff_mul_X]
    linarith [abs_sub (P.coeff i) (P.coeff (i+1) * a), h i]

private theorem coeff_mul_root_pow_bound (P : ℤ[X]) {M a : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (ha : |a| ≤ 9) (k j : ℕ) : |(P * (X-C a)^k).coeff j| ≤ M * 10^k := by
  induction k generalizing j with
  | zero => simpa using h j
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact coeff_mul_root_bound _ ih ha j

private theorem coeff_mul_twoLogNumerator_bound (P : ℤ[X]) {M : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (j : ℕ) : |(P * twoLogNumerator).coeff j| ≤ M * 10^14 := by
  have h₁ := coeff_mul_root_pow_bound P h (a := 6) (by decide) 6
  have h₂ := coeff_mul_root_pow_bound _ h₁ (a := 8) (by decide) 4
  have h₃ := coeff_mul_root_pow_bound _ h₂ (a := 9) (by decide) 3
  have h₄ := coeff_mul_root_bound _ h₃ (a := 7) (by decide) j
  simpa only [twoLogNumerator, mul_assoc, pow_succ, pow_zero, one_mul] using h₄

theorem twoLogPolynomial_coeff_bound (n j : ℕ) :
    |(twoLogPolynomial n).coeff j| ≤ 10 ^ (28*n+1 : ℕ) := by
  have h (k j : ℕ) : |(twoLogNumerator^k).coeff j| ≤ 10^(14*k : ℕ) := by
    induction k generalizing j with
    | zero => simp [coeff_one]; split <;> decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ, pow_add]
      exact coeff_mul_twoLogNumerator_bound _ ih j
  unfold twoLogPolynomial
  rw [pow_succ, show 28*n = 14*(2*n) by omega]
  exact coeff_mul_root_bound _ (h _) (by decide) _

/-- One integer coefficient works at all three endpoints. -/
noncomputable def twoLogCoeff (n : ℕ) : ℤ :=
  (Nat.lcmUpto (16*n+1) : ℤ) * (twoLogPolynomial n).coeff (12*n)

theorem twoLogCoeff_bound (n : ℕ) :
    |(twoLogCoeff n : ℝ)| ≤ 40 * ((4 : ℝ)^16 * 10^28)^n := by
  have hn : (Nat.lcmUpto (16*n+1) : ℝ) ≤ 4^(16*n+1) := by exact_mod_cast lcmUpto_le_four_pow _
  have hc : |((twoLogPolynomial n).coeff (12*n) : ℝ)| ≤ 10^(28*n+1) := by
    exact_mod_cast twoLogPolynomial_coeff_bound n (12*n)
  simp only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  calc
    _ ≤ 4^(16*n+1) * (10 : ℝ)^(28*n+1) := mul_le_mul hn hc (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ, pow_succ, pow_mul, pow_mul]; ring

private theorem twoLog_endpoint {a : ℤ} (ha : a = 6 ∨ a = 8 ∨ a = 9) (n j : ℕ) :
    a^(12*n-j) ∣ (twoLogPolynomial n).coeff j := by
  obtain ⟨R, hR⟩ := twoLogNumerator_rescale ha
  have h := laurent_power_endpoint_dvd twoLogNumerator R (X-C 8) (by rcases ha with rfl|rfl|rfl <;> decide) hR (2*n) j
  simpa only [twoLogPolynomial, show 6*(2*n)=12*n by omega] using h

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- A Laurent kernel common to the two adjacent logarithmic intervals. -/
def twoLogKernel (x : ℝ) : ℝ := (x-6)^6*(x-8)^4*(x-9)^3*(x-7)/x^6

def twoLogMomentIntegrand (n : ℕ) (x : ℝ) : ℝ := twoLogKernel x^(2*n)*(x-8)/x

def twoLogMomentLeft (n : ℕ) : ℝ := ∫ x in (6:ℝ)..8, twoLogMomentIntegrand n x

def twoLogMomentRight (n : ℕ) : ℝ := ∫ x in (8:ℝ)..9, twoLogMomentIntegrand n x

private def gridBound (i : ℕ) : Prop :=
  let z : ℤ := i
  10*4^8*(z+1)^6*(max (2000-z) (z+1-2000))^4*(3000-z)^3*
    (max (1000-z) (z+1-1000)) ≤ 9*1000^8*(6000+z)^6

private instance (i : ℕ) : Decidable (gridBound i) := by unfold gridBound; infer_instance

private theorem gridBound_cert (i : ℕ) (hi : i ≤ 3000) : gridBound i := by
  have cert : (List.range 3001).all (fun j => decide (gridBound j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert i (List.mem_range.mpr (by omega)))

/-- A rational interval certificate bounds the kernel on all of `[6,9]`. -/
theorem twoLogKernel_abs_le {x : ℝ} (h6 : 6 ≤ x) (h9 : x ≤ 9) :
    |twoLogKernel x| ≤ (9/10)/4^8 := by
  let i : ℕ := ⌊1000*(x-6)⌋₊
  have hlo : (i:ℝ) ≤ 1000*(x-6) := Nat.floor_le (by linarith)
  have hhi : 1000*(x-6) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hmax : i ≤ 3000 := by exact_mod_cast (show (i:ℝ) ≤ 3000 by linarith)
  have hb := gridBound_cert i hmax
  dsimp only [gridBound] at hb
  let z : ℝ := i
  have hcert : (10:ℝ)*4^8*(z+1)^6*(max (2000-z) (z+1-2000))^4*(3000-z)^3*
      (max (1000-z) (z+1-1000)) ≤ 9*1000^8*(6000+z)^6 := by
    dsimp only [z]
    exact_mod_cast hb
  change z ≤ _ at hlo
  change _ < z+1 at hhi
  have h8' : 1000*|x-8| ≤ max (2000-z) (z+1-2000) := by
    rw [show (1000:ℝ)*|x-8| = |1000*(x-8)| by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000)] ]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (2000-z) (z+1-2000), le_max_right (2000-z) (z+1-2000)]
  have h7' : 1000*|x-7| ≤ max (1000-z) (z+1-1000) := by
    rw [show (1000:ℝ)*|x-7| = |1000*(x-7)| by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000)] ]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (1000-z) (z+1-1000), le_max_right (1000-z) (z+1-1000)]
  have h6' : 1000*|x-6| ≤ z+1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h9' : 1000*|x-9| ≤ 3000-z := by rw [abs_of_nonpos (by linarith)]; linarith
  have hx' : 6000+z ≤ 1000*x := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : 0 ≤ 3000-z := by linarith
  have H : 10*4^8*(1000*|x-6|)^6*(1000*|x-8|)^4*(1000*|x-9|)^3*(1000*|x-7|) ≤
      9*1000^8*(1000*x)^6 := by
    refine le_trans ?_ (hcert.trans ?_)
    · gcongr
    · gcongr
  simp only [twoLogKernel, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ x by linarith)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [H]

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

open Polynomial MeasureTheory
open scoped Interval

private theorem twoLog_integrand_eq (n : ℕ) (x : ℝ) :
    aeval x (twoLogPolynomial n) / x^(12*n+1) = twoLogMomentIntegrand n x := by
  simp only [twoLogPolynomial, twoLogNumerator, map_pow, map_mul, map_sub, aeval_X, aeval_C,
    twoLogMomentIntegrand, twoLogKernel]
  simp only [map_ofNat]
  rw [div_pow, ← pow_mul, show 6*(2*n) = 12*n by omega, pow_succ x (12*n)]
  rw [div_mul_eq_mul_div, div_div]

private theorem twoLog_interval_integer (n : ℕ) {a b : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (ha' : a = 6 ∨ a = 8 ∨ a = 9) (hb' : b = 6 ∨ b = 8 ∨ b = 9) :
    ∃ A : ℤ, (twoLogCoeff n : ℝ) * Real.log ((b : ℝ)/a) - A =
      (Nat.lcmUpto (16*n+1) : ℝ) * ∫ x in (a : ℝ)..b, twoLogMomentIntegrand n x := by
  obtain ⟨z, hz⟩ := laurent_integral_cleared (twoLogPolynomial n)
    (by omega : 12*n ≤ 16*n+1) (twoLogPolynomial_degree n) ha (ha.trans_le hab)
    (twoLog_endpoint ha' n) (twoLog_endpoint hb' n)
  have hi : (∫ x in (a : ℝ)..b, aeval x (twoLogPolynomial n) / x^(12*n+1)) =
      ∫ x in (a : ℝ)..b, twoLogMomentIntegrand n x := by
    apply intervalIntegral.integral_congr
    exact fun x _ => twoLog_integrand_eq n x
  rw [hi] at hz
  refine ⟨-z, ?_⟩
  simpa only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add] using hz.symm

/-- The adjacent intervals give simultaneous rational approximants with exactly
the same logarithmic coefficient at each index. -/
theorem twoLog_approximants (n : ℕ) : ∃ A B : ℤ,
    (twoLogCoeff n : ℝ) * Real.log (8/6) - A =
      (Nat.lcmUpto (16*n+1) : ℝ) * twoLogMomentLeft n ∧
    (twoLogCoeff n : ℝ) * Real.log (9/8) - B =
      (Nat.lcmUpto (16*n+1) : ℝ) * twoLogMomentRight n := by
  obtain ⟨A, hA⟩ := twoLog_interval_integer n (a:=6) (b:=8) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨B, hB⟩ := twoLog_interval_integer n (a:=8) (b:=9) (by decide) (by decide) (by decide) (by decide)
  exact ⟨A, B, by simpa only [twoLogMomentLeft, Int.cast_ofNat] using hA,
    by simpa only [twoLogMomentRight, Int.cast_ofNat] using hB⟩

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

private theorem twoLogMomentIntegrable (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (twoLogMomentIntegrand n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hn (x : ℝ) (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hp : Continuous (fun x : ℝ => (x-6)^6*(x-8)^4*(x-9)^3*(x-7)) := by fun_prop
  have hc : ContinuousOn twoLogKernel (Icc a b) :=
    hp.continuousOn.div (continuousOn_id.pow 6) (fun x hx => pow_ne_zero _ (hn x hx))
  exact ((hc.pow _).mul (continuousOn_id.sub continuousOn_const)).div continuousOn_id hn

private theorem twoLogMomentIntegrand_right_nonneg (n : ℕ) {x : ℝ} (hx : 8 ≤ x) :
    0 ≤ twoLogMomentIntegrand n x := by
  unfold twoLogMomentIntegrand
  rw [pow_mul]
  exact div_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (by linarith)) (by linarith)

theorem twoLogMoment_signs (n : ℕ) :
    twoLogMomentLeft n ≤ 0 ∧ 0 ≤ twoLogMomentRight n := by
  constructor
  · unfold twoLogMomentLeft
    have h := intervalIntegral.integral_nonneg (f := fun x => -twoLogMomentIntegrand n x)
      (by norm_num : (6:ℝ) ≤ 8) (μ:=volume) (by
        intro x hx
        apply neg_nonneg.mpr
        unfold twoLogMomentIntegrand
        rw [pow_mul]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg (sq_nonneg _) _) (sub_nonpos.mpr hx.2)) (by linarith [hx.1]))
    simpa using h
  · exact intervalIntegral.integral_nonneg (by norm_num) fun _ hx =>
      twoLogMomentIntegrand_right_nonneg n hx.1

private theorem twoLogMomentIntegrand_abs_le (n : ℕ) {x : ℝ} (h6 : 6 ≤ x) (h9 : x ≤ 9) :
    |twoLogMomentIntegrand n x| ≤ ((9/10)/4^8:ℝ)^(2*n) := by
  have hpos : 0 < x := by linarith
  have hgap : |x-8| ≤ x := by rw [abs_le]; constructor <;> linarith
  simp only [twoLogMomentIntegrand, abs_div, abs_mul, abs_pow, abs_of_pos hpos]
  rw [div_le_iff₀ hpos]
  gcongr
  exact twoLogKernel_abs_le h6 h9

theorem twoLogMoment_abs_le (n : ℕ) :
    |twoLogMomentLeft n| ≤ 2*(((9/10)/4^8:ℝ)^(2*n)) ∧
    |twoLogMomentRight n| ≤ ((9/10)/4^8:ℝ)^(2*n) := by
  constructor
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (6:ℝ)) (b := 8) (f := twoLogMomentIntegrand n) (by
        intro x hx
        rw [uIoc_of_le (by norm_num)] at hx
        exact twoLogMomentIntegrand_abs_le n hx.1.le (by linarith [hx.2]))
    rw [show |(8:ℝ)-6| = 2 by norm_num] at h
    simpa [twoLogMomentLeft, Real.norm_eq_abs, mul_comm] using h
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (8:ℝ)) (b := 9) (f := twoLogMomentIntegrand n) (by
        intro x hx
        rw [uIoc_of_le (by norm_num)] at hx
        exact twoLogMomentIntegrand_abs_le n (by linarith [hx.1]) hx.2)
    rw [show |(9:ℝ)-8| = 1 by norm_num, mul_one] at h
    exact h

private theorem twoLogKernel_abs_lower_right {x : ℝ} (hx : x ∈ Icc (33/4:ℝ) (17/2)) :
    (1/20000000:ℝ) ≤ |twoLogKernel x| := by
  have h₁ : 2 ≤ |x-6| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₂ : 1/4 ≤ |x-8| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₃ : 1/2 ≤ |x-9| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
  have h₄ : 1 ≤ |x-7| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₅ : |x| ≤ 9 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  simp only [twoLogKernel, abs_div, abs_mul, abs_pow]
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr (by linarith [hx.1])) _)]
  calc
    _ ≤ (1/20000000:ℝ)*9^6 := by gcongr
    _ ≤ 2^6*(1/4:ℝ)^4*(1/2)^3*1 := by norm_num
    _ ≤ _ := by gcongr

/-- Positive geometric lower bound from the quarter interval `[33/4,17/2]`. -/
theorem twoLogMomentRight_lower (n : ℕ) :
    (1/144:ℝ)*(1/20000000:ℝ)^(2*n) ≤ twoLogMomentRight n := by
  let g : ℝ := (1/20000000:ℝ)^(2*n)
  calc
    _ = ∫ _x in (33/4:ℝ)..17/2, g/36 := by simp [g]; ring
    _ ≤ ∫ x in (33/4:ℝ)..17/2, twoLogMomentIntegrand n x := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (twoLogMomentIntegrable n (by norm_num) (by norm_num))
      intro x hx
      have h := pow_le_pow_left₀ (by norm_num) (twoLogKernel_abs_lower_right hx) (2*n)
      rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)] at h
      have hx' : (1/36:ℝ) ≤ (x-8)/x := by
        rw [le_div_iff₀ (by linarith [hx.1])]
        linarith [hx.1]
      calc
        _ = g*(1/36) := by ring
        _ ≤ twoLogKernel x^(2*n)*((x-8)/x) := mul_le_mul h hx' (by norm_num) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        _ = _ := by unfold twoLogMomentIntegrand; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using
          twoLogMomentIntegrand_right_nonneg n hx.1.le
      · exact twoLogMomentIntegrable n (by norm_num) (by norm_num)

/-- The common denominator costs one additional factor of four. -/
theorem twoLogMoment_scaled_upper (n : ℕ) :
    (Nat.lcmUpto (16*n+1):ℝ)*|twoLogMomentLeft n| ≤ 8*(81/100:ℝ)^n ∧
    (Nat.lcmUpto (16*n+1):ℝ)*|twoLogMomentRight n| ≤ 4*(81/100:ℝ)^n := by
  have hd : (Nat.lcmUpto (16*n+1):ℝ) ≤ (4:ℝ)^(16*n+1) := by
    exact_mod_cast lcmUpto_le_four_pow (16*n+1)
  have hid : (4:ℝ)^(16*n+1)*(((9/10)/4^8:ℝ)^(2*n)) = 4*(81/100:ℝ)^n := by
    rw [pow_succ', pow_mul, pow_mul]
    rw [mul_assoc, ← mul_pow]
    norm_num
  obtain ⟨hl,hr⟩ := twoLogMoment_abs_le n
  constructor
  · calc
      _ ≤ (4:ℝ)^(16*n+1)*(2*(((9/10)/4^8:ℝ)^(2*n))) := by gcongr
      _ = 2*((4:ℝ)^(16*n+1)*(((9/10)/4^8:ℝ)^(2*n))) := by ring
      _ = _ := by rw [hid]; ring
  · exact (mul_le_mul hd hr (abs_nonneg _) (by positivity)).trans_eq hid

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- Transfer a bound on the two adjacent log ratios to the `log 2, log 3`
basis. Slopes outside the wedge (3/2, 2) have a uniform elementary gap. -/
theorem two_log_power_transfer {F : ℕ → ℝ}
    (small : ∀ K, 0 < K → F K ≤ 1/100)
    (near : ∀ m n K : ℕ, 1 ≤ m → 1 ≤ n → m ≤ 2*K → n ≤ 2*K →
      F K ≤ |m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8)|)
    (S K : ℕ) (hK : 0 < K) :
    F K ≤ |(S:ℝ) * Real.log 2 - K * Real.log 3| := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hlo : 2*S ≤ 3*K
  · have hsl : 2*(S:ℝ) ≤ 3*K := by exact_mod_cast hlo
    have ha := mul_le_mul_of_nonneg_right hsl htwo
    have hb := mul_le_mul_of_nonneg_left
      (show (1/100:ℝ) ≤ Real.log 3 - (3/2)*Real.log 2 by
        linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)
    have hx : 1/100 ≤ -((S:ℝ)*Real.log 2 - K*Real.log 3) := by
      linarith only [ha,hb,hK']
    exact (small K hK).trans (hx.trans (neg_le_abs _))
  by_cases hhi : 2*K ≤ S
  · have hsl : 2*(K:ℝ) ≤ S := by exact_mod_cast hhi
    have ha := mul_le_mul_of_nonneg_right hsl htwo
    have hb := mul_le_mul_of_nonneg_left
      (show (1/100:ℝ) ≤ 2*Real.log 2 - Real.log 3 by
        linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)
    have hx : 1/100 ≤ (S:ℝ)*Real.log 2 - K*Real.log 3 := by
      linarith only [ha,hb,hK']
    exact (small K hK).trans (hx.trans (le_abs_self _))
  let m := 2*S-3*K
  let n := 2*K-S
  have hm : (m:ℝ) = 2*(S:ℝ)-3*K := by dsimp [m]; push_cast [Nat.cast_sub (by omega : 3*K ≤ 2*S)]; ring
  have hn : (n:ℝ) = 2*(K:ℝ)-S := by dsimp [n]; push_cast [Nat.cast_sub (by omega : S ≤ 2*K)]; ring
  have hx : Real.log ((8:ℝ)/6) = 2 * Real.log 2 - Real.log 3 := by
    rw [show (8:ℝ)/6 = 2^2/3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hy : Real.log ((9:ℝ)/8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (9:ℝ)/8 = 3^2/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have he : m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8) =
      (S:ℝ)*Real.log 2 - K*Real.log 3 := by rw [hm,hn,hx,hy]; ring
  rw [← he]
  exact near m n K (by dsimp [m]; omega) (by dsimp [n]; omega)
    (by dsimp [m]; omega) (by dsimp [n]; omega)

/-- Extend a denominator-only bound to integral numerators. A negative
numerator gives a logarithmic gap of at least `log 3`. -/
theorem two_log_integer_extension {F : ℕ → ℝ} (small : ∀ K, 0 < K → F K ≤ 1/100)
    (bound : ∀ S K : ℕ, 0 < K → F K ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3|)
    (S K : ℤ) (hk : 0 < K) : F K.toNat ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  lift K to ℕ using hk.le
  have hK : 0 < K := by exact_mod_cast hk
  simp only [Int.toNat_natCast, Int.cast_natCast]
  by_cases hs : 0 ≤ S
  · lift S to ℕ using hs
    simpa only [Int.cast_natCast] using bound S K hK
  · have hs' : (S:ℝ) ≤ 0 := by exact_mod_cast le_of_lt (lt_of_not_ge hs)
    have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
    have hlog : 1/100 ≤ (K:ℝ)*Real.log 3 :=
      (show (1/100:ℝ) ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
        (le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) hK')
    have hneg := mul_nonpos_of_nonpos_of_nonneg hs' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact (small K hK).trans ((show 1/100 ≤ -((S:ℝ)*Real.log 2-K*Real.log 3) by linarith only
      [hlog,hneg]).trans (neg_le_abs _))

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
/-- Round the real exponent and prefactor from the signed-moment criterion
outwards to integer powers. -/
private theorem round_twoLog_measure {K : ℕ} (hk : 0 < K) :
    let B : ℝ := (10:ℝ)^38 * 10^15
    let μ := Real.log B / Real.log (100/81)
    1 / ((10:ℝ)^1300 * (K:ℝ)^600) ≤
      min (1/2) (1/1000) / (40 * B * (max 1 (8*(8:ℝ)))^μ) * (K:ℝ)^(-μ) := by
  let B : ℝ := 10^38 * 10^15
  let μ := Real.log B / Real.log (100/81)
  change _ ≤ min (1/2) (1/1000) / (40 * B * (max 1 (8*(8:ℝ)))^μ) * (K:ℝ)^(-μ)
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hB : B = (10:ℝ)^53 := by norm_num [B]
  have hρ : (1:ℝ) < 100/81 := by norm_num
  have hμ : μ ≤ 600 := by
    rw [show μ = _ from rfl, div_le_iff₀ (Real.log_pos hρ)]
    have hpow : B ≤ (100/81 : ℝ)^600 := calc
      B = 10^53 := hB
      _ ≤ ((100/81 : ℝ)^11)^53 := by gcongr; norm_num
      _ = (100/81 : ℝ)^(11*53) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hρ.le (by decide)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity : 0 < B) hpow
  have h64 : (64:ℝ)^μ ≤ (10^2 : ℝ)^600 := calc
    _ ≤ (64:ℝ)^(600:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hμ
    _ = (64:ℝ)^600 := Real.rpow_natCast _ _
    _ ≤ _ := by gcongr; norm_num
  have hK : (K:ℝ)^μ ≤ (K:ℝ)^600 := by
    rw [← Real.rpow_natCast (K:ℝ) 600]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hμ
  have hC : 1000 * (40 * B * (64:ℝ)^μ) ≤ (10:ℝ)^1300 := calc
    _ ≤ (10:ℝ)^3 * (10^2 * 10^53 * (10^2)^600) := by
      rw [hB]
      gcongr <;> norm_num
    _ = (10:ℝ)^1258 := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)
  rw [show min (1/2 : ℝ) (1/1000) = 1/1000 by norm_num,
    show max 1 (8*(8:ℝ)) = 64 by norm_num, Real.rpow_neg (Nat.cast_nonneg K),
    div_div, one_div, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul hC hK (Real.rpow_nonneg (Nat.cast_nonneg K) _) (by positivity)

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- A uniform effective power floor for the homogeneous form. -/
noncomputable def twoLogPowerFloor (K : ℕ) : ℝ := 1 / ((10:ℝ)^1300 * (K:ℝ)^600)

private theorem twoLogPowerFloor_small (K : ℕ) (hk : 0 < K) : twoLogPowerFloor K ≤ 1/100 := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  apply one_div_le_one_div_of_le (by norm_num)
  have hten : (100:ℝ) ≤ 10^1300 :=
    (by norm_num : (100:ℝ) ≤ 10^2).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  exact hten.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK))

/-- The signed moments on the adjacent intervals give a uniform power bound
for all positive weights of height at most twice K. -/
theorem adjacent_log_power_bound (m n K : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmK : m ≤ 2*K) (hnK : n ≤ 2*K) :
    twoLogPowerFloor K ≤ |m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8)| := by
  choose A B hA hB using twoLog_approximants
  let d (i : ℕ) : ℝ := Nat.lcmUpto (16*i+1)
  have hd (i) : (1 : ℝ) ≤ d i := by
    dsimp [d]
    exact_mod_cast (Nat.lcmUpto_pos (16*i+1) : 1 ≤ Nat.lcmUpto (16*i+1))
  apply (round_twoLog_measure (K := K) (by omega)).trans
  apply effective_two_log_of_simultaneous (q := twoLogCoeff) (a := A) (b := B)
    (c := 1/1000) (D := 40) (E := 8) (ρ := 100/81) (Q := 10^38) (T := 10^15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ hm hn hmK hnK
  · intro i
    exact (twoLogCoeff_bound i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by norm_num : (4:ℝ)^16 * 10^28 ≤ 10^38) i) (by norm_num))
  · intro i
    rw [hA i, hB i, abs_mul, abs_mul, Nat.abs_cast]
    obtain ⟨hu, hv⟩ := twoLogMoment_scaled_upper i
    rw [show 8/(100/81 : ℝ)^i = 8*(81/100:ℝ)^i by
      rw [div_eq_mul_inv, ← inv_pow]; norm_num]
    exact max_le hu (hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  · intro i
    rw [hA i, hB i]
    obtain ⟨hl, hr⟩ := twoLogMoment_signs i
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)
      (mul_nonneg (by positivity) hr)
  · intro i
    rw [hB i, abs_of_nonneg (mul_nonneg (by positivity) (twoLogMoment_signs i).2)]
    apply le_trans _ (le_max_right _ _)
    change _ ≤ d i * twoLogMomentRight i
    apply le_trans _ (le_mul_of_one_le_left (twoLogMoment_signs i).2 (hd i))
    apply le_trans _ (twoLogMomentRight_lower i)
    rw [pow_mul, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) i)
      (by positivity) (by norm_num)

/-- An unconditional polynomial lower bound, uniform in the numerator and
with explicit constants, for every positive denominator. -/
theorem two_log_power_bound (S K : ℕ) (hK : 0 < K) :
    1 / ((10:ℝ)^1300 * (K:ℝ)^600) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| :=
  two_log_power_transfer (F := twoLogPowerFloor) twoLogPowerFloor_small adjacent_log_power_bound S K hK

theorem two_log_power_bound_int (S K : ℤ) (hK : 0 < K) :
    1 / ((10:ℝ)^1300 * (K:ℝ)^600) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  lift K to ℕ using hK.le
  have h := two_log_integer_extension (F := twoLogPowerFloor) twoLogPowerFloor_small two_log_power_bound S K hK
  simpa only [twoLogPowerFloor, Int.toNat_natCast, Int.cast_natCast] using h

open Collatz.Wave3.TwoSidedCycles

/-- The homogeneous effective irrationality measure supplies the polynomial
instance consumed by the Wave 3 chain filter. -/
theorem polynomial_linearFormBound : LinearFormBound twoLogPowerFloor := by
  intro S K hK hg
  simpa only [twoLogPowerFloor, logGap, abs_of_pos (show 0 < (S:ℝ)*Real.log 2-K*Real.log 3 from hg)]
    using two_log_power_bound S K hK

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- The sharper denominator estimate improves the error decay by more than a
factor of one hundred per index. -/
private theorem twoLog_large_prefactor_estimates {C : ℝ} (hC : 0 < C) (i : ℕ)
    (hd : (Nat.lcmUpto (16*i+1):ℝ) ≤ C*3^(16*i+1)) :
    let d := (Nat.lcmUpto (16*i+1):ℝ)
    |(twoLogCoeff i:ℝ)| ≤ (30*C)*((5:ℝ)*10^35)^i ∧
    d*|twoLogMomentLeft i| ≤ 6*C/120^i ∧
    d*|twoLogMomentRight i| ≤ 6*C/120^i ∧
    (1/1000:ℝ)/(7000000000:ℝ)^i ≤ d*twoLogMomentRight i := by
  let d := (Nat.lcmUpto (16*i+1):ℝ)
  change |(twoLogCoeff i:ℝ)| ≤ (30*C)*((5:ℝ)*10^35)^i ∧
    d*|twoLogMomentLeft i| ≤ 6*C/120^i ∧ d*|twoLogMomentRight i| ≤ 6*C/120^i ∧
    (1/1000:ℝ)/(7000000000:ℝ)^i ≤ d*twoLogMomentRight i
  have h₁ : |(twoLogCoeff i:ℝ)| ≤ (30*C)*((5:ℝ)*10^35)^i := by
    have hp : |((twoLogPolynomial i).coeff (12*i) : ℝ)| ≤ 10^(28*i+1) := by
      exact_mod_cast twoLogPolynomial_coeff_bound i (12*i)
    simp only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    calc
      _ ≤ (C*3^(16*i+1))*(10:ℝ)^(28*i+1) := mul_le_mul hd hp (abs_nonneg _) (by positivity)
      _ = (30*C)*(((3:ℝ)^16*10^28)^i) := by
        rw [mul_pow, pow_succ (3:ℝ) (16*i), pow_succ (10:ℝ) (28*i), pow_mul (3:ℝ) 16 i,
          pow_mul (10:ℝ) 28 i, show (30:ℝ)=3*10 by norm_num]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) i) (by positivity)
  have hh : (3:ℝ)^(16*i+1)*(((9/10)/4^8:ℝ)^(2*i)) ≤ 3*(1/120:ℝ)^i := by
    rw [pow_succ', pow_mul, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) i) (by norm_num)
  have h' : ∀ z : ℝ, |z| ≤ 2*(((9/10)/4^8:ℝ)^(2*i)) → d*|z| ≤ 6*C/120^i := by
    intro z hz
    calc
      _ ≤ (C*3^(16*i+1))*(2*(((9/10)/4^8:ℝ)^(2*i))) :=
        mul_le_mul hd hz (abs_nonneg _) (by positivity)
      _ = (2*C)*((3:ℝ)^(16*i+1)*(((9/10)/4^8:ℝ)^(2*i))) := by ring
      _ ≤ (2*C)*(3*(1/120:ℝ)^i) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 6*C/120^i := by rw [one_div, inv_pow]; ring
  obtain ⟨hl, hr⟩ := twoLogMoment_abs_le i
  have hr' : |twoLogMomentRight i| ≤ 2*(((9/10)/4^8:ℝ)^(2*i)) :=
    hr.trans (by linarith [show 0 ≤ (((9/10)/4^8:ℝ)^(2*i)) by positivity])
  refine ⟨h₁, h' _ hl, h' _ hr', ?_⟩
  have hdlo : (65536:ℝ)^i ≤ d := by
    change (65536:ℝ)^i ≤ (Nat.lcmUpto (16*i+1):ℝ)
    exact_mod_cast (show (65536:ℕ)^i ≤ Nat.lcmUpto (16*i+1) by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact Nat.lcmUpto_pos _
      · have hb := Chebyshev.two_pow_le_lcmUpto (show 7 ≤ 16*i+1 by omega)
        rw [show (65536:ℕ) = 2^16 by decide, ← pow_mul]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans hb)
  calc
    _ = (1/1000:ℝ)*(1/(7000000000:ℝ))^i := by rw [one_div (7000000000:ℝ), inv_pow, div_eq_mul_inv]
    _ ≤ (1/144:ℝ)*(65536*(1/20000000:ℝ)^2)^i := mul_le_mul (by norm_num)
      (pow_le_pow_left₀ (by positivity) (by norm_num) i) (by positivity) (by positivity)
    _ = (65536:ℝ)^i*((1/144:ℝ)*(1/20000000:ℝ)^(2*i)) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := mul_le_mul hdlo (twoLogMomentRight_lower i) (by positivity) (by dsimp [d]; positivity)

private theorem twoLog_round_twenty_two {K : ℕ} (hk : 0 < K) :
    let C := (4:ℝ)^2000
    let B := ((5:ℝ)*10^35)*7000000000
    let μ := Real.log B / Real.log 120
    1 / ((10:ℝ)^28200*(K:ℝ)^22) ≤
      min (1/2) (1/1000) / ((30*C)*B*(max 1 (8*(6*C)))^μ) * (K:ℝ)^(-μ) := by
  let C := (4:ℝ)^2000
  let B := ((5:ℝ)*10^35)*7000000000
  let μ := Real.log B / Real.log 120
  let U := max 1 (8*(6*C))
  change _ ≤ min (1/2) (1/1000) / ((30*C)*B*U^μ) * (K:ℝ)^(-μ)
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hU : 1 ≤ U := le_max_left _ _
  have hρ : (1:ℝ) < 120 := by norm_num
  have hμ : μ ≤ 22 := by
    apply (div_le_iff₀ (Real.log_pos hρ)).mpr
    have hb : B ≤ (120:ℝ)^22 := by norm_num [B]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by dsimp [B]; positivity) hb
  have hCup : C ≤ (10:ℝ)^1220 := calc
    C = ((4:ℝ)^100)^20 := pow_mul (4:ℝ) 100 20
    _ ≤ ((10:ℝ)^61)^20 := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := (pow_mul (10:ℝ) 61 20).symm
  have hUup : U ≤ (10:ℝ)^1222 := by
    apply max_le (one_le_pow₀ (by norm_num)) _
    calc
      _ = 48*C := by rw [← mul_assoc, show (8:ℝ)*6=48 by norm_num]
      _ ≤ (10:ℝ)^2*10^1220 := mul_le_mul (by norm_num) hCup (zero_le_one.trans hC) (by positivity)
      _ = _ := (pow_add (10:ℝ) 2 1220).symm
  have hUμ : U^μ ≤ ((10:ℝ)^1222)^22 := calc
    _ ≤ U^(22:ℝ) := Real.rpow_le_rpow_of_exponent_le hU hμ
    _ = U^22 := Real.rpow_natCast _ _
    _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans hU) hUup _
  have hKμ : (K:ℝ)^μ ≤ (K:ℝ)^22 := by
    rw [← Real.rpow_natCast (K:ℝ) 22]
    exact Real.rpow_le_rpow_of_exponent_le hK hμ
  have h30 : 30*C ≤ (10:ℝ)^2*10^1220 :=
    mul_le_mul (by norm_num) hCup (zero_le_one.trans hC) (by positivity)
  have hDB : (30*C)*B ≤ ((10:ℝ)^2*10^1220)*10^46 :=
    mul_le_mul h30 (by norm_num [B]) (by dsimp [B]; positivity) (by positivity)
  have hscale : 1000*((30*C)*B*U^μ) ≤ (10:ℝ)^28200 := calc
    _ ≤ (10:ℝ)^3*((10^2 * 10^1220)*10^46*(10^1222)^22)  :=
      mul_le_mul (by norm_num) (mul_le_mul hDB hUμ (Real.rpow_nonneg (zero_le_one.trans hU) _)
        (by positivity)) (by positivity) (by positivity)
    _ = (10:ℝ)^(3+(2+1220+46+1222*22)) := by
      simp only [pow_add, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)
  rw [show min (1/2 : ℝ) (1/1000) = 1/1000 by norm_num,
    Real.rpow_neg (Nat.cast_nonneg K), div_div, one_div, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul hscale hKμ (Real.rpow_nonneg (Nat.cast_nonneg K) _) (by positivity)

/-- A stronger exponent for the homogeneous two-logarithm form. Here the
base-three upper bound and a base-two lower bound on the same LCM both enter. -/
theorem two_log_power_bound_twenty_two (S K : ℕ) (hk : 0 < K) :
    1 / ((10:ℝ)^28200 * (K:ℝ)^22) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  apply two_log_power_transfer (F := fun k => 1/((10:ℝ)^28200*(k:ℝ)^22)) _ _ S K hk
  · intro k hk'
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk'
    apply one_div_le_one_div_of_le (by norm_num)
    have hh : (100:ℝ) ≤ 10^28200 := (by norm_num : (100:ℝ) ≤ 10^2).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
    exact hh.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk₁))
  · intro m n k hm hn hmk hnk
    choose A B hA hB using twoLog_approximants
    have hest (i : ℕ) := twoLog_large_prefactor_estimates (C := (4:ℝ)^2000) (by positivity) i
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (lcmUpto_le_const_three_pow (16*i+1)))
    apply (twoLog_round_twenty_two (K := k) (by omega)).trans
    apply effective_two_log_of_simultaneous (q := twoLogCoeff) (a := A) (b := B)
      (c := 1/1000) (D := 30*(4:ℝ)^2000) (E := 6*(4:ℝ)^2000) (ρ := 120)
      (Q := 5*10^35) (T := 7000000000)
      (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ hm hn hmk hnk
    · exact fun i => (hest i).1
    · intro i
      rw [hA i, hB i, abs_mul, abs_mul, Nat.abs_cast]
      obtain ⟨_, hl, hr, _⟩ := hest i
      exact max_le hl hr
    · intro i
      rw [hA i, hB i]
      obtain ⟨hl, hr⟩ := twoLogMoment_signs i
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)
        (mul_nonneg (by positivity) hr)
    · intro i
      rw [hB i, abs_of_nonneg (mul_nonneg (by positivity) (twoLogMoment_signs i).2)]
      exact (hest i).2.2.2.trans (le_max_right _ _)

theorem two_log_power_bound_twenty_two_int (S K : ℤ) (hk : 0 < K) :
    1 / ((10:ℝ)^28200 * (K:ℝ)^22) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  lift K to ℕ using hk.le
  have hk' : 0 < K := by exact_mod_cast hk
  by_cases hs : 0 ≤ S
  · lift S to ℕ using hs
    simpa only [Int.cast_natCast] using two_log_power_bound_twenty_two S K hk'
  · have hh := two_log_power_bound_twenty_two 0 K hk'
    simp only [Nat.cast_zero, zero_mul, zero_sub, abs_neg, Int.cast_natCast] at hh ⊢
    have hs₀ : (S:ℝ) ≤ 0 := by exact_mod_cast le_of_lt (lt_of_not_ge hs)
    have htwo := mul_nonpos_of_nonpos_of_nonneg hs₀ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    apply hh.trans
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))]
    exact (by linarith only [htwo] : (K:ℝ)*Real.log 3 ≤ -((S:ℝ)*Real.log 2 - K*Real.log 3)).trans
      (neg_le_abs _)

open Collatz.Wave3.TwoSidedCycles in
theorem polynomial_linearFormBound_twenty_two :
    LinearFormBound (fun K => 1/((10:ℝ)^28200*(K:ℝ)^22)) := by
  intro S K hk hpos
  simpa only [logGap, abs_of_pos (show 0 < (S:ℝ)*Real.log 2 - K*Real.log 3 from hpos)] using
    two_log_power_bound_twenty_two S K hk

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- Convert a homogeneous linear-form bound to an approximation bound for
the ratio. The factor log 2 is at most one. -/
theorem ratio_bound_of_two_log {A : ℝ} {d : ℕ} (p q : ℤ) (hq : 1 ≤ q)
    (h : 1 / (A * (q:ℝ)^d) ≤ |(p:ℝ)*Real.log 2 - q*Real.log 3|) :
    1 / (A * (q:ℝ)^(d+1)) ≤ |Real.log 3 / Real.log 2 - (p:ℝ)/q| := by
  have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e := Real.log 3 / Real.log 2 - (p:ℝ)/q
  have he : (p:ℝ)*Real.log 2 - q*Real.log 3 = -((q:ℝ)*Real.log 2 * e) := by
    dsimp [e]
    field_simp
    ring
  rw [he, abs_neg, abs_mul, abs_of_pos (mul_pos hqR h2)] at h
  have hmul : (q:ℝ)*Real.log 2 ≤ (q:ℝ) := mul_le_of_le_one_right hqR.le
    (by linarith [Real.log_two_lt_d9])
  change _ ≤ |e|
  rw [pow_succ,
    ← mul_assoc, ← div_div, div_le_iff₀ hqR, mul_comm |e|]
  exact h.trans (mul_le_mul_of_nonneg_right hmul (abs_nonneg e))

/-- The smaller-prefactor-loss estimate for the ratio, useful at moderate height. -/
theorem log_three_div_log_two_effective (p q : ℤ) (hq : 1 ≤ q) :
    1 / ((10:ℝ)^1300 * (q:ℝ)^601) ≤ |Real.log 3 / Real.log 2 - (p:ℝ)/q| :=
  ratio_bound_of_two_log (d := 600) p q hq (two_log_power_bound_int p q (by omega))

/-- An effective rational-approximation exponent of 23 for log base 2 of 3. -/
theorem log_three_div_log_two_exponent_23 (p q : ℤ) (hq : 1 ≤ q) :
    1 / ((10:ℝ)^28200 * (q:ℝ)^23) ≤ |Real.log 3 / Real.log 2 - (p:ℝ)/q| :=
  ratio_bound_of_two_log (d := 22) p q hq (two_log_power_bound_twenty_two_int p q (by omega))

end Collatz.Theory.EffectiveIrrationality

/-! ## Consequences for one, two and five circuits -/

namespace Collatz.Theory.EffectiveIrrationality

/-- For at least ten million odd steps, the valley height at one sixteenth
of the count beats this explicit polynomial denominator. -/
theorem reciprocal_height_le_powerFloor {K N : ℕ} (hk : 10^7 ≤ K)
    (height : 2 ^ (K / 16) ≤ N + 1) :
    5 / (N : ℝ) ≤ 1 / ((10:ℝ)^1300 * (K:ℝ)^600) := by
  let j := K / 16 - 4
  have hKj : K ≤ 32 * j := by dsimp [j]; omega
  have hden : 5 * 2^j ≤ N := by
    rw [show K / 16 = j + 4 by dsimp [j]; omega, pow_add] at height
    have := Nat.one_le_two_pow (n := j)
    omega
  have hd : 5 * (2:ℝ)^j ≤ N := by exact_mod_cast hden
  have hN : (0:ℝ) < N := (by positivity : (0:ℝ) < 5 * (2:ℝ)^j).trans_le hd
  have hfrac : 5 / (N:ℝ) ≤ 1 / (2:ℝ)^j := by
    rwa [div_le_div_iff₀ hN (by positivity), one_mul]
  have hKr : (10:ℝ)^7 ≤ K := by exact_mod_cast hk
  have hKpos : (0:ℝ) < K := (by norm_num : (0:ℝ) < 10^7).trans_le hKr
  have hjr : (K:ℝ) ≤ 32 * j := by exact_mod_cast hKj
  have hten : Real.log 10 ≤ 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ) ≤ 2^4)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hKpos (by norm_num : (0:ℝ) < 10^7))
  rw [Real.log_div hKpos.ne' (by norm_num), Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hjlo := mul_le_mul_of_nonneg_left
    (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) j)
  apply hfrac.trans
  apply one_div_le_one_div_of_le (by positivity)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hlog, hten, hjlo, hjr, hKr]

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

open Collatz.Wave3.TwoSidedCycles
open Collatz.Wave1.DiophantineCycles Collatz.Wave2.CycleRigidity

/-- Steiner's exclusion on the raw Collatz clock. A nontrivial contiguous
block of odd updates followed by the even descent cannot close. -/
theorem steiner_one_circuit_unconditional {n t k e : ℕ} (hk : 1 < k) (pos : 0 < n)
    (word : offsets t n = List.range k) (weight : halves t n = k+e) :
    Collatz.iter t n ≠ n := by
  intro closed
  obtain ⟨hbig, _, height⟩ := oneCircuit_lower_bounds hk pos closed word weight
  have hc := (cycle_envelope pos closed (by simpa [word] using (show 0 < k by omega)) 0
    (fun _ _ _ => Nat.zero_le _)).1
  rw [word, List.length_range, weight] at hc
  have hsmall := oneCircuit_equation closed word
  rw [weight] at hsmall
  have h23 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have heq : (n : ℝ) * ((2 : ℝ)^(k+e) - 3^k) = 3^k - 2^k := by
    have eqR := congrArg (Nat.cast (R := ℝ)) hsmall
    simpa only [Nat.cast_mul, Nat.cast_sub hc.le, Nat.cast_sub h23, Nat.cast_pow, Nat.cast_ofNat] using eqR
  have hratio : (0 : ℝ) < 2^(k+e) / 3^k := by positivity
  have hlog : logGap (k+e) k = Real.log ((2 : ℝ)^(k+e) / 3^k) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, logGap]
  have hpos : 0 < logGap (k+e) k := by
    rw [hlog]
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    exact_mod_cast hc
  have hu : logGap (k+e) k < 1 / (n : ℝ) := by
    rw [hlog]
    apply (Real.log_le_sub_one_of_pos hratio).trans_lt
    have hn : (0 : ℝ) < n := by exact_mod_cast pos
    field_simp
    nlinarith only [heq, (by positivity : (0 : ℝ) < 2^k)]
  have hfloor := reciprocal_height_le_powerFloor (K := k) (N := n) (by omega)
    ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 16)).trans height)
  have lower := polynomial_linearFormBound (k+e) k (by omega) hpos
  exact (not_lt_of_ge (hfloor.trans lower)) (hu.trans_le
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)))

/-- Every nonempty closed chain of at most five maximal circuits starts at 1.
There is no bound on its total number of odd updates. -/
theorem five_circuit_exclusion_unconditional {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hm : cs.length ≤ 5) : x = 1 := by
  by_contra hx
  let K := circuitOdds cs
  have hbig := five_circuit_lower_bound hp hne hm hx
  have hk : 10^7 ≤ K := (by decide : 10^7 ≤ twoCircuitQ).trans hbig.le
  let N := 2^(K / 16) - 1
  have hpow : 0 < 2^(K / 16) := by positivity
  have hN : 0 < N := by
    have hb : 1 ≤ K / 16 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    dsimp [N]; omega
  have hNfloor : 2^(K / 16) ≤ N + 1 := by dsimp [N]; omega
  have hval := five_circuit_valley_floor (B := K / 16) hp hm (by change 16 * (K / 16) ≤ K; omega)
  have bounds := circuit_log_gap hp hne hN (fun v hv => by
    have := hval v hv
    dsimp [N]; omega)
  have hleft := polynomial_linearFormBound (circuitSteps cs) K (by omega) bounds.1
  have hright := reciprocal_height_le_powerFloor hk hNfloor
  have hu := bounds.2.2.trans_le (div_le_div_of_nonneg_right
    (show (cs.length : ℝ) ≤ 5 by exact_mod_cast hm) (Nat.cast_nonneg N))
  exact (not_lt_of_ge (hright.trans hleft)) hu

theorem two_circuit_exclusion_unconditional {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hm : cs.length = 2) : x = 1 := by
  exact five_circuit_exclusion_unconditional hp (by rintro rfl; simp at hm) (by omega)

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
open Collatz.Wave1.DiophantineCycles

/-- In a positive closed raw orbit beginning with a nonempty odd run and
having no later odd updates, the first value is 1. The total half count and
the length of the final even descent need not be supplied. -/
theorem steiner_one_circuit_trivial {n t k : ℕ} (hk : 0 < k) (hn : 0 < n)
    (closed : Collatz.iter t n = n) (word : offsets t n = List.range k) : n = 1 := by
  by_cases hk1 : k = 1
  · subst k
    have he := Collatz.Wave2.CycleRigidity.oneCircuit_equation closed word
    norm_num only [pow_one, Nat.reduceSub] at he
    exact Nat.dvd_one.mp ⟨_, he.symm⟩
  · have gap := (cycle_envelope hn closed (by simpa only [word, List.length_range] using hk)
        0 (fun _ _ _ => Nat.zero_le _)).1
    rw [word, List.length_range] at gap
    have hs : k ≤ halves t n := by
      by_contra! smaller
      have := (Nat.pow_le_pow_right (by decide : 0 < 2) smaller.le).trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
      omega
    exact (steiner_one_circuit_unconditional (e := halves t n-k) (by omega) hn word (by omega) closed).elim
end Collatz.Theory.EffectiveIrrationality

/-! ## Independent Gelfond and finite-range bounds -/

/-!
## Effective Gelfond estimate for the logarithms of 2 and 3

The following five sections adapt Lee Marshall’s Apache-2.0 licensed
`Collatz/Gelfond/{Basic,Analytic,Core,Params,Main}.lean` at commit
`4c5dfafd793e408578ef41d1608aee876587e40d`. The port uses a local namespace,
combines the modules and retains the independent number-theoretic endpoint.
The source link, changes and license are in the companion T5 guide.
-/

/-! ## Auxiliary exponential polynomial, integer jets and separation of the frequencies. -/

namespace Collatz.Theory.EffectiveIrrationality.Gelfond

open Finset Complex

/-- Index set of the exponents. -/
abbrev Idx (L : ℕ) := Fin L × Fin L

/-- The exponent `w_i = i₁ log 2 + i₂ log 3`. -/
noncomputable def w {L : ℕ} (i : Idx L) : ℝ :=
  ((i.1 : ℕ) : ℝ) * Real.log 2 + ((i.2 : ℕ) : ℝ) * Real.log 3

/-- The integer `u_i = i₁ K + i₂ p`, with `K w_i = log 2 · u_i − i₂ Λ`. -/
def u {L : ℕ} (p K : ℕ) (i : Idx L) : ℤ := ((i.1 : ℕ) * K + (i.2 : ℕ) * p : ℕ)

/-- The auxiliary function `F(z) = Σ c_i exp(w_i z)`. -/
noncomputable def auxF {L : ℕ} (c : Idx L → ℤ) (z : ℂ) : ℂ :=
  ∑ i, (c i : ℂ) * Complex.exp ((w i : ℂ) * z)

/-- The integers `Ψ(l, m) = Σ c_i u_i^m 2^{i₁ l} 3^{i₂ l}`. -/
def Psi {L : ℕ} (p K : ℕ) (c : Idx L → ℤ) (l m : ℕ) : ℤ :=
  ∑ i, c i * u p K i ^ m * (2 : ℤ) ^ ((i.1 : ℕ) * l) * (3 : ℤ) ^ ((i.2 : ℕ) * l)

/-- The linear form `Λ = p log 2 − K log 3`. -/
noncomputable def Lam (p K : ℕ) : ℝ := (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3

/-! ### L0: the range reduction -/

/-- **L0.** Outside `K ≤ p ≤ 2K` the form is large. -/
theorem one_third_le_abs_lam_of_range {p K : ℕ} (hK : 1 ≤ K) (h : p < K ∨ 2 * K < p) :
    (1 / 3 : ℝ) ≤ |Lam p K| := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have h32 : Real.log 3 - Real.log 2 ≥ 1 / 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    linarith
  have h43 : Real.log 3 - 2 * Real.log 2 ≤ -(1 / 4) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at this
    linarith
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rcases h with h | h
  · have hp : (p : ℝ) + 1 ≤ K := by exact_mod_cast h
    have : -Lam p K ≥ 1 / 3 := by
      unfold Lam
      nlinarith
    exact le_trans this (neg_le_abs _)
  · have hp : 2 * (K : ℝ) + 1 ≤ p := by exact_mod_cast h
    have : Lam p K ≥ 1 / 3 := by
      unfold Lam
      nlinarith
    exact le_trans this (le_abs_self _)

/-! ### L1: the auxiliary function -/

/-- **L1a.** Derivatives of `F`. -/
theorem iteratedDeriv_auxF {L : ℕ} (c : Idx L → ℤ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (auxF c) z = ∑ i, (c i : ℂ) * (w i : ℂ) ^ m * Complex.exp ((w i : ℂ) * z) := by
  have key : ∀ n : ℕ, iteratedDeriv n (auxF c) =
      fun z => ∑ i, (c i : ℂ) * (w i : ℂ) ^ n * Complex.exp ((w i : ℂ) * z) := by
    intro n
    induction n with
    | zero => funext z; simp [auxF]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      have hd : HasDerivAt (fun z : ℂ => ∑ i, (c i : ℂ) * (w i : ℂ) ^ n * Complex.exp ((w i : ℂ) * z))
          (∑ i, (c i : ℂ) * (w i : ℂ) ^ n * (Complex.exp ((w i : ℂ) * z) * ((w i : ℂ) * 1))) z := by
        apply HasDerivAt.fun_sum
        intro i _
        exact (((hasDerivAt_id z).const_mul (w i : ℂ)).cexp).const_mul ((c i : ℂ) * (w i : ℂ) ^ n)
      rw [hd.deriv]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  rw [key]

/-- **L1b.** `F` is entire. -/
theorem differentiable_auxF {L : ℕ} (c : Idx L → ℤ) : Differentiable ℂ (auxF c) := by
  unfold auxF
  fun_prop

/-- `log 6 ≤ 9/5`. -/
theorem log2_add_log3_le : Real.log 2 + Real.log 3 ≤ 9 / 5 := by
  rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num)]
  have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 5 by norm_num) 8
  refine le_trans ?_ this
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The exponents lie in `[0, 9L/5]`. -/
theorem w_bounds {L : ℕ} (i : Idx L) : 0 ≤ w i ∧ w i ≤ 9 / 5 * L := by
  have hlog6 := log2_add_log3_le
  have h1 : ((i.1 : ℕ) : ℝ) ≤ L := by exact_mod_cast i.1.isLt.le
  have h2 : ((i.2 : ℕ) : ℝ) ≤ L := by exact_mod_cast i.2.isLt.le
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have n1 : (0 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ ((i.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  unfold w
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_right h1 l2.le, mul_le_mul_of_nonneg_right h2 l3.le,
      mul_le_mul_of_nonneg_left hlog6 hL0]

/-- Power-difference bound. -/
theorem pow_diff_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R) (hbR : b ≤ R)
    (hR : R = 0 ∨ 1 ≤ R) (m : ℕ) : |a ^ m - b ^ m| ≤ m * |a - b| * R ^ m := by
  rcases hR with rfl | h1
  · have h1 : a = 0 := le_antisymm haR ha
    have h2 : b = 0 := le_antisymm hbR hb
    subst h1 h2
    simp
  · have hR0 : 0 ≤ R := by linarith
    rcases m with _ | m
    · simp
    · rw [show a ^ (m + 1) - b ^ (m + 1) = _ from (geom_sum₂_mul a b (m + 1)).symm, abs_mul]
      have hs : |∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m + 1 - 1 - i)| ≤
          (m + 1) * R ^ (m + 1) := by
        calc _ ≤ ∑ i ∈ Finset.range (m + 1), |a ^ i * b ^ (m + 1 - 1 - i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range (m + 1), R ^ (m + 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))]
              have hi' : i < m + 1 := Finset.mem_range.mp hi
              calc a ^ i * b ^ (m + 1 - 1 - i) ≤ R ^ i * R ^ (m + 1 - 1 - i) :=
                    mul_le_mul (pow_le_pow_left₀ ha haR _) (pow_le_pow_left₀ hb hbR _)
                      (pow_nonneg hb _) (pow_nonneg hR0 _)
                _ = R ^ m := by rw [← pow_add]; congr 1; omega
                _ ≤ R ^ (m + 1) := pow_le_pow_right₀ h1 (Nat.le_succ m)
          _ = (m + 1) * R ^ (m + 1) := by simp
      calc _ ≤ ((m + 1) * R ^ (m + 1)) * |a - b| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ = ((m + 1 : ℕ) : ℝ) * |a - b| * R ^ (m + 1) := by push_cast; ring

/-- **L1c.** Growth: `|F(z)| ≤ L² C exp(9/5 · L |z|)` when `|c_i| ≤ C`. -/
theorem norm_auxF_le {L : ℕ} (c : Idx L → ℤ) {C : ℝ} (hc : ∀ i, |(c i : ℝ)| ≤ C) (z : ℂ) :
    ‖auxF c z‖ ≤ (L : ℝ) ^ 2 * C * Real.exp (9 / 5 * L * ‖z‖) := by
  have hw := w_bounds (L := L)
  calc ‖auxF c z‖ ≤ ∑ i, ‖(c i : ℂ) * Complex.exp ((w i : ℂ) * z)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Idx L, C * Real.exp (9 / 5 * L * ‖z‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_exp]
      have hci : ‖(c i : ℂ)‖ ≤ C := by
        simpa [Complex.norm_intCast] using hc i
      have hC : 0 ≤ C := (norm_nonneg _).trans hci
      refine mul_le_mul hci (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC
      rw [Complex.re_ofReal_mul]
      calc w i * z.re ≤ w i * ‖z‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (hw i).1
        _ ≤ 9 / 5 * L * ‖z‖ := mul_le_mul_of_nonneg_right (hw i).2 (norm_nonneg _)
    _ = (L : ℝ) ^ 2 * C * Real.exp (9 / 5 * L * ‖z‖) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring

/-! ### L3: the integer approximants -/

/-- **L3.** `|K^m F^{(m)}(l) − (log 2)^m Ψ(l,m)| ≤ L² C · m · L |Λ| (3LK)^m 6^{L l}`. -/
theorem approx {L p K : ℕ} (hpK : p ≤ 2 * K) (c : Idx L → ℤ) {C : ℝ} (hc : ∀ i, |(c i : ℝ)| ≤ C)
    (l m : ℕ) :
    ‖(K : ℂ) ^ m * iteratedDeriv m (auxF c) (l : ℂ) -
        ((Real.log 2 : ℝ) : ℂ) ^ m * (Psi p K c l m : ℂ)‖ ≤
      (L : ℝ) ^ 2 * C * m * L * |Lam p K| * (3 * L * K) ^ m * 6 ^ (L * l) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hp : (p : ℝ) ≤ 2 * K := by exact_mod_cast hpK
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2le : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hRcase : (3 * (L : ℝ) * K = 0) ∨ (1 ≤ 3 * (L : ℝ) * K) := by
    by_cases h : 3 * L * K = 0
    · left
      have : ((3 * L * K : ℕ) : ℝ) = 0 := by rw [h]; simp
      push_cast at this
      exact this
    · right
      have : 1 ≤ 3 * L * K := Nat.one_le_iff_ne_zero.mpr h
      have h' : ((1 : ℕ) : ℝ) ≤ ((3 * L * K : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'
  have hEr : ∀ i : Idx L, Real.exp (w i * l) =
      (2 : ℝ) ^ ((i.1 : ℕ) * l) * 3 ^ ((i.2 : ℕ) * l) := by
    intro i
    have : w i * l = (((i.1 : ℕ) * l : ℕ) : ℝ) * Real.log 2 +
        (((i.2 : ℕ) * l : ℕ) : ℝ) * Real.log 3 := by
      unfold w; push_cast; ring
    rw [this, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have hEc : ∀ i : Idx L, Complex.exp ((w i : ℂ) * (l : ℂ)) =
      (2 : ℂ) ^ ((i.1 : ℕ) * l) * (3 : ℂ) ^ ((i.2 : ℕ) * l) := by
    intro i
    have h := congrArg (fun x : ℝ => (x : ℂ)) (hEr i)
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_ofNat] at h
    exact h
  have expr : (K : ℂ) ^ m * iteratedDeriv m (auxF c) (l : ℂ) -
      ((Real.log 2 : ℝ) : ℂ) ^ m * (Psi p K c l m : ℂ) =
      ((∑ i : Idx L, (c i : ℝ) * (((K : ℝ) * w i) ^ m - (Real.log 2 * (u p K i : ℝ)) ^ m) *
        ((2 : ℝ) ^ ((i.1 : ℕ) * l) * 3 ^ ((i.2 : ℕ) * l)) : ℝ) : ℂ) := by
    rw [iteratedDeriv_auxF]
    push_cast [Psi]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEc i]
    simp only [mul_pow]
    simp only [u]
    push_cast
    ring
  rw [expr, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ∑ i : Idx L, |(c i : ℝ) * (((K : ℝ) * w i) ^ m - (Real.log 2 * (u p K i : ℝ)) ^ m) *
        ((2 : ℝ) ^ ((i.1 : ℕ) * l) * 3 ^ ((i.2 : ℕ) * l))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Idx L, C * (m * (L * |Lam p K|) * (3 * (L : ℝ) * K) ^ m) * 6 ^ (L * l) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hci := hc i
      have hC : 0 ≤ C := (abs_nonneg _).trans hci
      have hi1 : ((i.1 : ℕ) : ℝ) ≤ L := by exact_mod_cast i.1.isLt.le
      have hi2 : ((i.2 : ℕ) : ℝ) ≤ L := by exact_mod_cast i.2.isLt.le
      have n1 : (0 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have n2 : (0 : ℝ) ≤ ((i.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hu : ((u p K i : ℤ) : ℝ) = ((i.1 : ℕ) : ℝ) * K + ((i.2 : ℕ) : ℝ) * p := by
        simp [u]
      have hw := w_bounds i
      have hu0 : (0 : ℝ) ≤ (u p K i : ℝ) := by rw [hu]; positivity
      have hu1 : (u p K i : ℝ) ≤ 3 * L * K := by
        rw [hu]
        nlinarith [mul_le_mul_of_nonneg_right hi1 hK0, mul_le_mul hi2 hp hp0 hL0]
      have ha0 : 0 ≤ (K : ℝ) * w i := mul_nonneg hK0 hw.1
      have ha1 : (K : ℝ) * w i ≤ 3 * L * K := by
        nlinarith [mul_le_mul_of_nonneg_left hw.2 hK0]
      have hb0 : 0 ≤ Real.log 2 * (u p K i : ℝ) := mul_nonneg l2.le hu0
      have hb1 : Real.log 2 * (u p K i : ℝ) ≤ 3 * L * K := by
        nlinarith [mul_le_mul l2le hu1 hu0 zero_le_one]
      have hab := pow_diff_le ha0 hb0 ha1 hb1 hRcase m
      have hdiff : |(K : ℝ) * w i - Real.log 2 * (u p K i : ℝ)| ≤ L * |Lam p K| := by
        have : (K : ℝ) * w i - Real.log 2 * (u p K i : ℝ) = -((i.2 : ℕ) : ℝ) * Lam p K := by
          rw [hu]; unfold w Lam; ring
        rw [this, abs_mul, abs_neg, abs_of_nonneg n2]
        exact mul_le_mul_of_nonneg_right hi2 (abs_nonneg _)
      have hD : |((K : ℝ) * w i) ^ m - (Real.log 2 * (u p K i : ℝ)) ^ m| ≤
          m * (L * |Lam p K|) * (3 * (L : ℝ) * K) ^ m := by
        refine hab.trans ?_
        have hR0 : 0 ≤ 3 * (L : ℝ) * K := by positivity
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hm0) (pow_nonneg hR0 _)
      have hE : |(2 : ℝ) ^ ((i.1 : ℕ) * l) * 3 ^ ((i.2 : ℕ) * l)| ≤ 6 ^ (L * l) := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : (2 : ℝ) ^ ((i.1 : ℕ) * l) ≤ 2 ^ (L * l) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ i.1.isLt.le)
        have h2 : (3 : ℝ) ^ ((i.2 : ℕ) * l) ≤ 3 ^ (L * l) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ i.2.isLt.le)
        calc _ ≤ (2 : ℝ) ^ (L * l) * 3 ^ (L * l) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 6 ^ (L * l) := by rw [← mul_pow]; norm_num
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hci hD (abs_nonneg _) hC) hE (abs_nonneg _)
        (mul_nonneg hC (by positivity))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring

/-! ### L8: separation of the exponents -/

/-- **L8.** `|a log 2 + b log 3| ≥ 36^{−L}` for `(a, b) ≠ 0`, `|a|, |b| ≤ L`. -/
theorem sep {L : ℕ} (_hL : 1 ≤ L) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    (1 / 36 : ℝ) ^ L ≤ |(a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3| := by
  set A : ℕ := 2 ^ a.toNat * 3 ^ b.toNat with hA
  set B : ℕ := 2 ^ (-a).toNat * 3 ^ (-b).toNat with hB
  have habs := abs_le.mp ha
  have hbbs := abs_le.mp hb
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hA6 : A ≤ 6 ^ L := by
    have h1 : 2 ^ a.toNat ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ b.toNat ≤ 3 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc A ≤ 2 ^ L * 3 ^ L := Nat.mul_le_mul h1 h2
      _ = 6 ^ L := by rw [← mul_pow]; norm_num
  have hB6 : B ≤ 6 ^ L := by
    have h1 : 2 ^ (-a).toNat ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (-b).toNat ≤ 3 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc B ≤ 2 ^ L * 3 ^ L := Nat.mul_le_mul h1 h2
      _ = 6 ^ L := by rw [← mul_pow]; norm_num
  have hne : A ≠ B := by
    intro hAB
    have h2 := congrArg (fun n => Nat.factorization n 2) hAB
    have h3 := congrArg (fun n => Nat.factorization n 3) hAB
    simp [hA, hB, Nat.factorization_mul, Nat.factorization_pow,
      Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three] at h2 h3
    omega
  have hx : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = Real.log A - Real.log B := by
    have e1 : Real.log A = (a.toNat : ℝ) * Real.log 2 + (b.toNat : ℝ) * Real.log 3 := by
      rw [hA]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have e2 : Real.log B = ((-a).toNat : ℝ) * Real.log 2 + ((-b).toNat : ℝ) * Real.log 3 := by
      rw [hB]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have ea : (a : ℝ) = (a.toNat : ℝ) - ((-a).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_sub_toNat_neg a).symm
    have eb : (b : ℝ) = (b.toNat : ℝ) - ((-b).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_sub_toNat_neg b).symm
    rw [e1, e2, ea, eb]; ring
  have gap : ∀ U V : ℕ, 0 < V → V < U → U ≤ 6 ^ L →
      (1 / 36 : ℝ) ^ L ≤ Real.log U - Real.log V := by
    intro U V hV hVU hU
    have hVr : (0 : ℝ) < V := by exact_mod_cast hV
    have hUr : (0 : ℝ) < U := by exact_mod_cast hV.trans hVU
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (V : ℝ) / U by positivity)
    rw [Real.log_div hVr.ne' hUr.ne'] at h1
    have h2 : (1 : ℝ) / U ≤ 1 - (V : ℝ) / U := by
      rw [div_le_iff₀ hUr, sub_mul, div_mul_cancel₀ _ hUr.ne']
      have : (V : ℝ) + 1 ≤ U := by exact_mod_cast hVU
      linarith
    have h3 : (1 / 36 : ℝ) ^ L ≤ 1 / (U : ℝ) := by
      have hU' : (U : ℝ) ≤ 6 ^ L := by exact_mod_cast hU
      have h4 : (1 / 36 : ℝ) ^ L ≤ (1 / 6 : ℝ) ^ L :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) L
      calc (1 / 36 : ℝ) ^ L ≤ (1 / 6 : ℝ) ^ L := h4
        _ = 1 / 6 ^ L := by rw [one_div, inv_pow, one_div]
        _ ≤ 1 / U := one_div_le_one_div_of_le hUr hU'
    linarith
  rw [hx]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm, abs_of_nonneg]
    · exact gap B A hApos h hB6
    · have := gap B A hApos h hB6
      have : (0 : ℝ) ≤ (1 / 36 : ℝ) ^ L := by positivity
      linarith
  · rw [abs_of_nonneg]
    · exact gap A B hBpos h hA6
    · have := gap A B hBpos h hA6
      have : (0 : ℝ) ≤ (1 / 36 : ℝ) ^ L := by positivity
      linarith

/-- Distinct exponents are `36^{−L}`-separated. -/
theorem sep_w {L : ℕ} (hL : 1 ≤ L) {i j : Idx L} (hij : i ≠ j) :
    (1 / 36 : ℝ) ^ L ≤ |w i - w j| := by
  have hi1 := i.1.isLt
  have hi2 := i.2.isLt
  have hj1 := j.1.isLt
  have hj2 := j.2.isLt
  have key := sep hL (((i.1 : ℕ) : ℤ) - ((j.1 : ℕ) : ℤ)) (((i.2 : ℕ) : ℤ) - ((j.2 : ℕ) : ℤ))
    (by
      by_contra hcon
      push Not at hcon
      apply hij
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
  have e : w i - w j = (((((i.1 : ℕ) : ℤ) - ((j.1 : ℕ) : ℤ) : ℤ)) : ℝ) * Real.log 2 +
      (((((i.2 : ℕ) : ℤ) - ((j.2 : ℕ) : ℤ) : ℤ)) : ℝ) * Real.log 3 := by
    unfold w; push_cast; ring
  rw [e]; exact key

end Collatz.Theory.EffectiveIrrationality.Gelfond

/-! ## Hermite interpolation and a higher-order Schwarz bound. -/

namespace Collatz.Theory.EffectiveIrrationality.Gelfond

open Finset Complex

section Hermite
open Polynomial

/-- Taylor polynomial of the data `D l ·` at the node `l`, of degree `k`. -/
noncomputable def hermTaylor (D : ℕ → ℕ → ℂ) (l k : ℕ) : ℂ[X] :=
  ∑ t ∈ range (k + 1), C (D l t / (t.factorial : ℂ)) * (X - C (l : ℂ)) ^ t

/-- Confluent interpolant (Neville recursion) for the node window `i, …, i+k` of the node
sequence `j ↦ j / M`. -/
noncomputable def hermQ (M : ℕ) (D : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ[X]
  | i, 0 => hermTaylor D (i / M) 0
  | i, k + 1 =>
    if i / M = (i + k + 1) / M then hermTaylor D (i / M) (k + 1)
    else C ((((i + k + 1) / M : ℕ) : ℂ) - ((i / M : ℕ) : ℂ))⁻¹ *
      ((X - C ((i / M : ℕ) : ℂ)) * hermQ M D (i + 1) k -
        (X - C (((i + k + 1) / M : ℕ) : ℂ)) * hermQ M D i k)

/-- Multiplicity of the node `l` in the window `i, …, i+k`. -/
def hermMu (M l i k : ℕ) : ℕ := ∑ t ∈ range (k + 1), if (i + t) / M = l then 1 else 0

theorem hermTaylor_jet (D : ℕ → ℕ → ℂ) (l k m : ℕ) (hm : m ≤ k) :
    (derivative^[m] (hermTaylor D l k)).eval (l : ℂ) = D l m := by
  unfold hermTaylor
  rw [iterate_derivative_sum, eval_finsetSum]
  have : ∀ t ∈ range (k + 1), (derivative^[m] (C (D l t / (t.factorial : ℂ)) *
      (X - C (l : ℂ)) ^ t)).eval (l : ℂ) = if t = m then D l m else 0 := by
    intro t _
    rw [iterate_derivative_C_mul, iterate_derivative_X_sub_pow]
    simp only [eval_mul, eval_C, eval_natCast, eval_pow, eval_sub, eval_X, sub_self, nsmul_eq_mul]
    by_cases htm : t = m
    · subst htm
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, ite_true]
      have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
      field_simp
    · rw [ite_eq_right htm]
      rcases lt_or_gt_of_ne htm with h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
      · rw [zero_pow (by omega)]; simp
  rw [sum_congr rfl this, sum_ite_eq' (range (k + 1)) m, ite_eq_left (mem_range.mpr (by omega))]

theorem hermLeib (Q : ℂ[X]) (a l : ℂ) (m : ℕ) :
    (derivative^[m] ((X - C a) * Q)).eval l =
      (l - a) * (derivative^[m] Q).eval l + (m : ℂ) * (derivative^[m - 1] Q).eval l := by
  have e : (X - C a) * Q = Q * X - C a * Q := by ring
  rw [e, iterate_derivative_sub, iterate_derivative_mul_X, iterate_derivative_C_mul]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_natCast, nsmul_eq_mul]
  ring

theorem hermMu_succ_right (M l i k : ℕ) :
    hermMu M l i (k + 1) = hermMu M l i k + if (i + k + 1) / M = l then 1 else 0 := by
  unfold hermMu
  rw [sum_range_succ _ (k + 1)]
  simp [add_assoc]

theorem hermMu_succ_left (M l i k : ℕ) :
    hermMu M l i (k + 1) = hermMu M l (i + 1) k + if i / M = l then 1 else 0 := by
  unfold hermMu
  rw [sum_range_succ' _ (k + 1)]
  simp only [add_zero]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [show i + (t + 1) = i + 1 + t by ring]

theorem hermQ_jet (M : ℕ) (D : ℕ → ℕ → ℂ) :
    ∀ k i l m, m < hermMu M l i k →
      (derivative^[m] (hermQ M D i k)).eval (l : ℂ) = D l m := by
  intro k
  induction k with
  | zero =>
    intro i l m hm
    simp only [hermMu, zero_add, range_one, sum_singleton, add_zero] at hm
    split_ifs at hm with hl
    · have hm0 : m = 0 := by omega
      subst hm0; subst hl
      exact hermTaylor_jet D _ 0 0 le_rfl
    · omega
  | succ k ih =>
    intro i l m hm
    unfold hermQ
    split_ifs with he
    · -- equal ends
      have hall : ∀ t ≤ k + 1, (i + t) / M = i / M := by
        intro t ht
        refine le_antisymm ?_ (Nat.div_le_div_right (by omega))
        rw [he]; exact Nat.div_le_div_right (by omega)
      have hmu : hermMu M l i (k + 1) = if i / M = l then k + 2 else 0 := by
        unfold hermMu
        rw [sum_congr rfl (g := fun _ => if i / M = l then 1 else 0)]
        · simp
        · intro t ht
          rw [hall t (by have := mem_range.mp ht; omega)]
      rw [hmu] at hm
      split_ifs at hm with hl
      · subst hl
        exact hermTaylor_jet D _ _ m (by omega)
      · omega
    · -- Neville step
      set ia := i / M with hia
      set ib := (i + k + 1) / M with hib
      have hδ : (ib : ℂ) - (ia : ℂ) ≠ 0 := by
        intro h0
        exact he (by exact_mod_cast (sub_eq_zero.mp h0).symm)
      have hR := hermMu_succ_right M l i k
      have hL := hermMu_succ_left M l i k
      rw [← hib] at hR
      rw [← hia] at hL
      rw [iterate_derivative_C_mul, eval_mul, iterate_derivative_sub, eval_sub,
        hermLeib, hermLeib]
      simp only [eval_C]
      -- known values
      have F1 : ((l : ℂ) - (ia : ℂ)) * (derivative^[m] (hermQ M D (i + 1) k)).eval (l : ℂ) =
          ((l : ℂ) - (ia : ℂ)) * D l m := by
        by_cases hl : ia = l
        · rw [hl]; simp
        · rw [ih (i + 1) l m (by rw [ite_eq_right hl] at hL; omega)]
      have F2 : ((l : ℂ) - (ib : ℂ)) * (derivative^[m] (hermQ M D i k)).eval (l : ℂ) =
          ((l : ℂ) - (ib : ℂ)) * D l m := by
        by_cases hl : ib = l
        · rw [hl]; simp
        · rw [ih i l m (by rw [ite_eq_right hl] at hR; omega)]
      have F3 : (m : ℂ) * (derivative^[m - 1] (hermQ M D (i + 1) k)).eval (l : ℂ) =
          (m : ℂ) * D l (m - 1) := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp
        · rw [ih (i + 1) l (m - 1) (by
            have : (if ia = l then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega)]
      have F4 : (m : ℂ) * (derivative^[m - 1] (hermQ M D i k)).eval (l : ℂ) =
          (m : ℂ) * D l (m - 1) := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp
        · rw [ih i l (m - 1) (by
            have : (if ib = l then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega)]
      rw [F1, F2, F3, F4]
      field_simp
      ring

theorem hermTaylor_bound (D : ℕ → ℕ → ℂ) {ε : ℝ} (M h l k : ℕ) (hl : l < h) (hk : k < M)
    (hD : ∀ l < h, ∀ m < M, ‖D l m‖ ≤ ε) (hε : 0 ≤ ε) (z : ℂ) (hr : 1 ≤ ‖z‖ + h) :
    ‖(hermTaylor D l k).eval z‖ ≤ ε * (k + 1) * (2 * (‖z‖ + h)) ^ k := by
  set r : ℝ := ‖z‖ + h with hrdef
  unfold hermTaylor
  rw [eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  have hzl : ‖z - (l : ℂ)‖ ≤ r := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast]
    have : (l : ℝ) ≤ h := by exact_mod_cast hl.le
    linarith
  have hterm : ∀ t ∈ range (k + 1), ‖(C (D l t / (t.factorial : ℂ)) *
      (X - C (l : ℂ)) ^ t).eval z‖ ≤ ε * (2 * r) ^ k := by
    intro t ht
    have htk : t ≤ k := by have := mem_range.mp ht; omega
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, norm_mul, norm_pow, norm_div,
      Complex.norm_natCast]
    have hfac : (1 : ℝ) ≤ t.factorial := by exact_mod_cast t.factorial_pos
    have h1 : ‖D l t‖ / (t.factorial : ℝ) ≤ ε :=
      (div_le_self (norm_nonneg _) hfac).trans (hD l hl t (by omega))
    have h2 : ‖z - (l : ℂ)‖ ^ t ≤ (2 * r) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) hzl t).trans
        ((pow_le_pow_right₀ hr htk).trans (pow_le_pow_left₀ (by linarith) (by linarith) k))
    exact mul_le_mul h1 h2 (by positivity) hε
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [card_range, nsmul_eq_mul]
  push_cast
  linarith

theorem hermQ_bound (M h : ℕ) (hM : 1 ≤ M) (D : ℕ → ℕ → ℂ) {ε : ℝ}
    (hD : ∀ l < h, ∀ m < M, ‖D l m‖ ≤ ε) (hε : 0 ≤ ε) (z : ℂ) (hr : 1 ≤ ‖z‖ + h) :
    ∀ k i, i + k < h * M → ‖(hermQ M D i k).eval z‖ ≤ ε * (k + 1) * (2 * (‖z‖ + h)) ^ k := by
  set r : ℝ := ‖z‖ + h with hrdef
  have hM0 : 0 < M := hM
  have hlt : ∀ j, j < h * M → j / M < h := fun j hj => (Nat.div_lt_iff_lt_mul hM0).mpr hj
  have hzn : ∀ j, j < h → ‖z - (j : ℂ)‖ ≤ r := by
    intro j hj
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast]
    have : (j : ℝ) ≤ h := by exact_mod_cast hj.le
    linarith
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [hermQ]
    have := hermTaylor_bound D M h (i / M) 0 (hlt i (by omega)) hM0 hD hε z hr
    simpa using this
  | succ k ih =>
    intro i hi
    unfold hermQ
    split_ifs with he
    · have hkM : k + 1 < M := by
        have h1 : (i + (k + 1)) / M < i / M + 1 := by rw [show i + (k + 1) = i + k + 1 by ring, ← he]; omega
        rw [Nat.div_lt_iff_lt_mul hM0] at h1
        have h2 : i / M * M ≤ i := Nat.div_mul_le_self i M
        have h3 : (i / M + 1) * M = i / M * M + M := by ring
        omega
      have := hermTaylor_bound D M h (i / M) (k + 1) (hlt i (by omega)) hkM hD hε z hr
      simpa using this
    · have hmono : i / M ≤ (i + k + 1) / M := Nat.div_le_div_right (by omega)
      have hne : i / M < (i + k + 1) / M := lt_of_le_of_ne hmono he
      have hδ : ‖(((i + k + 1) / M : ℕ) : ℂ) - ((i / M : ℕ) : ℂ)‖ ≥ 1 := by
        rw [← Nat.cast_sub hmono, Complex.norm_natCast]
        exact_mod_cast Nat.sub_pos_of_lt hne
      have hδ' : ‖((((i + k + 1) / M : ℕ) : ℂ) - ((i / M : ℕ) : ℂ))⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hδ
      have B1 := ih (i + 1) (by omega)
      have B2 := ih i (by omega)
      have hza := hzn (i / M) (hlt i (by omega))
      have hzb := hzn ((i + k + 1) / M) (hlt _ (by omega))
      have hB : 0 ≤ ε * (k + 1) * (2 * r) ^ k := by positivity
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      rw [norm_mul]
      have hin : ‖(z - (((i / M : ℕ)) : ℂ)) * (hermQ M D (i + 1) k).eval z -
          (z - ((((i + k + 1) / M : ℕ)) : ℂ)) * (hermQ M D i k).eval z‖ ≤
          2 * r * (ε * (k + 1) * (2 * r) ^ k) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have := mul_le_mul hza B1 (norm_nonneg _) (by linarith)
        have := mul_le_mul hzb B2 (norm_nonneg _) (by linarith)
        nlinarith
      calc _ ≤ 1 * (2 * r * (ε * (k + 1) * (2 * r) ^ k)) :=
            mul_le_mul hδ' hin (norm_nonneg _) zero_le_one
        _ = ε * (k + 1) * (2 * r) ^ (k + 1) := by ring
        _ ≤ ε * ((k + 1 : ℕ) + 1) * (2 * r) ^ (k + 1) := by
            have : 0 ≤ ε * (2 * r) ^ (k + 1) := by positivity
            push_cast; nlinarith

theorem hermMu_count (M h l : ℕ) (hM : 0 < M) (hl : l < h) : hermMu M l 0 (h * M - 1) = M := by
  have hn : 0 < h * M := Nat.mul_pos (by omega) hM
  unfold hermMu
  rw [Nat.sub_add_cancel hn, ← Finset.card_filter]
  have : (range (h * M)).filter (fun t => (0 + t) / M = l) = Ico (l * M) (l * M + M) := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico, zero_add]
    constructor
    · rintro ⟨ht, he⟩
      have h1 := (Nat.le_div_iff_mul_le hM).mp he.ge
      have h2 := (Nat.div_lt_iff_lt_mul hM).mp (show t / M < l + 1 by omega)
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have : (l + 1) * M ≤ h * M := Nat.mul_le_mul_right _ hl
      refine ⟨by nlinarith, ?_⟩
      apply le_antisymm
      · have := (Nat.div_lt_iff_lt_mul hM).mpr (show t < (l + 1) * M by nlinarith)
        omega
      · exact (Nat.le_div_iff_mul_le hM).mpr h1
  rw [this]; simp

/-- **L4.** Hermite interpolation with a growth bound. -/
theorem hermite (h M : ℕ) (D : ℕ → ℕ → ℂ) {ε : ℝ} (hD : ∀ l < h, ∀ m < M, ‖D l m‖ ≤ ε)
    (hε : 0 ≤ ε) :
    ∃ P : Polynomial ℂ, (∀ l < h, ∀ m < M, (Polynomial.derivative^[m] P).eval (l : ℂ) = D l m) ∧
      ∀ z : ℂ, ‖P.eval z‖ ≤ ε * (h * M) * (2 * (‖z‖ + h)) ^ (h * M) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact ⟨0, by simp, by simp⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨0, by simp, by simp⟩
  have hn : 0 < h * M := Nat.mul_pos hh hM
  refine ⟨hermQ M D 0 (h * M - 1), ?_, ?_⟩
  · intro l hl m hm
    apply hermQ_jet
    rw [hermMu_count M h l hM hl]
    exact hm
  · intro z
    have hr : (1 : ℝ) ≤ ‖z‖ + h := by
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh
      linarith [norm_nonneg z]
    have hb := hermQ_bound M h hM D hD hε z hr (h * M - 1) 0 (by omega)
    have hc : ((h * M - 1 : ℕ) : ℝ) + 1 = (h : ℝ) * M := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]; push_cast; ring
    rw [hc] at hb
    refine hb.trans ?_
    have hpow : (2 * (‖z‖ + h)) ^ (h * M - 1) ≤ (2 * (‖z‖ + h)) ^ (h * M) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : 0 ≤ ε * ((h : ℝ) * M) := by positivity
    exact mul_le_mul_of_nonneg_left hpow this
end Hermite

/-- An entire function of analytic order `≥ M` at `a` is `(z-a)^M` times an entire function. -/
theorem schwarz_factor_one (a : ℂ) :
    ∀ (M : ℕ) (f : ℂ → ℂ), Differentiable ℂ f → (M : ℕ∞) ≤ analyticOrderAt f a →
      ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, f z = (z - a) ^ M * q z := by
  intro M
  induction M with
  | zero => intro f hf _; exact ⟨f, hf, fun z => by simp⟩
  | succ M ih =>
    intro f hf hord
    have hfa : f a = 0 := by
      have h1 : analyticOrderAt f a ≠ 0 := by
        intro h0; rw [h0] at hord; simp at hord
      exact (hf.analyticAt a).analyticOrderAt_ne_zero.mp h1
    have hq1 : Differentiable ℂ (dslope f a) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
    have hfq : f = (fun z => z - a) * dslope f a := by
      funext z
      have := sub_smul_dslope f a z
      simp only [hfa, sub_zero, smul_eq_mul] at this
      simp [this]
    have hord2 : (M : ℕ∞) ≤ analyticOrderAt (dslope f a) a := by
      rw [hfq, analyticOrderAt_mul (by fun_prop) (hq1.analyticAt a),
        analyticOrderAt_id_sub_const_self] at hord
      rw [add_comm] at hord
      have : (M : ℕ∞) + 1 ≤ analyticOrderAt (dslope f a) a + 1 := by
        simpa using hord
      exact (ENat.add_le_add_iff_right (by simp)).mp this
    obtain ⟨q, hq, hqe⟩ := ih _ hq1 hord2
    refine ⟨q, hq, fun z => ?_⟩
    have := congrFun hfq z
    simp only [Pi.mul_apply] at this
    rw [this, hqe z]; ring

/-- Factorization through the nodes `0, …, h-1`. -/
theorem schwarz_factor_finset (M : ℕ) : ∀ (s : Finset ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
    (∀ a ∈ s, (M : ℕ∞) ≤ analyticOrderAt f (a : ℂ)) →
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, f z = Q z * ∏ a ∈ s, (z - (a : ℂ)) ^ M := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, fun z => by simp⟩
  | insert a s has ih =>
    intro f hf hord
    obtain ⟨q, hq, hqe⟩ := schwarz_factor_one (a : ℂ) M f hf (hord a (mem_insert_self _ _))
    have hfe : f = (fun z => z - (a : ℂ)) ^ M * q := by
      funext z; simp [hqe z]
    have hord' : ∀ b ∈ s, (M : ℕ∞) ≤ analyticOrderAt q (b : ℂ) := by
      intro b hb
      have hba : (b : ℂ) ≠ (a : ℂ) := by
        intro h; exact has (by have := Nat.cast_injective h; rwa [← this])
      have := hord b (mem_insert_of_mem hb)
      rw [hfe, analyticOrderAt_mul (by fun_prop) (hq.analyticAt _),
        analyticOrderAt_pow (by fun_prop), analyticOrderAt_id_sub_const_of_ne hba] at this
      simpa using this
    obtain ⟨Q, hQ, hQe⟩ := ih q hq hord'
    refine ⟨Q, hQ, fun z => ?_⟩
    rw [hqe z, hQe z, prod_insert has]; ring

/-- **L5.** The Schwarz-type bound for an entire function with zeros of order `M` at `0..h−1`. -/
theorem schwarz {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h M : ℕ)
    (hz : ∀ l < h, ∀ m < M, iteratedDeriv m g (l : ℂ) = 0) {R S : ℝ} (hR : (h : ℝ) < R)
    (hS : ∀ ζ : ℂ, ‖ζ‖ = R → ‖g ζ‖ ≤ S) {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖g z‖ ≤ S * (∏ l ∈ range h, ‖z - (l : ℂ)‖ ^ M) / (R - h) ^ (h * M) := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hR0 : 0 < R := lt_of_le_of_lt hh0 hR
  have hRh : 0 < R - h := sub_pos.mpr hR
  obtain ⟨Q, hQ, hQe⟩ := schwarz_factor_finset M (range h) g hg (fun a ha => by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg.analyticAt _)]
    exact fun m hm => hz a (mem_range.mp ha) m hm)
  set D : ℝ := (R - h) ^ (h * M) with hD
  have hDpos : 0 < D := by positivity
  have hnormP : ∀ w : ℂ, ‖∏ a ∈ range h, (w - (a : ℂ)) ^ M‖ = ∏ a ∈ range h, ‖w - (a : ℂ)‖ ^ M := by
    intro w; simp [norm_prod, norm_pow]
  have hbd : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) R), ‖Q ζ‖ ≤ S / D := by
    intro ζ hζ
    rw [frontier_ball _ hR0.ne'] at hζ
    have hζn : ‖ζ‖ = R := by simpa using hζ
    have hlow : D ≤ ∏ a ∈ range h, ‖ζ - (a : ℂ)‖ ^ M := by
      have : ∏ a ∈ range h, (R - h) ^ M ≤ ∏ a ∈ range h, ‖ζ - (a : ℂ)‖ ^ M := by
        refine prod_le_prod₀ (fun _ _ => by positivity) (fun a ha => ?_)
        refine pow_le_pow_left₀ hRh.le ?_ M
        have h1 := norm_sub_norm_le ζ (a : ℂ)
        have h2 : ((a : ℕ) : ℝ) ≤ h := by exact_mod_cast (mem_range.mp ha).le
        simp only [Complex.norm_natCast] at h1
        linarith
      rw [prod_const, card_range, ← pow_mul, mul_comm M h] at this
      exact this
    have h1 : ‖g ζ‖ = ‖Q ζ‖ * ∏ a ∈ range h, ‖ζ - (a : ℂ)‖ ^ M := by
      rw [hQe ζ, norm_mul, hnormP]
    rw [le_div_iff₀ hDpos]
    calc ‖Q ζ‖ * D ≤ ‖Q ζ‖ * ∏ a ∈ range h, ‖ζ - (a : ℂ)‖ ^ M :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = ‖g ζ‖ := h1.symm
      _ ≤ S := hS ζ hζn
  have hmax : ‖Q z‖ ≤ S / D := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hQ.diffContOnCl hbd ?_
    rw [closure_ball _ hR0.ne']
    simpa using hzR
  rw [hQe z, norm_mul, hnormP, mul_div_right_comm, mul_comm]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hmax (by positivity)

end Collatz.Theory.EffectiveIrrationality.Gelfond

/-! ## Siegel short vector, doubling of the vanishing range and Vandermonde contradiction. -/

namespace Collatz.Theory.EffectiveIrrationality.Gelfond

open Finset

attribute [local instance] Matrix.seminormedAddCommGroup

/-- The coefficient bound from Siegel's lemma: `L² (3LK)^M 6^{L h₀}`. -/
noncomputable def siegelC (L M h0 K : ℕ) : ℝ := (L : ℝ) ^ 2 * (3 * L * K) ^ M * 6 ^ (L * h0)

/-- The bound for `|F^{(m)}(l)|` at nodes `l < h` once `Ψ` vanishes there:
`L² C · M · L δ (3L)^M 6^{L h}`. -/
noncomputable def epsAt (L M h0 K : ℕ) (δ : ℝ) (h : ℕ) : ℝ :=
  (L : ℝ) ^ 2 * siegelC L M h0 K * M * L * δ * (3 * L) ^ M * 6 ^ (L * h)

/-- The Hermite growth factor `hM (2(R + h))^{hM}` of L4. -/
noncomputable def hermB (h M : ℕ) (R : ℝ) : ℝ := (h * M : ℝ) * (2 * (R + h)) ^ (h * M)

/-- The extrapolation inequality at `h` (outer circle `16h`, inner circles of radius `1/2`). -/
def ExtIneq (L M h0 K : ℕ) (δ : ℝ) (h : ℕ) : Prop :=
  (K : ℝ) ^ M * (M.factorial : ℝ) * 2 ^ M *
      (((L : ℝ) ^ 2 * siegelC L M h0 K * Real.exp (29 * L * h) +
            epsAt L M h0 K δ h * hermB h M (16 * h)) * (1 / 7) ^ (h * M) +
        epsAt L M h0 K δ h * hermB h M (2 * h + 1)) +
    (L : ℝ) ^ 2 * siegelC L M h0 K * M * L * δ * (3 * L * K) ^ M * 6 ^ (L * (2 * h)) <
    (69 / 100 : ℝ) ^ M

/-- The bound for `|F|` on `|z| ≤ 1` after extrapolation to `H` (outer circle `20H`). -/
noncomputable def finFmax (L M h0 K : ℕ) (δ : ℝ) (H : ℕ) : ℝ :=
  ((L : ℝ) ^ 2 * siegelC L M h0 K * Real.exp (36 * L * H) +
      epsAt L M h0 K δ H * hermB H M (20 * H)) * (1 / 19) ^ (H * M) +
    epsAt L M h0 K δ H * hermB H M 1

/-- The final inequality: `N · (N−1)! · (9L/5)^{N(N−1)/2} · 36^{L N(N−1)/2} · N! · Fmax < 1`,
with `N = L²`. -/
def FinIneq (L M h0 K : ℕ) (δ : ℝ) (H : ℕ) : Prop :=
  ((L ^ 2 : ℕ) : ℝ) * ((L ^ 2 - 1).factorial : ℝ) *
      (9 / 5 * (L : ℝ)) ^ (L ^ 2 * (L ^ 2 - 1) / 2) * (36 : ℝ) ^ (L * (L ^ 2 * (L ^ 2 - 1) / 2)) *
      ((L ^ 2).factorial : ℝ) * finFmax L M h0 K δ H < 1

/-- Parameters and the inequalities they must satisfy. -/
structure Setup where
  p : ℕ
  K : ℕ
  L : ℕ
  M : ℕ
  h0 : ℕ
  J : ℕ
  δ : ℝ
  hK : 1 ≤ K
  hpK : K ≤ p ∧ p ≤ 2 * K
  hL : 1 ≤ L
  hM : 1 ≤ M
  hh0 : 1 ≤ h0
  hsieg : 2 * h0 * M ≤ L * L
  hδ : 0 ≤ δ
  ext : ∀ j < J, ExtIneq L M h0 K δ (h0 * 2 ^ j)
  fin : FinIneq L M h0 K δ (h0 * 2 ^ J)

/-- **L2 (Siegel).** A nonzero integer vector `c` with `Ψ(l,m) = 0` for `l < h₀`, `m < M`. -/
theorem siegel {L M h0 p K : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) (hh0 : 1 ≤ h0)
    (hS : 2 * h0 * M ≤ L * L) (hK : 1 ≤ K) (hpK : p ≤ 2 * K) :
    ∃ c : Idx L → ℤ, c ≠ 0 ∧ (∀ l < h0, ∀ m < M, Psi p K c l m = 0) ∧
      ∀ i, |(c i : ℝ)| ≤ siegelC L M h0 K := by
  classical
  let A : Matrix (Fin h0 × Fin M) (Idx L) ℤ := fun r i =>
    u p K i ^ (r.2 : ℕ) * (2 : ℤ) ^ ((i.1 : ℕ) * (r.1 : ℕ)) * (3 : ℤ) ^ ((i.2 : ℕ) * (r.1 : ℕ))
  have hcr : Fintype.card (Fin h0 × Fin M) = h0 * M := by simp
  have hcb : Fintype.card (Idx L) = L * L := by simp
  have hr0 : 0 < h0 * M := Nat.mul_pos hh0 hM
  have hn : Fintype.card (Fin h0 × Fin M) < Fintype.card (Idx L) := by
    rw [hcr, hcb]; nlinarith
  have hm : 0 < Fintype.card (Fin h0 × Fin M) := by rw [hcr]; exact hr0
  -- entry bound
  set B : ℝ := (3 * L * K : ℝ) ^ M * 6 ^ (L * h0) with hB
  have hLK : (1 : ℝ) ≤ 3 * L * K := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLK) (one_le_pow₀ (by norm_num))
  have hnorm : ‖A‖ ≤ B := by
    rw [Matrix.norm_le_iff (by linarith)]
    intro r i
    rw [Int.norm_eq_abs]
    have hu0 : 0 ≤ u p K i := by unfold u; exact Int.natCast_nonneg _
    have hu : (u p K i : ℝ) ≤ 3 * L * K := by
      simp only [u]
      push_cast
      have h1 : ((i.1 : ℕ) : ℝ) ≤ L := by exact_mod_cast i.1.isLt.le
      have h2 : ((i.2 : ℕ) : ℝ) ≤ L := by exact_mod_cast i.2.isLt.le
      have h3 : (p : ℝ) ≤ 2 * K := by exact_mod_cast hpK
      have h4 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h5 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have h6 : (0 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h7 : (0 : ℝ) ≤ ((i.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul h1 (le_refl (K : ℝ)) h4 (Nat.cast_nonneg L),
        mul_le_mul h2 h3 h5 (Nat.cast_nonneg L)]
    have hl : (r.1 : ℕ) ≤ h0 := r.1.isLt.le
    have hmM : (r.2 : ℕ) ≤ M := r.2.isLt.le
    have e1 : (|A r i| : ℝ) = (u p K i : ℝ) ^ (r.2 : ℕ) * (2 : ℝ) ^ ((i.1 : ℕ) * (r.1 : ℕ)) *
        (3 : ℝ) ^ ((i.2 : ℕ) * (r.1 : ℕ)) := by
      have : ((|A r i| : ℤ) : ℝ) = |((A r i : ℤ) : ℝ)| := by push_cast; rfl
      rw [← Int.cast_abs] at *
      simp only [A]
      push_cast
      rw [abs_of_nonneg]
      positivity
    rw [e1]
    have hp1 : (u p K i : ℝ) ^ (r.2 : ℕ) ≤ (3 * L * K : ℝ) ^ M :=
      (pow_le_pow_left₀ (by exact_mod_cast hu0) hu _).trans
        (pow_le_pow_right₀ hLK hmM)
    have i1 : (i.1 : ℕ) * (r.1 : ℕ) ≤ L * h0 := Nat.mul_le_mul i.1.isLt.le hl
    have i2 : (i.2 : ℕ) * (r.1 : ℕ) ≤ L * h0 := Nat.mul_le_mul i.2.isLt.le hl
    have hp2 : (2 : ℝ) ^ ((i.1 : ℕ) * (r.1 : ℕ)) * (3 : ℝ) ^ ((i.2 : ℕ) * (r.1 : ℕ)) ≤
        6 ^ (L * h0) := by
      calc (2 : ℝ) ^ ((i.1 : ℕ) * (r.1 : ℕ)) * (3 : ℝ) ^ ((i.2 : ℕ) * (r.1 : ℕ))
          ≤ (2 : ℝ) ^ (L * h0) * (3 : ℝ) ^ (L * h0) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) i1) (pow_le_pow_right₀ (by norm_num) i2)
              (by positivity) (by positivity)
        _ = 6 ^ (L * h0) := by rw [← mul_pow]; norm_num
    rw [hB, mul_assoc]
    exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
  obtain ⟨c, hc0, hAc, hcn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hn hm
  refine ⟨c, hc0, ?_, ?_⟩
  · intro l hl m hm'
    have := congrFun hAc (⟨l, hl⟩, ⟨m, hm'⟩)
    simp only [Matrix.mulVec, dotProduct, A, Pi.zero_apply] at this
    unfold Psi
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro i
    have hnb : (Fintype.card (Idx L) : ℝ) * max 1 ‖A‖ ≥ 1 := by
      rw [hcb]
      have : (1 : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact one_le_mul_of_one_le_of_one_le this (le_max_left _ _)
    have hnbB : (Fintype.card (Idx L) : ℝ) * max 1 ‖A‖ ≤ (L : ℝ) ^ 2 * B := by
      rw [hcb]; push_cast
      rw [sq]
      exact mul_le_mul_of_nonneg_left (max_le hB1 hnorm) (by positivity)
    have hexp : ((Fintype.card (Fin h0 × Fin M) : ℕ) : ℝ) / ((Fintype.card (Idx L) : ℕ) - (Fintype.card (Fin h0 × Fin M) : ℕ)) ≤ 1 := by
      rw [hcr, hcb]
      have : ((2 * h0 * M : ℕ) : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast hS
      have h' : (0 : ℝ) < ((h0 * M : ℕ) : ℝ) := by exact_mod_cast hr0
      push_cast at this h' ⊢
      rw [div_le_one (by nlinarith)]
      nlinarith
    have h1 : ‖c‖ ≤ (L : ℝ) ^ 2 * B := by
      refine hcn.trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le hnb hexp).trans ?_
      rw [Real.rpow_one]; exact hnbB
    have h2 : ‖c i‖ ≤ ‖c‖ := norm_le_pi_norm c i
    rw [Int.norm_eq_abs] at h2
    have : |(c i : ℝ)| ≤ (L : ℝ) ^ 2 * B := by
      exact h2.trans h1
    simpa [siegelC, hB, mul_assoc] using this

/-- `n`-th iterated derivative of a polynomial function. -/
theorem iteratedDeriv_polyEval (P : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => P.eval z) = fun z => (Polynomial.derivative^[m] P).eval z := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have : deriv (fun z : ℂ => P.eval z) = fun z => (Polynomial.derivative P).eval z := by
      funext z; simp
    rw [this, ih, Function.iterate_succ_apply]

/-- Input jets: `Ψ = 0` at `l < h`, `m < M` makes `|F^{(m)}(l)| ≤ epsAt`. -/
theorem jet_bound (S : Setup) {c : Idx S.L → ℤ}
    (hc : ∀ i, |(c i : ℝ)| ≤ siegelC S.L S.M S.h0 S.K) (hΛ : |Lam S.p S.K| ≤ S.δ) {h : ℕ}
    (hz : ∀ l < h, ∀ m < S.M, Psi S.p S.K c l m = 0) :
    ∀ l < h, ∀ m < S.M, ‖iteratedDeriv m (auxF c) (l : ℂ)‖ ≤ epsAt S.L S.M S.h0 S.K S.δ h := by
  intro l hl m hm
  have hap := approx S.hpK.2 c hc l m
  rw [hz l hl m hm] at hap
  have hK : (1 : ℝ) ≤ S.K := by exact_mod_cast S.hK
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.hL
  have hKm : (0 : ℝ) < (S.K : ℝ) ^ m := by positivity
  have hC : 0 ≤ siegelC S.L S.M S.h0 S.K := by unfold siegelC; positivity
  have hδ := S.hδ
  simp only [Int.cast_zero, mul_zero, sub_zero, norm_mul, norm_pow, Complex.norm_natCast] at hap
  have h3 : (3 * (S.L : ℝ) * S.K) ^ m = (3 * S.L) ^ m * S.K ^ m := by rw [mul_pow]
  rw [h3] at hap
  have key : ‖iteratedDeriv m (auxF c) (l : ℂ)‖ ≤
      (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * m * S.L * |Lam S.p S.K| * (3 * S.L) ^ m *
        6 ^ (S.L * l) := by
    refine le_of_mul_le_mul_left ?_ hKm
    calc _ ≤ _ := hap
      _ = _ := by ring
  refine key.trans ?_
  unfold epsAt
  have h3L : (1 : ℝ) ≤ 3 * S.L := by linarith
  have hmM : (m : ℝ) ≤ S.M := by exact_mod_cast hm.le
  have hlh : (6 : ℝ) ^ (S.L * l) ≤ (6 : ℝ) ^ (S.L * h) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hl.le)
  have hpm : (3 * (S.L : ℝ)) ^ m ≤ (3 * S.L) ^ S.M := pow_le_pow_right₀ h3L hm.le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ S.L := by linarith
  have hM0 : (0 : ℝ) ≤ S.M := by linarith
  have hA : (0 : ℝ) ≤ |Lam S.p S.K| := abs_nonneg _
  have e1 : (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * m * S.L * |Lam S.p S.K| ≤
      (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * S.M * S.L * S.δ := by
    have : (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K ≥ 0 := by positivity
    gcongr
  have e2 : (3 * (S.L : ℝ)) ^ m * 6 ^ (S.L * l) ≤ (3 * S.L) ^ S.M * 6 ^ (S.L * h) :=
    mul_le_mul hpm hlh (by positivity) (by positivity)
  have e0 : 0 ≤ (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * m * S.L * |Lam S.p S.K| := by positivity
  calc _ = ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * m * S.L * |Lam S.p S.K|) *
        ((3 * (S.L : ℝ)) ^ m * 6 ^ (S.L * l)) := by ring
    _ ≤ ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * S.M * S.L * S.δ) *
        ((3 * (S.L : ℝ)) ^ S.M * 6 ^ (S.L * h)) := mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

/-- The pointwise bound for `F` after interpolation and Schwarz. -/
theorem F_bound (S : Setup) {c : Idx S.L → ℤ}
    (hc : ∀ i, |(c i : ℝ)| ≤ siegelC S.L S.M S.h0 S.K) (hΛ : |Lam S.p S.K| ≤ S.δ) {h : ℕ}
    (hz : ∀ l < h, ∀ m < S.M, Psi S.p S.K c l m = 0) {R : ℝ} (hR : (h : ℝ) < R) {z : ℂ}
    (hzR : ‖z‖ ≤ R) :
    ‖auxF c z‖ ≤ ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (9 / 5 * S.L * R) +
        epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M R) *
        (∏ l ∈ range h, ‖z - (l : ℂ)‖ ^ S.M) / (R - h) ^ (h * S.M) +
      epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M ‖z‖ := by
  have hε : 0 ≤ epsAt S.L S.M S.h0 S.K S.δ h := by
    have := S.hδ
    unfold epsAt siegelC; positivity
  obtain ⟨P, hP1, hP2⟩ := hermite h S.M (fun l m => iteratedDeriv m (auxF c) (l : ℂ))
    (jet_bound S hc hΛ hz) hε
  have hgd : Differentiable ℂ (fun z => auxF c z - P.eval z) :=
    (differentiable_auxF c).sub P.differentiable
  have hg0 : ∀ l < h, ∀ m < S.M,
      iteratedDeriv m (fun z => auxF c z - P.eval z) (l : ℂ) = 0 := by
    intro l hl m hm
    rw [iteratedDeriv_fun_sub ((differentiable_auxF c).contDiff.contDiffAt)
      (P.differentiable.contDiff.contDiffAt), iteratedDeriv_polyEval]
    have : (Polynomial.derivative^[m] P).eval (l : ℂ) = iteratedDeriv m (auxF c) (l : ℂ) :=
      hP1 l hl m hm
    show iteratedDeriv m (auxF c) (l : ℂ) - (Polynomial.derivative^[m] P).eval (l : ℂ) = 0
    rw [this]; exact sub_self _
  have hS : ∀ ζ : ℂ, ‖ζ‖ = R → ‖auxF c ζ - P.eval ζ‖ ≤
      (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (9 / 5 * S.L * R) +
        epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M R := by
    intro ζ hζ
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have := norm_auxF_le c hc ζ
      rwa [hζ] at this
    · have := hP2 ζ
      rw [hζ] at this
      exact le_of_le_of_eq this (by unfold hermB; ring)
  have hsch : ‖auxF c z - P.eval z‖ ≤ _ := schwarz hgd h S.M hg0 hR hS hzR
  calc ‖auxF c z‖ = ‖(auxF c z - P.eval z) + P.eval z‖ := by rw [sub_add_cancel]
    _ ≤ ‖auxF c z - P.eval z‖ + ‖P.eval z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hsch (le_of_le_of_eq (hP2 z) (by unfold hermB; ring))

/-- **L6 (one extrapolation step).** -/
theorem ext_step (S : Setup) {c : Idx S.L → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ siegelC S.L S.M S.h0 S.K)
    (hΛ : |Lam S.p S.K| ≤ S.δ) {h : ℕ} (hh : S.h0 ≤ h) (hE : ExtIneq S.L S.M S.h0 S.K S.δ h)
    (hz : ∀ l < h, ∀ m < S.M, Psi S.p S.K c l m = 0) :
    ∀ l < 2 * h, ∀ m < S.M, Psi S.p S.K c l m = 0 := by
  intro l' hl' m hm
  by_contra hne
  have hh1 : 1 ≤ h := le_trans S.hh0 hh
  have hh1r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hl'r : (l' : ℝ) + 1 ≤ 2 * h := by exact_mod_cast hl'
  have hK : (1 : ℝ) ≤ S.K := by exact_mod_cast S.hK
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.hL
  have hL0 : (0 : ℝ) ≤ S.L := by linarith
  have hC : 0 ≤ siegelC S.L S.M S.h0 S.K := by unfold siegelC; positivity
  have hε : 0 ≤ epsAt S.L S.M S.h0 S.K S.δ h := by
    have := S.hδ
    unfold epsAt siegelC; positivity
  have hδ := S.hδ
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K *
        Real.exp (29 * S.L * h) + epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M (16 * h)) *
        (1 / 7) ^ (h * S.M) + epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M (2 * h + 1) :=
    ⟨_, rfl⟩
  have hB16 : 0 ≤ hermB h S.M (16 * h) := by unfold hermB; positivity
  have hB2 : 0 ≤ hermB h S.M (2 * h + 1) := by unfold hermB; positivity
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hcirc : ∀ ζ : ℂ, ζ ∈ Metric.sphere (l' : ℂ) (1 / 2) → ‖auxF c ζ‖ ≤ B := by
    intro ζ hζ
    rw [mem_sphere_iff_norm] at hζ
    have hnζ : ‖ζ‖ ≤ 2 * h + 1 / 2 := by
      have e : ζ = (ζ - l') + l' := by ring
      have := norm_add_le (ζ - (l' : ℂ)) (l' : ℂ)
      rw [← e, hζ, Complex.norm_natCast] at this
      linarith
    have hR16 : (h : ℝ) < 16 * h := by linarith
    have hnζ16 : ‖ζ‖ ≤ 16 * (h : ℝ) := by linarith
    have hFb := F_bound S hc hΛ hz hR16 hnζ16
    have hprod : ∏ l ∈ range h, ‖ζ - (l : ℂ)‖ ^ S.M ≤ ((2 * (h : ℝ)) ^ S.M) ^ h := by
      have := Finset.prod_le_prod₀ (s :=range h) (f := fun l : ℕ => ‖ζ - (l : ℂ)‖ ^ S.M)
        (g := fun _ => (2 * (h : ℝ)) ^ S.M) (fun l _ => by positivity) (by
          intro l hl
          have hl' : l < h := Finset.mem_range.mp hl
          apply pow_le_pow_left₀ (norm_nonneg _)
          have e : ζ - (l : ℂ) = (ζ - l') + (((l' : ℝ) - l : ℝ) : ℂ) := by push_cast; ring
          have h1 : ‖ζ - (l : ℂ)‖ ≤ ‖ζ - (l' : ℂ)‖ + |(l' : ℝ) - l| := by
            calc _ = ‖(ζ - (l' : ℂ)) + (((l' : ℝ) - l : ℝ) : ℂ)‖ := by rw [e]
              _ ≤ _ := by
                refine (norm_add_le _ _).trans ?_
                rw [Complex.norm_real, Real.norm_eq_abs]
          have hlr : (l : ℝ) + 1 ≤ h := by exact_mod_cast hl'
          have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          have h2 : |(l' : ℝ) - l| ≤ 2 * h - 1 := by
            rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l' : (0 : ℝ) ≤ l')]
          rw [hζ] at h1
          linarith)
      rw [Finset.prod_const, Finset.card_range] at this
      exact this
    have hden : 0 < (16 * (h : ℝ) - h) := by linarith
    have hratio : (∏ l ∈ range h, ‖ζ - (l : ℂ)‖ ^ S.M) / (16 * (h : ℝ) - h) ^ (h * S.M) ≤
        (1 / 7) ^ (h * S.M) := by
      rw [div_le_iff₀ (pow_pos hden _)]
      calc _ ≤ ((2 * (h : ℝ)) ^ S.M) ^ h := hprod
        _ = (2 * (h : ℝ)) ^ (h * S.M) := by rw [← pow_mul, mul_comm S.M h]
        _ ≤ (1 / 7) ^ (h * S.M) * (16 * (h : ℝ) - h) ^ (h * S.M) := by
          rw [← mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          linarith
    have hX0 : 0 ≤ (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (9 / 5 * S.L * (16 * h)) +
        epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M (16 * h) := by positivity
    have hXX : (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (9 / 5 * S.L * (16 * h)) +
        epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M (16 * h) ≤
        (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (29 * S.L * h) +
        epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M (16 * h) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) le_rfl
      have := mul_nonneg hL0 (by linarith : (0 : ℝ) ≤ h)
      nlinarith
    have hmono : hermB h S.M ‖ζ‖ ≤ hermB h S.M (2 * h + 1) := by
      unfold hermB
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith
    calc ‖auxF c ζ‖ ≤ _ := hFb
      _ ≤ ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (29 * S.L * h) +
        epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M (16 * h)) * (1 / 7) ^ (h * S.M) +
        epsAt S.L S.M S.h0 S.K S.δ h * hermB h S.M (2 * h + 1) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hmono hε)
          rw [mul_div_assoc]
          exact (mul_le_mul_of_nonneg_left hratio hX0).trans
            (mul_le_mul_of_nonneg_right hXX (by positivity))
      _ = B := hBdef.symm
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (l' : ℂ))
    (R := 1 / 2) (C := B) (f := auxF c) m (by norm_num) (differentiable_auxF c).diffContOnCl hcirc
  have hder : ‖iteratedDeriv m (auxF c) (l' : ℂ)‖ ≤ (S.M.factorial : ℝ) * 2 ^ S.M * B := by
    refine hcau.trans ?_
    have e : (m.factorial : ℝ) * B / (1 / 2 : ℝ) ^ m = m.factorial * 2 ^ m * B := by
      rw [one_div, inv_pow, div_inv_eq_mul]; ring
    rw [e]
    have h1 : (m.factorial : ℝ) ≤ S.M.factorial := by exact_mod_cast Nat.factorial_le hm.le
    have h2 : (2 : ℝ) ^ m ≤ 2 ^ S.M := pow_le_pow_right₀ (by norm_num) hm.le
    gcongr
  have happ := approx S.hpK.2 c hc l' m
  have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hPsi : (69 / 100 : ℝ) ^ S.M ≤ ‖((Real.log 2 : ℝ) : ℂ) ^ m * (Psi S.p S.K c l' m : ℂ)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos (by norm_num))]
    have h1 : (1 : ℝ) ≤ ‖(Psi S.p S.K c l' m : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (1 : ℤ) ≤ |Psi S.p S.K c l' m| := Int.one_le_abs hne
      exact_mod_cast this
    calc (69 / 100 : ℝ) ^ S.M ≤ (69 / 100) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm.le
      _ ≤ (Real.log 2) ^ m := pow_le_pow_left₀ (by norm_num) hl2 m
      _ = (Real.log 2) ^ m * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.log_pos (by norm_num)).le _)
  have htri : ‖((Real.log 2 : ℝ) : ℂ) ^ m * (Psi S.p S.K c l' m : ℂ)‖ ≤
      ‖(S.K : ℂ) ^ m * iteratedDeriv m (auxF c) (l' : ℂ)‖ +
        ‖(S.K : ℂ) ^ m * iteratedDeriv m (auxF c) (l' : ℂ) -
          ((Real.log 2 : ℝ) : ℂ) ^ m * (Psi S.p S.K c l' m : ℂ)‖ := by
    calc _ = ‖(S.K : ℂ) ^ m * iteratedDeriv m (auxF c) (l' : ℂ) -
          ((S.K : ℂ) ^ m * iteratedDeriv m (auxF c) (l' : ℂ) -
            ((Real.log 2 : ℝ) : ℂ) ^ m * (Psi S.p S.K c l' m : ℂ))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hA1 : ‖(S.K : ℂ) ^ m * iteratedDeriv m (auxF c) (l' : ℂ)‖ ≤
      (S.K : ℝ) ^ S.M * ((S.M.factorial : ℝ) * 2 ^ S.M * B) := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (pow_le_pow_right₀ hK hm.le) hder (norm_nonneg _) (by positivity)
  have h3LK : (1 : ℝ) ≤ 3 * S.L * S.K := by nlinarith
  have hA2 : ‖(S.K : ℂ) ^ m * iteratedDeriv m (auxF c) (l' : ℂ) -
          ((Real.log 2 : ℝ) : ℂ) ^ m * (Psi S.p S.K c l' m : ℂ)‖ ≤
      (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * S.M * S.L * S.δ * (3 * S.L * S.K) ^ S.M *
        6 ^ (S.L * (2 * h)) := by
    refine happ.trans ?_
    have hmM : (m : ℝ) ≤ S.M := by exact_mod_cast hm.le
    have hpm : (3 * (S.L : ℝ) * S.K) ^ m ≤ (3 * S.L * S.K) ^ S.M := pow_le_pow_right₀ h3LK hm.le
    have hlh : (6 : ℝ) ^ (S.L * l') ≤ (6 : ℝ) ^ (S.L * (2 * h)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hl'.le)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hA : (0 : ℝ) ≤ |Lam S.p S.K| := abs_nonneg _
    have e1 : (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * m * S.L * |Lam S.p S.K| ≤
        (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * S.M * S.L * S.δ := by
      have : (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K ≥ 0 := by positivity
      gcongr
    have e2 : (3 * (S.L : ℝ) * S.K) ^ m * 6 ^ (S.L * l') ≤
        (3 * S.L * S.K) ^ S.M * 6 ^ (S.L * (2 * h)) :=
      mul_le_mul hpm hlh (by positivity) (by positivity)
    have e0 : 0 ≤ (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * m * S.L * |Lam S.p S.K| := by
      positivity
    calc _ = ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * m * S.L * |Lam S.p S.K|) *
          ((3 * (S.L : ℝ) * S.K) ^ m * 6 ^ (S.L * l')) := by ring
      _ ≤ ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * S.M * S.L * S.δ) *
          ((3 * (S.L : ℝ) * S.K) ^ S.M * 6 ^ (S.L * (2 * h))) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = _ := by ring
  have hE' := hE
  unfold ExtIneq at hE'
  rw [← hBdef] at hE'
  have hfin : (69 / 100 : ℝ) ^ S.M < (69 / 100 : ℝ) ^ S.M := by
    calc (69 / 100 : ℝ) ^ S.M ≤ _ := hPsi
      _ ≤ _ := htri
      _ ≤ _ := add_le_add hA1 hA2
      _ < _ := by
        convert hE' using 1
        ring
  exact lt_irrefl _ hfin

/-- The extrapolation, iterated `J` times (proved from L6). -/
theorem extrapolate (S : Setup) {c : Idx S.L → ℤ}
    (hc : ∀ i, |(c i : ℝ)| ≤ siegelC S.L S.M S.h0 S.K) (hΛ : |Lam S.p S.K| ≤ S.δ)
    (h0z : ∀ l < S.h0, ∀ m < S.M, Psi S.p S.K c l m = 0) :
    ∀ j ≤ S.J, ∀ l < S.h0 * 2 ^ j, ∀ m < S.M, Psi S.p S.K c l m = 0 := by
  intro j
  induction j with
  | zero => intro _; simpa using h0z
  | succ j ih =>
    intro hj l hl m hm
    have hj' : j < S.J := by omega
    have hstep := ext_step S hc hΛ (h := S.h0 * 2 ^ j)
      (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_two_pow)) (S.ext j hj') (ih hj'.le)
    have e : S.h0 * 2 ^ (j + 1) = 2 * (S.h0 * 2 ^ j) := by ring
    rw [e] at hl
    exact hstep l hl m hm

/-- Elementary: `2^n ≤ (n+1)!`. -/
theorem two_pow_le_factorial (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n + 1)]
    nlinarith [Nat.zero_le (n * (n + 1).factorial)]

/-- Linear-algebra-free Vandermonde step. -/
theorem vander_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (c w : ι → ℝ) {B ε : ℝ}
    (hB : ∀ i, |w i| ≤ B) (N : ℕ) (hT : ∀ r < N, |∑ i, c i * w i ^ r| ≤ ε) :
    ∀ s : Finset ι, ∀ r, r + s.card < N →
      |∑ i, c i * w i ^ r * ∏ a ∈ s, (w i - w a)| ≤ (1 + B) ^ s.card * ε := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro r hr
    simpa using hT r (by simpa using hr)
  | insert a s has ih =>
    intro r hr
    rw [Finset.card_insert_of_notMem has] at hr ⊢
    have e : ∑ i, c i * w i ^ r * ∏ b ∈ insert a s, (w i - w b) =
        ∑ i, c i * w i ^ (r + 1) * ∏ b ∈ s, (w i - w b) -
          w a * ∑ i, c i * w i ^ r * ∏ b ∈ s, (w i - w b) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert has]; ring
    rw [e]
    have h1 := ih (r + 1) (by omega)
    have h2 := ih r (by omega)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a)
    calc _ ≤ |∑ i, c i * w i ^ (r + 1) * ∏ b ∈ s, (w i - w b)| +
          |w a * ∑ i, c i * w i ^ r * ∏ b ∈ s, (w i - w b)| := abs_sub _ _
      _ ≤ (1 + B) ^ s.card * ε + B * ((1 + B) ^ s.card * ε) := by
          rw [abs_mul]
          exact add_le_add h1 (mul_le_mul (hB a) h2 (abs_nonneg _) hB0)
      _ = (1 + B) ^ (s.card + 1) * ε := by ring

/-- The numerical inequality `FinIneq` implies the bound used with the Lagrange-type estimate. -/
theorem fin_arith (L : ℕ) (hL : 1 ≤ L) (Fm : ℝ) (hF : 0 ≤ Fm)
    (hfin : ((L ^ 2 : ℕ) : ℝ) * ((L ^ 2 - 1).factorial : ℝ) *
      (9 / 5 * (L : ℝ)) ^ (L ^ 2 * (L ^ 2 - 1) / 2) *
      (36 : ℝ) ^ (L * (L ^ 2 * (L ^ 2 - 1) / 2)) * ((L ^ 2).factorial : ℝ) * Fm < 1) :
    ((1 + 9 / 5 * (L : ℝ)) * 36 ^ L) ^ (L ^ 2 - 1) * (((L ^ 2).factorial : ℝ) * Fm) < 1 := by
  obtain ⟨n, hn⟩ : ∃ n, L ^ 2 = n + 1 :=
    ⟨L ^ 2 - 1, by have := pow_pos (show 0 < L from hL) 2; omega⟩
  rw [hn] at hfin ⊢
  simp only [Nat.add_sub_cancel] at hfin ⊢
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hB1 : (1 : ℝ) ≤ 9 / 5 * L := by linarith
  have hnE : n ≤ (n + 1) * n / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    rcases n with _ | n
    · simp
    · nlinarith
  have h2n : (2 : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    have := two_pow_le_factorial n
    rw [Nat.factorial_succ] at this
    exact_mod_cast this
  have hP : ((1 + 9 / 5 * (L : ℝ)) * 36 ^ L) ^ n ≤
      ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * (9 / 5 * (L : ℝ)) ^ ((n + 1) * n / 2) *
        (36 : ℝ) ^ (L * ((n + 1) * n / 2)) := by
    rw [mul_pow, ← pow_mul]
    have a1 : (1 + 9 / 5 * (L : ℝ)) ^ n ≤ 2 ^ n * (9 / 5 * (L : ℝ)) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    have a2 : (9 / 5 * (L : ℝ)) ^ n ≤ (9 / 5 * (L : ℝ)) ^ ((n + 1) * n / 2) :=
      pow_le_pow_right₀ hB1 hnE
    have a3 : (36 : ℝ) ^ (L * n) ≤ (36 : ℝ) ^ (L * ((n + 1) * n / 2)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hnE)
    calc (1 + 9 / 5 * (L : ℝ)) ^ n * (36 : ℝ) ^ (L * n)
        ≤ (2 ^ n * (9 / 5 * (L : ℝ)) ^ n) * (36 : ℝ) ^ (L * n) :=
          mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * (9 / 5 * (L : ℝ)) ^ ((n + 1) * n / 2)) *
          (36 : ℝ) ^ (L * ((n + 1) * n / 2)) := by
          refine mul_le_mul ?_ a3 (by positivity) (by positivity)
          exact mul_le_mul h2n a2 (by positivity) (by positivity)
  calc _ ≤ (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * (9 / 5 * (L : ℝ)) ^ ((n + 1) * n / 2) *
        (36 : ℝ) ^ (L * ((n + 1) * n / 2))) * (((n + 1).factorial : ℝ) * Fm) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
    _ < 1 := by
      refine lt_of_eq_of_lt ?_ hfin
      ring

/-- **L7 (final step).** -/
theorem final_step (S : Setup) {c : Idx S.L → ℤ} (hc0 : c ≠ 0)
    (hc : ∀ i, |(c i : ℝ)| ≤ siegelC S.L S.M S.h0 S.K) (hΛ : |Lam S.p S.K| ≤ S.δ)
    (hz : ∀ l < S.h0 * 2 ^ S.J, ∀ m < S.M, Psi S.p S.K c l m = 0) : False := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (funext h)
  obtain ⟨H, hH⟩ : ∃ H, H = S.h0 * 2 ^ S.J := ⟨_, rfl⟩
  rw [← hH] at hz
  have hfin := S.fin
  rw [← hH] at hfin
  have hH1 : 1 ≤ H := by
    rw [hH]; exact Nat.mul_pos S.hh0 (by positivity)
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.hL
  have hK : (1 : ℝ) ≤ S.K := by exact_mod_cast S.hK
  have hL0 : (0 : ℝ) ≤ S.L := by linarith
  have hδ := S.hδ
  have hC : 0 ≤ siegelC S.L S.M S.h0 S.K := by unfold siegelC; positivity
  have hε : 0 ≤ epsAt S.L S.M S.h0 S.K S.δ H := by
    unfold epsAt siegelC; positivity
  obtain ⟨Fm, hFm⟩ : ∃ Fm, Fm = finFmax S.L S.M S.h0 S.K S.δ H := ⟨_, rfl⟩
  have hB20 : 0 ≤ hermB H S.M (20 * H) := by unfold hermB; positivity
  have hB1' : 0 ≤ hermB H S.M 1 := by unfold hermB; positivity
  have hFm0 : 0 ≤ Fm := by
    rw [hFm]; unfold finFmax; positivity
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖auxF c ζ‖ ≤ Fm := by
    intro ζ hζ
    have hR : (H : ℝ) < 20 * H := by linarith
    have hFb := F_bound S hc hΛ hz hR (z := ζ) (by rw [hζ]; linarith)
    have e36 : (9 / 5 * (S.L : ℝ) * (20 * H)) = 36 * S.L * H := by ring
    rw [e36, hζ] at hFb
    have hprod : ∏ l ∈ range H, ‖ζ - (l : ℂ)‖ ^ S.M ≤ ((H : ℝ) ^ S.M) ^ H := by
      have := Finset.prod_le_prod₀ (s := range H) (f := fun l : ℕ => ‖ζ - (l : ℂ)‖ ^ S.M)
        (g := fun _ => (H : ℝ) ^ S.M) (fun l _ => by positivity) (by
          intro l hl
          have hl' : l < H := Finset.mem_range.mp hl
          apply pow_le_pow_left₀ (norm_nonneg _)
          have h1 : ‖ζ - (l : ℂ)‖ ≤ ‖ζ‖ + ‖(l : ℂ)‖ := norm_sub_le _ _
          rw [hζ, Complex.norm_natCast] at h1
          have hlr : (l : ℝ) + 1 ≤ H := by exact_mod_cast hl'
          linarith)
      rw [Finset.prod_const, Finset.card_range] at this
      exact this
    have hden : 0 < (20 * (H : ℝ) - H) := by linarith
    have hratio : (∏ l ∈ range H, ‖ζ - (l : ℂ)‖ ^ S.M) / (20 * (H : ℝ) - H) ^ (H * S.M) ≤
        (1 / 19) ^ (H * S.M) := by
      rw [div_le_iff₀ (pow_pos hden _)]
      calc _ ≤ ((H : ℝ) ^ S.M) ^ H := hprod
        _ = (H : ℝ) ^ (H * S.M) := by rw [← pow_mul, mul_comm S.M H]
        _ ≤ (1 / 19) ^ (H * S.M) * (20 * (H : ℝ) - H) ^ (H * S.M) := by
          rw [← mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          linarith
    have hX0 : 0 ≤ (S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (36 * S.L * H) +
        epsAt S.L S.M S.h0 S.K S.δ H * hermB H S.M (20 * H) := by positivity
    calc ‖auxF c ζ‖ ≤ _ := hFb
      _ ≤ ((S.L : ℝ) ^ 2 * siegelC S.L S.M S.h0 S.K * Real.exp (36 * S.L * H) +
        epsAt S.L S.M S.h0 S.K S.δ H * hermB H S.M (20 * H)) * (1 / 19) ^ (H * S.M) +
        epsAt S.L S.M S.h0 S.K S.δ H * hermB H S.M 1 := by
          refine add_le_add ?_ le_rfl
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hratio hX0
      _ = Fm := by rw [hFm]; rfl
  have hT : ∀ m < S.L ^ 2, |∑ i : Idx S.L, (c i : ℝ) * w i ^ m| ≤
      ((S.L ^ 2).factorial : ℝ) * Fm := by
    intro m hm
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ))
      (R := 1) (C := Fm) (f := auxF c) m one_pos (differentiable_auxF c).diffContOnCl
      (fun z hz => hcirc z (by simpa using hz))
    have e : iteratedDeriv m (auxF c) 0 = ((∑ i : Idx S.L, (c i : ℝ) * w i ^ m : ℝ) : ℂ) := by
      rw [iteratedDeriv_auxF]; push_cast; simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, one_pow, div_one] at hcau
    refine hcau.trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hm.le) hFm0
  have hB : ∀ i : Idx S.L, |w i| ≤ 9 / 5 * S.L := fun i => by
    rw [abs_of_nonneg (w_bounds i).1]; exact (w_bounds i).2
  have hcard : (Finset.univ.erase j).card = S.L ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hNpos : 0 < S.L ^ 2 := pow_pos S.hL 2
  have hvb := vander_bound (fun i : Idx S.L => (c i : ℝ)) w hB (S.L ^ 2) hT
    (Finset.univ.erase j) 0 (by rw [hcard]; omega)
  have hlhs : ∑ i : Idx S.L, (c i : ℝ) * w i ^ 0 * ∏ a ∈ Finset.univ.erase j, (w i - w a) =
      (c j : ℝ) * ∏ a ∈ Finset.univ.erase j, (w j - w a) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) (sub_self _),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hlhs, hcard, abs_mul] at hvb
  have hsep : ((1 / 36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) ≤
      |∏ a ∈ Finset.univ.erase j, (w j - w a)| := by
    rw [Finset.abs_prod]
    have := Finset.prod_le_prod₀ (s := Finset.univ.erase j) (f := fun _ => (1 / 36 : ℝ) ^ S.L)
      (g := fun a => |w j - w a|) (fun _ _ => by positivity)
      (fun a ha => sep_w S.hL (Finset.ne_of_mem_erase ha).symm)
    rw [Finset.prod_const, hcard] at this
    exact this
  have hcj : |(c j : ℝ)| * ((1 / 36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) ≤
      (1 + 9 / 5 * (S.L : ℝ)) ^ (S.L ^ 2 - 1) * (((S.L ^ 2).factorial : ℝ) * Fm) :=
    (mul_le_mul_of_nonneg_left hsep (abs_nonneg _)).trans hvb
  have hone : ((1 / 36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) * ((36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have hlt : |(c j : ℝ)| < 1 := by
    have h36 : 0 ≤ ((36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcj h36
    have hfa := fin_arith S.L S.hL Fm hFm0 (by rw [hFm]; exact hfin)
    calc |(c j : ℝ)| = |(c j : ℝ)| * (((1 / 36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) *
          ((36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1)) := by rw [hone, mul_one]
      _ = |(c j : ℝ)| * ((1 / 36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) *
          ((36 : ℝ) ^ S.L) ^ (S.L ^ 2 - 1) := by ring
      _ ≤ _ := h1
      _ = ((1 + 9 / 5 * (S.L : ℝ)) * 36 ^ S.L) ^ (S.L ^ 2 - 1) *
          (((S.L ^ 2).factorial : ℝ) * Fm) := by rw [mul_pow]; ring
      _ < 1 := hfa
  have : |c j| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at this
  exact hj (by omega)

/-- **The Gelfond contradiction.** No `Setup` is compatible with `|Λ| ≤ δ`. -/
theorem gelfond_core (S : Setup) (hΛ : |Lam S.p S.K| ≤ S.δ) : False := by
  obtain ⟨c, hc0, h0z, hc⟩ := siegel S.hL S.hM S.hh0 S.hsieg S.hK S.hpK.2
  exact final_step S hc0 hc hΛ (extrapolate S hc hΛ h0z S.J le_rfl)

end Collatz.Theory.EffectiveIrrationality.Gelfond

/-! ## Explicit Gelfond parameters for the large-denominator tail. -/

namespace Collatz.Theory.EffectiveIrrationality.Gelfond
namespace Params

set_option exponentiation.threshold 1000

open Real

/-- (a) The bit length of `K ≥ 10^100` is at least `333`. -/
theorem bitlen {K : ℕ} (hK : 10 ^ 100 ≤ K) :
    ∃ b : ℕ, 333 ≤ b ∧ 2 ^ b ≤ 2 * K ∧ K < 2 ^ b := by
  have hK0 : K ≠ 0 := by
    have : 0 < 10 ^ 100 := by norm_num
    omega
  refine ⟨Nat.log 2 K + 1, ?_, ?_, Nat.lt_pow_succ_log_self (by norm_num) K⟩
  · by_contra hcon
    have h1 : Nat.log 2 K + 1 ≤ 332 := by omega
    have h2 : K < 2 ^ 332 := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) K)
      (Nat.pow_le_pow_right (by norm_num) h1)
    have h3 : (2 : ℕ) ^ 332 < 10 ^ 100 := by norm_num
    omega
  · have := Nat.pow_log_le_self 2 hK0
    rw [pow_succ]
    omega

/-! ### Elementary bounds for `exp` -/

theorem exp_one_gt' : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

theorem exp_one_lt' : exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)

theorem exp_nat' (n : ℕ) : exp (n : ℝ) = exp 1 ^ n := by
  simp [← Real.exp_nat_mul]

theorem two_le_exp : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt']

theorem seven_le_exp2 : (7 : ℝ) ≤ exp 2 := by
  have h : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]; nlinarith [exp_one_gt']

theorem six_le_exp2 : (6 : ℝ) ≤ exp 2 := by linarith [seven_le_exp2]

theorem five_le_exp2 : (5 : ℝ) ≤ exp 2 := by linarith [seven_le_exp2]

theorem exp_neg_two_le : exp (-2) ≤ 1 / 5 := by
  rw [Real.exp_neg]
  have h := five_le_exp2
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem thirtysix_le_exp4 : (36 : ℝ) ≤ exp 4 := by
  have h : exp 4 = exp 2 * exp 2 := by rw [← Real.exp_add]; norm_num
  rw [h]; nlinarith [seven_le_exp2]

theorem exp_three_half_le : exp (3 / 2) ≤ 7 := by
  have hy : exp (3 / 2) * exp (3 / 2) = exp 1 * exp 1 * exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 := exp_one_lt'
  have h0 := Real.exp_pos 1
  have hp := Real.exp_pos (3 / 2)
  have h3 : exp 1 * exp 1 * exp 1 ≤ 2.72 * 2.72 * 2.72 := by gcongr
  by_contra hcon
  push Not at hcon
  nlinarith

theorem exp_five_half_le : exp (5 / 2) ≤ 19 := by
  have hy : exp (5 / 2) * exp (5 / 2) = exp 1 ^ 5 := by
    rw [← Real.exp_add, ← exp_nat']; norm_num
  have h1 := exp_one_lt'
  have h0 := Real.exp_pos 1
  have hp := Real.exp_pos (5 / 2)
  have h3 : exp 1 ^ 5 ≤ 2.72 ^ 5 := by gcongr
  by_contra hcon
  push Not at hcon
  nlinarith

theorem inv7_ge : (1 / 7 : ℝ) ≤ exp (-(3 / 2)) := by
  rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
  exact exp_three_half_le

theorem inv19_ge : (1 / 19 : ℝ) ≤ exp (-(5 / 2)) := by
  rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
  exact exp_five_half_le

theorem exp_neg_half_le : exp (-(1 / 2)) ≤ 69 / 100 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  nlinarith

theorem pow69_ge (M : ℕ) : exp (-((M : ℝ) / 2)) ≤ (69 / 100 : ℝ) ^ M := by
  have h : exp (-((M : ℝ) / 2)) = exp (-(1 / 2)) ^ M := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le M

theorem pow_le_exp {y a : ℝ} {n : ℕ} (hy : 0 ≤ y) (h : y ≤ exp a) :
    y ^ n ≤ exp ((n : ℝ) * a) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hy h n

theorem mul_exp_le {x y a c : ℝ} (hy : 0 ≤ y) (h1 : x ≤ exp a) (h2 : y ≤ exp c) :
    x * y ≤ exp (a + c) := by
  rw [Real.exp_add]; exact mul_le_mul h1 h2 hy (Real.exp_pos _).le

theorem le_exp_self (y : ℝ) : y ≤ exp y := by linarith [Real.add_one_le_exp y]

/-- the six-th power step -/
theorem six_step (b : ℕ) (hb : 333 ≤ b) : (b + 1) ^ 6 ≤ 2 * b ^ 6 := by
  have h : 9 * (b + 1) ≤ 10 * b := by omega
  have h2 : (9 * (b + 1)) ^ 6 ≤ (10 * b) ^ 6 := Nat.pow_le_pow_left h 6
  rw [mul_pow, mul_pow] at h2
  generalize (b + 1) ^ 6 = u at *
  generalize b ^ 6 = v at *
  norm_num at h2
  omega

/-- (c) the exact integer domination lemma (strengthened form). -/
theorem dom (b : ℕ) (hb : 333 ≤ b) : 10 ^ 15 * b ^ 6 * 2 ^ 81 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h6 := six_step n hn
    calc 10 ^ 15 * (n + 1) ^ 6 * 2 ^ 81 ≤ 10 ^ 15 * (2 * n ^ 6) * 2 ^ 81 := by gcongr
      _ = 2 * (10 ^ 15 * n ^ 6 * 2 ^ 81) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

theorem D_ge {b K : ℕ} (hb : 333 ≤ b) (h2 : 2 ^ b ≤ 2 * K) :
    10 ^ 15 * (b : ℝ) ^ 6 ≤ (K : ℝ) / 2 ^ 80 := by
  have h := dom b hb
  have h' : (10 : ℝ) ^ 15 * (b : ℝ) ^ 6 * 2 ^ 81 ≤ 2 * (K : ℝ) := by
    exact_mod_cast le_trans h h2
  rw [le_div_iff₀ (by positivity)]
  norm_num at h' ⊢
  linarith

theorem x_le_exp (x : ℝ) (hx : 333 ≤ x) : x ≤ exp (x / 10) := by
  have h := Real.pow_div_factorial_le_exp (x / 10) (by positivity) 3
  have h6 : (((3 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  have h1 : x ^ 2 ≥ 6000 := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 6000)]

theorem cx_le_exp (c x : ℝ) (_hc0 : 0 ≤ c) (hc : c ≤ 10 ^ 12) (hx : 333 ≤ x) :
    c * x ≤ exp (x / 5) := by
  have h1 : c ≤ exp (x / 10) := by
    calc c ≤ 10 ^ 12 := hc
      _ ≤ (2.7 : ℝ) ^ 33 := by norm_num
      _ ≤ exp 1 ^ 33 := pow_le_pow_left₀ (by norm_num) exp_one_gt'.le 33
      _ = exp 33 := by rw [← exp_nat']; norm_num
      _ ≤ exp (x / 10) := Real.exp_le_exp.mpr (by linarith)
  calc c * x ≤ exp (x / 10) * exp (x / 10) :=
        mul_le_mul h1 (x_le_exp x hx) (by linarith) (Real.exp_pos _).le
    _ = exp (x / 5) := by rw [← Real.exp_add]; ring_nf

theorem K_le_exp {b K : ℕ} (hK : K < 2 ^ b) : (K : ℝ) ≤ exp (b : ℝ) := by
  have h1 : (K : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hK.le
  calc (K : ℝ) ≤ (2 : ℝ) ^ b := h1
    _ ≤ exp 1 ^ b := pow_le_pow_left₀ (by norm_num) two_le_exp b
    _ = exp (b : ℝ) := by rw [exp_nat']


/-! ### Bounds on the Siegel constant, `epsAt`, the Hermite factor -/

theorem x333 {b : ℕ} (hb : 333 ≤ b) : (333 : ℝ) ≤ b := by exact_mod_cast hb

theorem siegelC_nonneg (L M h0 K : ℕ) : 0 ≤ siegelC L M h0 K := by
  unfold siegelC; positivity

theorem xpow (x : ℝ) (hx : 333 ≤ x) :
    x * 333 ≤ x ^ 2 ∧ x ^ 2 * 333 ≤ x ^ 3 ∧ x ^ 3 * 333 ≤ x ^ 4 ∧ x ^ 4 * 333 ≤ x ^ 5 ∧
      x ^ 5 * 333 ≤ x ^ 6 := by
  have h0 : 0 ≤ x := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc x * 333 ≤ x * x := by gcongr
      _ = x ^ 2 := by ring
  · calc x ^ 2 * 333 ≤ x ^ 2 * x := by gcongr
      _ = x ^ 3 := by ring
  · calc x ^ 3 * 333 ≤ x ^ 3 * x := by gcongr
      _ = x ^ 4 := by ring
  · calc x ^ 4 * 333 ≤ x ^ 4 * x := by gcongr
      _ = x ^ 5 := by ring
  · calc x ^ 5 * 333 ≤ x ^ 5 * x := by gcongr
      _ = x ^ 6 := by ring

theorem siegelC_le {b K : ℕ} (hb : 333 ≤ b) (hK : (K : ℝ) ≤ exp (b : ℝ)) :
    siegelC (400 * b) (19200 * b) (4 * b) K ≤ exp (27000 * (b : ℝ) ^ 2) := by
  have hx := x333 hb
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  unfold siegelC
  push_cast
  have h1 : (400 * (b : ℝ)) ^ 2 ≤ exp (((2 : ℕ) : ℝ) * ((b : ℝ) / 5)) :=
    pow_le_exp (by positivity) (cx_le_exp 400 b (by norm_num) (by norm_num) hx)
  have h3 : 3 * (400 * (b : ℝ)) * K ≤ exp ((b : ℝ) / 5 + b) := by
    have := cx_le_exp 1200 b (by norm_num) (by norm_num) hx
    exact mul_exp_le hK0 (by linarith) hK
  have h4 : (3 * (400 * (b : ℝ)) * K) ^ (19200 * b) ≤
      exp (((19200 * b : ℕ) : ℝ) * ((b : ℝ) / 5 + b)) := pow_le_exp (by positivity) h3
  have h5 : (6 : ℝ) ^ (400 * b * (4 * b)) ≤ exp (((400 * b * (4 * b) : ℕ) : ℝ) * 2) :=
    pow_le_exp (by norm_num) six_le_exp2
  have h6 := mul_exp_le (by positivity) (mul_exp_le (by positivity) h1 h4) h5
  refine le_trans h6 (Real.exp_le_exp.mpr ?_)
  push_cast
  nlinarith

theorem epsAt_eq (L M h0 K h : ℕ) (δ : ℝ) :
    epsAt L M h0 K δ h =
      ((L : ℝ) ^ 2 * siegelC L M h0 K * M * L * (3 * L) ^ M * 6 ^ (L * h)) * δ := by
  unfold epsAt; ring

theorem epsAt_le {b K : ℕ} (hb : 333 ≤ b) (hK : (K : ℝ) ≤ exp (b : ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ℕ) :
    epsAt (400 * b) (19200 * b) (4 * b) K δ h ≤
      exp (32000 * (b : ℝ) ^ 2 + 800 * b * h) * δ := by
  have hx := x333 hb
  have hC := siegelC_le hb hK
  have hCn := siegelC_nonneg (400 * b) (19200 * b) (4 * b) K
  rw [epsAt_eq]
  refine mul_le_mul_of_nonneg_right ?_ hδ
  push_cast
  have h1 : (400 * (b : ℝ)) ^ 2 ≤ exp (((2 : ℕ) : ℝ) * ((b : ℝ) / 5)) :=
    pow_le_exp (by positivity) (cx_le_exp 400 b (by norm_num) (by norm_num) hx)
  have h2 : 19200 * (b : ℝ) ≤ exp ((b : ℝ) / 5) := cx_le_exp 19200 b (by norm_num) (by norm_num) hx
  have h3 : 400 * (b : ℝ) ≤ exp ((b : ℝ) / 5) := cx_le_exp 400 b (by norm_num) (by norm_num) hx
  have h4 : (3 * (400 * (b : ℝ))) ^ (19200 * b) ≤ exp (((19200 * b : ℕ) : ℝ) * ((b : ℝ) / 5)) :=
    pow_le_exp (by positivity) (by
      have := cx_le_exp 1200 b (by norm_num) (by norm_num) hx
      linarith)
  have h5 : (6 : ℝ) ^ (400 * b * h) ≤ exp (((400 * b * h : ℕ) : ℝ) * 2) :=
    pow_le_exp (by norm_num) six_le_exp2
  have s1 := mul_exp_le hCn h1 hC
  have s2 := mul_exp_le (by positivity) s1 h2
  have s3 := mul_exp_le (by positivity) s2 h3
  have s4 := mul_exp_le (by positivity) s3 h4
  have s5 := mul_exp_le (by positivity) s4 h5
  refine le_trans s5 (Real.exp_le_exp.mpr ?_)
  push_cast
  nlinarith

theorem Q_le {b K : ℕ} (hb : 333 ≤ b) (hK : (K : ℝ) ≤ exp (b : ℝ)) :
    (K : ℝ) ^ (19200 * b) * (((19200 * b).factorial : ℕ) : ℝ) * 2 ^ (19200 * b) ≤
      exp (24000 * (b : ℝ) ^ 2) := by
  have hx := x333 hb
  have hf : (((19200 * b).factorial : ℕ) : ℝ) ≤ (((19200 * b : ℕ)) : ℝ) ^ (19200 * b) := by
    exact_mod_cast Nat.factorial_le_pow (19200 * b)
  have hM : (((19200 * b : ℕ)) : ℝ) ≤ exp ((b : ℝ) / 5) := by
    push_cast; exact cx_le_exp 19200 b (by norm_num) (by norm_num) hx
  have h1 : (K : ℝ) ^ (19200 * b) ≤ exp (((19200 * b : ℕ) : ℝ) * (b : ℝ)) :=
    pow_le_exp (Nat.cast_nonneg K) hK
  have h2 : (((19200 * b : ℕ)) : ℝ) ^ (19200 * b) ≤ exp (((19200 * b : ℕ) : ℝ) * ((b : ℝ) / 5)) :=
    pow_le_exp (Nat.cast_nonneg _) hM
  have h3 : (2 : ℝ) ^ (19200 * b) ≤ exp (((19200 * b : ℕ) : ℝ) * 1) :=
    pow_le_exp (by norm_num) two_le_exp
  have s1 := mul_exp_le (Nat.cast_nonneg _) h1 (le_trans hf h2)
  have s2 := mul_exp_le (by positivity) s1 h3
  refine le_trans s2 (Real.exp_le_exp.mpr ?_)
  push_cast
  nlinarith

theorem hermB_le {b h : ℕ} (hb : 333 ≤ b) (hh1 : 1 ≤ h) (hh2 : (h : ℝ) ≤ 6 * 10 ^ 9 * (b : ℝ) ^ 4)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 20 * h) :
    hermB h (19200 * b) R ≤ exp (19200 * (b : ℝ) * h + 9600 * (b : ℝ) ^ 2 * h) := by
  have hx := x333 hb
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  unfold hermB
  push_cast
  have hb42 : 2 * (R + h) ≤ exp ((b : ℝ) / 2) := by
    have hc := cx_le_exp 252000000000 b (by norm_num) (by norm_num) hx
    have hx3 : (b : ℝ) ^ 3 ≤ exp (((3 : ℕ) : ℝ) * ((b : ℝ) / 10)) :=
      pow_le_exp (by positivity) (x_le_exp b hx)
    have hm := mul_exp_le (by positivity) hc hx3
    have hq : exp ((b : ℝ) / 5 + ((3 : ℕ) : ℝ) * ((b : ℝ) / 10)) = exp ((b : ℝ) / 2) := by
      congr 1; push_cast; ring
    rw [hq] at hm
    have : 2 * (R + h) ≤ 252000000000 * (b : ℝ) * (b : ℝ) ^ 3 := by nlinarith
    linarith
  have hpow : (2 * (R + h)) ^ (h * (19200 * b)) ≤
      exp (((h * (19200 * b) : ℕ) : ℝ) * ((b : ℝ) / 2)) :=
    pow_le_exp (by positivity) hb42
  have hpre : (h : ℝ) * (19200 * (b : ℝ)) ≤ exp ((h : ℝ) * (19200 * (b : ℝ))) := le_exp_self _
  have s := mul_exp_le (by positivity) hpre hpow
  refine le_trans s (Real.exp_le_exp.mpr (le_of_eq ?_))
  push_cast
  ring

theorem hermB_nonneg (h M : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ hermB h M R := by
  unfold hermB
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)

theorem eps_herm_le {b K h : ℕ} (hb : 333 ≤ b) (hK : (K : ℝ) ≤ exp (b : ℝ)) (hh1 : 1 ≤ h)
    (hh2 : (h : ℝ) ≤ 6 * 10 ^ 9 * (b : ℝ) ^ 4) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 20 * h)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    epsAt (400 * b) (19200 * b) (4 * b) K δ h * hermB h (19200 * b) R ≤
      exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ := by
  have hx := x333 hb
  have hxp := xpow b hx
  have e := epsAt_le hb hK hδ h
  have hh := hermB_le hb hh1 hh2 hR0 hR
  have hε : 0 ≤ epsAt (400 * b) (19200 * b) (4 * b) K δ h := by
    unfold epsAt siegelC; positivity
  have hB : 0 ≤ hermB h (19200 * b) R := hermB_nonneg _ _ hR0
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  calc epsAt (400 * b) (19200 * b) (4 * b) K δ h * hermB h (19200 * b) R
      ≤ (exp (32000 * (b : ℝ) ^ 2 + 800 * b * h) * δ) *
        exp (19200 * (b : ℝ) * h + 9600 * (b : ℝ) ^ 2 * h) :=
        mul_le_mul e hh hB (by positivity)
    _ = exp (32000 * (b : ℝ) ^ 2 + 800 * b * h + (19200 * (b : ℝ) * h + 9600 * (b : ℝ) ^ 2 * h))
          * δ := by
          rw [Real.exp_add (32000 * (b : ℝ) ^ 2 + 800 * b * h)
            (19200 * (b : ℝ) * h + 9600 * (b : ℝ) ^ 2 * h)]
          ring
    _ ≤ exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hδ
        have e1 : (b : ℝ) * h ≤ (b : ℝ) * (6 * 10 ^ 9 * (b : ℝ) ^ 4) := by gcongr
        have e2 : (b : ℝ) ^ 2 * h ≤ (b : ℝ) ^ 2 * (6 * 10 ^ 9 * (b : ℝ) ^ 4) := by gcongr
        obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
        nlinarith

theorem T3_le {b K h : ℕ} (hb : 333 ≤ b) (hK : (K : ℝ) ≤ exp (b : ℝ))
    (hh2 : (h : ℝ) ≤ 6 * 10 ^ 9 * (b : ℝ) ^ 4) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((400 * b : ℕ) : ℝ) ^ 2 * siegelC (400 * b) (19200 * b) (4 * b) K * ((19200 * b : ℕ) : ℝ) *
        ((400 * b : ℕ) : ℝ) * δ * (3 * ((400 * b : ℕ) : ℝ) * K) ^ (19200 * b) *
        6 ^ (400 * b * (2 * h)) ≤ exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ := by
  have hx := x333 hb
  have hxp := xpow b hx
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hC := siegelC_le hb hK
  have hCn := siegelC_nonneg (400 * b) (19200 * b) (4 * b) K
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have key : ((400 * b : ℕ) : ℝ) ^ 2 * siegelC (400 * b) (19200 * b) (4 * b) K *
        ((19200 * b : ℕ) : ℝ) * ((400 * b : ℕ) : ℝ) * δ *
        (3 * ((400 * b : ℕ) : ℝ) * K) ^ (19200 * b) * 6 ^ (400 * b * (2 * h)) =
      (((400 * b : ℕ) : ℝ) ^ 2 * siegelC (400 * b) (19200 * b) (4 * b) K *
        ((19200 * b : ℕ) : ℝ) * ((400 * b : ℕ) : ℝ) *
        (3 * ((400 * b : ℕ) : ℝ) * K) ^ (19200 * b) * 6 ^ (400 * b * (2 * h))) * δ := by ring
  rw [key]
  refine mul_le_mul_of_nonneg_right ?_ hδ
  push_cast
  have h1 : (400 * (b : ℝ)) ^ 2 ≤ exp (((2 : ℕ) : ℝ) * ((b : ℝ) / 5)) :=
    pow_le_exp (by positivity) (cx_le_exp 400 b (by norm_num) (by norm_num) hx)
  have h2 : 19200 * (b : ℝ) ≤ exp ((b : ℝ) / 5) := cx_le_exp 19200 b (by norm_num) (by norm_num) hx
  have h3 : 400 * (b : ℝ) ≤ exp ((b : ℝ) / 5) := cx_le_exp 400 b (by norm_num) (by norm_num) hx
  have h4' : 3 * (400 * (b : ℝ)) * K ≤ exp ((b : ℝ) / 5 + b) := by
    have := cx_le_exp 1200 b (by norm_num) (by norm_num) hx
    exact mul_exp_le hK0 (by linarith) hK
  have h4 : (3 * (400 * (b : ℝ)) * K) ^ (19200 * b) ≤
      exp (((19200 * b : ℕ) : ℝ) * ((b : ℝ) / 5 + b)) := pow_le_exp (by positivity) h4'
  have h5 : (6 : ℝ) ^ (400 * b * (2 * h)) ≤ exp (((400 * b * (2 * h) : ℕ) : ℝ) * 2) :=
    pow_le_exp (by norm_num) six_le_exp2
  have s1 := mul_exp_le hCn h1 hC
  have s2 := mul_exp_le (by positivity) s1 h2
  have s3 := mul_exp_le (by positivity) s2 h3
  have s4 := mul_exp_le (by positivity) s3 h4
  have s5 := mul_exp_le (by positivity) s4 h5
  refine le_trans s5 (Real.exp_le_exp.mpr ?_)
  push_cast
  have e1 : (b : ℝ) * h ≤ (b : ℝ) * (6 * 10 ^ 9 * (b : ℝ) ^ 4) := by gcongr
  obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
  nlinarith


/-! ### The final-step prefactor and the abstract inequality shapes -/

theorem Pf_le {b L : ℕ} (hb : 333 ≤ b) (hL : L = 400 * b) :
    ((L ^ 2 : ℕ) : ℝ) * (((L ^ 2 - 1).factorial : ℕ) : ℝ) *
      (9 / 5 * (L : ℝ)) ^ (L ^ 2 * (L ^ 2 - 1) / 2) *
      (36 : ℝ) ^ (L * (L ^ 2 * (L ^ 2 - 1) / 2)) * (((L ^ 2).factorial : ℕ) : ℝ) ≤
      exp (42 * 10 ^ 12 * (b : ℝ) ^ 5) := by
  have hx := x333 hb
  have hxp := xpow b hx
  have hx0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hLr : (L : ℝ) = 400 * (b : ℝ) := by rw [hL]; push_cast; ring
  obtain ⟨N, hN⟩ : ∃ N, N = L ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨e, he⟩ : ∃ e, e = N * (N - 1) / 2 := ⟨_, rfl⟩
  rw [← he]
  have hNr : (N : ℝ) = 160000 * (b : ℝ) ^ 2 := by rw [hN]; push_cast; rw [hLr]; ring
  have heN : e ≤ N * N := by
    rw [he]; exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul le_rfl (Nat.sub_le N 1))
  have heR : (e : ℝ) ≤ 25600000000 * (b : ℝ) ^ 4 := by
    have : (e : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast heN
    rw [hNr] at this; nlinarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hNe : (N : ℝ) ≤ exp (((2 : ℕ) : ℝ) * ((b : ℝ) / 5)) := by
    have h1 := pow_le_exp (n := 2) (y := 400 * (b : ℝ)) (by positivity)
      (cx_le_exp 400 b (by norm_num) (by norm_num) hx)
    have : (N : ℝ) = (400 * (b : ℝ)) ^ 2 := by rw [hN]; push_cast; rw [hLr]
    rw [this]; exact h1
  have hf2 : ((N.factorial : ℕ) : ℝ) ≤ exp ((N : ℝ) * (((2 : ℕ) : ℝ) * ((b : ℝ) / 5))) :=
    le_trans (by exact_mod_cast Nat.factorial_le_pow N) (pow_le_exp (Nat.cast_nonneg _) hNe)
  have hf1 : (((N - 1).factorial : ℕ) : ℝ) ≤ exp ((N : ℝ) * (((2 : ℕ) : ℝ) * ((b : ℝ) / 5))) :=
    le_trans (by exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)) hf2
  have hp1 : (9 / 5 * (L : ℝ)) ^ e ≤ exp ((e : ℝ) * ((b : ℝ) / 5)) :=
    pow_le_exp (by positivity) (by
      rw [hLr]
      have := cx_le_exp 720 b (by norm_num) (by norm_num) hx
      linarith)
  have hp2 : (36 : ℝ) ^ (L * e) ≤ exp (((L * e : ℕ) : ℝ) * 4) :=
    pow_le_exp (by norm_num) thirtysix_le_exp4
  have s1 := mul_exp_le (Nat.cast_nonneg _) hNe hf1
  have s2 := mul_exp_le (by positivity) s1 hp1
  have s3 := mul_exp_le (by positivity) s2 hp2
  have s4 := mul_exp_le (Nat.cast_nonneg _) s3 hf2
  refine le_trans s4 (Real.exp_le_exp.mpr ?_)
  push_cast
  rw [hNr, hLr]
  have k1 : (b : ℝ) * e ≤ (b : ℝ) * (25600000000 * (b : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left heR hx0
  obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
  nlinarith

theorem ext_abs {Q A E eps B1 B2 w T3 P : ℝ} (hP : 0 < P)
    (h1 : Q * (A * E * w) ≤ P / 5) (h2 : Q * (eps * B1 * w) ≤ P / 5)
    (h3 : Q * (eps * B2) ≤ P / 5) (h4 : T3 ≤ P / 5) :
    Q * ((A * E + eps * B1) * w + eps * B2) + T3 < P := by
  have : Q * ((A * E + eps * B1) * w + eps * B2) =
      Q * (A * E * w) + Q * (eps * B1 * w) + Q * (eps * B2) := by ring
  rw [this]; linarith

theorem fin_abs {Pf A E eps B1 B2 w : ℝ}
    (h1 : Pf * (A * E * w) ≤ 1 / 5) (h2 : Pf * (eps * B1 * w) ≤ 1 / 5)
    (h3 : Pf * (eps * B2) ≤ 1 / 5) :
    Pf * ((A * E + eps * B1) * w + eps * B2) < 1 := by
  have : Pf * ((A * E + eps * B1) * w + eps * B2) =
      Pf * (A * E * w) + Pf * (eps * B1 * w) + Pf * (eps * B2) := by ring
  rw [this]; linarith

theorem small_of {T a : ℝ} {M : ℕ} (hT : T ≤ exp a) (ha : a ≤ -((M : ℝ) / 2) - 2) :
    T ≤ (69 / 100 : ℝ) ^ M / 5 := by
  calc T ≤ exp a := hT
    _ ≤ exp (-((M : ℝ) / 2) + -2) := Real.exp_le_exp.mpr (by linarith)
    _ = exp (-((M : ℝ) / 2)) * exp (-2) := Real.exp_add _ _
    _ ≤ (69 / 100 : ℝ) ^ M * (1 / 5) :=
        mul_le_mul (pow69_ge M) exp_neg_two_le (Real.exp_pos _).le (by positivity)
    _ = (69 / 100 : ℝ) ^ M / 5 := by ring

theorem small_one {T a : ℝ} (hT : T ≤ exp a) (ha : a ≤ -2) : T ≤ 1 / 5 :=
  le_trans hT (le_trans (Real.exp_le_exp.mpr ha) exp_neg_two_le)

theorem inv7_pow (n : ℕ) : (1 / 7 : ℝ) ^ n ≤ exp ((n : ℝ) * (-(3 / 2))) :=
  pow_le_exp (by norm_num) inv7_ge

theorem inv19_pow (n : ℕ) : (1 / 19 : ℝ) ^ n ≤ exp ((n : ℝ) * (-(5 / 2))) :=
  pow_le_exp (by norm_num) inv19_ge

theorem A_nonneg (b K : ℕ) :
    0 ≤ ((400 * b : ℕ) : ℝ) ^ 2 * siegelC (400 * b) (19200 * b) (4 * b) K :=
  mul_nonneg (by positivity) (siegelC_nonneg _ _ _ _)

theorem A_le {b K : ℕ} (hb : 333 ≤ b) (hK : (K : ℝ) ≤ exp (b : ℝ)) :
    ((400 * b : ℕ) : ℝ) ^ 2 * siegelC (400 * b) (19200 * b) (4 * b) K ≤
      exp (28000 * (b : ℝ) ^ 2) := by
  have hx := x333 hb
  have hC := siegelC_le hb hK
  have h1 : ((400 * b : ℕ) : ℝ) ^ 2 ≤ exp (((2 : ℕ) : ℝ) * ((b : ℝ) / 5)) := by
    calc ((400 * b : ℕ) : ℝ) ^ 2 = (400 * (b : ℝ)) ^ 2 := by push_cast; ring
      _ ≤ _ := pow_le_exp (by positivity) (cx_le_exp 400 b (by norm_num) (by norm_num) hx)
  have s := mul_exp_le (siegelC_nonneg _ _ _ _) h1 hC
  refine le_trans s (Real.exp_le_exp.mpr ?_)
  push_cast
  nlinarith

/-- bound `Q * T` for a delta term -/
theorem big_small {Q T δ : ℝ} {b M : ℕ} (hb : 333 ≤ b) (hM : M = 19200 * b) (_hQ0 : 0 ≤ Q)
    (hT0 : 0 ≤ T) (hQ : Q ≤ exp (24000 * (b : ℝ) ^ 2))
    (hT : T ≤ exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ) (hδ : δ ≤ exp (-(10 ^ 15 * (b : ℝ) ^ 6))) :
    Q * T ≤ (69 / 100 : ℝ) ^ M / 5 := by
  have hx := x333 hb
  have hxp := xpow b hx
  have h1 : exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ ≤
      exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * exp (-(10 ^ 15 * (b : ℝ) ^ 6)) :=
    mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le
  have h2 := mul_le_mul hQ (le_trans hT h1) hT0 (Real.exp_pos _).le
  simp only [← Real.exp_add] at h2
  refine small_of h2 ?_
  have hM' : (M : ℝ) = 19200 * (b : ℝ) := by rw [hM]; push_cast; ring
  rw [hM']
  obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
  nlinarith

theorem small_T {T δ : ℝ} {b M : ℕ} (hb : 333 ≤ b) (hM : M = 19200 * b) (_hT0 : 0 ≤ T)
    (hT : T ≤ exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ) (hδ : δ ≤ exp (-(10 ^ 15 * (b : ℝ) ^ 6))) :
    T ≤ (69 / 100 : ℝ) ^ M / 5 := by
  have hx := x333 hb
  have hxp := xpow b hx
  have h1 : exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ ≤
      exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * exp (-(10 ^ 15 * (b : ℝ) ^ 6)) :=
    mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le
  simp only [← Real.exp_add] at h1
  refine small_of (le_trans hT h1) ?_
  have hM' : (M : ℝ) = 19200 * (b : ℝ) := by rw [hM]; push_cast; ring
  rw [hM']
  obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
  nlinarith

/-! ### `ExtIneq` for every `h ∈ [4b, L⁴/10)` -/

theorem ext_ok {b K : ℕ} (hb : 333 ≤ b) (hK2 : K < 2 ^ b)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ exp (-(10 ^ 15 * (b : ℝ) ^ 6))) {h : ℕ}
    (hh1 : 4 * b ≤ h) (hh2 : 10 * h < (400 * b) ^ 4) :
    ExtIneq (400 * b) (19200 * b) (4 * b) K δ h := by
  have hx := x333 hb
  have hxp := xpow b hx
  have hK : (K : ℝ) ≤ exp (b : ℝ) := K_le_exp hK2
  have hh1R : 4 * (b : ℝ) ≤ h := by exact_mod_cast hh1
  have hhR : (h : ℝ) ≤ 6 * 10 ^ 9 * (b : ℝ) ^ 4 := by
    have : (10 : ℝ) * h < (400 * (b : ℝ)) ^ 4 := by exact_mod_cast hh2
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 4]
  have hh1' : 1 ≤ h := by omega
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hxh : (b : ℝ) * (4 * b) ≤ (b : ℝ) * h :=
    mul_le_mul_of_nonneg_left hh1R (Nat.cast_nonneg b)
  have hQ := Q_le hb hK
  have hQ0 : 0 ≤ (K : ℝ) ^ (19200 * b) * (((19200 * b).factorial : ℕ) : ℝ) * 2 ^ (19200 * b) := by
    positivity
  unfold ExtIneq
  refine ext_abs (P := (69 / 100 : ℝ) ^ (19200 * b)) (by positivity) ?_ ?_ ?_ ?_
  · -- the non-delta main term
    have hA := A_le hb hK
    have hE : exp (29 * ((400 * b : ℕ) : ℝ) * h) ≤ exp (29 * ((400 * b : ℕ) : ℝ) * h) := le_rfl
    have hw := inv7_pow (h * (19200 * b))
    have s1 := mul_exp_le (by positivity) hA hE
    have s2 := mul_exp_le (by positivity) s1 hw
    have s3 := mul_exp_le (mul_nonneg (mul_nonneg (A_nonneg b K) (Real.exp_pos _).le)
      (by positivity)) hQ s2
    refine small_of s3 ?_
    push_cast
    obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
    nlinarith
  · -- T1''
    have hε := eps_herm_le hb hK hh1' hhR (R := 16 * h) (by positivity) (by linarith)
      (δ := δ) hδ0
    have hB0 := hermB_nonneg h (19200 * b) (R := 16 * (h : ℝ)) (by positivity)
    have hε0 : 0 ≤ epsAt (400 * b) (19200 * b) (4 * b) K δ h := by
      unfold epsAt siegelC; positivity
    have hw1 : (1 / 7 : ℝ) ^ (h * (19200 * b)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hw0 : (0 : ℝ) ≤ (1 / 7 : ℝ) ^ (h * (19200 * b)) := by positivity
    have hT : epsAt (400 * b) (19200 * b) (4 * b) K δ h *
        hermB h (19200 * b) (16 * h) * (1 / 7 : ℝ) ^ (h * (19200 * b)) ≤
        exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ :=
      le_trans (mul_le_of_le_one_right (mul_nonneg hε0 hB0) hw1) hε
    exact big_small hb rfl hQ0 (mul_nonneg (mul_nonneg hε0 hB0) hw0) hQ hT hδ
  · -- T2
    have hε := eps_herm_le hb hK hh1' hhR (R := 2 * h + 1) (by positivity)
      (by have : (1 : ℝ) ≤ h := by exact_mod_cast hh1'
          linarith)
      (δ := δ) hδ0
    have hB0 := hermB_nonneg h (19200 * b) (R := 2 * (h : ℝ) + 1) (by positivity)
    have hε0 : 0 ≤ epsAt (400 * b) (19200 * b) (4 * b) K δ h := by
      unfold epsAt siegelC; positivity
    exact big_small hb rfl hQ0 (mul_nonneg hε0 hB0) hQ hε hδ
  · -- T3
    exact small_T hb rfl (by unfold siegelC; positivity) (T3_le hb hK hhR hδ0) hδ

/-! ### `FinIneq` at `H ∈ [L⁴/10, L⁴/5)` -/

theorem fin_ok {b K : ℕ} (hb : 333 ≤ b) (hK2 : K < 2 ^ b)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ exp (-(10 ^ 15 * (b : ℝ) ^ 6))) {H : ℕ}
    (hH1 : (400 * b) ^ 4 ≤ 10 * H) (hH2 : 5 * H < (400 * b) ^ 4) :
    FinIneq (400 * b) (19200 * b) (4 * b) K δ H := by
  have hx := x333 hb
  have hxp := xpow b hx
  have hx0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hK : (K : ℝ) ≤ exp (b : ℝ) := K_le_exp hK2
  have hH1R : (2.56 * 10 ^ 9) * (b : ℝ) ^ 4 ≤ H := by
    have : (400 * (b : ℝ)) ^ 4 ≤ 10 * H := by exact_mod_cast hH1
    nlinarith
  have hH2R : (H : ℝ) ≤ 6 * 10 ^ 9 * (b : ℝ) ^ 4 := by
    have : (5 : ℝ) * H < (400 * (b : ℝ)) ^ 4 := by exact_mod_cast hH2
    nlinarith [pow_nonneg hx0 4]
  have hH1' : 1 ≤ H := by
    have : 0 < (400 * b) ^ 4 := by positivity
    omega
  have hHr1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1'
  have hHxb : (b : ℝ) * ((2.56 * 10 ^ 9) * (b : ℝ) ^ 4) ≤ (b : ℝ) * H :=
    mul_le_mul_of_nonneg_left hH1R hx0
  have hPf := Pf_le (b := b) (L := 400 * b) hb rfl
  unfold FinIneq finFmax
  refine fin_abs ?_ ?_ ?_
  · -- main term
    have hA := A_le hb hK
    have hE : exp (36 * ((400 * b : ℕ) : ℝ) * H) ≤ exp (36 * ((400 * b : ℕ) : ℝ) * H) := le_rfl
    have hw := inv19_pow (H * (19200 * b))
    have s1 := mul_exp_le (by positivity) hA hE
    have s2 := mul_exp_le (by positivity) s1 hw
    have s3 := mul_exp_le (mul_nonneg (mul_nonneg (A_nonneg b K) (Real.exp_pos _).le)
      (by positivity)) hPf s2
    refine small_one s3 ?_
    push_cast
    obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
    nlinarith
  · -- delta term with B(H, M, 20 H)
    have hε := eps_herm_le hb hK hH1' hH2R (R := 20 * H) (by positivity) le_rfl
      (δ := δ) hδ0
    have hB0 := hermB_nonneg H (19200 * b) (R := 20 * (H : ℝ)) (by positivity)
    have hε0 : 0 ≤ epsAt (400 * b) (19200 * b) (4 * b) K δ H := by
      unfold epsAt siegelC; positivity
    have hw1 : (1 / 19 : ℝ) ^ (H * (19200 * b)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hT : epsAt (400 * b) (19200 * b) (4 * b) K δ H *
        hermB H (19200 * b) (20 * H) * (1 / 19 : ℝ) ^ (H * (19200 * b)) ≤
        exp (8 * 10 ^ 13 * (b : ℝ) ^ 6) * δ :=
      le_trans (mul_le_of_le_one_right (mul_nonneg hε0 hB0) hw1) hε
    have h1 := mul_le_mul hPf (le_trans hT (mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le))
      (mul_nonneg (mul_nonneg hε0 hB0) (by positivity)) (Real.exp_pos _).le
    simp only [← Real.exp_add] at h1
    refine small_one h1 ?_
    obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
    nlinarith
  · -- delta term with B(H, M, 1)
    have hε := eps_herm_le hb hK hH1' hH2R (R := 1) (by norm_num) (by linarith)
      (δ := δ) hδ0
    have hB0 := hermB_nonneg H (19200 * b) (R := 1) (by norm_num)
    have hε0 : 0 ≤ epsAt (400 * b) (19200 * b) (4 * b) K δ H := by
      unfold epsAt siegelC; positivity
    have h1 := mul_le_mul hPf (le_trans hε (mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le))
      (mul_nonneg hε0 hB0) (Real.exp_pos _).le
    simp only [← Real.exp_add] at h1
    refine small_one h1 ?_
    obtain ⟨p1, p2, p3, p4, p5⟩ := hxp
    nlinarith

/-! ### Choice of `J` and assembly of `Setup` -/

theorem exists_J (b : ℕ) (hb : 333 ≤ b) :
    ∃ J : ℕ, 0 < J ∧ (400 * b) ^ 4 ≤ 10 * (4 * b * 2 ^ J) ∧
      ∀ j < J, 10 * (4 * b * 2 ^ j) < (400 * b) ^ 4 := by
  classical
  have hex : ∃ J : ℕ, (400 * b) ^ 4 ≤ 10 * (4 * b * 2 ^ J) := by
    refine ⟨(400 * b) ^ 4, ?_⟩
    have h1 : (400 * b) ^ 4 < 2 ^ ((400 * b) ^ 4) := Nat.lt_two_pow_self
    have h2 : 2 ^ ((400 * b) ^ 4) ≤ 10 * (4 * b * 2 ^ ((400 * b) ^ 4)) := by
      have hb1 : 1 ≤ 10 * (4 * b) := by omega
      calc 2 ^ ((400 * b) ^ 4) = 1 * 2 ^ ((400 * b) ^ 4) := by ring
        _ ≤ (10 * (4 * b)) * 2 ^ ((400 * b) ^ 4) := Nat.mul_le_mul_right _ hb1
        _ = 10 * (4 * b * 2 ^ ((400 * b) ^ 4)) := by ring
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra hcon
    have h0 : Nat.find hex = 0 := by omega
    have hs := Nat.find_spec hex
    rw [h0] at hs
    have h4 : 400 * b ≤ (400 * b) ^ 4 := Nat.le_self_pow (by norm_num) _
    simp at hs
    omega
  · intro j hj
    exact not_le.mp (Nat.find_min hex hj)

theorem setup_exists' {p K b : ℕ} (hK1 : 1 ≤ K) (hpK : K ≤ p ∧ p ≤ 2 * K)
    (hb : 333 ≤ b) (hK2 : K < 2 ^ b) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ exp (-(10 ^ 15 * (b : ℝ) ^ 6))) :
    ∃ S : Setup, S.p = p ∧ S.K = K ∧ S.δ = δ := by
  obtain ⟨J, hJ, hJ1, hJ2⟩ := exists_J b hb
  refine ⟨{ p := p, K := K, L := 400 * b, M := 19200 * b, h0 := 4 * b, J := J,
            δ := δ, hK := hK1, hpK := hpK, hL := by omega,
            hM := by omega, hh0 := by omega, hsieg := by nlinarith [Nat.zero_le (b * b)],
            hδ := hδ0, ext := ?_, fin := ?_ }, rfl, rfl, rfl⟩
  · intro j hj
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    refine ext_ok hb hK2 hδ0 hδ (h := 4 * b * 2 ^ j) ?_ (hJ2 j hj)
    calc 4 * b = 4 * b * 1 := by ring
      _ ≤ 4 * b * 2 ^ j := Nat.mul_le_mul_left _ hpow
  · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have h3 := hJ2 J' (by omega)
    refine fin_ok hb hK2 hδ0 hδ (H := 4 * b * 2 ^ (J' + 1)) hJ1 ?_
    have : 5 * (4 * b * 2 ^ (J' + 1)) = 10 * (4 * b * 2 ^ J') := by ring
    rw [this]
    exact h3

end Params
end Collatz.Theory.EffectiveIrrationality.Gelfond

/-! ## The effective large-denominator estimate. -/

namespace Collatz.Theory.EffectiveIrrationality.Gelfond

/-- The effective measure at `10^100`. -/
def EffMeasure100 : Prop :=
  ∀ p K : ℕ, 10 ^ 100 ≤ K →
    Real.exp (-((K : ℝ) / 2 ^ 80)) < |(p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|

/-- **L9.** The concrete parameters satisfy every inequality of `Setup`. -/
theorem setup_exists {p K : ℕ} (hK : 10 ^ 100 ≤ K) (hpK : K ≤ p ∧ p ≤ 2 * K) :
    ∃ S : Setup, S.p = p ∧ S.K = K ∧ S.δ = Real.exp (-((K : ℝ) / 2 ^ 80)) :=
by
  obtain ⟨b, hb, h2, hK2⟩ := Params.bitlen hK
  exact Params.setup_exists' (le_trans (by decide : 1 ≤ 10^100) hK) hpK
    hb hK2 (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg (Params.D_ge hb h2)))

/-- **L10.** The effective measure for `p log 2 − K log 3`, `K ≥ 10^100`. -/
theorem effMeasure100 : EffMeasure100 := by
  intro p K hK
  have hK1 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by norm_num)) hK
  by_contra hcon
  push Not at hcon
  have hcon' : |Lam p K| ≤ Real.exp (-((K : ℝ) / 2 ^ 80)) := hcon
  by_cases hr : K ≤ p ∧ p ≤ 2 * K
  · obtain ⟨S, hp, hK', hδ⟩ := setup_exists hK hr
    apply gelfond_core S
    rw [hp, hK', hδ]
    exact hcon'
  · have h3 := one_third_le_abs_lam_of_range (p := p) hK1 (by omega)
    have hKR : (10 : ℝ) ^ 100 ≤ K := by exact_mod_cast hK
    have hexp : Real.exp (-((K : ℝ) / 2 ^ 80)) < 1 / 3 := by
      have h1 : Real.exp (-((K : ℝ) / 2 ^ 80)) ≤ Real.exp (-2) := by
        apply Real.exp_le_exp.mpr
        have h22 : (2 : ℝ) ≤ (K : ℝ) / 2 ^ 80 := by
          rw [le_div_iff₀ (by positivity)]
          have : (2 : ℝ) * 2 ^ 80 ≤ 10 ^ 100 := by norm_num
          linarith
        linarith
      have h2 : Real.exp (-2) < 1 / 3 := by
        rw [Real.exp_neg]
        have h3 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        rw [inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
        norm_num
        linarith
      linarith
    linarith

/-- Clipping the binary digit count at 333 makes the same interpolation parameters
valid at all positive heights. Keeping the intermediate tolerance gives a
sixth power of the bit length in the exponential. -/
theorem bitLength_gap (S K : ℕ) (hK : 0 < K) :
    let b := max 333 (Nat.log 2 K + 1)
    Real.exp (-(10 ^ 15 * (b : ℝ) ^ 6)) < |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  let b := max 333 (Nat.log 2 K + 1)
  have hb : 333 ≤ b := le_max_left _ _
  have hKb : K < 2 ^ b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  by_cases hr : K ≤ S ∧ S ≤ 2 * K
  · obtain ⟨T, hS, hK', hδ⟩ := Params.setup_exists' hK hr hb hKb
      (Real.exp_pos (-(10 ^ 15 * (b : ℝ) ^ 6))).le le_rfl
    apply lt_of_not_ge
    intro h
    exact gelfond_core T (by simpa only [hS, hK', hδ, Lam] using h)
  · have h := one_third_le_abs_lam_of_range (p := S) hK (by omega)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hb6 : 1 ≤ (b : ℝ) ^ 6 := one_le_pow₀ hb1
    have hd : -(10 ^ 15 * (b : ℝ) ^ 6) ≤ -2 := by linarith
    exact (Real.exp_le_exp.mpr hd).trans_lt
      (lt_of_le_of_lt Params.exp_neg_two_le (lt_of_lt_of_le (by norm_num) h))


end Collatz.Theory.EffectiveIrrationality.Gelfond

namespace Collatz.Theory.EffectiveIrrationality

/-- A coprime approximant to a slope excludes every smaller positive denominator.
Here `u` and `v` can be any real numbers with `u > 0`. -/
theorem finite_gap_of_coprime_approximant {P Q S K : ℤ} {u v G : ℝ}
    (hc : IsCoprime Q P) (hK : 0 < K) (hKQ : K < Q) (hu : 0 < u)
    (hcal : (Q : ℝ) * G + K * |(P : ℝ) * u - Q * v| ≤ u) :
    G ≤ |(S : ℝ) * u - K * v| := by
  have hd : Q * S - P * K ≠ 0 := by
    intro h
    have hdiv : Q ∣ P * K := ⟨S, (sub_eq_zero.mp h).symm⟩
    exact (not_le.mpr hKQ) (Int.le_of_dvd hK (hc.dvd_of_dvd_mul_left hdiv))
  have hint : (1 : ℝ) ≤ |(Q : ℝ) * S - P * K| := by exact_mod_cast Int.one_le_abs hd
  have he : ((Q : ℝ) * S - P * K) * u =
      Q * ((S : ℝ) * u - K * v) - K * ((P : ℝ) * u - Q * v) := by ring
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hK.trans hKQ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hunit : u ≤ |((Q : ℝ) * S - P * K) * u| := by
    rw [abs_mul, abs_of_pos hu]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hint hu.le
  rw [he] at hunit
  have htri := hunit.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hQpos, abs_of_pos hKpos] at htri
  exact (le_of_mul_le_mul_left (by linarith : (Q : ℝ) * G ≤ Q * |(S : ℝ) * u - K * v|) hQpos)

/-- Outward rounding for a truncated logarithm, using rational arithmetic. -/
theorem log_enclose_rational {u lo hi : ℚ} {n : ℕ} (h0 : 0 ≤ u) (h1 : u < 1)
    (cert : let t := ∑ i ∈ Finset.range n, u ^ (i+1) / (i+1)
            lo ≤ t - u^(n+1)/(1-u) ∧ t + u^(n+1)/(1-u) ≤ hi) :
    (lo : ℝ) ≤ -Real.log (1 - (u : ℝ)) ∧ -Real.log (1 - (u : ℝ)) ≤ (hi : ℝ) := by
  have hp : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have hu : (u : ℝ) < 1 := by exact_mod_cast h1
  have h := Real.abs_log_sub_add_sum_range_le (x := (u : ℝ)) (by rwa [abs_of_nonneg hp]) n
  rw [abs_of_nonneg hp, abs_le] at h
  let t := ∑ i ∈ Finset.range n, u ^ (i+1) / (i+1)
  change lo ≤ t - u^(n+1)/(1-u) ∧ t + u^(n+1)/(1-u) ≤ hi at cert
  have hl : (lo : ℝ) ≤ (t : ℝ) - (u : ℝ)^(n+1)/(1-u) := by exact_mod_cast cert.1
  have hr : (t : ℝ) + (u : ℝ)^(n+1)/(1-u) ≤ (hi : ℝ) := by exact_mod_cast cert.2
  simp only [t, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one] at hl hr
  constructor <;> linarith [h.1, h.2]

private def finiteScale : ℕ := 10 ^ 212
private def floorNineEighths : ℕ :=
  11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414282588164842878782628181704689939411509028749832917
private def floor256Over243 : ℕ :=
  5211600113901401836163078705278402136654828576829477429196840775967750966451289047882784190268905639616170283477615715764414075641244535099735665924422064243000672071006464562558781476932858825027394933893642603

set_option maxRecDepth 8192 in
private theorem log_nine_eighths_enclosure :
    (floorNineEighths : ℝ) / finiteScale ≤ 2 * Real.log 3 - 3 * Real.log 2 ∧
    2 * Real.log 3 - 3 * Real.log 2 ≤ (floorNineEighths + 1 : ℝ) / finiteScale := by
  have h := log_enclose_rational (u := 1/9) (n := 230)
    (lo := (floorNineEighths : ℚ) / finiteScale)
    (hi := (floorNineEighths + 1 : ℚ) / finiteScale) (by norm_num) (by norm_num) (by decide +kernel)
  have he : 1 - ((1/9 : ℚ) : ℝ) = 2^3 / 3^2 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_add, Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 8192 in
private theorem log_256_243_enclosure :
    (floor256Over243 : ℝ) / finiteScale ≤ 8 * Real.log 2 - 5 * Real.log 3 ∧
    8 * Real.log 2 - 5 * Real.log 3 ≤ (floor256Over243 + 1 : ℝ) / finiteScale := by
  have h := log_enclose_rational (u := 13/256) (n := 170)
    (lo := (floor256Over243 : ℚ) / finiteScale)
    (hi := (floor256Over243 + 1 : ℚ) / finiteScale) (by norm_num) (by norm_num) (by decide +kernel)
  have he : 1 - ((13/256 : ℚ) : ℝ) = 3^5 / 2^8 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_add, Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2]

private def finiteP : ℤ :=
  100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787
private def finiteQ : ℤ :=
  63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171

private theorem approximant_residual_bound :
    |(finiteP : ℝ) * Real.log 2 - finiteQ * Real.log 3| ≤ 2 / 10^102 := by
  obtain ⟨a,b⟩ := log_nine_eighths_enclosure
  obtain ⟨c,d⟩ := log_256_243_enclosure
  rw [abs_le]
  norm_num [finiteP, finiteQ, finiteScale, floorNineEighths, floor256Over243] at *
  constructor <;> linarith

/-- A uniform lower bound through denominator `10^100`, for every integral
numerator of either sign. -/
theorem log_two_log_three_finite_gap (S K : ℤ) (hK : 1 ≤ K) (hmax : K ≤ 10^100) :
    1 / (10:ℝ)^101 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  apply finite_gap_of_coprime_approximant (P := finiteP) (Q := finiteQ)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by omega)
    (lt_of_le_of_lt hmax (by decide +kernel)) (Real.log_pos (by norm_num))
  have hcap : (K : ℝ) ≤ 10^100 := by exact_mod_cast hmax
  have hcoef := mul_le_mul hcap approximant_residual_bound (abs_nonneg _) (by positivity)
  have hlog : (69 : ℝ) / 100 ≤ Real.log 2 := by
    obtain ⟨a,b⟩ := log_nine_eighths_enclosure
    obtain ⟨c,d⟩ := log_256_243_enclosure
    norm_num [floorNineEighths, floor256Over243, finiteScale] at *
    linarith
  norm_num [finiteQ] at hcoef ⊢
  linarith

/-- Natural-number version with a round margin for the circuit APIs. -/
theorem finite_two_log_bound {S K : ℕ} (hk : 0 < K) (hmax : K ≤ 10^100) :
    1 / (10:ℝ)^110 ≤ |(S:ℝ) * Real.log 2 - (K:ℝ) * Real.log 3| := by
  have h := log_two_log_three_finite_gap S K (by exact_mod_cast hk) (by exact_mod_cast hmax)
  push_cast at h
  exact le_trans (by norm_num : 1 / (10:ℝ)^110 ≤ 1 / (10:ℝ)^101) h


end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

open Collatz.Wave3.TwoSidedCycles
open Collatz.Wave1.DiophantineCycles Collatz.Wave2.CycleRigidity

/-- A positive, denominator-only lower bound on the two-log form. The constant
on the first branch is supplied by a single coprime rational approximant. -/
noncomputable def circuitGapFloor (K : ℕ) : ℝ :=
  if K ≤ 10^100 then 1 / 10^110 else Real.exp (-((K : ℝ) / 2^80))

theorem circuitGapFloor_pos (K : ℕ) : 0 < circuitGapFloor K := by
  unfold circuitGapFloor
  split <;> positivity

theorem two_log_gap_lower (S K : ℕ) (hK : 0 < K) :
    circuitGapFloor K ≤ |logGap S K| := by
  unfold circuitGapFloor
  split
  · exact finite_two_log_bound hK ‹_›
  · exact (Gelfond.effMeasure100 S K (by omega)).le

/-- The Gelfond and finite-range estimates implement the Wave 3 interface. -/
theorem unconditional_linearFormBound : LinearFormBound circuitGapFloor := by
  intro S K hk h
  simpa only [abs_of_pos h] using two_log_gap_lower S K hk

set_option exponentiation.threshold 500 in
/-- For the cycle application, growth at one sixteenth of the odd count
already makes five reciprocal valley heights smaller than the gap floor. -/
theorem reciprocal_height_le_gapFloor {K N : ℕ} (hk : 10000 ≤ K)
    (height : 2 ^ (K / 16) ≤ N + 1) : 5 / (N : ℝ) ≤ circuitGapFloor K := by
  let j := K / 16 - 4
  have hj : 400 ≤ j := by dsimp [j]; omega
  have hKj : K ≤ 32 * j := by dsimp [j]; omega
  have hden : 5 * 2^j ≤ N := by
    rw [show K / 16 = j + 4 by dsimp [j]; omega, pow_add] at height
    have := Nat.one_le_two_pow (n := j)
    omega
  have hd : 5 * (2 : ℝ)^j ≤ N := by exact_mod_cast hden
  have hN : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 5 * (2 : ℝ)^j).trans_le hd
  have hfrac : 5 / (N : ℝ) ≤ 1 / (2 : ℝ)^j := by
    rwa [div_le_div_iff₀ hN (by positivity), one_mul]
  apply hfrac.trans
  unfold circuitGapFloor
  split
  · apply one_div_le_one_div_of_le (by positivity)
    exact (by exact_mod_cast (by decide : 10^110 ≤ 2^400) : (10 : ℝ)^110 ≤ 2^400).trans (pow_le_pow_right₀ (by norm_num) hj)
  · rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2 ^ j by positivity),
      ← Real.exp_neg, Real.log_pow, Real.exp_le_exp]
    have hkr : (K : ℝ) ≤ 32 * j := by exact_mod_cast hKj
    have hlog := mul_le_mul_of_nonneg_left
      (show (1/2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) j)
    linarith

end Collatz.Theory.EffectiveIrrationality

/-! ## Transitive axiom audit -/

#print axioms Collatz.Theory.EffectiveIrrationality.determinant_alternative
#print axioms Collatz.Theory.EffectiveIrrationality.determinant_unit_bound
#print axioms Collatz.Theory.EffectiveIrrationality.effective_irrationality_of_sequence
#print axioms Collatz.Theory.EffectiveIrrationality.max_abs_le_abs_sub_of_opposite
#print axioms Collatz.Theory.EffectiveIrrationality.effective_two_log_of_simultaneous
#print axioms Collatz.Theory.EffectiveIrrationality.lcmUpto_add_dvd
#print axioms Collatz.Theory.EffectiveIrrationality.lcmUpto_le_four_pow
#print axioms Collatz.Theory.EffectiveIrrationality.lcmUpto_le_const_three_pow
#print axioms Collatz.Theory.EffectiveIrrationality.lcmUpto_geometric_of_exp_one_lt
#print axioms Collatz.Theory.EffectiveIrrationality.lcmUpto_geometric_68_25
#print axioms Collatz.Theory.EffectiveIrrationality.log_two_pade_exponent_lt
#print axioms Collatz.Theory.EffectiveIrrationality.polynomial_div_integral
#print axioms Collatz.Theory.EffectiveIrrationality.polynomial_div_integral_cleared
#print axioms Collatz.Theory.EffectiveIrrationality.polynomial_shift_integral_cleared
#print axioms Collatz.Theory.EffectiveIrrationality.shiftedLegendre_integral_cleared
#print axioms Collatz.Theory.EffectiveIrrationality.affineNumerator_aeval
#print axioms Collatz.Theory.EffectiveIrrationality.polynomial_affine_integral_cleared
#print axioms Collatz.Theory.EffectiveIrrationality.shiftedLegendre_affine_integral_cleared
#print axioms Collatz.Theory.EffectiveIrrationality.shiftedLegendre_integral_eq_remainder
#print axioms Collatz.Theory.EffectiveIrrationality.laurent_integral_cleared
#print axioms Collatz.Theory.EffectiveIrrationality.laurent_power_endpoint_dvd
#print axioms Collatz.Theory.EffectiveIrrationality.padeRemainder_integer
#print axioms Collatz.Theory.EffectiveIrrationality.padeLogCoeff_le
#print axioms Collatz.Theory.EffectiveIrrationality.padeLogCoeff_mono
#print axioms Collatz.Theory.EffectiveIrrationality.padeLogCoeff_pos
#print axioms Collatz.Theory.EffectiveIrrationality.padeRemainder_le
#print axioms Collatz.Theory.EffectiveIrrationality.padeLogCoeff_le_weighted
#print axioms Collatz.Theory.EffectiveIrrationality.padeRemainder_eq_integral
#print axioms Collatz.Theory.EffectiveIrrationality.padeRemainder_positive
#print axioms Collatz.Theory.EffectiveIrrationality.padeRemainder_le_of_kernel
#print axioms Collatz.Theory.EffectiveIrrationality.pade_log_effective
#print axioms Collatz.Theory.EffectiveIrrationality.pade_log_effective_of_lcm
#print axioms Collatz.Theory.EffectiveIrrationality.effective_log_two
#print axioms Collatz.Theory.EffectiveIrrationality.padeRemainder_three_halves_le
#print axioms Collatz.Theory.EffectiveIrrationality.effective_log_three_halves
#print axioms Collatz.Theory.EffectiveIrrationality.rational_approximation_of_linear_form
#print axioms Collatz.Theory.EffectiveIrrationality.log_two_irrationality_measure_lt_463_100
#print axioms Collatz.Theory.EffectiveIrrationality.sharpKernel_abs_le
#print axioms Collatz.Theory.EffectiveIrrationality.sharp_pade_exponent_lt
#print axioms Collatz.Theory.EffectiveIrrationality.twistCoeff_le_weighted
#print axioms Collatz.Theory.EffectiveIrrationality.sharpCoeff_mono
#print axioms Collatz.Theory.EffectiveIrrationality.sharpCoeff_pos
#print axioms Collatz.Theory.EffectiveIrrationality.sharpRemainder_integer
#print axioms Collatz.Theory.EffectiveIrrationality.sharpRemainder_positive
#print axioms Collatz.Theory.EffectiveIrrationality.sharpRemainder_bound
#print axioms Collatz.Theory.EffectiveIrrationality.sharpExponent_lt
#print axioms Collatz.Theory.EffectiveIrrationality.sharpPrefactor_pos
#print axioms Collatz.Theory.EffectiveIrrationality.effective_log_two_sharp
#print axioms Collatz.Theory.EffectiveIrrationality.effective_log_two_rational
#print axioms Collatz.Theory.EffectiveIrrationality.log_three_halves_effective_exponent_lt_four
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogPolynomial_degree
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogNumerator_rescale
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogPolynomial_coeff_bound
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogCoeff_bound
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogKernel_abs_le
#print axioms Collatz.Theory.EffectiveIrrationality.twoLog_approximants
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogMoment_signs
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogMoment_abs_le
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogMomentRight_lower
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogMoment_scaled_upper
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_power_transfer
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_integer_extension
#print axioms Collatz.Theory.EffectiveIrrationality.adjacent_log_power_bound
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_power_bound
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_power_bound_int
#print axioms Collatz.Theory.EffectiveIrrationality.polynomial_linearFormBound
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_power_bound_twenty_two
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_power_bound_twenty_two_int
#print axioms Collatz.Theory.EffectiveIrrationality.polynomial_linearFormBound_twenty_two
#print axioms Collatz.Theory.EffectiveIrrationality.ratio_bound_of_two_log
#print axioms Collatz.Theory.EffectiveIrrationality.log_three_div_log_two_effective
#print axioms Collatz.Theory.EffectiveIrrationality.log_three_div_log_two_exponent_23
#print axioms Collatz.Theory.EffectiveIrrationality.reciprocal_height_le_powerFloor
#print axioms Collatz.Theory.EffectiveIrrationality.steiner_one_circuit_unconditional
#print axioms Collatz.Theory.EffectiveIrrationality.five_circuit_exclusion_unconditional
#print axioms Collatz.Theory.EffectiveIrrationality.two_circuit_exclusion_unconditional
#print axioms Collatz.Theory.EffectiveIrrationality.steiner_one_circuit_trivial
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.one_third_le_abs_lam_of_range
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.iteratedDeriv_auxF
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.differentiable_auxF
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.log2_add_log3_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.w_bounds
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.pow_diff_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.norm_auxF_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.approx
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.sep
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.sep_w
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermTaylor_jet
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermLeib
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermMu_succ_right
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermMu_succ_left
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermQ_jet
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermTaylor_bound
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermQ_bound
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermMu_count
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.hermite
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.schwarz_factor_one
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.schwarz_factor_finset
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.schwarz
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.siegel
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.iteratedDeriv_polyEval
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.jet_bound
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.F_bound
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.ext_step
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.extrapolate
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.two_pow_le_factorial
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.vander_bound
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.fin_arith
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.final_step
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.gelfond_core
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.bitlen
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exp_one_gt'
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exp_one_lt'
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exp_nat'
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.two_le_exp
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.seven_le_exp2
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.six_le_exp2
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.five_le_exp2
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exp_neg_two_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.thirtysix_le_exp4
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exp_three_half_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exp_five_half_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.inv7_ge
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.inv19_ge
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exp_neg_half_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.pow69_ge
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.pow_le_exp
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.mul_exp_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.le_exp_self
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.six_step
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.dom
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.D_ge
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.x_le_exp
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.cx_le_exp
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.K_le_exp
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.x333
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.siegelC_nonneg
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.xpow
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.siegelC_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.epsAt_eq
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.epsAt_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.Q_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.hermB_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.hermB_nonneg
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.eps_herm_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.T3_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.Pf_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.ext_abs
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.fin_abs
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.small_of
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.small_one
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.inv7_pow
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.inv19_pow
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.A_nonneg
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.A_le
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.big_small
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.small_T
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.ext_ok
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.fin_ok
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.exists_J
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.Params.setup_exists'
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.setup_exists
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.effMeasure100
#print axioms Collatz.Theory.EffectiveIrrationality.Gelfond.bitLength_gap
#print axioms Collatz.Theory.EffectiveIrrationality.finite_gap_of_coprime_approximant
#print axioms Collatz.Theory.EffectiveIrrationality.log_enclose_rational
#print axioms Collatz.Theory.EffectiveIrrationality.log_two_log_three_finite_gap
#print axioms Collatz.Theory.EffectiveIrrationality.finite_two_log_bound
#print axioms Collatz.Theory.EffectiveIrrationality.circuitGapFloor_pos
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_gap_lower
#print axioms Collatz.Theory.EffectiveIrrationality.unconditional_linearFormBound
#print axioms Collatz.Theory.EffectiveIrrationality.reciprocal_height_le_gapFloor
