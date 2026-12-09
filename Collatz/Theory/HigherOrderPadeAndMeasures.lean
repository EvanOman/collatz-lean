import Collatz.Theory.ChebyshevAndSharpPade

/-!
# Higher-order asymmetric Padé approximants, Sylvester-2310 Chebyshev bounds,
and sharp two-logarithm irrationality measures

This module sharpens both halves of `Collatz.Theory.ChebyshevAndSharpPade` (T8):

1. **Elementary Stirling sandwich and Sylvester-2310 LCM bounds:**
   An elementary derivative-based Stirling sandwich with gap `1/12`, combined
   with the period-2310 Sylvester factorial identity
   `1 + 1/6 + 1/10 + 1/2310 = 1/2 + 1/3 + 1/5 + 1/7 + 1/11`, yields coupled
   effective bounds for all `n`:
   - `Nat.lcmUpto n ≤ (29/10)^n` (improving Hanson's `3^n`),
   - `(127/50)^n ≤ Nat.lcmUpto n` for `97 ≤ n` and `(127/50)^n ≤ 5 * Nat.lcmUpto n`
     for all `n` (improving Chebyshev-30's `(49/20)^n / 4`).
2. **Exact Kummer double-carry cancellation and asymmetric `(5 : 4)` Padé separation:**
   For arbitrary `(n, b)` we prove the exact prime-power double-carry cancellation
   criterion for `padePolyQ n b`. Balancing the `(9/8)` Padé degrees at `n : b = 5 : 4`
   yields:
   - Effective moving-shift exponent `8` (`t ≤ 2^335 * M^8`, per-circuit base `√2.4390`),
     beating T8's effective `M^14` and even T8's PNT `M^9` completely effectively.
   - Multi-interval PNT moving-shift exponent `6` (`t ≤ 2^A * M^6`, per-circuit base
     `√2.4147`).
3. **Balanced `(3, 4, 6, 5)` Laurent kernel and opposite-sign two-row criterion:**
   Eliminating the lower-bound residual factor `T` via two adjacent shifted Laurent
   integrals of the positive-root kernel `(x-3)^2 (x-4)^3 (x-6)^2 (x-5) / x^4`
   yields:
   - Effective all-height bound `|S log 2 - K log 3| ≥ 1 / (10^26 * K^(107/10))`,
   - Optimal-prefactor all-height bound `|S log 2 - K log 3| ≥ log(4/3) / K^11`
     (and `1 / K^11` for `2 ≤ K`), crushing T8's `18` down to `11`,
   - Weak-PNT all-height bound `∃ C > 0, C / K^9 ≤ |S log 2 - K log 3|`.
-/

namespace Collatz.Theory.HigherOrderPadeAndMeasures

/-! ## Elementary Stirling sandwich and Sylvester-2310 LCM bounds -/

section SylvesterLCM

open Finset

private theorem log_ratio_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < 1 + t := fun t ht => by linarith [ht.1]
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < 1 - t := fun t ht => by linarith [ht.2]
  have hlogDeriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have hp := h1 t ht
    have hm := h2 t ht
    have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      convert hnum.div hden hm.ne' using 1
      field_simp [hm.ne']
      ring
    convert hq.log (div_pos hp hm).ne' using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [hp, hm]
    field_simp [hp.ne', hm.ne', hsq]
    ring
  constructor
  · let g : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have hp := h1 t ht
      have hm := h2 t ht
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [hp, hm]
      have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      convert (hlogDeriv t ht).sub h2x using 1
      field_simp [hsq]
      ring
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg t (interior_subset ht)).deriv]
        have hp := h1 t (interior_subset ht)
        have hm := h2 t (interior_subset ht)
        have hsq : 0 < 1 - t ^ 2 := by nlinarith [hp, hm]
        positivity
    have h0 := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp [g] at h0
    norm_num at h0
    linarith
  · let h : ℝ → ℝ := fun x => 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) - Real.log ((1 + x) / (1 - x))
    have hh : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt h (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
      intro t ht
      have hp := h1 t ht
      have hm := h2 t ht
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [hp, hm]
      have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hd2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).const_mul 2) using 1; ring
      have hd3 : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (-6 * t) t := by
        have h1' : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
          simpa using (hasDerivAt_pow 2 t).const_sub 1
        convert h1'.const_mul 3 using 1; ring
      have hq := hd2.div hd3 (by positivity : (3 : ℝ) * (1 - t ^ 2) ≠ 0)
      convert (hd1.add hq).sub (hlogDeriv t ht) using 1
      field_simp [hsq]
      ring
    have hmono : MonotoneOn h (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hh t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hh t (interior_subset ht)).deriv]
        have hp := h1 t (interior_subset ht)
        have hm := h2 t (interior_subset ht)
        have hsq : 0 < 1 - t ^ 2 := by nlinarith [hp, hm]
        positivity
    have h0 := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp [h] at h0
    norm_num at h0
    linarith

/-- Elementary Stirling sandwich with uniform gap `1/12` for all positive integers,
proved purely from monotonicity of `log(m!) - ((m + 1/2) log m - m)` and its
`1/(12m)`-adjusted partner. -/
theorem stirling_log_factorial_bounds {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1 / 2) * Real.log m - m + 11 / 12 ≤ Real.log (m.factorial : ℝ) ∧
      Real.log (m.factorial : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.log m - m + 1 := by
  let f : ℕ → ℝ := fun k => Real.log (k.factorial : ℝ) - (((k : ℝ) + 1 / 2) * Real.log k - k)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      f (k + 1) ≤ f k ∧ f k - 1 / (12 * (k : ℝ)) ≤ f (k + 1) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hu0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 1) := by positivity
    have hu1 : (1 : ℝ) / (2 * (k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have ⟨hlo, hhi⟩ := log_ratio_bounds hu0 hu1
    have hrat : (1 + 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) + 1)) =
        ((k : ℝ) + 1) / k := by
      have hne : (2 : ℝ) * k + 1 ≠ 0 := by linarith
      field_simp [hne, hk0.ne']
      ring
    rw [hrat, Real.log_div hk1.ne' hk0.ne'] at hlo hhi
    have hdiff : f (k + 1) - f k =
        1 - ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
      dsimp [f]
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast
      ring
    have h1 : 1 ≤ ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
      have hmul := mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ k + 1 / 2)
      have hEq : ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * k + 1))) = 1 := by
        have hne : (2 : ℝ) * k + 1 ≠ 0 := by linarith
        field_simp [hne]
      linarith
    have h2 : ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤
        1 + 1 / (12 * (k : ℝ)) - 1 / (12 * ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ k + 1 / 2)
      have hEq : ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * k + 1)) +
          2 * (1 / (2 * k + 1)) ^ 3 / (3 * (1 - (1 / (2 * k + 1)) ^ 2))) =
          1 + 1 / (12 * (k : ℝ)) - 1 / (12 * ((k : ℝ) + 1)) := by
        have hne : (2 : ℝ) * k + 1 ≠ 0 := by linarith
        have hsq : (1 : ℝ) - (1 / (2 * k + 1)) ^ 2 = 4 * k * (k + 1) / (2 * k + 1) ^ 2 := by
          field_simp [hne]; ring
        rw [hsq]
        field_simp [hne, hk0.ne', hk1.ne']
        ring
      linarith
    push_cast
    constructor <;> linarith
  have hind : ∀ k : ℕ, 1 ≤ k → 11 / 12 ≤ f k - 1 / (12 * (k : ℝ)) ∧ f k ≤ 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      dsimp [f]
      norm_num
    | succ k hk ih =>
      have ⟨hs1, hs2⟩ := hstep k hk
      exact ⟨ih.1.trans hs2, hs1.trans ih.2⟩
  have ⟨hL, hU⟩ := hind m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h12 : (0 : ℝ) ≤ 1 / (12 * (m : ℝ)) := by positivity
  dsimp [f] at hL hU
  constructor <;> linarith

/-- The periodic Sylvester-2310 floor combination. -/
private def sylvF (k : ℕ) : ℤ :=
  (k : ℤ) + (k / 6 : ℕ) + (k / 10 : ℕ) + (k / 2310 : ℕ) -
    ((k / 2 : ℕ) + (k / 3 : ℕ) + (k / 5 : ℕ) + (k / 7 : ℕ) + (k / 11 : ℕ))

private theorem sylvF_add_period (k : ℕ) : sylvF (k + 2310) = sylvF k := by
  unfold sylvF
  omega

private theorem sylvF_eq_mod (k : ℕ) : sylvF k = sylvF (k % 2310) := by
  have hdiv : k = k % 2310 + 2310 * (k / 2310) := by omega
  conv_lhs => rw [hdiv]
  generalize k / 2310 = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, sylvF_add_period, ih]

private def sylvUpperRHS (k : ℕ) : ℤ :=
  (if 1 ≤ k then 1 else 0) - (if 15 ≤ k then 1 else 0) + (if 17 ≤ k then 1 else 0) -
    (if 22 ≤ k then 1 else 0) + (if 23 ≤ k then 1 else 0) - (if 28 ≤ k then 1 else 0) +
    (if 29 ≤ k then 1 else 0) - (if 35 ≤ k then 1 else 0) - (if 616 ≤ k then 1 else 0)

private def sylvLowerRHS (k : ℕ) : ℤ :=
  (if 1 ≤ k then 1 else 0) + (if 13 ≤ k then 1 else 0) - (if 14 ≤ k then 1 else 0) +
    (if 19 ≤ k then 1 else 0) - (if 21 ≤ k then 1 else 0) + (if 31 ≤ k then 1 else 0)

private theorem sylvF_range_mod (r : ℕ) (hr : r < 2310) :
    -1 ≤ sylvF r ∧ sylvF r ≤ 2 := by
  have hcert : (List.range 2310).all (fun j => decide (-1 ≤ sylvF j ∧ sylvF j ≤ 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcert r (List.mem_range.mpr hr))

private theorem sylvF_range (k : ℕ) : -1 ≤ sylvF k ∧ sylvF k ≤ 2 := by
  rw [sylvF_eq_mod]
  exact sylvF_range_mod _ (Nat.mod_lt _ (by decide))

private theorem sylv_upper_step (k : ℕ) : sylvUpperRHS k ≤ sylvF k := by
  by_cases h : k < 2310
  · have hcert : (List.range 2310).all (fun j => decide (sylvUpperRHS j ≤ sylvF j)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hcert k (List.mem_range.mpr h))
  · have hge : 616 ≤ k := by omega
    have hr : sylvUpperRHS k = -1 := by
      unfold sylvUpperRHS
      split_ifs <;> omega
    rw [hr]
    exact (sylvF_range k).1

private theorem sylv_lower_step (k : ℕ) : sylvF k ≤ sylvLowerRHS k := by
  by_cases h : k < 2310
  · have hcert : (List.range 2310).all (fun j => decide (sylvF j ≤ sylvLowerRHS j)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hcert k (List.mem_range.mpr h))
  · have hr : sylvLowerRHS k = 2 := by
      unfold sylvLowerRHS
      split_ifs <;> omega
    rw [hr]
    exact (sylvF_range k).2

private theorem count_div_ge (p n d : ℕ) (hp : p.Prime) (hd : 0 < d) (B : ℕ)
    (hB : p.log n < B) :
    (∑ i ∈ Ico 1 B, if d ≤ n / p ^ i then (1 : ℕ) else 0) = p.log (n / d) := by
  rw [sum_boole, Nat.cast_id]
  by_cases hnd : n / d = 0
  · rw [hnd, Nat.log_zero_right]
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [mem_filter, mem_Ico, notMem_empty, iff_false, not_and, not_le]
    intro hi
    have hlt : n < d := (Nat.div_eq_zero_iff_lt hd).mp hnd
    have hq : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
    exact (Nat.div_le_self n (p ^ i)).trans_lt hlt
  · have hset : (Ico 1 B).filter (fun i => d ≤ n / p ^ i) = Ico 1 (p.log (n / d) + 1) := by
      ext i
      simp only [mem_filter, mem_Ico]
      have hlog : p.log (n / d) < B := (Nat.log_mono_right (Nat.div_le_self n d)).trans_lt hB
      have heq : d ≤ n / p ^ i ↔ p ^ i ≤ n / d := by
        rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _), Nat.le_div_iff_mul_le hd, mul_comm]
      rw [heq, ← Nat.le_log_iff_pow_le hp.one_lt hnd]
      omega
    rw [hset, Nat.card_Ico]
    omega

private theorem sylv_upper_step_nat (k : ℕ) :
    (if 1 ≤ k then 1 else 0) + (if 17 ≤ k then 1 else 0) + (if 23 ≤ k then 1 else 0) +
      (if 29 ≤ k then 1 else 0) + (k / 2 + k / 3 + k / 5 + k / 7 + k / 11) ≤
    (if 15 ≤ k then 1 else 0) + (if 22 ≤ k then 1 else 0) + (if 28 ≤ k then 1 else 0) +
      (if 35 ≤ k then 1 else 0) + (if 616 ≤ k then 1 else 0) +
      (k + k / 6 + k / 10 + k / 2310) := by
  have h := sylv_upper_step k
  unfold sylvUpperRHS sylvF at h
  zify at h ⊢
  linarith

private theorem sylv_lower_step_nat (k : ℕ) :
    (k + k / 6 + k / 10 + k / 2310) + ((if 14 ≤ k then 1 else 0) + (if 21 ≤ k then 1 else 0)) ≤
    (k / 2 + k / 3 + k / 5 + k / 7 + k / 11) +
      ((if 1 ≤ k then 1 else 0) + (if 13 ≤ k then 1 else 0) +
       (if 19 ≤ k then 1 else 0) + (if 31 ≤ k then 1 else 0)) := by
  have h := sylv_lower_step k
  unfold sylvLowerRHS sylvF at h
  zify at h ⊢
  linarith

/-- Sylvester-2310 upper divisibility on `Nat.lcmUpto` using the 8-jump clamped profile. -/
theorem sylvester2310_upper_dvd (n : ℕ) :
    Nat.lcmUpto n * Nat.lcmUpto (n / 17) * Nat.lcmUpto (n / 23) * Nat.lcmUpto (n / 29) *
      ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
        (n / 7).factorial * (n / 11).factorial) ∣
    Nat.lcmUpto (n / 15) * Nat.lcmUpto (n / 22) * Nat.lcmUpto (n / 28) *
      Nat.lcmUpto (n / 35) * Nat.lcmUpto (n / 616) *
      (n.factorial * (n / 6).factorial * (n / 10).factorial * (n / 2310).factorial) := by
  have hne1 : Nat.lcmUpto n * Nat.lcmUpto (n / 17) * Nat.lcmUpto (n / 23) *
      Nat.lcmUpto (n / 29) * ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
      (n / 7).factorial * (n / 11).factorial) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Nat.lcmUpto_ne_zero, Nat.factorial_ne_zero, or_self,
      not_false_eq_true]
  have hne2 : Nat.lcmUpto (n / 15) * Nat.lcmUpto (n / 22) * Nat.lcmUpto (n / 28) *
      Nat.lcmUpto (n / 35) * Nat.lcmUpto (n / 616) * (n.factorial * (n / 6).factorial *
      (n / 10).factorial * (n / 2310).factorial) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Nat.lcmUpto_ne_zero, Nat.factorial_ne_zero, or_self,
      not_false_eq_true]
  apply (Nat.factorization_prime_le_iff_dvd hne1 hne2).mp
  intro p hp
  let B := p.log n + 1
  have hB : p.log n < B := Nat.lt_succ_self _
  have hlcm (u : ℕ) : (Nat.lcmUpto u).factorization p = p.log u := Nat.factorization_lcmUpto u hp
  have hfac (u : ℕ) (hu : u ≤ n) : u.factorial.factorization p = ∑ i ∈ Ico 1 B, u / p ^ i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hu).trans_lt hB)
  have hnd (d : ℕ) : n / d ≤ n := Nat.div_le_self n d
  simp only [Nat.factorization_mul, Finsupp.add_apply, hlcm,
    Nat.lcmUpto_ne_zero, Nat.factorial_ne_zero, ne_eq, mul_eq_zero, or_self,
    not_false_eq_true]
  rw [hfac n le_rfl, hfac (n / 2) (hnd 2), hfac (n / 3) (hnd 3), hfac (n / 5) (hnd 5),
    hfac (n / 7) (hnd 7), hfac (n / 11) (hnd 11), hfac (n / 6) (hnd 6),
    hfac (n / 10) (hnd 10), hfac (n / 2310) (hnd 2310)]
  have hcnt (d : ℕ) (hd : 0 < d) := count_div_ge p n d hp hd B hB
  have hcnt1 := hcnt 1 (by decide)
  rw [Nat.div_one] at hcnt1
  rw [← hcnt1, ← hcnt 17 (by decide), ← hcnt 23 (by decide), ← hcnt 29 (by decide),
    ← hcnt 15 (by decide), ← hcnt 22 (by decide), ← hcnt 28 (by decide),
    ← hcnt 35 (by decide), ← hcnt 616 (by decide)]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hswap (d : ℕ) : n / d / p ^ i = n / p ^ i / d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp only [hswap]
  exact sylv_upper_step_nat (n / p ^ i)

/-- Sylvester-2310 lower divisibility on `Nat.lcmUpto` using the 5-jump clamped profile. -/
theorem sylvester2310_lower_dvd (n : ℕ) :
    n.factorial * (n / 6).factorial * (n / 10).factorial * (n / 2310).factorial *
      (Nat.lcmUpto (n / 14) * Nat.lcmUpto (n / 21)) ∣
    (n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
      (n / 7).factorial * (n / 11).factorial *
      (Nat.lcmUpto n * Nat.lcmUpto (n / 13) * Nat.lcmUpto (n / 19) * Nat.lcmUpto (n / 31)) := by
  have hne1 : n.factorial * (n / 6).factorial * (n / 10).factorial * (n / 2310).factorial *
      (Nat.lcmUpto (n / 14) * Nat.lcmUpto (n / 21)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Nat.lcmUpto_ne_zero, Nat.factorial_ne_zero, or_self,
      not_false_eq_true]
  have hne2 : (n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
      (n / 7).factorial * (n / 11).factorial *
      (Nat.lcmUpto n * Nat.lcmUpto (n / 13) * Nat.lcmUpto (n / 19) * Nat.lcmUpto (n / 31)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Nat.lcmUpto_ne_zero, Nat.factorial_ne_zero, or_self,
      not_false_eq_true]
  apply (Nat.factorization_prime_le_iff_dvd hne1 hne2).mp
  intro p hp
  let B := p.log n + 1
  have hB : p.log n < B := Nat.lt_succ_self _
  have hlcm (u : ℕ) : (Nat.lcmUpto u).factorization p = p.log u := Nat.factorization_lcmUpto u hp
  have hfac (u : ℕ) (hu : u ≤ n) : u.factorial.factorization p = ∑ i ∈ Ico 1 B, u / p ^ i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hu).trans_lt hB)
  have hnd (d : ℕ) : n / d ≤ n := Nat.div_le_self n d
  simp only [Nat.factorization_mul, Finsupp.add_apply, hlcm,
    Nat.lcmUpto_ne_zero, Nat.factorial_ne_zero, ne_eq, mul_eq_zero, or_self,
    not_false_eq_true]
  rw [hfac n le_rfl, hfac (n / 2) (hnd 2), hfac (n / 3) (hnd 3), hfac (n / 5) (hnd 5),
    hfac (n / 7) (hnd 7), hfac (n / 11) (hnd 11), hfac (n / 6) (hnd 6),
    hfac (n / 10) (hnd 10), hfac (n / 2310) (hnd 2310)]
  have hcnt (d : ℕ) (hd : 0 < d) := count_div_ge p n d hp hd B hB
  have hcnt1 := hcnt 1 (by decide)
  rw [Nat.div_one] at hcnt1
  rw [← hcnt1, ← hcnt 13 (by decide), ← hcnt 14 (by decide), ← hcnt 19 (by decide),
    ← hcnt 21 (by decide), ← hcnt 31 (by decide)]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hswap (d : ℕ) : n / d / p ^ i = n / p ^ i / d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp only [hswap]
  exact sylv_lower_step_nat (n / p ^ i)

/-! ### Rational logarithm enclosures and analytic factorial-ratio bounds -/

open Collatz.Theory.EffectiveIrrationality in
private theorem log_small_enclosures :
    (693147 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 ∧
    (1098612 / 1000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1098614 / 1000000 ∧
    (1609437 / 1000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1609440 / 1000000 ∧
    (1945909 / 1000000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1945913 / 1000000 ∧
    (2397894 / 1000000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 2397899 / 1000000 ∧
    (1064709 / 1000000 : ℝ) ≤ Real.log (29 / 10) ∧ Real.log (29 / 10) ≤ 1064714 / 1000000 ∧
    (932162 / 1000000 : ℝ) ≤ Real.log (127 / 50) ∧ Real.log (127 / 50) ≤ 932167 / 1000000 := by
  have h2 := log_enclose_rational (u := 1 / 2) (n := 25)
    (lo := 693147 / 1000000) (hi := 693148 / 1000000) (by norm_num) (by norm_num) (by decide +kernel)
  have h32 := log_enclose_rational (u := 1 / 3) (n := 17)
    (lo := 405465 / 1000000) (hi := 405466 / 1000000) (by norm_num) (by norm_num) (by decide +kernel)
  have h54 := log_enclose_rational (u := 1 / 5) (n := 11)
    (lo := 223143 / 1000000) (hi := 223144 / 1000000) (by norm_num) (by norm_num) (by decide +kernel)
  have h76 := log_enclose_rational (u := 1 / 7) (n := 9)
    (lo := 154150 / 1000000) (hi := 154151 / 1000000) (by norm_num) (by norm_num) (by decide +kernel)
  have h1110 := log_enclose_rational (u := 1 / 11) (n := 7)
    (lo := 95310 / 1000000) (hi := 95311 / 1000000) (by norm_num) (by norm_num) (by decide +kernel)
  have h2925 := log_enclose_rational (u := 4 / 29) (n := 10)
    (lo := 148420 / 1000000) (hi := 148421 / 1000000) (by norm_num) (by norm_num) (by decide +kernel)
  have h127125 := log_enclose_rational (u := 2 / 127) (n := 5)
    (lo := 15873 / 1000000) (hi := 15874 / 1000000) (by norm_num) (by norm_num) (by decide +kernel)
  have e2 : -Real.log (1 - ((1 / 2 : ℚ) : ℝ)) = Real.log 2 := by
    rw [show 1 - ((1 / 2 : ℚ) : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have e32 : -Real.log (1 - ((1 / 3 : ℚ) : ℝ)) = Real.log 3 - Real.log 2 := by
    rw [show 1 - ((1 / 3 : ℚ) : ℝ) = (2 : ℝ) / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  have e54 : -Real.log (1 - ((1 / 5 : ℚ) : ℝ)) = Real.log 5 - 2 * Real.log 2 := by
    rw [show 1 - ((1 / 5 : ℚ) : ℝ) = (2 : ℝ) ^ 2 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have e76 : -Real.log (1 - ((1 / 7 : ℚ) : ℝ)) = Real.log 7 - Real.log 2 - Real.log 3 := by
    rw [show 1 - ((1 / 7 : ℚ) : ℝ) = (2 * 3 : ℝ) / 7 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have e1110 : -Real.log (1 - ((1 / 11 : ℚ) : ℝ)) = Real.log 11 - Real.log 2 - Real.log 5 := by
    rw [show 1 - ((1 / 11 : ℚ) : ℝ) = (2 * 5 : ℝ) / 11 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have e2925 : -Real.log (1 - ((4 / 29 : ℚ) : ℝ)) = Real.log (29 / 10) - Real.log 5 + Real.log 2 := by
    rw [show 1 - ((4 / 29 : ℚ) : ℝ) = (25 : ℝ) / 29 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  have e127125 : -Real.log (1 - ((2 / 127 : ℚ) : ℝ)) =
      Real.log (127 / 50) - Real.log 5 + Real.log 2 := by
    rw [show 1 - ((2 / 127 : ℚ) : ℝ) = (125 : ℝ) / 127 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (125 : ℝ) = 5 ^ 3 by norm_num, show (50 : ℝ) = 2 * 5 ^ 2 by norm_num,
      Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [e2] at h2; rw [e32] at h32; rw [e54] at h54; rw [e76] at h76
  rw [e1110] at h1110; rw [e2925] at h2925; rw [e127125] at h127125
  norm_num at h2 h32 h54 h76 h1110 h2925 h127125
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Elementary cancellation identity for `m * log(m / (n/d)) + r/d` where `m = n / d` and `r = n % d`. -/
private theorem stirling_div_piece {n d : ℕ} (hd : 0 < d) (hnd : d ≤ n) :
    let m : ℝ := (n / d : ℕ)
    let r : ℝ := (n % d : ℕ)
    0 ≤ m * Real.log (m / ((n : ℝ) / d)) + r / d ∧
    m * Real.log (m / ((n : ℝ) / d)) + r / d ≤ (d : ℝ) / n ∧
    -((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ (1 / 2) * Real.log (m / ((n : ℝ) / d)) ∧
    (1 / 2) * Real.log (m / ((n : ℝ) / d)) ≤ 0 := by
  intro m r
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hd.trans_le hnd)
  have hm_pos : 1 ≤ n / d := Nat.div_pos hnd hd
  have hm1 : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hm_pos
  have hm0 : (0 : ℝ) < m := by linarith
  have hdiv : (n : ℝ) = d * m + r := by
    dsimp [m, r]
    exact_mod_cast (Nat.div_add_mod n d).symm
  have hr0 : (0 : ℝ) ≤ r := by dsimp [r]; positivity
  have hr_lt : r ≤ (d : ℝ) - 1 := by
    have hlt : n % d + 1 ≤ d := Nat.mod_lt n hd
    have hlt' : ((n % d : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hlt
    dsimp [r]; linarith
  have hx : m / ((n : ℝ) / d) = 1 - r / n := by
    field_simp [hd0.ne', hn0.ne']
    linarith
  have hpos_x : 0 < m / ((n : ℝ) / d) := by positivity
  have hle1 : m / ((n : ℝ) / d) ≤ 1 := by rw [hx]; linarith [div_nonneg hr0 hn0.le]
  have hinv_x : ((n : ℝ) / d) / m = 1 + r / (d * m) := by
    field_simp [hd0.ne', hm0.ne']
    linarith
  have hlog_le : Real.log (m / ((n : ℝ) / d)) ≤ -(r / n) := by
    have h1 := Real.log_le_sub_one_of_pos hpos_x
    linarith [hx]
  have hlog_ge : -(r / (d * m)) ≤ Real.log (m / ((n : ℝ) / d)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hn0 hd0) hm0)
    have h2 : Real.log (((n : ℝ) / d) / m) = -Real.log (m / ((n : ℝ) / d)) := by
      rw [Real.log_div (div_pos hn0 hd0).ne' hm0.ne', Real.log_div hm0.ne' (div_pos hn0 hd0).ne']
      ring
    linarith [h1, h2, hinv_x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlog_ge hm0.le
    have heq : m * -(r / (d * m)) = -(r / d) := by field_simp [hd0.ne', hm0.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hlog_le hm0.le
    have h1 : m * -(r / n) + r / d = r ^ 2 / (d * n) := by
      field_simp [hd0.ne', hn0.ne']
      nlinarith [hdiv]
    have h2 : r ^ 2 / (d * n) ≤ (d : ℝ) / n := by
      rw [div_le_div_iff₀ (mul_pos hd0 hn0) hn0]
      have hrd : r ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith [hr0, hr_lt, hd0]
      nlinarith [hrd, hn0]
    linarith
  · have hdm : (d : ℝ) ≤ d * m := by nlinarith
    have h1 : r / (d * m) ≤ ((d : ℝ) - 1) / d := by
      calc r / (d * m) ≤ ((d : ℝ) - 1) / (d * m) := div_le_div_of_nonneg_right hr_lt (by positivity)
        _ ≤ ((d : ℝ) - 1) / d := div_le_div_of_nonneg_left (by linarith) hd0 hdm
    have h2 : -((d : ℝ) - 1) / (2 * (d : ℝ)) = (1 / 2) * -(((d : ℝ) - 1) / d) := by ring
    linarith
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hpos_x.le hle1)

/-- Integer-scaled `phi` upper/lower certificate modulo 2310 (scaled by `2310 * 10^6`). -/
private def phiHiZ (r : ℕ) : ℤ :=
  let l2 : ℤ := 693148; let l2' : ℤ := 693147
  let l3 : ℤ := 1098614; let l3' : ℤ := 1098612
  let l5 : ℤ := 1609440; let l5' : ℤ := 1609437
  let l7' : ℤ := 1945909; let l7 : ℤ := 1945913
  let l11' : ℤ := 2397894; let l11 : ℤ := 2397899
  385 * ((r % 6 : ℕ) : ℤ) * (l2 + l3) + 231 * ((r % 10 : ℕ) : ℤ) * (l2 + l5) +
    ((r % 2310 : ℕ) : ℤ) * (l2 + l3 + l5 + l7 + l11) -
    (1155 * ((r % 2 : ℕ) : ℤ) * l2' + 770 * ((r % 3 : ℕ) : ℤ) * l3' +
     462 * ((r % 5 : ℕ) : ℤ) * l5' + 330 * ((r % 7 : ℕ) : ℤ) * l7' +
     210 * ((r % 11 : ℕ) : ℤ) * l11')

private def phiLoZ (r : ℕ) : ℤ :=
  let l2 : ℤ := 693148; let l2' : ℤ := 693147
  let l3 : ℤ := 1098614; let l3' : ℤ := 1098612
  let l5 : ℤ := 1609440; let l5' : ℤ := 1609437
  let l7' : ℤ := 1945909; let l7 : ℤ := 1945913
  let l11' : ℤ := 2397894; let l11 : ℤ := 2397899
  385 * ((r % 6 : ℕ) : ℤ) * (l2' + l3') + 231 * ((r % 10 : ℕ) : ℤ) * (l2' + l5') +
    ((r % 2310 : ℕ) : ℤ) * (l2' + l3' + l5' + l7' + l11') -
    (1155 * ((r % 2 : ℕ) : ℤ) * l2 + 770 * ((r % 3 : ℕ) : ℤ) * l3 +
     462 * ((r % 5 : ℕ) : ℤ) * l5 + 330 * ((r % 7 : ℕ) : ℤ) * l7 +
     210 * ((r % 11 : ℕ) : ℤ) * l11)

private def phiUpLimit (f : ℤ) : ℤ :=
  (if f = 2 then 115 else if f = 1 then 510 else if f = 0 then 730 else 886) * (2310 * 10000)

private def phiLoLimit (f : ℤ) : ℤ :=
  (if f = -1 then 395 else if f = 0 then -1 else if f = 1 then -221 else -377) * (2310 * 10000)

private theorem phiHiZ_le (r : ℕ) (hr : r < 2310) : phiHiZ r ≤ phiUpLimit (sylvF r) := by
  have hcert : (List.range 2310).all (fun j => decide (phiHiZ j ≤ phiUpLimit (sylvF j))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcert r (List.mem_range.mpr hr))

private theorem phiLoZ_ge (r : ℕ) (hr : r < 2310) : phiLoLimit (sylvF r) ≤ phiLoZ r := by
  have hcert : (List.range 2310).all (fun j => decide (phiLoLimit (sylvF j) ≤ phiLoZ j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcert r (List.mem_range.mpr hr))

private theorem sylv_phi_comb_bounds {r : ℕ} (hr : r < 2310) {x phiR : ℝ}
    (hx : 8 ≤ x)
    (hhi : phiR ≤ (phiHiZ r : ℝ) / (2310 * 1000000))
    (hlo : (phiLoZ r : ℝ) / (2310 * 1000000) ≤ phiR) :
    -(3 / 2 : ℝ) * x + 395 / 100 ≤ ((sylvF r : ℝ) - 1 / 2) * x + phiR ∧
    ((sylvF r : ℝ) - 1 / 2) * x + phiR ≤ (3 / 2 : ℝ) * x + 115 / 100 := by
  have hFrange := sylvF_range_mod r hr
  have hphiUpR : (phiHiZ r : ℝ) ≤ (phiUpLimit (sylvF r) : ℝ) := by exact_mod_cast phiHiZ_le r hr
  have hphiLoR : (phiLoLimit (sylvF r) : ℝ) ≤ (phiLoZ r : ℝ) := by exact_mod_cast phiLoZ_ge r hr
  have hcases : sylvF r = -1 ∨ sylvF r = 0 ∨ sylvF r = 1 ∨ sylvF r = 2 := by omega
  rcases hcases with h | h | h | h
  · have hl1 : (phiUpLimit (-1) : ℝ) = 886 * (2310 * 10000) := by norm_num [phiUpLimit]
    have hl2 : (phiLoLimit (-1) : ℝ) = 395 * (2310 * 10000) := by norm_num [phiLoLimit]
    rw [h] at hphiUpR hphiLoR ⊢; rw [hl1] at hphiUpR; rw [hl2] at hphiLoR
    push_cast; constructor <;> linarith only [hx, hhi, hlo, hphiUpR, hphiLoR]
  · have hl1 : (phiUpLimit 0 : ℝ) = 730 * (2310 * 10000) := by norm_num [phiUpLimit]
    have hl2 : (phiLoLimit 0 : ℝ) = -1 * (2310 * 10000) := by norm_num [phiLoLimit]
    rw [h] at hphiUpR hphiLoR ⊢; rw [hl1] at hphiUpR; rw [hl2] at hphiLoR
    push_cast; constructor <;> linarith only [hx, hhi, hlo, hphiUpR, hphiLoR]
  · have hl1 : (phiUpLimit 1 : ℝ) = 510 * (2310 * 10000) := by norm_num [phiUpLimit]
    have hl2 : (phiLoLimit 1 : ℝ) = -221 * (2310 * 10000) := by norm_num [phiLoLimit]
    rw [h] at hphiUpR hphiLoR ⊢; rw [hl1] at hphiUpR; rw [hl2] at hphiLoR
    push_cast; constructor <;> linarith only [hx, hhi, hlo, hphiUpR, hphiLoR]
  · have hl1 : (phiUpLimit 2 : ℝ) = 115 * (2310 * 10000) := by norm_num [phiUpLimit]
    have hl2 : (phiLoLimit 2 : ℝ) = -377 * (2310 * 10000) := by norm_num [phiLoLimit]
    rw [h] at hphiUpR hphiLoR ⊢; rw [hl1] at hphiUpR; rw [hl2] at hphiLoR
    push_cast; constructor <;> linarith only [hx, hhi, hlo, hphiUpR, hphiLoR]

private theorem stirling_div_piece_tight {n d : ℕ} (hd : 0 < d) (hnd : d < n) :
    -((d : ℝ) - 1) / (2 * ((n : ℝ) - d)) ≤
      (1 / 2) * Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d)) := by
  let m : ℝ := (n / d : ℕ)
  change -((d : ℝ) - 1) / (2 * ((n : ℝ) - d)) ≤ (1 / 2) * Real.log (m / ((n : ℝ) / d))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hd.trans hnd)
  have hndR : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < n := by exact_mod_cast hnd
    linarith
  have hm_pos : 1 ≤ n / d := Nat.div_pos hnd.le hd
  have hm0 : (0 : ℝ) < m := by dsimp [m]; exact_mod_cast hm_pos
  let r : ℝ := (n % d : ℕ)
  have hdiv : (n : ℝ) = d * m + r := by dsimp [m, r]; exact_mod_cast (Nat.div_add_mod n d).symm
  have hr_lt : r ≤ (d : ℝ) - 1 := by
    have hlt : n % d + 1 ≤ d := Nat.mod_lt n hd
    have hlt' : ((n % d : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hlt
    dsimp [r]; linarith
  have hinv_x : ((n : ℝ) / d) / m = 1 + r / (d * m) := by
    field_simp [hd0.ne', hm0.ne']; linarith
  have hlog_ge : -(r / (d * m)) ≤ Real.log (m / ((n : ℝ) / d)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hn0 hd0) hm0)
    have h2 : Real.log (((n : ℝ) / d) / m) = -Real.log (m / ((n : ℝ) / d)) := by
      rw [Real.log_div (div_pos hn0 hd0).ne' hm0.ne', Real.log_div hm0.ne' (div_pos hn0 hd0).ne']
      ring
    linarith [h1, h2, hinv_x]
  have hdm : (n : ℝ) - d ≤ d * m := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : r / (d * m) ≤ ((d : ℝ) - 1) / ((n : ℝ) - d) := by
    calc r / (d * m) ≤ ((d : ℝ) - 1) / (d * m) := div_le_div_of_nonneg_right hr_lt (by positivity)
      _ ≤ ((d : ℝ) - 1) / ((n : ℝ) - d) := div_le_div_of_nonneg_left (by linarith) hndR hdm
  have h2 : -((d : ℝ) - 1) / (2 * ((n : ℝ) - d)) = (1 / 2) * -(((d : ℝ) - 1) / ((n : ℝ) - d)) := by
    field_simp [hndR.ne']
  linarith

private theorem sylv_log_term_lower_tight {n d : ℕ} (hd : 0 < d) (hnd : d < n) :
    ((n / d : ℕ) : ℝ) * Real.log n - ((n / d : ℕ) : ℝ) * Real.log d +
      (1 / 2 : ℝ) * Real.log n - (1 / 2 : ℝ) * Real.log d - (n : ℝ) / d -
      ((d : ℝ) - 1) / (2 * ((n : ℝ) - d)) + 11 / 12 ≤ Real.log ((n / d).factorial : ℝ) := by
  have hm1 : 1 ≤ n / d := Nat.div_pos hnd.le hd
  have ⟨sL, _⟩ := stirling_log_factorial_bounds hm1
  have ⟨p1, _, _, _⟩ := stirling_div_piece hd hnd.le
  have p3 := stirling_div_piece_tight hd hnd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hd.trans hnd)
  have hm0 : (0 : ℝ) < (n / d : ℕ) := by exact_mod_cast hm1
  have hdiv : (n : ℝ) = d * (n / d : ℕ) + (n % d : ℕ) := by
    exact_mod_cast (Nat.div_add_mod n d).symm
  have hlogm : Real.log ((n / d : ℕ) : ℝ) =
      Real.log n - Real.log d + Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d)) := by
    rw [Real.log_div hm0.ne' (div_pos hn0 hd0).ne', Real.log_div hn0.ne' hd0.ne']
    ring
  have hsub : ((n / d : ℕ) : ℝ) = (n : ℝ) / d - (n % d : ℕ) / d := by
    field_simp [hd0.ne']; linarith
  have hexp :
      (((n / d : ℕ) : ℝ) + 1 / 2) * (Real.log n - Real.log d + Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d))) -
      ((n / d : ℕ) : ℝ) =
      ((n / d : ℕ) : ℝ) * Real.log n - ((n / d : ℕ) : ℝ) * Real.log d +
      (1 / 2 : ℝ) * Real.log n - (1 / 2 : ℝ) * Real.log d - (n : ℝ) / d +
      (((n / d : ℕ) : ℝ) * Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d)) + ((n % d : ℕ) : ℝ) / d) +
      (1 / 2 : ℝ) * Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d)) := by
    linear_combination -hsub
  rw [hlogm, hexp] at sL
  have hneg : -((d : ℝ) - 1) / (2 * ((n : ℝ) - d)) = -(((d : ℝ) - 1) / (2 * ((n : ℝ) - d))) := by ring
  linarith only [sL, p1, p3, hneg]

private theorem sylv_log_term_bounds {n d : ℕ} (hd : 0 < d) (hnd : d ≤ n) :
    ((n / d : ℕ) : ℝ) * Real.log n - ((n / d : ℕ) : ℝ) * Real.log d +
      (1 / 2 : ℝ) * Real.log n - (1 / 2 : ℝ) * Real.log d - (n : ℝ) / d -
      ((d : ℝ) - 1) / (2 * d) + 11 / 12 ≤ Real.log ((n / d).factorial : ℝ) ∧
    Real.log ((n / d).factorial : ℝ) ≤
    ((n / d : ℕ) : ℝ) * Real.log n - ((n / d : ℕ) : ℝ) * Real.log d +
      (1 / 2 : ℝ) * Real.log n - (1 / 2 : ℝ) * Real.log d - (n : ℝ) / d +
      (d : ℝ) / n + 1 := by
  have hm1 : 1 ≤ n / d := Nat.div_pos hnd hd
  have ⟨sL, sU⟩ := stirling_log_factorial_bounds hm1
  have ⟨p1, p2, p3, p4⟩ := stirling_div_piece hd hnd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hd.trans_le hnd)
  have hm0 : (0 : ℝ) < (n / d : ℕ) := by exact_mod_cast hm1
  have hdiv : (n : ℝ) = d * (n / d : ℕ) + (n % d : ℕ) := by
    exact_mod_cast (Nat.div_add_mod n d).symm
  have hlogm : Real.log ((n / d : ℕ) : ℝ) =
      Real.log n - Real.log d + Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d)) := by
    rw [Real.log_div hm0.ne' (div_pos hn0 hd0).ne', Real.log_div hn0.ne' hd0.ne']
    ring
  have hsub : ((n / d : ℕ) : ℝ) = (n : ℝ) / d - (n % d : ℕ) / d := by
    field_simp [hd0.ne']; linarith
  have hexp :
      (((n / d : ℕ) : ℝ) + 1 / 2) * (Real.log n - Real.log d + Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d))) -
      ((n / d : ℕ) : ℝ) =
      ((n / d : ℕ) : ℝ) * Real.log n - ((n / d : ℕ) : ℝ) * Real.log d +
      (1 / 2 : ℝ) * Real.log n - (1 / 2 : ℝ) * Real.log d - (n : ℝ) / d +
      (((n / d : ℕ) : ℝ) * Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d)) + ((n % d : ℕ) : ℝ) / d) +
      (1 / 2 : ℝ) * Real.log (((n / d : ℕ) : ℝ) / ((n : ℝ) / d)) := by
    linear_combination -hsub
  rw [hlogm, hexp] at sL sU
  have hneg : -((d : ℝ) - 1) / (2 * (d : ℝ)) = -(((d : ℝ) - 1) / (2 * d)) := by ring
  constructor <;> linarith only [sL, sU, p1, p2, p3, p4, hneg]

private theorem sylv_phiR_enclose (r : ℕ) :
    let phiR : ℝ :=
      ((r % 6 : ℕ) : ℝ) / 6 * Real.log 6 + ((r % 10 : ℕ) : ℝ) / 10 * Real.log 10 +
      ((r % 2310 : ℕ) : ℝ) / 2310 * Real.log 2310 -
      (((r % 2 : ℕ) : ℝ) / 2 * Real.log 2 + ((r % 3 : ℕ) : ℝ) / 3 * Real.log 3 +
       ((r % 5 : ℕ) : ℝ) / 5 * Real.log 5 + ((r % 7 : ℕ) : ℝ) / 7 * Real.log 7 +
       ((r % 11 : ℕ) : ℝ) / 11 * Real.log 11)
    (phiLoZ r : ℝ) / (2310 * 1000000) ≤ phiR ∧ phiR ≤ (phiHiZ r : ℝ) / (2310 * 1000000) := by
  intro phiR
  have hlog := log_small_enclosures
  have h2l := hlog.1; have h2u := hlog.2.1
  have h3l := hlog.2.2.1; have h3u := hlog.2.2.2.1
  have h5l := hlog.2.2.2.2.1; have h5u := hlog.2.2.2.2.2.1
  have h7l := hlog.2.2.2.2.2.2.1; have h7u := hlog.2.2.2.2.2.2.2.1
  have h11l := hlog.2.2.2.2.2.2.2.2.1; have h11u := hlog.2.2.2.2.2.2.2.2.2.1
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog2310 : Real.log 2310 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 := by
    rw [show (2310 : ℝ) = 2 * 3 * 5 * 7 * 11 by norm_num]
    simp only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0), Real.log_mul (by norm_num : (2*3:ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2*3*5:ℝ) ≠ 0), Real.log_mul (by norm_num : (2*3*5*7:ℝ) ≠ 0),
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  have hmul (c a b : ℝ) (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b :=
    mul_le_mul_of_nonneg_left hab hc
  constructor
  · dsimp only [phiR, phiLoZ]
    rw [hlog6, hlog10, hlog2310]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    have h6 := hmul (((r % 6 : ℕ) : ℝ) / 6) _ _ (by positivity) (by linarith only [h2l, h3l] : (693147 / 1000000 + 1098612 / 1000000 : ℝ) ≤ Real.log 2 + Real.log 3)
    have h10 := hmul (((r % 10 : ℕ) : ℝ) / 10) _ _ (by positivity) (by linarith only [h2l, h5l] : (693147 / 1000000 + 1609437 / 1000000 : ℝ) ≤ Real.log 2 + Real.log 5)
    have h2310 := hmul (((r % 2310 : ℕ) : ℝ) / 2310) _ _ (by positivity) (by linarith only [h2l, h3l, h5l, h7l, h11l] : (693147 / 1000000 + 1098612 / 1000000 + 1609437 / 1000000 + 1945909 / 1000000 + 2397894 / 1000000 : ℝ) ≤ Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11)
    have h2' := hmul (((r % 2 : ℕ) : ℝ) / 2) _ _ (by positivity) h2u
    have h3' := hmul (((r % 3 : ℕ) : ℝ) / 3) _ _ (by positivity) h3u
    have h5' := hmul (((r % 5 : ℕ) : ℝ) / 5) _ _ (by positivity) h5u
    have h7' := hmul (((r % 7 : ℕ) : ℝ) / 7) _ _ (by positivity) h7u
    have h11' := hmul (((r % 11 : ℕ) : ℝ) / 11) _ _ (by positivity) h11u
    linarith only [h6, h10, h2310, h2', h3', h5', h7', h11']
  · dsimp only [phiR, phiHiZ]
    rw [hlog6, hlog10, hlog2310]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    have h6 := hmul (((r % 6 : ℕ) : ℝ) / 6) _ _ (by positivity) (by linarith only [h2u, h3u] : Real.log 2 + Real.log 3 ≤ 693148 / 1000000 + 1098614 / 1000000)
    have h10 := hmul (((r % 10 : ℕ) : ℝ) / 10) _ _ (by positivity) (by linarith only [h2u, h5u] : Real.log 2 + Real.log 5 ≤ 693148 / 1000000 + 1609440 / 1000000)
    have h2310 := hmul (((r % 2310 : ℕ) : ℝ) / 2310) _ _ (by positivity) (by linarith only [h2u, h3u, h5u, h7u, h11u] : Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 ≤ 693148 / 1000000 + 1098614 / 1000000 + 1609440 / 1000000 + 1945913 / 1000000 + 2397899 / 1000000)
    have h2' := hmul (((r % 2 : ℕ) : ℝ) / 2) _ _ (by positivity) h2l
    have h3' := hmul (((r % 3 : ℕ) : ℝ) / 3) _ _ (by positivity) h3l
    have h5' := hmul (((r % 5 : ℕ) : ℝ) / 5) _ _ (by positivity) h5l
    have h7' := hmul (((r % 7 : ℕ) : ℝ) / 7) _ _ (by positivity) h7l
    have h11' := hmul (((r % 11 : ℕ) : ℝ) / 11) _ _ (by positivity) h11l
    linarith only [h6, h10, h2310, h2', h3', h5', h7', h11']

/-- Shared algebraic identities for the Sylvester-2310 log-factorial ratio. -/
private theorem sylv_log_ratio_lower {n : ℕ} (hn : 3500 ≤ n) :
    (998404 / 1000000 : ℝ) * n - (3 / 2 : ℝ) * Real.log n - 9 / 10 ≤
      Real.log (n.factorial : ℝ) + Real.log ((n / 6).factorial : ℝ) +
      Real.log ((n / 10).factorial : ℝ) + Real.log ((n / 2310).factorial : ℝ) -
      (Real.log ((n / 2).factorial : ℝ) + Real.log ((n / 3).factorial : ℝ) +
       Real.log ((n / 5).factorial : ℝ) + Real.log ((n / 7).factorial : ℝ) +
       Real.log ((n / 11).factorial : ℝ)) := by
  have hlog := log_small_enclosures
  have h2l := hlog.1; have h2u := hlog.2.1
  have h3l := hlog.2.2.1; have h3u := hlog.2.2.2.1
  have h5l := hlog.2.2.2.2.1; have h5u := hlog.2.2.2.2.2.1
  have h7l := hlog.2.2.2.2.2.2.1; have h7u := hlog.2.2.2.2.2.2.2.1
  have h11l := hlog.2.2.2.2.2.2.2.2.1; have h11u := hlog.2.2.2.2.2.2.2.2.2.1
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog2310 : Real.log 2310 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 := by
    rw [show (2310 : ℝ) = 2 * 3 * 5 * 7 * 11 by norm_num]
    simp only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0), Real.log_mul (by norm_num : (2*3:ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2*3*5:ℝ) ≠ 0), Real.log_mul (by norm_num : (2*3*5*7:ℝ) ≠ 0),
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  have a1 := (sylv_log_term_bounds (n := n) (d := 1) (by decide) (by omega)).1
  have a6 := (sylv_log_term_bounds (n := n) (d := 6) (by decide) (by omega)).1
  have a10 := (sylv_log_term_bounds (n := n) (d := 10) (by decide) (by omega)).1
  have a2310 := (sylv_log_term_bounds (n := n) (d := 2310) (by decide) (by omega)).1
  have b2 := (sylv_log_term_bounds (n := n) (d := 2) (by decide) (by omega)).2
  have b3 := (sylv_log_term_bounds (n := n) (d := 3) (by decide) (by omega)).2
  have b5 := (sylv_log_term_bounds (n := n) (d := 5) (by decide) (by omega)).2
  have b7 := (sylv_log_term_bounds (n := n) (d := 7) (by decide) (by omega)).2
  have b11 := (sylv_log_term_bounds (n := n) (d := 11) (by decide) (by omega)).2
  let r := n % 2310
  have hr : r < 2310 := Nat.mod_lt n (by decide)
  have hmod (d : ℕ) (hd : 0 < d) (hd2 : d ∣ 2310) :
      ((n / d : ℕ) : ℝ) = (n : ℝ) / d - ((r % d : ℕ) : ℝ) / d := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hrm : n % d = r % d := by obtain ⟨k, hk⟩ := hd2; dsimp [r]; rw [hk, Nat.mod_mul_right_mod]
    have hdiv : (n : ℝ) = d * (n / d : ℕ) + (r % d : ℕ) := by
      rw [← hrm]; exact_mod_cast (Nat.div_add_mod n d).symm
    field_simp [hd0.ne']; linarith
  have hF' : ((n : ℝ) + ((n / 6 : ℕ) : ℝ) + ((n / 10 : ℕ) : ℝ) + ((n / 2310 : ℕ) : ℝ) -
      (((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) +
       ((n / 7 : ℕ) : ℝ) + ((n / 11 : ℕ) : ℝ))) * Real.log n = (sylvF r : ℝ) * Real.log n := by
    have hFc : ((n : ℝ) + ((n / 6 : ℕ) : ℝ) + ((n / 10 : ℕ) : ℝ) + ((n / 2310 : ℕ) : ℝ) -
      (((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) +
       ((n / 7 : ℕ) : ℝ) + ((n / 11 : ℕ) : ℝ))) = (sylvF r : ℝ) := by
      rw [← sylvF_eq_mod n]; unfold sylvF; simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    exact congrArg (· * Real.log n) hFc
  have ⟨hphiLo, hphiHi⟩ := sylv_phiR_enclose r
  have hlogn : (8 : ℝ) ≤ Real.log n := by
    have h3500 : (3000 : ℝ) ≤ n := by exact_mod_cast (show 3000 ≤ n by omega)
    have hlog3000 : (8 : ℝ) ≤ Real.log 3000 := by
      have : (3000 : ℝ) = 2 ^ 3 * 3 * 5 ^ 3 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast; linarith only [h2l, h3l, h5l]
    exact hlog3000.trans (Real.log_le_log (by norm_num) h3500)
  have ⟨hcombLo, _⟩ := sylv_phi_comb_bounds hr hlogn hphiHi hphiLo
  have hnR : (3500 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv_n : (1 : ℝ) / n ≤ 1 / 3500 := one_div_le_one_div_of_le (by norm_num) hnR
  have hlogC : (998404 / 1000000 : ℝ) ≤
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
      Real.log 11 / 11 - Real.log 6 / 6 - Real.log 10 / 10 - Real.log 2310 / 2310 := by
    rw [hlog6, hlog10, hlog2310]; linarith only [h2l, h2u, h3l, h3u, h5l, h5u, h7l, h7u, h11l, h11u]
  have hsum_d' :
      (((n / 2 : ℕ) : ℝ) * Real.log 2 + ((n / 3 : ℕ) : ℝ) * Real.log 3 +
       ((n / 5 : ℕ) : ℝ) * Real.log 5 + ((n / 7 : ℕ) : ℝ) * Real.log 7 +
       ((n / 11 : ℕ) : ℝ) * Real.log 11) -
      ((n : ℝ) * Real.log 1 + ((n / 6 : ℕ) : ℝ) * Real.log 6 +
       ((n / 10 : ℕ) : ℝ) * Real.log 10 + ((n / 2310 : ℕ) : ℝ) * Real.log 2310) =
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
       Real.log 11 / 11 - Real.log 6 / 6 - Real.log 10 / 10 - Real.log 2310 / 2310) * n +
      (((r % 6 : ℕ) : ℝ) / 6 * Real.log 6 + ((r % 10 : ℕ) : ℝ) / 10 * Real.log 10 +
       ((r % 2310 : ℕ) : ℝ) / 2310 * Real.log 2310 -
       (((r % 2 : ℕ) : ℝ) / 2 * Real.log 2 + ((r % 3 : ℕ) : ℝ) / 3 * Real.log 3 +
        ((r % 5 : ℕ) : ℝ) / 5 * Real.log 5 + ((r % 7 : ℕ) : ℝ) / 7 * Real.log 7 +
        ((r % 11 : ℕ) : ℝ) / 11 * Real.log 11)) := by
    rw [hmod 2 (by decide) (by decide), hmod 3 (by decide) (by decide),
      hmod 5 (by decide) (by decide), hmod 7 (by decide) (by decide),
      hmod 11 (by decide) (by decide), hmod 6 (by decide) (by decide),
      hmod 10 (by decide) (by decide), hmod 2310 (by decide) (by decide), Real.log_one, mul_zero]
    ring
  have hlog60 : (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log 5 +
      (1 / 2 : ℝ) * Real.log 7 + (1 / 2 : ℝ) * Real.log 11 -
      ((1 / 2 : ℝ) * Real.log 1 + (1 / 2 : ℝ) * Real.log 6 + (1 / 2 : ℝ) * Real.log 10 +
       (1 / 2 : ℝ) * Real.log 2310) = -(Real.log 2 + (1 / 2) * Real.log 3 + (1 / 2) * Real.log 5) := by
    rw [Real.log_one, hlog6, hlog10, hlog2310]; ring
  have hinv_bound2 : (2 : ℝ) / n + 3 / n + 5 / n + 7 / n + 11 / n ≤ 28 / 3500 := by
    have : (2 : ℝ) / n + 3 / n + 5 / n + 7 / n + 11 / n = 28 * (1 / n) := by ring
    linarith only [this, hinv_n]
  have hlin_cancel : (n : ℝ) / 2 + n / 3 + n / 5 + n / 7 + n / 11 -
      ((n : ℝ) / 1 + n / 6 + n / 10 + n / 2310) = 0 := by ring
  simp only [Nat.div_one, Nat.cast_one] at a1
  norm_num at a1 a6 a10 a2310 b2 b3 b5 b7 b11 hsum_d' hlog60 hlin_cancel
  have hlogC_n := mul_le_mul_of_nonneg_right hlogC (by positivity : (0 : ℝ) ≤ n)
  linarith only [a1, a6, a10, a2310, b2, b3, b5, b7, b11, hF', hsum_d', hlog60, hlin_cancel,
    hcombLo, hlogC_n, h2u, h3u, h5u, hinv_bound2]

private theorem sylv_log_ratio_upper {n : ℕ} (hn : 3500 ≤ n) :
    Real.log (n.factorial : ℝ) + Real.log ((n / 6).factorial : ℝ) +
    Real.log ((n / 10).factorial : ℝ) + Real.log ((n / 2310).factorial : ℝ) -
    (Real.log ((n / 2).factorial : ℝ) + Real.log ((n / 3).factorial : ℝ) +
     Real.log ((n / 5).factorial : ℝ) + Real.log ((n / 7).factorial : ℝ) +
     Real.log ((n / 11).factorial : ℝ)) ≤
      (998407 / 1000000 : ℝ) * n + (3 / 2 : ℝ) * Real.log n - 7 / 10 := by
  have hlog := log_small_enclosures
  have h2l := hlog.1; have h2u := hlog.2.1
  have h3l := hlog.2.2.1; have h3u := hlog.2.2.2.1
  have h5l := hlog.2.2.2.2.1; have h5u := hlog.2.2.2.2.2.1
  have h7l := hlog.2.2.2.2.2.2.1; have h7u := hlog.2.2.2.2.2.2.2.1
  have h11l := hlog.2.2.2.2.2.2.2.2.1; have h11u := hlog.2.2.2.2.2.2.2.2.2.1
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog2310 : Real.log 2310 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 := by
    rw [show (2310 : ℝ) = 2 * 3 * 5 * 7 * 11 by norm_num]
    simp only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0), Real.log_mul (by norm_num : (2*3:ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2*3*5:ℝ) ≠ 0), Real.log_mul (by norm_num : (2*3*5*7:ℝ) ≠ 0),
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  have a1 := (sylv_log_term_bounds (n := n) (d := 1) (by decide) (by omega)).2
  have a6 := (sylv_log_term_bounds (n := n) (d := 6) (by decide) (by omega)).2
  have a10 := (sylv_log_term_bounds (n := n) (d := 10) (by decide) (by omega)).2
  have a2310 := (sylv_log_term_bounds (n := n) (d := 2310) (by decide) (by omega)).2
  have b2 := sylv_log_term_lower_tight (n := n) (d := 2) (by decide) (by omega)
  have b3 := sylv_log_term_lower_tight (n := n) (d := 3) (by decide) (by omega)
  have b5 := sylv_log_term_lower_tight (n := n) (d := 5) (by decide) (by omega)
  have b7 := sylv_log_term_lower_tight (n := n) (d := 7) (by decide) (by omega)
  have b11 := sylv_log_term_lower_tight (n := n) (d := 11) (by decide) (by omega)
  let r := n % 2310
  have hr : r < 2310 := Nat.mod_lt n (by decide)
  have hmod (d : ℕ) (hd : 0 < d) (hd2 : d ∣ 2310) :
      ((n / d : ℕ) : ℝ) = (n : ℝ) / d - ((r % d : ℕ) : ℝ) / d := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hrm : n % d = r % d := by obtain ⟨k, hk⟩ := hd2; dsimp [r]; rw [hk, Nat.mod_mul_right_mod]
    have hdiv : (n : ℝ) = d * (n / d : ℕ) + (r % d : ℕ) := by
      rw [← hrm]; exact_mod_cast (Nat.div_add_mod n d).symm
    field_simp [hd0.ne']; linarith
  have hF' : ((n : ℝ) + ((n / 6 : ℕ) : ℝ) + ((n / 10 : ℕ) : ℝ) + ((n / 2310 : ℕ) : ℝ) -
      (((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) +
       ((n / 7 : ℕ) : ℝ) + ((n / 11 : ℕ) : ℝ))) * Real.log n = (sylvF r : ℝ) * Real.log n := by
    have hFc : ((n : ℝ) + ((n / 6 : ℕ) : ℝ) + ((n / 10 : ℕ) : ℝ) + ((n / 2310 : ℕ) : ℝ) -
      (((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) +
       ((n / 7 : ℕ) : ℝ) + ((n / 11 : ℕ) : ℝ))) = (sylvF r : ℝ) := by
      rw [← sylvF_eq_mod n]; unfold sylvF; simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    exact congrArg (· * Real.log n) hFc
  have ⟨hphiLo, hphiHi⟩ := sylv_phiR_enclose r
  have hlogn : (8 : ℝ) ≤ Real.log n := by
    have h3500 : (3000 : ℝ) ≤ n := by exact_mod_cast (show 3000 ≤ n by omega)
    have hlog3000 : (8 : ℝ) ≤ Real.log 3000 := by
      have : (3000 : ℝ) = 2 ^ 3 * 3 * 5 ^ 3 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast; linarith only [h2l, h3l, h5l]
    exact hlog3000.trans (Real.log_le_log (by norm_num) h3500)
  have ⟨_, hcombUp⟩ := sylv_phi_comb_bounds hr hlogn hphiHi hphiLo
  have hnR : (3500 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv_n : (1 : ℝ) / n ≤ 1 / 3500 := one_div_le_one_div_of_le (by norm_num) hnR
  have hnd_small (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 11) :
      ((d : ℝ) - 1) / (2 * ((n : ℝ) - d)) ≤ ((d : ℝ) - 1) / 6000 := by
    have hdR1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdR : (d : ℝ) ≤ 11 := by exact_mod_cast hd
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have e2 := hnd_small 2 (by decide) (by decide)
  have e3 := hnd_small 3 (by decide) (by decide)
  have e5 := hnd_small 5 (by decide) (by decide)
  have e7 := hnd_small 7 (by decide) (by decide)
  have e11 := hnd_small 11 (by decide) (by decide)
  have hlogC :
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
      Real.log 11 / 11 - Real.log 6 / 6 - Real.log 10 / 10 - Real.log 2310 / 2310 ≤
      998407 / 1000000 := by
    rw [hlog6, hlog10, hlog2310]; linarith only [h2l, h2u, h3l, h3u, h5l, h5u, h7l, h7u, h11l, h11u]
  have hsum_d' :
      (((n / 2 : ℕ) : ℝ) * Real.log 2 + ((n / 3 : ℕ) : ℝ) * Real.log 3 +
       ((n / 5 : ℕ) : ℝ) * Real.log 5 + ((n / 7 : ℕ) : ℝ) * Real.log 7 +
       ((n / 11 : ℕ) : ℝ) * Real.log 11) -
      ((n : ℝ) * Real.log 1 + ((n / 6 : ℕ) : ℝ) * Real.log 6 +
       ((n / 10 : ℕ) : ℝ) * Real.log 10 + ((n / 2310 : ℕ) : ℝ) * Real.log 2310) =
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
       Real.log 11 / 11 - Real.log 6 / 6 - Real.log 10 / 10 - Real.log 2310 / 2310) * n +
      (((r % 6 : ℕ) : ℝ) / 6 * Real.log 6 + ((r % 10 : ℕ) : ℝ) / 10 * Real.log 10 +
       ((r % 2310 : ℕ) : ℝ) / 2310 * Real.log 2310 -
       (((r % 2 : ℕ) : ℝ) / 2 * Real.log 2 + ((r % 3 : ℕ) : ℝ) / 3 * Real.log 3 +
        ((r % 5 : ℕ) : ℝ) / 5 * Real.log 5 + ((r % 7 : ℕ) : ℝ) / 7 * Real.log 7 +
        ((r % 11 : ℕ) : ℝ) / 11 * Real.log 11)) := by
    rw [hmod 2 (by decide) (by decide), hmod 3 (by decide) (by decide),
      hmod 5 (by decide) (by decide), hmod 7 (by decide) (by decide),
      hmod 11 (by decide) (by decide), hmod 6 (by decide) (by decide),
      hmod 10 (by decide) (by decide), hmod 2310 (by decide) (by decide), Real.log_one, mul_zero]
    ring
  have hlog60 : (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log 5 +
      (1 / 2 : ℝ) * Real.log 7 + (1 / 2 : ℝ) * Real.log 11 -
      ((1 / 2 : ℝ) * Real.log 1 + (1 / 2 : ℝ) * Real.log 6 + (1 / 2 : ℝ) * Real.log 10 +
       (1 / 2 : ℝ) * Real.log 2310) = -(Real.log 2 + (1 / 2) * Real.log 3 + (1 / 2) * Real.log 5) := by
    rw [Real.log_one, hlog6, hlog10, hlog2310]; ring
  have hinv_bound1 : (1 : ℝ) / n + 6 / n + 10 / n + 2310 / n ≤ 2327 / 3500 := by
    have : (1 : ℝ) / n + 6 / n + 10 / n + 2310 / n = 2327 * (1 / n) := by ring
    linarith only [this, hinv_n]
  have hlin_cancel : (n : ℝ) / 2 + n / 3 + n / 5 + n / 7 + n / 11 -
      ((n : ℝ) / 1 + n / 6 + n / 10 + n / 2310) = 0 := by ring
  simp only [Nat.div_one, Nat.cast_one] at a1
  norm_num at a1 a6 a10 a2310 b2 b3 b5 b7 b11 e2 e3 e5 e7 e11 hsum_d' hlog60 hinv_bound1 hlin_cancel
  have hlogC_n := mul_le_mul_of_nonneg_right hlogC (by positivity : (0 : ℝ) ≤ n)
  linarith only [a1, a6, a10, a2310, b2, b3, b5, b7, b11, e2, e3, e5, e7, e11,
    hF', hsum_d', hlog60, hlin_cancel, hcombUp, hlogC_n, h2l, h3l, h5l, hinv_bound1]

private theorem sylv_log_ratio_bounds {n : ℕ} (hn : 3500 ≤ n) :
    let logR :=
      Real.log (n.factorial : ℝ) + Real.log ((n / 6).factorial : ℝ) +
      Real.log ((n / 10).factorial : ℝ) + Real.log ((n / 2310).factorial : ℝ) -
      (Real.log ((n / 2).factorial : ℝ) + Real.log ((n / 3).factorial : ℝ) +
       Real.log ((n / 5).factorial : ℝ) + Real.log ((n / 7).factorial : ℝ) +
       Real.log ((n / 11).factorial : ℝ))
    (998404 / 1000000 : ℝ) * n - (3 / 2 : ℝ) * Real.log n - 9 / 10 ≤ logR ∧
    logR ≤ (998407 / 1000000 : ℝ) * n + (3 / 2 : ℝ) * Real.log n - 7 / 10 :=
  ⟨sylv_log_ratio_lower hn, sylv_log_ratio_upper hn⟩

private theorem lcmUpto_succ' (n : ℕ) : Nat.lcmUpto (n + 1) = (n + 1).lcm (Nat.lcmUpto n) := by
  unfold Nat.lcmUpto
  have he : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [he, lcm_insert]; rfl

private def lcmStep : ℕ → ℕ → ℕ → ℕ
  | 0, _, l => l
  | k + 1, n, l => lcmStep k (n + 1) ((n + 1).lcm l)

private theorem lcmStep_eq (k n : ℕ) : lcmStep k n (Nat.lcmUpto n) = Nat.lcmUpto (n + k) := by
  induction k generalizing n with
  | zero => simp [lcmStep]
  | succ k ih =>
    simp only [lcmStep, ← lcmUpto_succ', ih, show n + 1 + k = n + (k + 1) by omega]

private def sylvTinyCheck : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | k + 1, n, l, p10, p29, p50, p127 =>
    let okUp := decide (p10 * l ≤ p29)
    let okLo := if n < 97 then decide (p127 ≤ 5 * p50 * l) else decide (p127 ≤ p50 * l)
    okUp && okLo && sylvTinyCheck k (n + 1) ((n + 1).lcm l) (p10 * 10) (p29 * 29) (p50 * 50) (p127 * 127)

private theorem sylvTinyCheck_sound (k n : ℕ)
    (h : sylvTinyCheck k n (Nat.lcmUpto n) (10 ^ n) (29 ^ n) (50 ^ n) (127 ^ n) = true)
    {j : ℕ} (h1 : n ≤ j) (h2 : j < n + k) :
    10 ^ j * Nat.lcmUpto j ≤ 29 ^ j ∧
      (if j < 97 then 127 ^ j ≤ 5 * 50 ^ j * Nat.lcmUpto j else 127 ^ j ≤ 50 ^ j * Nat.lcmUpto j) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [sylvTinyCheck, Bool.and_eq_true, decide_eq_true_eq, ← lcmUpto_succ', ← pow_succ] at h
    rcases eq_or_lt_of_le h1 with rfl | hj
    · refine ⟨h.1.1, ?_⟩
      split_ifs with hlt
      · simpa [hlt] using h.1.2
      · simpa [hlt] using h.1.2
    · exact ih (n + 1) h.2 hj (by omega)

private def sylvCheckpointCheck : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | d :: ds, n, l =>
    let l' := lcmStep d n l
    decide (10 ^ n * l' ≤ 29 ^ n) &&
    decide (127 ^ (n + d) ≤ 50 ^ (n + d) * l) &&
    sylvCheckpointCheck ds (n + d) l'

private theorem sylvCheckpointCheck_sound (ds : List ℕ) (n : ℕ)
    (h : sylvCheckpointCheck ds n (Nat.lcmUpto n) = true)
    {j : ℕ} (h1 : n ≤ j) (h2 : j < n + ds.sum) :
    (Nat.lcmUpto j : ℝ) ≤ (29 / 10 : ℝ) ^ j ∧ (127 / 50 : ℝ) ^ j ≤ (Nat.lcmUpto j : ℝ) := by
  induction ds generalizing n with
  | nil =>
    simp only [List.sum_nil, add_zero] at h2
    omega
  | cons d ds ih =>
    simp only [sylvCheckpointCheck, lcmStep_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.sum_cons] at h2
    by_cases hjd : j ≤ n + d
    · have hmono1 : Nat.lcmUpto j ≤ Nat.lcmUpto (n + d) :=
        Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hjd)
      have hmono2 : Nat.lcmUpto n ≤ Nat.lcmUpto j :=
        Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto h1)
      constructor
      · have hup : (Nat.lcmUpto (n + d) : ℝ) ≤ (29 / 10 : ℝ) ^ n := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          exact_mod_cast (show Nat.lcmUpto (n + d) * 10 ^ n ≤ 29 ^ n by rw [mul_comm]; exact h.1.1)
        exact (by exact_mod_cast hmono1 : (Nat.lcmUpto j : ℝ) ≤ Nat.lcmUpto (n + d)).trans
          (hup.trans (pow_le_pow_right₀ (by norm_num) h1))
      · have hlo : (127 / 50 : ℝ) ^ (n + d) ≤ (Nat.lcmUpto n : ℝ) := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          exact_mod_cast (show 127 ^ (n + d) ≤ Nat.lcmUpto n * 50 ^ (n + d) by
            rw [mul_comm]; exact h.1.2)
        exact (pow_le_pow_right₀ (by norm_num) hjd).trans
          (hlo.trans (by exact_mod_cast hmono2))
    · exact ih (n + d) h.2 (by omega) (by omega)

private def sylvCheckSteps : List ℕ :=
  [21, 5, 6, 12, 18, 13, 13, 22, 17, 18, 15, 22, 25, 25, 27, 27, 32, 34, 30, 34,
   36, 38, 48, 48, 50, 46, 64, 60, 56, 60, 78, 80, 84, 87, 97, 78, 96, 124, 119,
   123, 148, 142, 164, 164, 150, 180, 216, 210, 38]

set_option maxRecDepth 20000 in
private theorem sylv_base_small {n : ℕ} (hn : n < 3500) :
    (Nat.lcmUpto n : ℝ) ≤ (29 / 10 : ℝ) ^ n ∧
      (if n < 97 then (127 / 50 : ℝ) ^ n ≤ 5 * (Nat.lcmUpto n : ℝ)
       else (127 / 50 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ)) := by
  by_cases h200 : n < 200
  · have hcert : sylvTinyCheck 200 0 1 1 1 1 1 = true := by decide +kernel
    have h := sylvTinyCheck_sound 200 0 (by simpa [Nat.lcmUpto] using hcert) (Nat.zero_le n) (by omega)
    constructor
    · rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast (show Nat.lcmUpto n * 10 ^ n ≤ 29 ^ n by rw [mul_comm]; exact h.1)
    · split_ifs with hlt
      · rw [div_pow, div_le_iff₀ (by positivity)]
        have h' : 127 ^ n ≤ 5 * 50 ^ n * Nat.lcmUpto n := by simpa [hlt] using h.2
        have h'' : (127 : ℝ) ^ n ≤ 5 * (50 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) := by exact_mod_cast h'
        linarith
      · rw [div_pow, div_le_iff₀ (by positivity)]
        have h' : 127 ^ n ≤ 50 ^ n * Nat.lcmUpto n := by simpa [hlt] using h.2
        have h'' : (127 : ℝ) ^ n ≤ (50 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) := by exact_mod_cast h'
        linarith
  · have hcert : sylvCheckpointCheck sylvCheckSteps 200 (lcmStep 200 0 1) = true := by decide +kernel
    have h200eq : lcmStep 200 0 1 = Nat.lcmUpto 200 := by
      simpa [Nat.lcmUpto] using lcmStep_eq 200 0
    rw [h200eq] at hcert
    have hsum : sylvCheckSteps.sum = 3300 := by decide
    have ⟨hu, hl⟩ := sylvCheckpointCheck_sound sylvCheckSteps 200 hcert (j := n) (by omega) (by omega)
    exact ⟨hu, by rwa [ite_eq_right (by omega : ¬ n < 97)]⟩

/-- Coupled Sylvester-2310 bounds for all `n`: upper base `29/10 = 2.90`, lower base `127/50 = 2.54`. -/
private theorem lcmUpto_sharp_coupled (n : ℕ) :
    (Nat.lcmUpto n : ℝ) ≤ (29 / 10 : ℝ) ^ n ∧
      (if n < 97 then (127 / 50 : ℝ) ^ n ≤ 5 * (Nat.lcmUpto n : ℝ)
       else (127 / 50 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < 3500
    · exact sylv_base_small hsmall
    have hn : 3500 ≤ n := by omega
    have hlog := log_small_enclosures
    have hBl := hlog.2.2.2.2.2.2.2.2.2.2.1
    have hBu := hlog.2.2.2.2.2.2.2.2.2.2.2.1
    have hAl := hlog.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAu := hlog.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hihU (d : ℕ) (hd : 2 ≤ d) : Real.log (Nat.lcmUpto (n / d) : ℝ) ≤ (n / d : ℕ) * Real.log (29 / 10) := by
      have hle := (ih (n / d) (Nat.div_lt_self (by omega) (by omega))).1
      have h1 := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos _) hle
      rwa [Real.log_pow] at h1
    have hihL (d : ℕ) (hd : 2 ≤ d) (hge : 97 ≤ n / d) :
        (n / d : ℕ) * Real.log (127 / 50) ≤ Real.log (Nat.lcmUpto (n / d) : ℝ) := by
      have hle := (ih (n / d) (Nat.div_lt_self (by omega) (by omega))).2
      rw [ite_eq_right (by omega : ¬ n / d < 97)] at hle
      have h1 := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at h1
    have hdiv_le (d : ℕ) (hd : 0 < d) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      rw [le_div_iff₀ hd0]
      exact_mod_cast Nat.div_mul_le_self n d
    have hdiv_ge (d : ℕ) (hd : 0 < d) : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      have h1 : n < d * (n / d) + d := by
        have := Nat.div_add_mod n d; have := Nat.mod_lt n hd; omega
      have h2 : (n : ℝ) ≤ d * (n / d : ℕ) + d := by exact_mod_cast h1.le
      rw [sub_le_iff_le_add, div_le_iff₀ hd0]
      linarith
    have ⟨hRlo, hRhi⟩ := sylv_log_ratio_bounds hn
    have hlogn_lin : Real.log n ≤ 817 / 100 + ((n : ℝ) - 3500) / 3500 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n) (by norm_num : (0 : ℝ) < 3500))
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have hlog3500 : Real.log 3500 ≤ 817 / 100 := by
        have : (3500 : ℝ) = 2 ^ 2 * 5 ^ 3 * 7 := by norm_num
        rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]
        push_cast; linarith [hlog.2.1, hlog.2.2.2.2.2.1, hlog.2.2.2.2.2.2.2.1]
      linarith
    have hnR : (3500 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have hBpos : 0 ≤ Real.log (29 / 10) := by linarith
    have hApos : 0 ≤ Real.log (127 / 50) := by linarith
    have hlposN (u : ℕ) : 0 < Nat.lcmUpto u := Nat.lcmUpto_pos u
    have hlposR (u : ℕ) : (0 : ℝ) < (Nat.lcmUpto u : ℝ) := by exact_mod_cast Nat.lcmUpto_pos u
    have hlne (u : ℕ) : (Nat.lcmUpto u : ℝ) ≠ 0 := (hlposR u).ne'
    have hfne (u : ℕ) : (u.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero u
    have hBnL := mul_le_mul_of_nonneg_left hBl hn0
    have hBnU := mul_le_mul_of_nonneg_left hBu hn0
    have hAnL := mul_le_mul_of_nonneg_left hAl hn0
    have hAnU := mul_le_mul_of_nonneg_left hAu hn0
    constructor
    · -- Upper bound: log(lcmUpto n) <= n * log(29/10)
      have hdvd := sylvester2310_upper_dvd n
      have hposR : 0 < Nat.lcmUpto (n / 15) * Nat.lcmUpto (n / 22) * Nat.lcmUpto (n / 28) *
          Nat.lcmUpto (n / 35) * Nat.lcmUpto (n / 616) *
          (n.factorial * (n / 6).factorial * (n / 10).factorial * (n / 2310).factorial) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hlposN _) (hlposN _))
          (hlposN _)) (hlposN _)) (hlposN _)) (by positivity)
      have hposL : (0 : ℝ) < Nat.lcmUpto n * Nat.lcmUpto (n / 17) * Nat.lcmUpto (n / 23) *
          Nat.lcmUpto (n / 29) * ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
          (n / 7).factorial * (n / 11).factorial) :=
        mul_pos (mul_pos (mul_pos (mul_pos (hlposR _) (hlposR _)) (hlposR _)) (hlposR _)) (by positivity)
      have hle : (Nat.lcmUpto n * Nat.lcmUpto (n / 17) * Nat.lcmUpto (n / 23) * Nat.lcmUpto (n / 29) *
          ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
           (n / 7).factorial * (n / 11).factorial) : ℝ) ≤
        Nat.lcmUpto (n / 15) * Nat.lcmUpto (n / 22) * Nat.lcmUpto (n / 28) *
          Nat.lcmUpto (n / 35) * Nat.lcmUpto (n / 616) *
          (n.factorial * (n / 6).factorial * (n / 10).factorial * (n / 2310).factorial) := by
        exact_mod_cast Nat.le_of_dvd hposR hdvd
      have hL := Real.log_le_log hposL hle
      simp only [Real.log_mul, hlne, hfne, ne_eq, mul_eq_zero, or_self, not_false_eq_true] at hL
      have hu15 := (hihU 15 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 15 (by decide)) hBpos)
      have hu22 := (hihU 22 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 22 (by decide)) hBpos)
      have hu28 := (hihU 28 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 28 (by decide)) hBpos)
      have hu35 := (hihU 35 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 35 (by decide)) hBpos)
      have hu616 := (hihU 616 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 616 (by decide)) hBpos)
      have hl17 := (mul_le_mul_of_nonneg_right (hdiv_ge 17 (by decide)) hApos).trans (hihL 17 (by decide) (by omega))
      have hl23 := (mul_le_mul_of_nonneg_right (hdiv_ge 23 (by decide)) hApos).trans (hihL 23 (by decide) (by omega))
      have hl29 := (mul_le_mul_of_nonneg_right (hdiv_ge 29 (by decide)) hApos).trans (hihL 29 (by decide) (by omega))
      have hlog_final : Real.log (Nat.lcmUpto n : ℝ) ≤ (n : ℝ) * Real.log (29 / 10) := by
        linarith [hL, hRhi, hu15, hu22, hu28, hu35, hu616, hl17, hl23, hl29, hlogn_lin, hnR,
          hBnL, hBnU, hAnL, hAu]
      rw [← Real.log_pow] at hlog_final
      exact (Real.log_le_log_iff (hlposR n) (by positivity)).mp hlog_final
    · -- Lower bound: since n >= 3500 >= 97, prove (127/50)^n <= lcmUpto n
      rw [ite_eq_right (by omega : ¬ n < 97)]
      have hdvd := sylvester2310_lower_dvd n
      have hposR : 0 < (n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
          (n / 7).factorial * (n / 11).factorial *
          (Nat.lcmUpto n * Nat.lcmUpto (n / 13) * Nat.lcmUpto (n / 19) * Nat.lcmUpto (n / 31)) :=
        Nat.mul_pos (by positivity)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hlposN _) (hlposN _)) (hlposN _)) (hlposN _))
      have hposL : (0 : ℝ) < n.factorial * (n / 6).factorial * (n / 10).factorial *
          (n / 2310).factorial * (Nat.lcmUpto (n / 14) * Nat.lcmUpto (n / 21)) :=
        mul_pos (by positivity) (mul_pos (hlposR _) (hlposR _))
      have hle : (n.factorial * (n / 6).factorial * (n / 10).factorial * (n / 2310).factorial *
          (Nat.lcmUpto (n / 14) * Nat.lcmUpto (n / 21)) : ℝ) ≤
        (n / 2).factorial * (n / 3).factorial * (n / 5).factorial *
          (n / 7).factorial * (n / 11).factorial *
          (Nat.lcmUpto n * Nat.lcmUpto (n / 13) * Nat.lcmUpto (n / 19) * Nat.lcmUpto (n / 31)) := by
        exact_mod_cast Nat.le_of_dvd hposR hdvd
      have hL := Real.log_le_log hposL hle
      simp only [Real.log_mul, hlne, hfne, ne_eq, mul_eq_zero, or_self, not_false_eq_true] at hL
      have hu13 := (hihU 13 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 13 (by decide)) hBpos)
      have hu19 := (hihU 19 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 19 (by decide)) hBpos)
      have hu31 := (hihU 31 (by decide)).trans (mul_le_mul_of_nonneg_right (hdiv_le 31 (by decide)) hBpos)
      have hl14 := (mul_le_mul_of_nonneg_right (hdiv_ge 14 (by decide)) hApos).trans (hihL 14 (by decide) (by omega))
      have hl21 := (mul_le_mul_of_nonneg_right (hdiv_ge 21 (by decide)) hApos).trans (hihL 21 (by decide) (by omega))
      have hlog_final : (n : ℝ) * Real.log (127 / 50) ≤ Real.log (Nat.lcmUpto n : ℝ) := by
        linarith [hL, hRlo, hu13, hu19, hu31, hl14, hl21, hlogn_lin, hnR,
          hBnU, hAnL, hAnU, hAu]
      rw [← Real.log_pow] at hlog_final
      exact (Real.log_le_log_iff (by positivity) (hlposR n)).mp hlog_final

/-- Uniform elementary Sylvester-2310 upper LCM bound, strictly sharpening Hanson's `3^n`. -/
theorem lcmUpto_le_sharp (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ (29 / 10 : ℝ) ^ n :=
  (lcmUpto_sharp_coupled n).1

/-- Sharp elementary Sylvester-2310 lower LCM bound with unit prefactor for `97 ≤ n`. -/
theorem lcmUpto_lower_sharp_of_ge {n : ℕ} (hn : 97 ≤ n) :
    (127 / 50 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ) := by
  have h := (lcmUpto_sharp_coupled n).2
  rwa [ite_eq_right (by omega : ¬ n < 97)] at h

/-- All-`n` sharp elementary Sylvester-2310 lower LCM bound, sharpening `(49/20)^n / 4`. -/
theorem lcmUpto_lower_sharp (n : ℕ) :
    (127 / 50 : ℝ) ^ n ≤ 5 * (Nat.lcmUpto n : ℝ) := by
  have h := (lcmUpto_sharp_coupled n).2
  split_ifs at h
  · exact h
  · linarith [show (0 : ℝ) ≤ Nat.lcmUpto n by positivity]

/-- Sharp elementary Chebyshev `ψ` bound `ψ(x) ≤ x log(29/10)`. -/
theorem psi_le_log_sharp {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ x * Real.log (29 / 10) := by
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  calc
    _ ≤ Real.log ((29 / 10 : ℝ) ^ ⌊x⌋₊) :=
      Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos _) (lcmUpto_le_sharp ⌊x⌋₊)
    _ ≤ _ := by
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hx) (Real.log_nonneg (by norm_num))

/-- Sharp elementary Chebyshev `θ` bound `θ(x) ≤ x log(29/10)`. -/
theorem theta_le_log_sharp {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ x * Real.log (29 / 10) :=
  (Chebyshev.theta_le_psi x).trans (psi_le_log_sharp hx)

end SylvesterLCM

/-! ## Exact Kummer double-carry cancellation and asymmetric `(5 : 4)` Padé separation -/

section KummerPade54

open Finset Polynomial PadeSmoothSeparation ChebyshevAndSharpPade Filter
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth

private theorem sub_mod_cases {q n j : ℕ} (hq : 0 < q) (hj : j ≤ n) :
    (j % q ≤ n % q → (n - j) % q = n % q - j % q) ∧
    (n % q < j % q → (n - j) % q = q + n % q - j % q) := by
  have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hj' : j = q * (j / q) + j % q := (Nat.div_add_mod j q).symm
  have hrn : n % q < q := Nat.mod_lt n hq
  have hrj : j % q < q := Nat.mod_lt j hq
  constructor
  · intro hle
    have hqle : j / q ≤ n / q := Nat.div_le_div_right hj
    have heq : n - j = (n % q - j % q) + q * (n / q - j / q) := by
      have : q * (j / q) ≤ q * (n / q) := Nat.mul_le_mul_left q hqle
      rw [Nat.mul_sub]
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro hlt
    have hqlt : j / q < n / q := by
      by_contra h
      push Not at h
      have : q * (n / q) ≤ q * (j / q) := Nat.mul_le_mul_left q h
      omega
    have heq : n - j = (q + n % q - j % q) + q * (n / q - j / q - 1) := by
      have h1 : q * (j / q + 1) ≤ q * (n / q) := Nat.mul_le_mul_left q hqlt
      have h2 : q * (n / q - j / q - 1) + q * (j / q) + q = q * (n / q) := by
        have : (n / q - j / q - 1) + j / q + 1 = n / q := by omega
        calc q * (n / q - j / q - 1) + q * (j / q) + q
            = q * ((n / q - j / q - 1) + j / q + 1) := by ring
          _ = q * (n / q) := by rw [this]
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Exact double-carry Kummer criterion: whenever `2*(n/q) + b/q + 2 ≤ (2*n + b + 1)/q`,
every index `0 ≤ j ≤ n` forces a base-`q` carry in either `b + j` or `n + (n - j)`. -/
theorem double_carry_forces_choose_carry {q n b j : ℕ} (hq : 0 < q) (hj : j ≤ n)
    (hdc : 2 * (n / q) + b / q + 2 ≤ (2 * n + b + 1) / q) :
    q ≤ b % q + j % q ∨ q ≤ n % q + (n - j) % q := by
  have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hb : b = q * (b / q) + b % q := (Nat.div_add_mod b q).symm
  have hrn : n % q < q := Nat.mod_lt n hq
  have hrb : b % q < q := Nat.mod_lt b hq
  have hrj : j % q < q := Nat.mod_lt j hq
  have hrem : 2 * q ≤ 2 * (n % q) + b % q + 1 := by
    have hmul : q * (2 * (n / q) + b / q + 2) ≤ 2 * n + b + 1 :=
      (Nat.mul_le_mul_left q hdc).trans (Nat.mul_div_le (2 * n + b + 1) q)
    nlinarith
  have ⟨hm1, hm2⟩ := sub_mod_cases hq hj
  by_cases hjn : j % q ≤ n % q
  · by_cases hbj : q ≤ b % q + j % q
    · exact Or.inl hbj
    · right
      rw [hm1 hjn]
      omega
  · right
    rw [hm2 (by omega)]
    omega

/-- The exact number of prime-power levels `p^i ≤ 2n + b + 1` where the double-carry
condition holds for `(n, b)`. -/
def doubleCarryExp (n b p : ℕ) : ℕ :=
  ((Ico 1 (p.log (2 * n + b + 1) + 1)).filter
    (fun i => 2 * (n / p ^ i) + b / p ^ i + 2 ≤ (2 * n + b + 1) / p ^ i)).card

/-- Every double-carry prime-power level contributes to the `p`-adic valuation of every
unsigned coefficient `(b + j).choose j * (2n - j).choose n` of `padePolyQ n b`. -/
theorem doubleCarryExp_le_factorization_Q_term {p n b j : ℕ} (hp : p.Prime) (hj : j ≤ n) :
    doubleCarryExp n b p ≤ ((b + j).choose j * (2 * n - j).choose n).factorization p := by
  let B := p.log (2 * n + b + 1) + 1
  have hB1 : p.log (b + j) < B :=
    (Nat.log_mono_right (show b + j ≤ 2 * n + b + 1 by omega)).trans_lt (Nat.lt_succ_self _)
  have hB2 : p.log ((n - j) + n) < B :=
    (Nat.log_mono_right (show (n - j) + n ≤ 2 * n + b + 1 by omega)).trans_lt (Nat.lt_succ_self _)
  have hpos1 : 0 < (b + j).choose j := Nat.choose_pos (by omega)
  have hpos2 : 0 < (2 * n - j).choose n := Nat.choose_pos (by omega)
  rw [Nat.factorization_mul hpos1.ne' hpos2.ne', Finsupp.add_apply,
    show 2 * n - j = (n - j) + n by omega,
    Nat.factorization_choose' hp hB1, Nat.factorization_choose' hp hB2]
  let S := (Ico 1 B).filter (fun i => 2 * (n / p ^ i) + b / p ^ i + 2 ≤ (2 * n + b + 1) / p ^ i)
  let A := (Ico 1 B).filter (fun i => p ^ i ≤ j % p ^ i + b % p ^ i)
  let C := (Ico 1 B).filter (fun i => p ^ i ≤ n % p ^ i + (n - j) % p ^ i)
  change S.card ≤ A.card + C.card
  have hsub : S ⊆ A ∪ C := by
    intro i hi
    simp only [S, A, C, mem_filter, mem_union] at hi ⊢
    rcases double_carry_forces_choose_carry (pow_pos hp.pos i) hj hi.2 with h1 | h2
    · left; exact ⟨hi.1, by omega⟩
    · right; exact ⟨hi.1, h2⟩
  exact (card_le_card hsub).trans (card_union_le A C)

/-- Any integer dividing every unsigned `padePolyQ n b` coefficient divides all three
integer Padé polynomials `padePolyP n b`, `padePolyQ n b`, and `padePolyE n b`. -/
theorem dvd_pade_polynomials_of_Q_terms {G n b : ℕ}
    (hQterms : ∀ j ≤ n, G ∣ (b + j).choose j * (2 * n - j).choose n) :
    C (G : ℤ) ∣ padePolyP n b ∧ C (G : ℤ) ∣ padePolyQ n b ∧ C (G : ℤ) ∣ padePolyE n b := by
  have hQ : C (G : ℤ) ∣ padePolyQ n b := by
    change C (G : ℤ) ∣ ∑ j ∈ range (n + 1), monomial j
      ((-1 : ℤ) ^ n * (b + j).choose j * (2 * n - j).choose n)
    apply Finset.dvd_sum
    intro j hj
    have hd : (G : ℤ) ∣ ((b + j).choose j : ℤ) * ((2 * n - j).choose n : ℤ) := by
      exact_mod_cast hQterms j (by simpa using hj)
    rw [mul_assoc]
    obtain ⟨k, hk⟩ := dvd_mul_of_dvd_right hd ((-1 : ℤ) ^ n)
    exact ⟨monomial j k, by rw [hk, C_mul_monomial]⟩
  let F : ℤ[X] := (1 - X) ^ (b + n + 1) * padePolyQ n b
  have hF := (C_dvd_iff_dvd_coeff (G : ℤ) F).mp (dvd_mul_of_dvd_right hQ _)
  have id : padePolyP n b - F = X ^ (2 * n + 1) * padePolyE n b := pade_poly_remainder n b
  refine ⟨(C_dvd_iff_dvd_coeff ..).mpr (fun j => ?_), hQ, (C_dvd_iff_dvd_coeff ..).mpr (fun j => ?_)⟩
  · by_cases hj : j ≤ n
    · have h := congrArg (fun f : ℤ[X] => f.coeff j) id
      simp only [coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega : ¬ 2 * n + 1 ≤ j), sub_eq_zero] at h
      exact h ▸ hF j
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [padePolyP_natDegree]; omega)]
      exact dvd_zero _
  · have h := congrArg (fun f : ℤ[X] => f.coeff (j + (2 * n + 1))) id
    simp only [coeff_sub, coeff_X_pow_mul, coeff_eq_zero_of_natDegree_lt
      (show (padePolyP n b).natDegree < j + (2 * n + 1) by rw [padePolyP_natDegree]; omega),
      zero_sub] at h
    rw [← h]
    exact dvd_neg.mpr (hF _)

private theorem lcm_interval_card {p L U : ℕ} (hp : p.Prime) (hLU : L ≤ U) (hU : U ≤ M) :
    ((Ico 1 (p.log M + 1)).filter (fun i => L < p ^ i ∧ p ^ i ≤ U)).card =
      (Nat.lcmUpto U / Nat.lcmUpto L).factorization p := by
  rw [Nat.factorization_div (Nat.lcmUpto_dvd_lcmUpto hLU), Finsupp.coe_tsub, Pi.sub_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  by_cases hU0 : U = 0
  · subst hU0
    have hL0 : L = 0 := by omega
    subst hL0
    simp only [Nat.log_zero_right, tsub_self]
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [mem_filter, mem_Ico, notMem_empty, iff_false, not_and]
    intro _ h1 h2; omega
  · have hset : (Ico 1 (p.log M + 1)).filter (fun i => L < p ^ i ∧ p ^ i ≤ U) =
        Ioc (p.log L) (p.log U) := by
      ext i
      simp only [mem_filter, mem_Ico, mem_Ioc]
      have hlogMU : p.log U ≤ p.log M := Nat.log_mono_right hU
      have hhi : p ^ i ≤ U ↔ i ≤ p.log U := (Nat.le_log_iff_pow_le hp.one_lt hU0).symm
      by_cases hL0 : L = 0
      · subst hL0
        rw [Nat.log_zero_right, hhi]
        have hpos : 0 < p ^ i := pow_pos hp.pos i
        omega
      · rw [← Nat.log_lt_iff_lt_pow hp.one_lt hL0, hhi]
        omega
    rw [hset, Nat.card_Ioc]

/-- The single-interval effective common divisor for the asymmetric `(5 : 4)` Padé rows. -/
def pade54DivisorEff (r : ℕ) : ℕ :=
  if r = 0 then 1 else Nat.lcmUpto (7 * r - 1) / Nat.lcmUpto (5 * r)

/-- The three-interval PNT common divisor for the asymmetric `(5 : 4)` Padé rows. -/
def pade54DivisorPNT (r : ℕ) : ℕ :=
  if r = 0 then 1 else
    (Nat.lcmUpto (7 * r - 1) / Nat.lcmUpto (5 * r)) *
    (Nat.lcmUpto ((14 * r - 1) / 5) / Nat.lcmUpto (5 * r / 2)) *
    (Nat.lcmUpto ((14 * r - 1) / 8) / Nat.lcmUpto (5 * r / 3))

theorem pade54DivisorEff_pos (r : ℕ) : 0 < pade54DivisorEff r := by
  unfold pade54DivisorEff
  split_ifs with h
  · decide
  · have hd := Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto (show 5 * r ≤ 7 * r - 1 by omega))
    by_contra! h0
    rw [Nat.le_zero.mp h0, zero_mul] at hd
    exact Nat.lcmUpto_ne_zero _ hd.symm

theorem pade54DivisorPNT_pos (r : ℕ) : 0 < pade54DivisorPNT r := by
  unfold pade54DivisorPNT
  split_ifs with h
  · decide
  · have hpos (a b : ℕ) (hab : a ≤ b) : 0 < Nat.lcmUpto b / Nat.lcmUpto a := by
      have hd := Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hab)
      by_contra! h0
      rw [Nat.le_zero.mp h0, zero_mul] at hd
      exact Nat.lcmUpto_ne_zero _ hd.symm
    exact Nat.mul_pos (Nat.mul_pos (hpos _ _ (by omega)) (hpos _ _ (by omega))) (hpos _ _ (by omega))

/-- The three-interval divisor divides every unsigned `padePolyQ n b` coefficient for both
adjacent `(5 : 4)` rows `(5r - 1, 4r)` and `(5r, 4r - 1)`. -/
theorem pade54DivisorPNT_dvd_Q_term {r n b j : ℕ} (hr : 1 ≤ r)
    (_hn1 : 5 * r - 1 ≤ n) (hn2 : n ≤ 5 * r) (_hb1 : 4 * r - 1 ≤ b) (hb2 : b ≤ 4 * r)
    (hsum : n + b + 1 = 9 * r) (hj : j ≤ n) :
    pade54DivisorPNT r ∣ (b + j).choose j * (2 * n - j).choose n := by
  have hne1 : pade54DivisorPNT r ≠ 0 := (pade54DivisorPNT_pos r).ne'
  have hne2 : (b + j).choose j * (2 * n - j).choose n ≠ 0 :=
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))).ne'
  apply (Nat.factorization_prime_le_iff_dvd hne1 hne2).mp
  intro p hp
  refine le_trans ?_ (doubleCarryExp_le_factorization_Q_term hp hj)
  unfold pade54DivisorPNT
  rw [ite_eq_right (by omega : r ≠ 0)]
  have hqpos (a c : ℕ) (hac : a ≤ c) : Nat.lcmUpto c / Nat.lcmUpto a ≠ 0 := by
    have hd := Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hac)
    intro h0; rw [h0, zero_mul] at hd; exact Nat.lcmUpto_ne_zero _ hd.symm
  rw [Nat.factorization_mul (mul_ne_zero (hqpos _ _ (by omega)) (hqpos _ _ (by omega)))
        (hqpos _ _ (by omega)),
      Nat.factorization_mul (hqpos _ _ (by omega)) (hqpos _ _ (by omega)),
      Finsupp.add_apply, Finsupp.add_apply]
  let M := 2 * n + b + 1
  have hM : 14 * r - 1 ≤ M := by dsimp [M]; omega
  rw [← lcm_interval_card hp (show 5 * r ≤ 7 * r - 1 by omega) (show 7 * r - 1 ≤ M by omega),
      ← lcm_interval_card hp (show 5 * r / 2 ≤ (14 * r - 1) / 5 by omega) (show (14 * r - 1) / 5 ≤ M by omega),
      ← lcm_interval_card hp (show 5 * r / 3 ≤ (14 * r - 1) / 8 by omega) (show (14 * r - 1) / 8 ≤ M by omega)]
  let B := p.log M + 1
  let S1 := (Ico 1 B).filter (fun i => 5 * r < p ^ i ∧ p ^ i ≤ 7 * r - 1)
  let S2 := (Ico 1 B).filter (fun i => 5 * r / 2 < p ^ i ∧ p ^ i ≤ (14 * r - 1) / 5)
  let S3 := (Ico 1 B).filter (fun i => 5 * r / 3 < p ^ i ∧ p ^ i ≤ (14 * r - 1) / 8)
  let D := (Ico 1 B).filter (fun i => 2 * (n / p ^ i) + b / p ^ i + 2 ≤ M / p ^ i)
  change S1.card + S2.card + S3.card ≤ D.card
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [S1, S2, mem_filter] at h1 h2; omega
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro i h1 h3
    simp only [S1, S3, mem_filter] at h1 h3; omega
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro i h2 h3
    simp only [S2, S3, mem_filter] at h2 h3; omega
  have hsub : S1 ∪ S2 ∪ S3 ⊆ D := by
    intro i hi
    simp only [S1, S2, S3, D, mem_union, mem_filter] at hi ⊢
    rcases hi with (⟨hI, hlo, hhi⟩ | ⟨hI, hlo, hhi⟩) | ⟨hI, hlo, hhi⟩
    · refine ⟨hI, ?_⟩
      have hq : 0 < p ^ i := pow_pos hp.pos i
      have h1 : n / p ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : b / p ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h3 : 2 ≤ M / p ^ i := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      omega
    · refine ⟨hI, ?_⟩
      have hq : 0 < p ^ i := pow_pos hp.pos i
      have h1 : n / p ^ i ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      have h2 : b / p ^ i ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      have h3 : 5 ≤ M / p ^ i := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      omega
    · refine ⟨hI, ?_⟩
      have hq : 0 < p ^ i := pow_pos hp.pos i
      have h1 : n / p ^ i ≤ 2 := by
        rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      have h2 : b / p ^ i ≤ 2 := by
        rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      have h3 : 8 ≤ M / p ^ i := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      omega
  rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
  exact card_le_card hsub

/-- The effective single-interval divisor divides the three-interval divisor, hence also
divides every unsigned `padePolyQ n b` coefficient for both `(5 : 4)` rows. -/
theorem pade54DivisorEff_dvd_PNT (r : ℕ) : pade54DivisorEff r ∣ pade54DivisorPNT r := by
  unfold pade54DivisorEff pade54DivisorPNT
  split_ifs
  · exact dvd_refl 1
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- Exact Stirling bound on the asymmetric `(5 : 4)` Padé factorial normalization. -/
theorem padeScale_54_le {r : ℕ} (hr : 1 ≤ r) :
    padeScale (5 * r - 1) (4 * r) ≤ ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) ^ r ∧
    padeScale (5 * r) (4 * r - 1) ≤ ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) ^ r := by
  have h14 := stirling_log_factorial_bounds (m := 14 * r) (by omega)
  have h5 := stirling_log_factorial_bounds (m := 5 * r) (by omega)
  have h4 := stirling_log_factorial_bounds (m := 4 * r) (by omega)
  have hlog := log_small_enclosures
  have h2l := hlog.1; have h2u := hlog.2.1
  have h5l := hlog.2.2.2.2.1; have h5u := hlog.2.2.2.2.2.1
  have h7l := hlog.2.2.2.2.2.2.1; have h7u := hlog.2.2.2.2.2.2.2.1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hSpos : (0 : ℝ) < (14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4) := by positivity
  have hlogS : Real.log ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) =
      14 * Real.log 14 - 10 * Real.log 5 - 4 * Real.log 4 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have htri : (4 * r : ℝ) * ((14 * r).factorial : ℝ) /
      (((5 * r).factorial : ℝ) ^ 2 * ((4 * r).factorial : ℝ)) ≤
      ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) ^ r := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hlogS]
    have hl14 : Real.log ((14 * r : ℕ) : ℝ) = Real.log 14 + Real.log r := by
      push_cast; exact Real.log_mul (by norm_num) hr0.ne'
    have hl5 : Real.log ((5 * r : ℕ) : ℝ) = Real.log 5 + Real.log r := by
      push_cast; exact Real.log_mul (by norm_num) hr0.ne'
    have hl4 : Real.log ((4 * r : ℕ) : ℝ) = Real.log 4 + Real.log r := by
      push_cast; exact Real.log_mul (by norm_num) hr0.ne'
    have h4r : Real.log (4 * (r : ℝ)) = Real.log 4 + Real.log r := Real.log_mul (by norm_num) hr0.ne'
    have u14 := h14.2; have l5 := h5.1; have l4 := h4.1
    rw [hl14] at u14; rw [hl5] at l5; rw [hl4] at l4
    push_cast at u14 l5 l4 ⊢
    have hconst : (1 / 2 : ℝ) * Real.log 14 - Real.log 5 + (1 / 2) * Real.log 4 - 7 / 4 ≤ 0 := by
      rw [hlog14, hlog4]; linarith only [h2u, h5l, h7u]
    linarith only [u14, l5, l4, hconst]
  constructor
  · have heq : padeScale (5 * r - 1) (4 * r) =
        ((5 * r : ℝ) ^ 2 / (14 * r : ℝ)) *
          (((14 * r).factorial : ℝ) / (((5 * r).factorial : ℝ) ^ 2 * ((4 * r).factorial : ℝ))) := by
      unfold padeScale
      have h1 : 2 * (5 * r - 1) + 4 * r + 1 = 14 * r - 1 := by omega
      have h2 : ((14 * r).factorial : ℝ) = (14 * r : ℝ) * ((14 * r - 1).factorial : ℝ) := by
        have := Nat.mul_factorial_pred (show 14 * r ≠ 0 by omega)
        exact_mod_cast this.symm
      have h3 : ((5 * r).factorial : ℝ) = (5 * r : ℝ) * ((5 * r - 1).factorial : ℝ) := by
        have := Nat.mul_factorial_pred (show 5 * r ≠ 0 by omega)
        exact_mod_cast this.symm
      rw [h1]
      have hne1 : ((5 * r - 1).factorial : ℝ) ≠ 0 := by positivity
      have hne2 : ((4 * r).factorial : ℝ) ≠ 0 := by positivity
      have hne3 : ((14 * r - 1).factorial : ℝ) ≠ 0 := by positivity
      rw [h2, h3]
      field_simp [hr0.ne', hne1, hne2, hne3]
    rw [heq]
    have hcoeff : (5 * (r : ℝ)) ^ 2 / (14 * r) ≤ 4 * r := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r : ℝ)]
    have hpos_f : 0 ≤ ((14 * r).factorial : ℝ) / (((5 * r).factorial : ℝ) ^ 2 * ((4 * r).factorial : ℝ)) := by
      positivity
    calc
      _ ≤ (4 * r : ℝ) * (((14 * r).factorial : ℝ) / (((5 * r).factorial : ℝ) ^ 2 * ((4 * r).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoeff hpos_f
      _ = (4 * r : ℝ) * ((14 * r).factorial : ℝ) / (((5 * r).factorial : ℝ) ^ 2 * ((4 * r).factorial : ℝ)) := by
        ring
      _ ≤ _ := htri
  · have heq : padeScale (5 * r) (4 * r - 1) =
        (4 * r : ℝ) * ((14 * r).factorial : ℝ) / (((5 * r).factorial : ℝ) ^ 2 * ((4 * r).factorial : ℝ)) := by
      unfold padeScale
      have h1 : 2 * (5 * r) + (4 * r - 1) + 1 = 14 * r := by omega
      have h2 : ((4 * r).factorial : ℝ) = (4 * r : ℝ) * ((4 * r - 1).factorial : ℝ) := by
        have := Nat.mul_factorial_pred (show 4 * r ≠ 0 by omega)
        exact_mod_cast this.symm
      rw [h1, h2]
      have hne1 : ((5 * r).factorial : ℝ) ≠ 0 := by positivity
      have hne2 : ((4 * r - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hr0.ne', hne1, hne2]
    rw [heq]
    exact htri

/-- Unimodal three-piece upper bound on the asymmetric `(5 : 4)` denominator integrand. -/
theorem pade54_integrand_Q_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ 4 * (1 - u) ^ 5 * (1 - 8 / 9 * u) ^ 5 ≤ 2895 / 10000000 := by
  let f : ℝ → ℝ := fun x => x ^ 4 * (1 - x) ^ 5 * (1 - 8 / 9 * x) ^ 5
  have hfDeriv : ∀ x : ℝ, HasDerivAt f
      (x ^ 3 * (1 - x) ^ 4 * (1 - 8 / 9 * x) ^ 4 * (112 * x ^ 2 - 153 * x + 36) / 9) x := by
    intro x
    have d1 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have d2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 5) (-5 * (1 - x) ^ 4) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      convert hsub.pow 5 using 1; norm_num
    have d3 : HasDerivAt (fun t : ℝ => (1 - 8 / 9 * t) ^ 5) (-(40 / 9) * (1 - 8 / 9 * x) ^ 4) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - 8 / 9 * t) (-(8 / 9)) x := by
        have hmul : HasDerivAt (fun t : ℝ => 8 / 9 * t) (8 / 9) x := by
          simpa using (hasDerivAt_id x).const_mul (8 / 9 : ℝ)
        simpa using hmul.const_sub 1
      convert hsub.pow 5 using 1; norm_num; ring
    have d12 : HasDerivAt (fun t : ℝ => t ^ 4 * (1 - t) ^ 5)
        (4 * x ^ 3 * (1 - x) ^ 5 + x ^ 4 * (-5 * (1 - x) ^ 4)) x := d1.mul d2
    convert d12.mul d3 using 1
    ring
  have hmid : ∀ x ∈ Set.Icc (3021 / 10000 : ℝ) (3022 / 10000), f x ≤ 2895 / 10000000 := by
    intro x hx
    have h1 : 0 ≤ x := by linarith [hx.1]
    have h2 : 0 ≤ 1 - x := by linarith [hx.2]
    have h3 : 0 ≤ 1 - 8 / 9 * x := by linarith [hx.2]
    have h1' : x ≤ 3022 / 10000 := hx.2
    have h2' : 1 - x ≤ 6979 / 10000 := by linarith [hx.1]
    have h3' : 1 - 8 / 9 * x ≤ 1 - 8 / 9 * (3021 / 10000) := by linarith [hx.1]
    calc
      f x ≤ (3022 / 10000) ^ 4 * (6979 / 10000) ^ 5 * (1 - 8 / 9 * (3021 / 10000)) ^ 5 := by
        dsimp [f]; gcongr
      _ ≤ 2895 / 10000000 := by norm_num
  rcases le_total u (3021 / 10000) with hL | hR
  · have hmono : MonotoneOn f (Set.Icc 0 (3021 / 10000)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hfDeriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hfDeriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hfDeriv x).deriv]
        have hq : 0 ≤ 112 * x ^ 2 - 153 * x + 36 := by
          have : (3021 / 10000 : ℝ) - x ≥ 0 := by linarith [hx'.2]
          nlinarith [hx'.1, hx'.2]
        have h1 : 0 ≤ x := hx'.1
        have h2 : 0 ≤ 1 - x := by linarith [hx'.2]
        have h3 : 0 ≤ 1 - 8 / 9 * x := by linarith [hx'.2]
        positivity
    exact (hmono ⟨hu.1, hL⟩ ⟨by norm_num, le_rfl⟩ hL).trans (hmid _ ⟨le_rfl, by norm_num⟩)
  · rcases le_total u (3022 / 10000) with hM | hRR
    · exact hmid u ⟨hR, hM⟩
    · have hanti : AntitoneOn f (Set.Icc (3022 / 10000) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x _ => (hfDeriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hfDeriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hfDeriv x).deriv]
          have hq : 112 * x ^ 2 - 153 * x + 36 ≤ 0 := by nlinarith [hx'.1, hx'.2]
          have h1 : 0 ≤ x := by linarith [hx'.1]
          have h2 : 0 ≤ 1 - x := by linarith [hx'.2]
          have h3 : 0 ≤ 1 - 8 / 9 * x := by linarith [hx'.2]
          have hp : 0 ≤ x ^ 3 * (1 - x) ^ 4 * (1 - 8 / 9 * x) ^ 4 := by positivity
          have hm : x ^ 3 * (1 - x) ^ 4 * (1 - 8 / 9 * x) ^ 4 * (112 * x ^ 2 - 153 * x + 36) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hp hq
          linarith
      exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hRR, hu.2⟩ hRR).trans (hmid _ ⟨by norm_num, le_rfl⟩)

/-- Unimodal three-piece upper bound on the asymmetric `(5 : 4)` error integrand. -/
theorem pade54_integrand_E_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ 5 * (1 - u) ^ 5 * (1 - 1 / 9 * u) ^ 4 ≤ 7818 / 10000000 := by
  let f : ℝ → ℝ := fun x => x ^ 5 * (1 - x) ^ 5 * (1 - 1 / 9 * x) ^ 4
  have hfDeriv : ∀ x : ℝ, HasDerivAt f
      (x ^ 4 * (1 - x) ^ 4 * (1 - 1 / 9 * x) ^ 3 * (14 * x ^ 2 - 99 * x + 45) / 9) x := by
    intro x
    have d1 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by
      simpa using hasDerivAt_pow 5 x
    have d2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 5) (-5 * (1 - x) ^ 4) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      convert hsub.pow 5 using 1; norm_num
    have d3 : HasDerivAt (fun t : ℝ => (1 - 1 / 9 * t) ^ 4) (-(4 / 9) * (1 - 1 / 9 * x) ^ 3) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - 1 / 9 * t) (-(1 / 9)) x := by
        have hmul : HasDerivAt (fun t : ℝ => 1 / 9 * t) (1 / 9) x := by
          simpa using (hasDerivAt_id x).const_mul (1 / 9 : ℝ)
        simpa using hmul.const_sub 1
      convert hsub.pow 4 using 1; norm_num; ring
    have d12 : HasDerivAt (fun t : ℝ => t ^ 5 * (1 - t) ^ 5)
        (5 * x ^ 4 * (1 - x) ^ 5 + x ^ 5 * (-5 * (1 - x) ^ 4)) x := d1.mul d2
    convert d12.mul d3 using 1
    ring
  have hmid : ∀ x ∈ Set.Icc (4882 / 10000 : ℝ) (4883 / 10000), f x ≤ 7818 / 10000000 := by
    intro x hx
    have h1 : 0 ≤ x := by linarith [hx.1]
    have h2 : 0 ≤ 1 - x := by linarith [hx.2]
    have h3 : 0 ≤ 1 - 1 / 9 * x := by linarith [hx.2]
    have h1' : x ≤ 4883 / 10000 := hx.2
    have h2' : 1 - x ≤ 5118 / 10000 := by linarith [hx.1]
    have h3' : 1 - 1 / 9 * x ≤ 1 - 1 / 9 * (4882 / 10000) := by linarith [hx.1]
    calc
      f x ≤ (4883 / 10000) ^ 5 * (5118 / 10000) ^ 5 * (1 - 1 / 9 * (4882 / 10000)) ^ 4 := by
        dsimp [f]; gcongr
      _ ≤ 7818 / 10000000 := by norm_num
  rcases le_total u (4882 / 10000) with hL | hR
  · have hmono : MonotoneOn f (Set.Icc 0 (4882 / 10000)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hfDeriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hfDeriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hfDeriv x).deriv]
        have hq : 0 ≤ 14 * x ^ 2 - 99 * x + 45 := by nlinarith [hx'.1, hx'.2]
        have h1 : 0 ≤ x := hx'.1
        have h2 : 0 ≤ 1 - x := by linarith [hx'.2]
        have h3 : 0 ≤ 1 - 1 / 9 * x := by linarith [hx'.2]
        positivity
    exact (hmono ⟨hu.1, hL⟩ ⟨by norm_num, le_rfl⟩ hL).trans (hmid _ ⟨le_rfl, by norm_num⟩)
  · rcases le_total u (4883 / 10000) with hM | hRR
    · exact hmid u ⟨hR, hM⟩
    · have hanti : AntitoneOn f (Set.Icc (4883 / 10000) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x _ => (hfDeriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hfDeriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hfDeriv x).deriv]
          have hq : 14 * x ^ 2 - 99 * x + 45 ≤ 0 := by nlinarith [hx'.1, hx'.2]
          have h1 : 0 ≤ x := by linarith [hx'.1]
          have h2 : 0 ≤ 1 - x := by linarith [hx'.2]
          have h3 : 0 ≤ 1 - 1 / 9 * x := by linarith [hx'.2]
          have hp : 0 ≤ x ^ 4 * (1 - x) ^ 4 * (1 - 1 / 9 * x) ^ 3 := by positivity
          have hm : x ^ 4 * (1 - x) ^ 4 * (1 - 1 / 9 * x) ^ 3 * (14 * x ^ 2 - 99 * x + 45) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hp hq
          linarith
      exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hRR, hu.2⟩ hRR).trans (hmid _ ⟨by norm_num, le_rfl⟩)

/-- Archimedean geometric bounds for both adjacent `(5 : 4)` Padé rows at `1/9`. -/
theorem pade54_row_bounds {r n b : ℕ} (hr : 1 ≤ r)
    (hn1 : 5 * r - 1 ≤ n) (hn2 : n ≤ 5 * r) (hb1 : 4 * r - 1 ≤ b) (hb2 : b ≤ 4 * r)
    (hscale : padeScale n b ≤ ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) ^ r) :
    |(9 : ℝ) ^ n * padeQ n b (1 / 9)| ≤ 4096 * (76000000 : ℝ) ^ r ∧
    |(9 : ℝ) ^ b * padeE n b (1 / 9)| ≤ 4096 * (22800000 : ℝ) ^ r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have qpos := padeQAbs_pos n b (show (0 : ℝ) ≤ 1 / 9 by norm_num)
  have epos := padeE_pos n b (show (1 / 9 : ℝ) ≤ 1 by norm_num)
  have unit_le {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ≤ c) :
      (∫ u in (0 : ℝ)..1, f u) ≤ c := by
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hf.intervalIntegrable ..) (g := fun _ => c) (continuous_const.intervalIntegrable ..) h
  have qint : (∫ u in (0 : ℝ)..1, u ^ b * (1 - u) ^ n * (1 - u + 1 / 9 * u) ^ n) ≤
      (2895 / 10000000 : ℝ) ^ s := by
    apply unit_le (by fun_prop)
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    have h2 : 1 - u + 1 / 9 * u = 1 - 8 / 9 * u := by ring
    have h3 : 0 ≤ 1 - 8 / 9 * u := by linarith [hu.2]
    have h3' : 1 - 8 / 9 * u ≤ 1 := by linarith [hu.1]
    rw [h2]
    have hpow : u ^ b * (1 - u) ^ n * (1 - 8 / 9 * u) ^ n ≤
        (u ^ 4 * (1 - u) ^ 5 * (1 - 8 / 9 * u) ^ 5) ^ s := by
      have ha : 4 * s ≤ b := by omega
      have hc : 5 * s ≤ n := by omega
      calc
        _ ≤ u ^ (4 * s) * (1 - u) ^ (5 * s) * (1 - 8 / 9 * u) ^ (5 * s) := by
          exact mul_le_mul (mul_le_mul (pow_le_pow_of_le_one hu0 hu.2 ha)
            (pow_le_pow_of_le_one h1 (by linarith [hu0]) hc) (by positivity) (by positivity))
            (pow_le_pow_of_le_one h3 h3' hc) (by positivity) (by positivity)
        _ = (u ^ 4 * (1 - u) ^ 5 * (1 - 8 / 9 * u) ^ 5) ^ s := by
          simp only [mul_pow, ← pow_mul]
    exact hpow.trans (pow_le_pow_left₀ (by positivity) (pade54_integrand_Q_le hu) s)
  have eint : (∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ n * (1 - 1 / 9 * u) ^ b) ≤
      (7818 / 10000000 : ℝ) ^ s := by
    apply unit_le (by fun_prop)
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    have h3 : 0 ≤ 1 - 1 / 9 * u := by linarith [hu.2]
    have h3' : 1 - 1 / 9 * u ≤ 1 := by linarith [hu.1]
    have hpow : u ^ n * (1 - u) ^ n * (1 - 1 / 9 * u) ^ b ≤
        (u ^ 5 * (1 - u) ^ 5 * (1 - 1 / 9 * u) ^ 4) ^ s := by
      have ha : 5 * s ≤ n := by omega
      have hc : 4 * s ≤ b := by omega
      calc
        _ ≤ u ^ (5 * s) * (1 - u) ^ (5 * s) * (1 - 1 / 9 * u) ^ (4 * s) := by
          exact mul_le_mul (mul_le_mul (pow_le_pow_of_le_one hu0 hu.2 ha)
            (pow_le_pow_of_le_one h1 (by linarith [hu0]) ha) (by positivity) (by positivity))
            (pow_le_pow_of_le_one h3 h3' hc) (by positivity) (by positivity)
        _ = (u ^ 5 * (1 - u) ^ 5 * (1 - 1 / 9 * u) ^ 4) ^ s := by
          simp only [mul_pow, ← pow_mul]
    exact hpow.trans (pow_le_pow_left₀ (by positivity) (pade54_integrand_E_le hu) s)
  constructor
  · simp only [padeQ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos qpos, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    unfold padeQAbs
    have hqi_nn : 0 ≤ ∫ u in (0 : ℝ)..1, u ^ b * (1 - u) ^ n * (1 - u + 1 / 9 * u) ^ n :=
      le_of_lt ((mul_pos_iff_of_pos_left (padeScale_pos n b)).mp qpos)
    have hbase : (9 : ℝ) ^ 5 * ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) * (2895 / 10000000) ≤ 76000000 := by
      norm_num
    calc
      (9 : ℝ) ^ n * (padeScale n b * ∫ u in (0 : ℝ)..1, u ^ b * (1 - u) ^ n * (1 - u + 1 / 9 * u) ^ n)
        ≤ (9 : ℝ) ^ (5 * (s + 1)) * (((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) ^ (s + 1) * (2895 / 10000000 : ℝ) ^ s) := by
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hn2)
            (mul_le_mul hscale qint hqi_nn (by positivity)) (mul_nonneg (padeScale_pos n b).le hqi_nn) (by positivity)
      _ = (10000000 / 2895 : ℝ) * ((9 : ℝ) ^ 5 * ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) * (2895 / 10000000)) ^ (s + 1) := by
          rw [pow_mul, mul_pow, mul_pow, pow_succ (2895 / 10000000 : ℝ) s]
          ring
      _ ≤ 4096 * (76000000 : ℝ) ^ (s + 1) :=
        mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hbase (s + 1)) (by positivity) (by norm_num)
  · rw [abs_of_pos (mul_pos (by positivity) epos)]
    unfold padeE
    have hei_nn : 0 ≤ ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ n * (1 - 1 / 9 * u) ^ b :=
      le_of_lt ((mul_pos_iff_of_pos_left (padeScale_pos n b)).mp epos)
    have hbase : (9 : ℝ) ^ 4 * ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) * (7818 / 10000000) ≤ 22800000 := by
      norm_num
    calc
      (9 : ℝ) ^ b * (padeScale n b * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ n * (1 - 1 / 9 * u) ^ b)
        ≤ (9 : ℝ) ^ (4 * (s + 1)) * (((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) ^ (s + 1) * (7818 / 10000000 : ℝ) ^ s) := by
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hb2)
            (mul_le_mul hscale eint hei_nn (by positivity)) (mul_nonneg (padeScale_pos n b).le hei_nn) (by positivity)
      _ = (10000000 / 7818 : ℝ) * ((9 : ℝ) ^ 4 * ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) * (7818 / 10000000)) ^ (s + 1) := by
          rw [pow_mul, mul_pow, mul_pow, pow_succ (7818 / 10000000 : ℝ) s]
          ring
      _ ≤ 4096 * (22800000 : ℝ) ^ (s + 1) :=
        mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hbase (s + 1)) (by positivity) (by norm_num)

private theorem divided_54_row {G : ℕ} {r n b : ℕ} (hr : 1 ≤ r)
    (hn1 : 5 * r - 1 ≤ n) (hn2 : n ≤ 5 * r) (hb1 : 4 * r - 1 ≤ b) (hb2 : b ≤ 4 * r)
    (hsum : b + n + 1 = 9 * r)
    (hscale : padeScale n b ≤ ((14 : ℝ) ^ 14 / (5 ^ 10 * 4 ^ 4)) ^ r)
    (hdvd : ∀ j ≤ n, G ∣ (b + j).choose j * (2 * n - j).choose n) :
    ∃ P Q E : ℤ,
      (G : ℝ) * P = 9 ^ n * padeP n b (1 / 9) ∧
      (G : ℝ) * Q = 9 ^ n * padeQ n b (1 / 9) ∧
      (387420489 : ℤ) ^ r * P - 134217728 ^ r * Q = E ∧
      (G : ℤ) * |Q| ≤ 4096 * 76000000 ^ r ∧
      (G : ℤ) * |E| ≤ 4096 * 22800000 ^ r := by
  obtain ⟨dp, dq, _⟩ := dvd_pade_polynomials_of_Q_terms hdvd
  obtain ⟨P, hP⟩ := cleared_eval_divisor dp (padePolyP_natDegree n b).le (by decide : 0 < 9)
  obtain ⟨Q, hQ⟩ := cleared_eval_divisor dq (padePolyQ_natDegree n b).le (by decide : 0 < 9)
  simp only [padePolyP_eval, padePolyQ_eval, Int.cast_natCast, Nat.cast_ofNat] at hP hQ
  let E : ℤ := 387420489 ^ r * P - 134217728 ^ r * Q
  have id := pade_ninth_identity n b
  rw [hsum, pow_mul, pow_mul, ← hP, ← hQ] at id
  have hE : (G : ℝ) * E = 9 ^ b * padeE n b (1 / 9) := by
    dsimp [E]
    push_cast
    norm_num at id
    linear_combination id
  have ⟨qb, eb⟩ := pade54_row_bounds hr hn1 hn2 hb1 hb2 hscale
  have hpos : (0 : ℝ) ≤ G := by positivity
  rw [← hQ, abs_mul, abs_of_nonneg hpos] at qb
  rw [← hE, abs_mul, abs_of_nonneg hpos] at eb
  exact ⟨P, Q, E, hP, hQ, rfl, by exact_mod_cast qb, by exact_mod_cast eb⟩

/-- Separation at `(9^9)^r` vs `(8^9)^r` for any common divisor `G r` of both `(5 : 4)` rows. -/
theorem pade54_row_separation_of_divisor {G : ℕ → ℕ}
    (hdiv : ∀ r, 1 ≤ r → G r ∣ pade54DivisorPNT r)
    (r a b : ℕ) (hr : 0 < r) (_ha : 0 < a) (hb : 0 < b) :
    ∃ P Q E : ℤ, (a : ℤ) * Q ≠ (b : ℤ) * P ∧
      (387420489 : ℤ) ^ r * P - 134217728 ^ r * Q = E ∧
      (G r : ℤ) * |Q| ≤ 4096 * 76000000 ^ r ∧
      (G r : ℤ) * |E| ≤ 4096 * 22800000 ^ r := by
  have scales := padeScale_54_le hr
  have hd1 : ∀ j ≤ 5 * r - 1, G r ∣ (4 * r + j).choose j * (2 * (5 * r - 1) - j).choose (5 * r - 1) :=
    fun j hj => (hdiv r hr).trans (pade54DivisorPNT_dvd_Q_term hr le_rfl (by omega) (by omega) le_rfl (by omega) hj)
  have hd2 : ∀ j ≤ 5 * r, G r ∣ (4 * r - 1 + j).choose j * (2 * (5 * r) - j).choose (5 * r) :=
    fun j hj => (hdiv r hr).trans (pade54DivisorPNT_dvd_Q_term hr (by omega) le_rfl le_rfl (by omega) (by omega) hj)
  obtain ⟨p, q, e, hp, hq, he, cq, ce⟩ := divided_54_row (G := G r) hr le_rfl (by omega) (by omega) le_rfl (by omega) scales.1 hd1
  obtain ⟨p', q', e', hp', hq', he', cq', ce'⟩ := divided_54_row (G := G r) hr (by omega) le_rfl le_rfl (by omega) (by omega) scales.2 hd2
  by_cases h : (a : ℤ) * q = b * p
  · refine ⟨p', q', e', ?_, he', cq', ce'⟩
    intro h'
    have hdet : (p : ℤ) * q' - p' * q = 0 := by
      apply (mul_eq_zero.mp (show (b : ℤ) * (p * q' - p' * q) = 0 by
        linear_combination -q' * h + q * h')).resolve_left (by exact_mod_cast hb.ne')
    have hdet' : (p : ℝ) * q' - p' * q = 0 := by exact_mod_cast hdet
    let g : ℝ := G r
    have hd : (g * p) * (g * q') - (g * p') * (g * q) = 0 := by linear_combination g ^ 2 * hdet'
    dsimp only [g] at hd
    rw [hp, hq', hp', hq] at hd
    have hdet_nz := pade_det_ne_zero (5 * r - 1) (4 * r - 1) (by norm_num : (1 / 9 : ℝ) ≠ 0)
    have hs1 : 5 * r - 1 + 1 = 5 * r := by omega
    have hs2 : 4 * r - 1 + 1 = 4 * r := by omega
    rw [hs1, hs2] at hdet_nz
    apply hdet_nz
    apply (mul_eq_zero.mp (show ((9 : ℝ) ^ (5 * r - 1) * 9 ^ (5 * r)) * _ = 0 by
      linear_combination hd)).resolve_left (by positivity)
  · exact ⟨p, q, e, h, he, cq, ce⟩

private theorem factor_blocks_54 {t D k m d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ht : t = 3 ^ k * d) (hV : t + D = 2 ^ m * e) :
    ∃ r a b : ℕ, 0 < a ∧ 0 < b ∧ t = 387420489 ^ r * a ∧ t + D = 134217728 ^ r * b ∧
      t ≤ 387420489 ^ r * (2 ^ 27 * max d e) := by
  let r := min (k / 18) (m / 27)
  let W := max d e
  let a := 3 ^ (k - 18 * r) * d
  let b := 2 ^ (m - 27 * r) * e
  have ha : 0 < a := Nat.mul_pos (by positivity) hd
  have hb : 0 < b := Nat.mul_pos (by positivity) he
  have rk : r ≤ k / 18 := min_le_left _ _
  have rm : r ≤ m / 27 := min_le_right _ _
  have ht' : t = 387420489 ^ r * a := by
    calc t = 3 ^ k * d := ht
      _ = (3 ^ 18) ^ r * (3 ^ (k - 18 * r) * d) := by rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by norm_num [a]
  have hV' : t + D = 134217728 ^ r * b := by
    calc t + D = 2 ^ m * e := hV
      _ = (2 ^ 27) ^ r * (2 ^ (m - 27 * r) * e) := by rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by norm_num [b]
  have hsize : t ≤ 387420489 ^ r * (2 ^ 27 * W) := by
    rcases le_total (k / 18) (m / 27) with hk | hm
    · have r' : r = k / 18 := min_eq_left hk
      rw [ht']
      have ha' : a ≤ 2 ^ 27 * W := Nat.mul_le_mul
        ((Nat.pow_le_pow_right (n := 3) (by decide) (show k - 18 * r ≤ 17 by omega)).trans (by decide))
        (le_max_left _ _)
      exact Nat.mul_le_mul_left _ ha'
    · have r' : r = m / 27 := min_eq_right hm
      have hb' : b ≤ 2 ^ 27 * W := Nat.mul_le_mul
        ((Nat.pow_le_pow_right (n := 2) (by decide) (show m - 27 * r ≤ 26 by omega)).trans (by decide))
        (le_max_right _ _)
      calc t ≤ t + D := Nat.le_add_right _ _
        _ = _ := hV'
        _ ≤ 387420489 ^ r * (2 ^ 27 * W) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hb'
  exact ⟨r, a, b, ha, hb, ht', hV', hsize⟩

/-- Transfer common-divisor growth at `(5 : 4)` Padé rows to a moving-shift power bound. -/
theorem moving_shift_of_divisor_54 {G : ℕ → ℕ} {L u : ℝ} {J N : ℕ}
    (hL : 0 < L) (hu : 0 ≤ u)
    (h1 : u * 76000000 ≤ L * 387420489) (h2 : u * 22800000 ≤ L * 134217728)
    (hJ : 387420489 ≤ u ^ J)
    (growth : ∀ r, L ^ r ≤ (2 : ℝ) ^ N * G r)
    (hdiv : ∀ r, 1 ≤ r → G r ∣ pade54DivisorPNT r)
    {t D k m d e : ℕ} (hD : 0 < D) (hd : 0 < d) (he : 0 < e)
    (ht : t = 3 ^ k * d) (hV : t + D = 2 ^ m * e) :
    t ≤ 2 ^ (27 + (40 + N) * J) * (max D (max d e)) ^ (J + 1) := by
  obtain ⟨r, a, b, ha, hb, ht', hV', hsize⟩ := factor_blocks_54 hd he ht hV
  let M := max D (max d e)
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M from hD.trans_le (le_max_left ..))
  have hDM : (D : ℝ) ≤ M := by exact_mod_cast (le_max_left D (max d e))
  have hsize' : (t : ℝ) ≤ 387420489 ^ r * (2 ^ 27 * (M : ℝ)) := by
    exact_mod_cast hsize.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right D (max d e))))
  have shift : (t : ℝ) + D = 134217728 ^ r * b := by exact_mod_cast hV'
  have cap : u ^ r ≤ (2 : ℝ) ^ (40 + N) * M := by
    by_cases hr : r = 0
    · rw [hr, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hm
    obtain ⟨P, Q, E, hn, hE, hQ, he'⟩ := pade54_row_separation_of_divisor hdiv r a b (by omega) ha hb
    have hz' : (387420489 : ℤ) ^ r * a + D = 134217728 ^ r * b := by exact_mod_cast (ht' ▸ hV')
    have hid : (387420489 : ℤ) ^ r * ((b : ℤ) * P - a * Q) = E * b + D * Q := by
      linear_combination (b : ℤ) * hE - Q * hz'
    have hlow : (1 : ℤ) ≤ |(b : ℤ) * P - a * Q| := by
      have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)); omega
    have hgapZ : (G r : ℤ) * 387420489 ^ r ≤ 4096 * ((D : ℤ) * 76000000 ^ r + b * 22800000 ^ r) := by
      have h1' : (387420489 : ℤ) ^ r ≤ |E| * b + D * |Q| := by
        have h := congrArg abs hid
        rw [abs_mul, abs_of_nonneg (by positivity)] at h
        calc (387420489 : ℤ) ^ r = (387420489 : ℤ) ^ r * 1 := (mul_one _).symm
          _ ≤ (387420489 : ℤ) ^ r * |(b : ℤ) * P - a * Q| := mul_le_mul_of_nonneg_left hlow (by positivity)
          _ = _ := h
          _ ≤ |E * b| + |(D : ℤ) * Q| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg b),
                          abs_of_nonneg (Int.natCast_nonneg D)]
      calc (G r : ℤ) * 387420489 ^ r
          ≤ (G r : ℤ) * (|E| * b + D * |Q|) := by gcongr
        _ = (G r * |E|) * b + D * (G r * |Q|) := by ring
        _ ≤ (4096 * 22800000 ^ r) * b + D * (4096 * 76000000 ^ r) := by gcongr
        _ = _ := by ring
    have hgap : (G r : ℝ) * 387420489 ^ r ≤ 4096 * ((D : ℝ) * 76000000 ^ r + b * 22800000 ^ r) := by
      exact_mod_cast hgapZ
    have q1 := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h1 r
    have e1 := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h2 r
    rw [mul_pow, mul_pow] at q1 e1
    have main : L ^ r * (387420489 ^ r * u ^ r) ≤
        L ^ r * ((2 : ℝ) ^ N * 4096 * (D * 387420489 ^ r + (t + D))) := calc
      _ ≤ ((2 : ℝ) ^ N * G r) * (387420489 ^ r * u ^ r) :=
        mul_le_mul_of_nonneg_right (growth r) (by positivity)
      _ = (2 : ℝ) ^ N * u ^ r * ((G r : ℝ) * 387420489 ^ r) := by ring
      _ ≤ (2 : ℝ) ^ N * u ^ r * (4096 * (D * 76000000 ^ r + b * 22800000 ^ r)) := by gcongr
      _ = (2 : ℝ) ^ N * 4096 * (D * (u ^ r * 76000000 ^ r) + b * (u ^ r * 22800000 ^ r)) := by ring
      _ ≤ (2 : ℝ) ^ N * 4096 * (D * (L ^ r * 387420489 ^ r) + b * (L ^ r * 134217728 ^ r)) := by gcongr
      _ = _ := by rw [shift]; ring
    have small := le_of_mul_le_mul_left main (pow_pos hL r)
    have dcap : (D : ℝ) ≤ M * 387420489 ^ r := hDM.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
    apply le_of_mul_le_mul_left (a := (387420489 : ℝ) ^ r) _ (by positivity)
    calc _ ≤ _ := small
      _ ≤ (2 : ℝ) ^ N * 4096 * (M * 387420489 ^ r + (387420489 ^ r * (2 ^ 27 * M) + M * 387420489 ^ r)) := by
          gcongr
      _ ≤ _ := by
          rw [pow_add]
          have h : (0 : ℝ) ≤ 2 ^ N * M * 387420489 ^ r := by positivity
          norm_num
          nlinarith only [h]
  have capJ := pow_le_pow_left₀ (pow_nonneg hu _) cap J
  have rowJ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 387420489) hJ r
  rw [← pow_mul, Nat.mul_comm J r, pow_mul] at rowJ
  have res : (t : ℝ) ≤ 2 ^ (27 + (40 + N) * J) * (M : ℝ) ^ (J + 1) := calc
    _ ≤ 387420489 ^ r * (2 ^ 27 * (M : ℝ)) := hsize'
    _ ≤ ((2 : ℝ) ^ (40 + N) * M) ^ J * (2 ^ 27 * (M : ℝ)) :=
      mul_le_mul (rowJ.trans capJ) le_rfl (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add 2 27, pow_succ]; ring
  exact_mod_cast res

/-- Effective common-divisor growth for the `(5 : 4)` Padé rows from Sylvester-2310 LCM bounds. -/
theorem pade54_divisor_growth_effective (r : ℕ) :
    (133 / 40 : ℝ) ^ r ≤ 16 * (pade54DivisorEff r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num [pade54DivisorEff]
  have hup := lcmUpto_le_sharp (5 * r)
  have hlo := lcmUpto_lower_sharp (7 * r - 1)
  have pr : (0 : ℝ) < Nat.lcmUpto (5 * r) := by exact_mod_cast Nat.lcmUpto_pos (5 * r)
  have heq : (Nat.lcmUpto (7 * r - 1) : ℝ) = (pade54DivisorEff r : ℝ) * Nat.lcmUpto (5 * r) := by
    unfold pade54DivisorEff
    rw [ite_eq_right hr.ne']
    exact_mod_cast (Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto (show 5 * r ≤ 7 * r - 1 by omega))).symm
  have hpow : (133 / 40 : ℝ) ^ r * (29 / 10 : ℝ) ^ (5 * r) ≤ 16 / 5 * (127 / 50 : ℝ) ^ (7 * r - 1) := by
    have h1 : (133 / 40 : ℝ) * (29 / 10) ^ 5 ≤ (127 / 50) ^ 7 := by norm_num
    have h7 : (127 / 50 : ℝ) ^ (7 * r) = (127 / 50 : ℝ) * (127 / 50 : ℝ) ^ (7 * r - 1) := by
      have : 7 * r = (7 * r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    calc (133 / 40 : ℝ) ^ r * (29 / 10 : ℝ) ^ (5 * r)
        = ((133 / 40 : ℝ) * (29 / 10) ^ 5) ^ r := by rw [pow_mul, ← mul_pow]
      _ ≤ ((127 / 50 : ℝ) ^ 7) ^ r := pow_le_pow_left₀ (by norm_num) h1 r
      _ = (127 / 50 : ℝ) * (127 / 50 : ℝ) ^ (7 * r - 1) := by rw [← pow_mul, h7]
      _ ≤ 16 / 5 * (127 / 50 : ℝ) ^ (7 * r - 1) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  apply le_of_mul_le_mul_right (a := (Nat.lcmUpto (5 * r) : ℝ)) _ pr
  calc (133 / 40 : ℝ) ^ r * Nat.lcmUpto (5 * r)
      ≤ (133 / 40 : ℝ) ^ r * (29 / 10 : ℝ) ^ (5 * r) := by gcongr
    _ ≤ 16 / 5 * (127 / 50 : ℝ) ^ (7 * r - 1) := hpow
    _ ≤ 16 / 5 * (5 * (Nat.lcmUpto (7 * r - 1) : ℝ)) := by gcongr
    _ = 16 * (pade54DivisorEff r : ℝ) * Nat.lcmUpto (5 * r) := by rw [heq]; ring

/-- Record effective moving-shift separation: exponent `8` with completely explicit constants,
beating T8's effective `M^14` and even T8's PNT `M^9` without PNT. -/
theorem moving_shift_effective_pow_eight {t D k m d e : ℕ}
    (hD : 0 < D) (hd : 0 < d) (he : 0 < e) (ht : t = 3 ^ k * d) (hV : t + D = 2 ^ m * e) :
    t ≤ 2 ^ 335 * (max D (max d e)) ^ 8 := by
  have h := moving_shift_of_divisor_54 (G := pade54DivisorEff) (L := 133 / 40) (u := 847 / 50) (J := 7) (N := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) ^ 4 = 16 by norm_num]; exact pade54_divisor_growth_effective)
    (fun r _ => pade54DivisorEff_dvd_PNT r) hD hd he ht hV
  simpa only [show 27 + (40 + 4) * 7 = 335 by decide, show 7 + 1 = 8 by decide] using h

private theorem delta_bounds' : 1584962 / 1000000 < delta ∧ delta < 1584963 / 1000000 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold delta
  constructor
  · exact (lt_div_iff₀ htwo).mpr (by linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9])
  · exact (div_lt_iff₀ htwo).mpr (by linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9])

private theorem bitHeight_nonneg'' (v : ℕ) : 0 ≤ bitHeight v :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) v] : 1 ≤ (v : ℝ) + 1)

/-- Effective two-circuit affine slope `24390/10000`, giving per-circuit base `√2.4390 ≈ 1.56173`. -/
theorem twoCircuit_effective_sub_delta_eight {x y z : ℕ} {a b : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight z ≤ (24390 / 10000 : ℝ) * bitHeight x + 27 := by
  have cap := twoCircuit_of_max_pow (by norm_num : 0 < 8) (A := 335)
    (@moving_shift_effective_pow_eight) f g
  have ⟨lo, hi⟩ := delta_bounds'
  have hs : delta ^ 2 - (delta - 1) / 8 ≤ 24390 / 10000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  push_cast at cap
  linarith only [cap, mul_le_mul_of_nonneg_right hs (bitHeight_nonneg'' x), hi]

/-- Effective unconditional multi-circuit odd-step ceiling with per-circuit base `√2.4390 ≈ 1.56173`,
strictly beating T8's effective `1.57175` and even T8's PNT `1.56435`. -/
theorem multiCircuit_effective_sub_delta_eight {x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (hx : 0 < x) :
    (circuitOdds cs : ℝ) ≤ 32 * cs.length * bitHeight x *
      (Real.sqrt (24390 / 10000)) ^ cs.length := by
  have cap := affine_pair_odd_ceiling (by norm_num) (by norm_num)
    (@twoCircuit_effective_sub_delta_eight) p hx
  have h : delta * (1 + 27 / (24390 / 10000 - 1)) ≤ 32 := by linarith only [delta_bounds'.2]
  exact cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
      (bitHeight_nonneg'' x)) (pow_nonneg (Real.sqrt_nonneg _) _))

/-- Three-interval asymptotic common-divisor growth via Mathlib Weak PNT. -/
theorem eventually_pade54_pnt_divisor_growth :
    ∀ᶠ r : ℕ in atTop, (107 / 10 : ℝ) ^ r ≤ (pade54DivisorPNT r : ℝ) := by
  have h := Nat.tendsto_log_lcmUpto_div_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h.eventually_const_lt (by norm_num : (9999 / 10000 : ℝ) < 1)).and
     (h.eventually_lt_const (by norm_num : (1 : ℝ) < 10001 / 10000)))
  have hlog : Real.log (107 / 10) < 2371 / 1000 := by
    have h2l := log_small_enclosures.1
    have h5l := log_small_enclosures.2.2.2.2.1
    have h11u := log_small_enclosures.2.2.2.2.2.2.2.2.2.1
    have h107 : Real.log (107 / 10 : ℝ) ≤ Real.log (11 : ℝ) - (110 - 107) / 110 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 107 / 110 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),
        show (110 : ℝ) = 10 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h1
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith
    linarith
  filter_upwards [eventually_ge_atTop (max N 2000)] with r hr
  have hrN : N ≤ r := (le_max_left _ _).trans hr
  have hr2000 : 2000 ≤ r := (le_max_right _ _).trans hr
  have hl (m : ℕ) (hm : N ≤ m) (hm0 : 0 < m) : (9999 / 10000 : ℝ) * m < Real.log (Nat.lcmUpto m : ℝ) :=
    (lt_div_iff₀ (by exact_mod_cast hm0 : (0 : ℝ) < m)).mp (hN m hm).1
  have hu (m : ℕ) (hm : N ≤ m) (hm0 : 0 < m) : Real.log (Nat.lcmUpto m : ℝ) < (10001 / 10000 : ℝ) * m :=
    (div_lt_iff₀ (by exact_mod_cast hm0 : (0 : ℝ) < m)).mp (hN m hm).2
  have hlo1 := hl (7 * r - 1) (by omega) (by omega)
  have hhi1 := hu (5 * r) (by omega) (by omega)
  have hlo2 := hl ((14 * r - 1) / 5) (by omega) (by omega)
  have hhi2 := hu (5 * r / 2) (by omega) (by omega)
  have hlo3 := hl ((14 * r - 1) / 8) (by omega) (by omega)
  have hhi3 := hu (5 * r / 3) (by omega) (by omega)
  have hquot (a b : ℕ) (hab : a ≤ b) :
      Real.log ((Nat.lcmUpto b / Nat.lcmUpto a : ℕ) : ℝ) =
      Real.log (Nat.lcmUpto b : ℝ) - Real.log (Nat.lcmUpto a : ℝ) := by
    have hmul : ((Nat.lcmUpto b / Nat.lcmUpto a : ℕ) : ℝ) * Nat.lcmUpto a = Nat.lcmUpto b := by
      exact_mod_cast Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hab)
    have hqne : ((Nat.lcmUpto b / Nat.lcmUpto a : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact (by exact_mod_cast Nat.lcmUpto_ne_zero b : (Nat.lcmUpto b : ℝ) ≠ 0) hmul.symm
    have hane : (Nat.lcmUpto a : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero a
    have hL := congrArg Real.log hmul
    rw [Real.log_mul hqne hane] at hL
    linarith
  apply (Real.log_le_log_iff (by positivity) (by exact_mod_cast pade54DivisorPNT_pos r)).mp
  rw [Real.log_pow]
  have hP : Real.log (pade54DivisorPNT r : ℝ) =
      (Real.log (Nat.lcmUpto (7 * r - 1) : ℝ) - Real.log (Nat.lcmUpto (5 * r) : ℝ)) +
      (Real.log (Nat.lcmUpto ((14 * r - 1) / 5) : ℝ) - Real.log (Nat.lcmUpto (5 * r / 2) : ℝ)) +
      (Real.log (Nat.lcmUpto ((14 * r - 1) / 8) : ℝ) - Real.log (Nat.lcmUpto (5 * r / 3) : ℝ)) := by
    unfold pade54DivisorPNT
    rw [ite_eq_right (by omega : r ≠ 0)]
    have hqpos (a b : ℕ) (hab : a ≤ b) : ((Nat.lcmUpto b / Nat.lcmUpto a : ℕ) : ℝ) ≠ 0 := by
      have hm := Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hab)
      intro h0
      have : Nat.lcmUpto b / Nat.lcmUpto a = 0 := by exact_mod_cast h0
      rw [this, zero_mul] at hm; exact Nat.lcmUpto_ne_zero _ hm.symm
    push_cast
    rw [Real.log_mul (mul_ne_zero (hqpos _ _ (by omega)) (hqpos _ _ (by omega))) (hqpos _ _ (by omega)),
      Real.log_mul (hqpos _ _ (by omega)) (hqpos _ _ (by omega)),
      hquot _ _ (by omega), hquot _ _ (by omega), hquot _ _ (by omega)]
  rw [hP]
  have s1 : (7 * (r : ℝ) - 1) ≤ ((7 * r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have s2 : (14 * (r : ℝ) - 5) / 5 ≤ (((14 * r - 1) / 5 : ℕ) : ℝ) := by
    have : 14 * r ≤ 5 * ((14 * r - 1) / 5) + 5 := by omega
    have h' : (14 * r : ℝ) ≤ 5 * (((14 * r - 1) / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast this
    linarith
  have s3 : (14 * (r : ℝ) - 8) / 8 ≤ (((14 * r - 1) / 8 : ℕ) : ℝ) := by
    have : 14 * r ≤ 8 * ((14 * r - 1) / 8) + 8 := by omega
    have h' : (14 * r : ℝ) ≤ 8 * (((14 * r - 1) / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast this
    linarith
  have u1 : ((5 * r : ℕ) : ℝ) = 5 * (r : ℝ) := by push_cast; ring
  have u2 : ((5 * r / 2 : ℕ) : ℝ) ≤ 5 * (r : ℝ) / 2 := by
    have : 2 * (5 * r / 2) ≤ 5 * r := by omega
    have h' : 2 * ((5 * r / 2 : ℕ) : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast this
    linarith
  have u3 : ((5 * r / 3 : ℕ) : ℝ) ≤ 5 * (r : ℝ) / 3 := by
    have : 3 * (5 * r / 3) ≤ 5 * r := by omega
    have h' : 3 * ((5 * r / 3 : ℕ) : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast this
    linarith
  have hrR : (2000 : ℝ) ≤ r := by exact_mod_cast hr2000
  have hlogr := mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg r)
  linarith only [hlo1, hhi1, hlo2, hhi2, hlo3, hhi3, s1, s2, s3, u1, u2, u3, hrR, hlogr]

/-- Uniform PNT common-divisor growth for all `r : ℕ`. -/
theorem exists_uniform_pade54_pnt_growth :
    ∃ N : ℕ, ∀ r : ℕ, (107 / 10 : ℝ) ^ r ≤ (2 : ℝ) ^ N * (pade54DivisorPNT r : ℝ) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 eventually_pade54_pnt_divisor_growth
  refine ⟨4 * R, fun r => ?_⟩
  have hpos : (1 : ℝ) ≤ pade54DivisorPNT r := by exact_mod_cast pade54DivisorPNT_pos r
  by_cases h : R ≤ r
  · exact (hR r h).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  · calc (107 / 10 : ℝ) ^ r ≤ (16 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ) ^ (4 * r) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (4 * R) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpos

/-- Record unconditional Weak-PNT moving-shift separation: exponent `6`, crushing T8's `M^9`. -/
theorem moving_shift_pnt_pow_six :
    ∃ A : ℕ, ∀ {t D k m d e : ℕ}, 0 < D → 0 < d → 0 < e →
      t = 3 ^ k * d → t + D = 2 ^ m * e → t ≤ 2 ^ A * (max D (max d e)) ^ 6 := by
  obtain ⟨N, growth⟩ := exists_uniform_pade54_pnt_growth
  refine ⟨27 + (40 + N) * 5, fun hD hd he ht hV => ?_⟩
  exact moving_shift_of_divisor_54 (G := pade54DivisorPNT) (L := 107 / 10) (u := 109 / 2) (J := 5) (N := N)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    growth (fun _ _ => dvd_refl _) hD hd he ht hV

/-- Record unconditional Weak-PNT two-circuit slope `24147/10000` (base `√2.4147 ≈ 1.55393`). -/
theorem twoCircuit_pnt_sub_delta_six :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y z : ℕ} {a b : Circuit},
      a.Fits x y → b.Fits y z → bitHeight z ≤ (24147 / 10000 : ℝ) * bitHeight x + C := by
  obtain ⟨A, sep⟩ := moving_shift_pnt_pow_six
  have ⟨lo, hi⟩ := delta_bounds'
  have hd : 0 < delta := by linarith only [lo]
  have hδ : 0 ≤ delta - 1 := by linarith only [lo]
  refine ⟨delta + (delta - 1) * A / 6, by positivity, ?_⟩
  intro x y z a b f g
  have cap := twoCircuit_of_max_pow (by norm_num : 0 < 6) (A := A) (@sep) f g
  have hs : delta ^ 2 - (delta - 1) / 6 ≤ 24147 / 10000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  push_cast at cap
  linarith only [cap, mul_le_mul_of_nonneg_right hs (bitHeight_nonneg'' x)]

/-- Record unconditional Weak-PNT multi-circuit odd-step ceiling with base `√2.4147 ≈ 1.55393`. -/
theorem multiCircuit_pnt_sub_delta_six :
    ∃ B : ℝ, 0 < B ∧ ∀ {x z : ℕ} {cs : List Circuit}, CircuitPath x cs z → 0 < x →
      (circuitOdds cs : ℝ) ≤ B * cs.length * bitHeight x *
        (Real.sqrt (24147 / 10000)) ^ cs.length := by
  obtain ⟨C, hC, h⟩ := twoCircuit_pnt_sub_delta_six
  have hd : 0 < delta := by linarith only [delta_bounds'.1]
  refine ⟨delta * (1 + C / (24147 / 10000 - 1)), by positivity, fun p hx => ?_⟩
  exact affine_pair_odd_ceiling (by norm_num) hC (@h) p hx

end KummerPade54

/-! ## Balanced `(3, 4, 6, 5)` Laurent kernel and opposite-sign two-log measures -/

section BalancedLaurentTwoLog

open Collatz.Theory.EffectiveIrrationality
open Collatz.Theory.ChebyshevAndSharpPade
open Polynomial MeasureTheory Set Filter
open scoped Interval

/-- Two-row opposite-sign simultaneous approximation criterion: when two families of
simultaneous rational approximants to `(x, y)` share the same residual sign pattern
(`r < 0 < s`) while their denominators have strictly opposite signs (`q₁ * q₂ < 0`),
at least one integer combination `m * a_k - n * b_k` is nonzero, eliminating the
lower-bound residual penalty `T` entirely. -/
theorem effective_two_log_of_opposite_sign_rows {x y D E ρ Q : ℝ}
    {q₁ q₂ a₁ a₂ b₁ b₂ : ℕ → ℤ}
    (hD : 0 < D) (hρ : 1 < ρ) (hQ : 1 ≤ Q)
    (hcoef : ∀ i, 1 ≤ i → |(q₁ i : ℝ)| ≤ D * Q ^ i ∧ |(q₂ i : ℝ)| ≤ D * Q ^ i)
    (hupper : ∀ i, 1 ≤ i →
      max |(q₁ i : ℝ) * x - a₁ i| |(q₁ i : ℝ) * y - b₁ i| ≤ E / ρ ^ i ∧
      max |(q₂ i : ℝ) * x - a₂ i| |(q₂ i : ℝ) * y - b₂ i| ≤ E / ρ ^ i)
    (hsigns : ∀ i, 1 ≤ i →
      (q₁ i : ℝ) * x - a₁ i < 0 ∧ 0 < (q₁ i : ℝ) * y - b₁ i ∧
      (q₂ i : ℝ) * x - a₂ i < 0 ∧ 0 < (q₂ i : ℝ) * y - b₂ i)
    (hprod : ∀ i, 1 ≤ i → (q₁ i : ℝ) * (q₂ i : ℝ) < 0)
    {m n K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m + n ≤ K) :
    let μ := Real.log Q / Real.log ρ
    1 / (2 * D * Q * (max 1 (2 * E)) ^ μ) * (K : ℝ) ^ (-μ) ≤ |m * x - n * y| := by
  let μ := Real.log Q / Real.log ρ
  let U := max 1 (2 * E)
  change 1 / (2 * D * Q * U ^ μ) * (K : ℝ) ^ (-μ) ≤ _
  have hK1 : 1 ≤ K := by omega
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (m : ℝ) + n ≤ K := by exact_mod_cast hmn
  have hU : 1 ≤ U := le_max_left _ _
  have hE : 2 * E ≤ U := le_max_right _ _
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hμ : 0 ≤ μ := div_nonneg (Real.log_nonneg hQ) (Real.log_nonneg hρ.le)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hU hK) hρ
  let i := j + 1
  have hi : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le j)
  let r₁ : ℝ := q₁ i * x - a₁ i
  let s₁ : ℝ := q₁ i * y - b₁ i
  let r₂ : ℝ := q₂ i * x - a₂ i
  let s₂ : ℝ := q₂ i * y - b₂ i
  let z₁ : ℤ := m * a₁ i - n * b₁ i
  let z₂ : ℤ := m * a₂ i - n * b₂ i
  let w₁ : ℝ := m * r₁ - n * s₁
  let w₂ : ℝ := m * r₂ - n * s₂
  let L : ℝ := m * x - n * y
  have he₁ : (z₁ : ℝ) + w₁ = q₁ i * L := by dsimp [z₁, w₁, r₁, s₁, L]; push_cast; ring
  have he₂ : (z₂ : ℝ) + w₂ = q₂ i * L := by dsimp [z₂, w₂, r₂, s₂, L]; push_cast; ring
  have hs := hsigns i hi
  have hw₁_neg : w₁ < 0 := by
    have h1 : (m : ℝ) * r₁ < 0 := mul_neg_of_pos_of_neg (by linarith) hs.1
    have h2 : 0 < (n : ℝ) * s₁ := mul_pos (by linarith) hs.2.1
    dsimp [w₁]; linarith
  have hw₂_neg : w₂ < 0 := by
    have h1 : (m : ℝ) * r₂ < 0 := mul_neg_of_pos_of_neg (by linarith) hs.2.2.1
    have h2 : 0 < (n : ℝ) * s₂ := mul_pos (by linarith) hs.2.2.2
    dsimp [w₂]; linarith
  have hnz : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (q₁ i : ℝ) * L = w₁ := by rw [← he₁, h.1, Int.cast_zero, zero_add]
    have h2 : (q₂ i : ℝ) * L = w₂ := by rw [← he₂, h.2, Int.cast_zero, zero_add]
    have hpos_prod : 0 < ((q₁ i : ℝ) * (q₂ i : ℝ)) * L ^ 2 := by
      have heq : ((q₁ i : ℝ) * (q₂ i : ℝ)) * L ^ 2 = ((q₁ i : ℝ) * L) * ((q₂ i : ℝ) * L) := by ring
      rw [heq, h1, h2]
      exact mul_pos_of_neg_of_neg hw₁_neg hw₂_neg
    have hnonpos : ((q₁ i : ℝ) * (q₂ i : ℝ)) * L ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hprod i hi).le (sq_nonneg L)
    linarith
  have hw_bound {r s : ℝ} (hub : max |r| |s| ≤ E / ρ ^ i) : |(m : ℝ) * r - n * s| ≤ 1 / 2 := by
    have hnn : 0 ≤ E / ρ ^ i := (abs_nonneg r).trans ((le_max_left _ _).trans hub)
    calc |(m : ℝ) * r - n * s|
        ≤ |(m : ℝ) * r| + |(n : ℝ) * s| := abs_sub _ _
      _ = m * |r| + n * |s| := by simp only [abs_mul, Nat.abs_cast]
      _ ≤ m * (E / ρ ^ i) + n * (E / ρ ^ i) := add_le_add
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hub) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hub) (Nat.cast_nonneg _))
      _ = ((m : ℝ) + n) * (E / ρ ^ i) := by ring
      _ ≤ K * (E / ρ ^ i) := mul_le_mul_of_nonneg_right hmn' hnn
      _ ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (pow_pos hρpos i)]
          have hb := (mul_le_mul_of_nonneg_right hE hKpos.le).trans hj'.le
          change 2 * E * K ≤ ρ ^ i at hb
          linarith
  have hhalf : 1 / 2 ≤ D * Q ^ i * |L| := by
    rcases hnz with hz | hz
    · have hunit : (1 : ℝ) ≤ |(z₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have htri : |(z₁ : ℝ)| ≤ |(z₁ : ℝ) + w₁| + |w₁| := by
        simpa only [add_sub_cancel_right] using abs_sub ((z₁ : ℝ) + w₁) w₁
      have hwm := hw_bound (hupper i hi).1
      have hmarg : 1 / 2 ≤ |(q₁ i : ℝ) * L| := by rw [← he₁]; linarith
      rw [abs_mul] at hmarg
      exact hmarg.trans (mul_le_mul_of_nonneg_right (hcoef i hi).1 (abs_nonneg L))
    · have hunit : (1 : ℝ) ≤ |(z₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have htri : |(z₂ : ℝ)| ≤ |(z₂ : ℝ) + w₂| + |w₂| := by
        simpa only [add_sub_cancel_right] using abs_sub ((z₂ : ℝ) + w₂) w₂
      have hwm := hw_bound (hupper i hi).2
      have hmarg : 1 / 2 ≤ |(q₂ i : ℝ) * L| := by rw [← he₂]; linarith
      rw [abs_mul] at hmarg
      exact hmarg.trans (mul_le_mul_of_nonneg_right (hcoef i hi).2 (abs_nonneg L))
  have hscale : (ρ ^ j) ^ μ = Q ^ j := by
    rw [← Real.rpow_natCast_mul hρpos.le, mul_comm (j : ℝ) μ,
      Real.rpow_mul_natCast hρpos.le, show ρ ^ μ = Q from Real.rpow_logb hρpos hρ.ne' hQpos]
  have hjQ : Q ^ j ≤ U ^ μ * (K : ℝ) ^ μ := by
    rw [← hscale, ← Real.mul_rpow hUpos.le hKpos.le]
    exact Real.rpow_le_rpow (pow_nonneg hρpos.le _) hj hμ
  have hQi : D * Q ^ i ≤ (D * Q * U ^ μ) * (K : ℝ) ^ μ := calc
    D * Q ^ i = (D * Q) * Q ^ j := by simp only [i, pow_succ]; ring
    _ ≤ (D * Q) * (U ^ μ * (K : ℝ) ^ μ) := mul_le_mul_of_nonneg_left hjQ (by positivity)
    _ = _ := by ring
  have hfin := hhalf.trans (mul_le_mul_of_nonneg_right hQi (abs_nonneg L))
  rw [Real.rpow_neg hKpos.le, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  change 1 ≤ |L| * (2 * D * Q * U ^ μ * (K : ℝ) ^ μ)
  linarith only [hfin]

/-- Strict sign alternation of coefficients is preserved under multiplication by `(X - C a)` for `a > 0`. -/
theorem pos_root_alternating_mul (P : ℤ[X]) {d : ℕ}
    (hdeg : P.natDegree = d)
    (hsign : ∀ j ≤ d, 0 < (-1 : ℤ) ^ (d - j) * P.coeff j)
    {a : ℤ} (ha : 0 < a) :
    (P * (X - C a)).natDegree = d + 1 ∧
    ∀ j ≤ d + 1, 0 < (-1 : ℤ) ^ (d + 1 - j) * (P * (X - C a)).coeff j := by
  have hPne : P ≠ 0 := by
    intro h0; have := hsign 0 (Nat.zero_le d); rw [h0, coeff_zero, mul_zero] at this; omega
  have hmon : (X - C a : ℤ[X]).Monic := monic_X_sub_C a
  have hdeg' : (P * (X - C a)).natDegree = d + 1 := by
    rw [mul_comm, hmon.natDegree_mul' hPne, natDegree_X_sub_C, hdeg]; omega
  refine ⟨hdeg', fun j hj => ?_⟩
  rw [mul_sub, coeff_sub, coeff_mul_C]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [coeff_mul_X_zero, zero_sub, show d + 1 - 0 = (d - 0) + 1 by omega, pow_succ]
    have h0 := hsign 0 (Nat.zero_le d)
    have heq : (-1 : ℤ) ^ (d - 0) * (-1) * -(P.coeff 0 * a) = a * ((-1 : ℤ) ^ (d - 0) * P.coeff 0) := by ring
    rw [heq]
    exact mul_pos ha h0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    rw [coeff_mul_X]
    by_cases hk : k = d
    · rw [hk]
      have hzero : P.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, zero_mul, sub_zero, Nat.sub_self, pow_zero, one_mul]
      simpa using hsign d le_rfl
    · have hklt : k < d := by omega
      have h1 := hsign k hklt.le
      have h2 := hsign (k + 1) (by omega)
      have hpow : d - k = (d + 1 - (k + 1)) := by omega
      have hpow2 : d + 1 - (k + 1) = (d - (k + 1)) + 1 := by omega
      have heq : (-1 : ℤ) ^ (d + 1 - (k + 1)) * (P.coeff k - P.coeff (k + 1) * a) =
          (-1 : ℤ) ^ (d - k) * P.coeff k + a * ((-1 : ℤ) ^ (d - (k + 1)) * P.coeff (k + 1)) := by
        rw [← hpow]
        conv_lhs => rw [show (-1 : ℤ) ^ (d - k) * (P.coeff k - P.coeff (k + 1) * a) =
          (-1 : ℤ) ^ (d - k) * P.coeff k - a * ((-1 : ℤ) ^ (d - k) * P.coeff (k + 1)) by ring]
        rw [show d - k = (d - (k + 1)) + 1 by omega, pow_succ]
        ring
      rw [heq]
      have ha2 : 0 < a * ((-1 : ℤ) ^ (d - (k + 1)) * P.coeff (k + 1)) := mul_pos ha h2
      omega

theorem pos_root_alternating_mul_pow (P : ℤ[X]) {d : ℕ}
    (hdeg : P.natDegree = d)
    (hsign : ∀ j ≤ d, 0 < (-1 : ℤ) ^ (d - j) * P.coeff j)
    {a : ℤ} (ha : 0 < a) (k : ℕ) :
    (P * (X - C a) ^ k).natDegree = d + k ∧
    ∀ j ≤ d + k, 0 < (-1 : ℤ) ^ (d + k - j) * (P * (X - C a) ^ k).coeff j := by
  induction k with
  | zero => simpa using ⟨hdeg, hsign⟩
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact pos_root_alternating_mul _ ih.1 ih.2 ha

/-- Balanced degree-8 numerator for the `(3, 4, 6, 5)` Laurent kernel. -/
noncomputable def balNumerator : ℤ[X] :=
  (X - C 3) ^ 2 * (X - C 4) ^ 3 * (X - C 6) ^ 2 * (X - C 5)

/-- Sign-separating Laurent polynomial at index `n` on `[3, 4]` and `[4, 6]`. -/
noncomputable def balPolynomial (n : ℕ) : ℤ[X] :=
  balNumerator ^ (2 * n) * (X - C 4)

theorem balPolynomial_alternating (n : ℕ) :
    (balPolynomial n).natDegree = 16 * n + 1 ∧
    ∀ j ≤ 16 * n + 1, 0 < (-1 : ℤ) ^ (16 * n + 1 - j) * (balPolynomial n).coeff j := by
  have h1 : ∀ k : ℕ, (balNumerator ^ k).natDegree = 8 * k ∧
      ∀ j ≤ 8 * k, 0 < (-1 : ℤ) ^ (8 * k - j) * (balNumerator ^ k).coeff j := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, fun j hj => ?_⟩
      have : j = 0 := by omega
      subst this; simp
    | succ k ih =>
      have hstep : balNumerator ^ (k + 1) =
          (((balNumerator ^ k * (X - C 3) ^ 2) * (X - C 4) ^ 3) * (X - C 6) ^ 2) * (X - C 5) := by
        rw [pow_succ, balNumerator]; ring
      rw [hstep, show 8 * (k + 1) = 8 * k + 2 + 3 + 2 + 1 by omega]
      have a1 := pos_root_alternating_mul_pow (balNumerator ^ k) ih.1 ih.2 (a := 3) (by decide) 2
      have a2 := pos_root_alternating_mul_pow _ a1.1 a1.2 (a := 4) (by decide) 3
      have a3 := pos_root_alternating_mul_pow _ a2.1 a2.2 (a := 6) (by decide) 2
      exact pos_root_alternating_mul _ a3.1 a3.2 (a := 5) (by decide)
  have h2 := h1 (2 * n)
  rw [show 8 * (2 * n) = 16 * n by omega] at h2
  exact pos_root_alternating_mul _ h2.1 h2.2 (a := 4) (by decide)

/-- Rescaling `balNumerator` at each of the three endpoints `3, 4, 6` clears `a^4`. -/
theorem balNumerator_rescale {a : ℤ} (ha : a = 3 ∨ a = 4 ∨ a = 6) :
    ∃ R : ℤ[X], balNumerator.comp (C a * X) = C (a ^ 4) * R := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨(X - 1) ^ 2 * (3 * X - 4) ^ 3 * (X - 2) ^ 2 * (3 * X - 5), ?_⟩
    simp [balNumerator, mul_comp, pow_comp, sub_comp]; ring
  · refine ⟨(4 * X - 3) ^ 2 * (X - 1) ^ 3 * (2 * X - 3) ^ 2 * (4 * X - 5), ?_⟩
    simp [balNumerator, mul_comp, pow_comp, sub_comp]; ring
  · refine ⟨2 * (2 * X - 1) ^ 2 * (3 * X - 2) ^ 3 * (X - 1) ^ 2 * (6 * X - 5), ?_⟩
    simp [balNumerator, mul_comp, pow_comp, sub_comp]; ring

private theorem bal_endpoint {a : ℤ} (ha : a = 3 ∨ a = 4 ∨ a = 6) (n j : ℕ) :
    a ^ (8 * n - j) ∣ (balPolynomial n).coeff j := by
  obtain ⟨R, hR⟩ := balNumerator_rescale ha
  have h := laurent_power_endpoint_dvd balNumerator R (X - C 4)
    (by rcases ha with rfl | rfl | rfl <;> decide) hR (2 * n) j
  simpa only [balPolynomial, show 4 * (2 * n) = 8 * n by omega] using h

/-- Radius-4 weighted coefficient bound for `balPolynomial n`. -/
theorem balPolynomial_weighted (n j : ℕ) :
    |(balPolynomial n).coeff j| * (4 : ℤ) ^ j ≤ 8 * 22579200 ^ (2 * n) := by
  have h3 : (4 + |3| : ℤ) = 7 := by norm_num
  have h4 : (4 + |4| : ℤ) = 8 := by norm_num
  have h6 : (4 + |6| : ℤ) = 10 := by norm_num
  have h5 : (4 + |5| : ℤ) = 9 := by norm_num
  have H (k j : ℕ) : |(balNumerator ^ k).coeff j| * (4 : ℤ) ^ j ≤ 22579200 ^ k := by
    induction k generalizing j with
    | zero => by_cases hj : j = 0 <;> simp [coeff_one, hj]
    | succ k ih =>
      have a1 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 4) ih 3 2
      have a2 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 4) a1 4 3
      have a3 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 4) a2 6 2
      have a4 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 4) a3 5 1 j
      rw [pow_succ balNumerator, pow_succ (22579200 : ℤ)]
      simpa only [balNumerator, pow_one, h3, h4, h6, h5, Int.reducePow, mul_assoc, Int.reduceMul] using a4
  have h := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 4) (H (2 * n)) 4 1 j
  simpa only [balPolynomial, pow_one, h4, mul_comm (22579200 ^ (2 * n) : ℤ)] using h

/-- The balanced Laurent kernel on `[3, 6]`. -/
noncomputable def balKernel (x : ℝ) : ℝ :=
  (x - 3) ^ 2 * (x - 4) ^ 3 * (x - 6) ^ 2 * (x - 5) / x ^ 4

noncomputable def balIntegrand₁ (n : ℕ) (x : ℝ) : ℝ := balKernel x ^ (2 * n) * (x - 4) / x
noncomputable def balIntegrand₂ (n : ℕ) (x : ℝ) : ℝ := balKernel x ^ (2 * n) * (x - 4)

noncomputable def balCoeff₁ (n : ℕ) : ℤ :=
  (Nat.lcmUpto (8 * n + 2) : ℤ) * (balPolynomial n).coeff (8 * n)

noncomputable def balCoeff₂ (n : ℕ) : ℤ :=
  (Nat.lcmUpto (8 * n + 2) : ℤ) * (balPolynomial n).coeff (8 * n - 1)

/-- The two shifted denominator sequences have strictly opposite signs at every `n ≥ 1`. -/
theorem balCoeff_opposite_sign {n : ℕ} (hn : 1 ≤ n) :
    (balCoeff₁ n : ℝ) * (balCoeff₂ n : ℝ) < 0 := by
  have ⟨_, hsign⟩ := balPolynomial_alternating n
  have h1 := hsign (8 * n) (by omega)
  have h2 := hsign (8 * n - 1) (by omega)
  have he1 : (-1 : ℤ) ^ (16 * n + 1 - 8 * n) = -1 := by
    rw [show 16 * n + 1 - 8 * n = 2 * (4 * n) + 1 by omega, pow_succ, pow_mul]; norm_num
  have he2 : (-1 : ℤ) ^ (16 * n + 1 - (8 * n - 1)) = 1 := by
    rw [show 16 * n + 1 - (8 * n - 1) = 2 * (4 * n + 1) by omega, pow_mul]; norm_num
  rw [he1] at h1
  rw [he2] at h2
  have hc1 : ((balPolynomial n).coeff (8 * n) : ℝ) < 0 := by exact_mod_cast (show (balPolynomial n).coeff (8 * n) < 0 by omega)
  have hc2 : (0 : ℝ) < ((balPolynomial n).coeff (8 * n - 1) : ℝ) := by exact_mod_cast (show 0 < (balPolynomial n).coeff (8 * n - 1) by omega)
  have hlpos : (0 : ℝ) < Nat.lcmUpto (8 * n + 2) := by exact_mod_cast Nat.lcmUpto_pos (8 * n + 2)
  unfold balCoeff₁ balCoeff₂
  push_cast
  have hq1 : (Nat.lcmUpto (8 * n + 2) : ℝ) * ((balPolynomial n).coeff (8 * n) : ℝ) < 0 :=
    mul_neg_of_pos_of_neg hlpos hc1
  have hq2 : 0 < (Nat.lcmUpto (8 * n + 2) : ℝ) * ((balPolynomial n).coeff (8 * n - 1) : ℝ) :=
    mul_pos hlpos hc2
  exact mul_neg_of_neg_of_pos hq1 hq2

private def balGridBound (i : ℕ) : Prop :=
  let z : ℤ := i
  50000 * (z + 1) ^ 2 * (max (700 - z) (z + 1 - 700)) ^ 3 * (2100 - z) ^ 2 *
    (max (1400 - z) (z + 1 - 1400)) ≤ 163 * 700 ^ 4 * (2100 + z) ^ 4

private instance (i : ℕ) : Decidable (balGridBound i) := by unfold balGridBound; infer_instance

private theorem balGridBound_cert (i : ℕ) (hi : i ≤ 2100) : balGridBound i := by
  have hcert : (List.range 2101).all (fun j => decide (balGridBound j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcert i (List.mem_range.mpr (by omega)))

/-- Rational 2100-cell interval certificate proving `|balKernel x| ≤ 163/50000` on `[3, 6]`. -/
theorem balKernel_abs_le {x : ℝ} (h3 : 3 ≤ x) (h6 : x ≤ 6) :
    |balKernel x| ≤ 163 / 50000 := by
  let i : ℕ := ⌊700 * (x - 3)⌋₊
  have hlo : (i : ℝ) ≤ 700 * (x - 3) := Nat.floor_le (by linarith)
  have hhi : 700 * (x - 3) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmax : i ≤ 2100 := by exact_mod_cast (show (i : ℝ) ≤ 2100 by linarith)
  have hb := balGridBound_cert i hmax
  dsimp only [balGridBound] at hb
  let z : ℝ := i
  have hcert : (50000 : ℝ) * (z + 1) ^ 2 * (max (700 - z) (z + 1 - 700)) ^ 3 * (2100 - z) ^ 2 *
      (max (1400 - z) (z + 1 - 1400)) ≤ 163 * 700 ^ 4 * (2100 + z) ^ 4 := by
    dsimp only [z]; exact_mod_cast hb
  change z ≤ _ at hlo; change _ < z + 1 at hhi
  have h4' : 700 * |x - 4| ≤ max (700 - z) (z + 1 - 700) := by
    have h4eq : (700 : ℝ) * |x - 4| = |700 * (x - 4)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 700)]
    rw [h4eq]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (700 - z) (z + 1 - 700), le_max_right (700 - z) (z + 1 - 700)]
  have h5' : 700 * |x - 5| ≤ max (1400 - z) (z + 1 - 1400) := by
    have h5eq : (700 : ℝ) * |x - 5| = |700 * (x - 5)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 700)]
    rw [h5eq]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (1400 - z) (z + 1 - 1400), le_max_right (1400 - z) (z + 1 - 1400)]
  have h3' : 700 * |x - 3| ≤ z + 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h6' : 700 * |x - 6| ≤ 2100 - z := by rw [abs_of_nonpos (by linarith)]; linarith
  have hx' : 2100 + z ≤ 700 * x := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : 0 ≤ 2100 - z := by linarith
  have hm4 : 0 ≤ max (700 - z) (z + 1 - 700) := le_trans (by positivity) h4'
  have hm5 : 0 ≤ max (1400 - z) (z + 1 - 1400) := le_trans (by positivity) h5'
  have H : 50000 * (700 * |x - 3|) ^ 2 * (700 * |x - 4|) ^ 3 * (700 * |x - 6|) ^ 2 * (700 * |x - 5|) ≤
      163 * 700 ^ 4 * (700 * x) ^ 4 := by
    refine le_trans ?_ (hcert.trans ?_)
    · gcongr
    · gcongr
  simp only [balKernel, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ x by linarith)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [H]

private theorem bal_integrand₁_eq (n : ℕ) (x : ℝ) :
    aeval x (balPolynomial n) / x ^ (8 * n + 1) = balIntegrand₁ n x := by
  simp only [balPolynomial, balNumerator, map_pow, map_mul, map_sub, aeval_X,
    balIntegrand₁, balKernel, map_ofNat]
  rw [div_pow, ← pow_mul, show 4 * (2 * n) = 8 * n by omega, pow_succ x (8 * n),
    div_mul_eq_mul_div, div_div]

private theorem bal_integrand₂_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    aeval x (balPolynomial n) / x ^ ((8 * n - 1) + 1) = balIntegrand₂ n x := by
  rw [show (8 * n - 1) + 1 = 8 * n by omega]
  simp only [balPolynomial, balNumerator, map_pow, map_mul, map_sub, aeval_X,
    balIntegrand₂, balKernel, map_ofNat]
  rw [div_pow, ← pow_mul, show 4 * (2 * n) = 8 * n by omega]
  field_simp [hx]

/-- Simultaneous rational approximants for BOTH shifted rows at every `n ≥ 1`. -/
theorem bal_two_row_approximants (n : ℕ) (hn : 1 ≤ n) :
    ∃ A₁ B₁ A₂ B₂ : ℤ,
      (balCoeff₁ n : ℝ) * Real.log (4 / 3) - A₁ =
        (Nat.lcmUpto (8 * n + 2) : ℝ) * ∫ x in (3 : ℝ)..4, balIntegrand₁ n x ∧
      (balCoeff₁ n : ℝ) * Real.log (3 / 2) - B₁ =
        (Nat.lcmUpto (8 * n + 2) : ℝ) * ∫ x in (4 : ℝ)..6, balIntegrand₁ n x ∧
      (balCoeff₂ n : ℝ) * Real.log (4 / 3) - A₂ =
        (Nat.lcmUpto (8 * n + 2) : ℝ) * ∫ x in (3 : ℝ)..4, balIntegrand₂ n x ∧
      (balCoeff₂ n : ℝ) * Real.log (3 / 2) - B₂ =
        (Nat.lcmUpto (8 * n + 2) : ℝ) * ∫ x in (4 : ℝ)..6, balIntegrand₂ n x := by
  have hdeg := (balPolynomial_alternating n).1
  have hdeg1 : (balPolynomial n).natDegree ≤ 8 * n + (8 * n + 2) := by omega
  have hdeg2 : (balPolynomial n).natDegree ≤ (8 * n - 1) + (8 * n + 2) := by omega
  have hdiv2 {a : ℤ} (ha : a = 3 ∨ a = 4 ∨ a = 6) (j : ℕ) :
      a ^ ((8 * n - 1) - j) ∣ (balPolynomial n).coeff j :=
    (pow_dvd_pow a (show (8 * n - 1) - j ≤ 8 * n - j by omega)).trans (bal_endpoint ha n j)
  obtain ⟨z₁, hz₁⟩ := laurent_integral_cleared (balPolynomial n) (n := 8 * n + 2) (by omega) hdeg1
    (a := 3) (b := 4) (by decide) (by decide) (bal_endpoint (by decide) n) (bal_endpoint (by decide) n)
  obtain ⟨w₁, hw₁⟩ := laurent_integral_cleared (balPolynomial n) (n := 8 * n + 2) (by omega) hdeg1
    (a := 4) (b := 6) (by decide) (by decide) (bal_endpoint (by decide) n) (bal_endpoint (by decide) n)
  obtain ⟨z₂, hz₂⟩ := laurent_integral_cleared (balPolynomial n) (n := 8 * n + 2) (by omega) hdeg2
    (a := 3) (b := 4) (by decide) (by decide) (hdiv2 (by decide)) (hdiv2 (by decide))
  obtain ⟨w₂, hw₂⟩ := laurent_integral_cleared (balPolynomial n) (n := 8 * n + 2) (by omega) hdeg2
    (a := 4) (b := 6) (by decide) (by decide) (hdiv2 (by decide)) (hdiv2 (by decide))
  simp only [Int.cast_ofNat] at hz₁ hw₁ hz₂ hw₂
  have eq1L : (∫ x in (3 : ℝ)..4, aeval x (balPolynomial n) / x ^ (8 * n + 1)) =
      ∫ x in (3 : ℝ)..4, balIntegrand₁ n x :=
    intervalIntegral.integral_congr fun x _ => bal_integrand₁_eq n x
  have eq1R : (∫ x in (4 : ℝ)..6, aeval x (balPolynomial n) / x ^ (8 * n + 1)) =
      ∫ x in (4 : ℝ)..6, balIntegrand₁ n x :=
    intervalIntegral.integral_congr fun x _ => bal_integrand₁_eq n x
  have eq2L : (∫ x in (3 : ℝ)..4, aeval x (balPolynomial n) / x ^ ((8 * n - 1) + 1)) =
      ∫ x in (3 : ℝ)..4, balIntegrand₂ n x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      exact bal_integrand₂_eq hn (by linarith [hx.1])
  have eq2R : (∫ x in (4 : ℝ)..6, aeval x (balPolynomial n) / x ^ ((8 * n - 1) + 1)) =
      ∫ x in (4 : ℝ)..6, balIntegrand₂ n x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      exact bal_integrand₂_eq hn (by linarith [hx.1])
  rw [eq1L] at hz₁; rw [eq1R] at hw₁; rw [eq2L] at hz₂; rw [eq2R] at hw₂
  have h64 : (6 : ℝ) / 4 = 3 / 2 := by norm_num
  rw [h64] at hw₁ hw₂
  refine ⟨-z₁, -w₁, -z₂, -w₂, ?_, ?_, ?_, ?_⟩
  · simpa only [balCoeff₁, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add] using hz₁.symm
  · simpa only [balCoeff₁, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add] using hw₁.symm
  · simpa only [balCoeff₂, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add] using hz₂.symm
  · simpa only [balCoeff₂, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add] using hw₂.symm

private theorem bal_integrals_signs_and_bounds (n : ℕ) :
    (∫ x in (3 : ℝ)..4, balIntegrand₁ n x) < 0 ∧
    0 < (∫ x in (4 : ℝ)..6, balIntegrand₁ n x) ∧
    (∫ x in (3 : ℝ)..4, balIntegrand₂ n x) < 0 ∧
    0 < (∫ x in (4 : ℝ)..6, balIntegrand₂ n x) ∧
    |∫ x in (3 : ℝ)..4, balIntegrand₁ n x| ≤ 2 * (163 / 50000 : ℝ) ^ (2 * n) ∧
    |∫ x in (4 : ℝ)..6, balIntegrand₁ n x| ≤ 2 * (163 / 50000 : ℝ) ^ (2 * n) ∧
    |∫ x in (3 : ℝ)..4, balIntegrand₂ n x| ≤ 2 * (163 / 50000 : ℝ) ^ (2 * n) ∧
    |∫ x in (4 : ℝ)..6, balIntegrand₂ n x| ≤ 2 * (163 / 50000 : ℝ) ^ (2 * n) := by
  have hcK {a b : ℝ} (ha : 0 < a) : ContinuousOn balKernel (Icc a b) := by
    have hp : Continuous (fun x : ℝ => (x - 3) ^ 2 * (x - 4) ^ 3 * (x - 6) ^ 2 * (x - 5)) := by fun_prop
    exact hp.continuousOn.div (continuousOn_id.pow 4) (fun x hx => pow_ne_zero 4 (ha.trans_le hx.1).ne')
  have hc1 {a b : ℝ} (ha : 0 < a) : ContinuousOn (balIntegrand₁ n) (Icc a b) :=
    (((hcK ha).pow (2 * n)).mul (continuousOn_id.sub continuousOn_const)).div continuousOn_id
      (fun x hx => (ha.trans_le hx.1).ne')
  have hc2 {a b : ℝ} (ha : 0 < a) : ContinuousOn (balIntegrand₂ n) (Icc a b) :=
    ((hcK ha).pow (2 * n)).mul (continuousOn_id.sub continuousOn_const)
  have hker_sq (x : ℝ) : 0 ≤ balKernel x ^ (2 * n) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  have hker_pos {x : ℝ} (hx : balKernel x ≠ 0) : 0 < balKernel x ^ (2 * n) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hx) n
  have hneg_int {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (3 : ℝ) 4))
      (hle : ∀ x ∈ Ioc (3 : ℝ) 4, 0 ≤ -f x) (hpt : 0 < -f (7 / 2)) :
      (∫ x in (3 : ℝ)..4, f x) < 0 := by
    have hpos : 0 < ∫ x in (3 : ℝ)..4, -f x :=
      intervalIntegral.integral_pos (by norm_num) hc.neg hle ⟨7 / 2, ⟨by norm_num, by norm_num⟩, hpt⟩
    rw [intervalIntegral.integral_neg] at hpos
    linarith
  have hpos_int {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (4 : ℝ) 6))
      (hle : ∀ x ∈ Ioc (4 : ℝ) 6, 0 ≤ f x) (hpt : 0 < f (9 / 2)) :
      0 < ∫ x in (4 : ℝ)..6, f x :=
    intervalIntegral.integral_pos (by norm_num) hc hle ⟨9 / 2, ⟨by norm_num, by norm_num⟩, hpt⟩
  have hk72 : balKernel (7 / 2) ≠ 0 := by unfold balKernel; norm_num
  have hk92 : balKernel (9 / 2) ≠ 0 := by unfold balKernel; norm_num
  have hbound1 {x : ℝ} (h3 : 3 ≤ x) (h6 : x ≤ 6) : |balIntegrand₁ n x| ≤ (163 / 50000 : ℝ) ^ (2 * n) := by
    have hpos : 0 < x := by linarith
    have hgap : |x - 4| ≤ x := by rw [abs_le]; constructor <;> linarith
    simp only [balIntegrand₁, abs_div, abs_mul, abs_pow, abs_of_pos hpos]
    rw [div_le_iff₀ hpos]
    have hK := pow_le_pow_left₀ (abs_nonneg _) (balKernel_abs_le h3 h6) (2 * n)
    exact mul_le_mul hK hgap (abs_nonneg _) (by positivity)
  have hbound2L {x : ℝ} (h3 : 3 ≤ x) (h4 : x ≤ 4) : |balIntegrand₂ n x| ≤ (163 / 50000 : ℝ) ^ (2 * n) := by
    have hgap : |x - 4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    simp only [balIntegrand₂, abs_mul, abs_pow]
    have hK := pow_le_pow_left₀ (abs_nonneg _) (balKernel_abs_le h3 (by linarith)) (2 * n)
    simpa only [mul_one] using mul_le_mul hK hgap (abs_nonneg _) (by positivity)
  have hpos2R : 0 < ∫ x in (4 : ℝ)..6, balIntegrand₂ n x := by
    apply hpos_int (hc2 (by norm_num))
    · intro x hx
      unfold balIntegrand₂
      exact mul_nonneg (hker_sq x) (by linarith [hx.1])
    · unfold balIntegrand₂
      exact mul_pos (hker_pos hk92) (by norm_num)
  refine ⟨?_, ?_, ?_, hpos2R, ?_, ?_, ?_, ?_⟩
  · apply hneg_int (hc1 (by norm_num))
    · intro x hx
      unfold balIntegrand₁
      rw [← neg_div, ← mul_neg]
      exact div_nonneg (mul_nonneg (hker_sq x) (by linarith [hx.2])) (by linarith [hx.1])
    · unfold balIntegrand₁
      rw [← neg_div, ← mul_neg]
      exact div_pos (mul_pos (hker_pos hk72) (by norm_num)) (by norm_num)
  · apply hpos_int (hc1 (by norm_num))
    · intro x hx
      unfold balIntegrand₁
      exact div_nonneg (mul_nonneg (hker_sq x) (by linarith [hx.1])) (by linarith [hx.1])
    · unfold balIntegrand₁
      exact div_pos (mul_pos (hker_pos hk92) (by norm_num)) (by norm_num)
  · apply hneg_int (hc2 (by norm_num))
    · intro x hx
      unfold balIntegrand₂
      rw [← mul_neg]
      exact mul_nonneg (hker_sq x) (by linarith [hx.2])
    · unfold balIntegrand₂
      rw [← mul_neg]
      exact mul_pos (hker_pos hk72) (by norm_num)
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (3 : ℝ)) (b := 4)
      (f := balIntegrand₁ n) (fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        simpa [Real.norm_eq_abs] using hbound1 hx.1.le (by linarith [hx.2]))
    rw [show |(4 : ℝ) - 3| = 1 by norm_num, mul_one] at h
    simpa [Real.norm_eq_abs] using h.trans (by linarith [show (0 : ℝ) ≤ (163 / 50000 : ℝ) ^ (2 * n) by positivity])
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (4 : ℝ)) (b := 6)
      (f := balIntegrand₁ n) (fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        simpa [Real.norm_eq_abs] using hbound1 (by linarith [hx.1]) hx.2)
    rw [show |(6 : ℝ) - 4| = 2 by norm_num] at h
    simpa [Real.norm_eq_abs, mul_comm] using h
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (3 : ℝ)) (b := 4)
      (f := balIntegrand₂ n) (fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        simpa [Real.norm_eq_abs] using hbound2L hx.1.le hx.2)
    rw [show |(4 : ℝ) - 3| = 1 by norm_num, mul_one] at h
    simpa [Real.norm_eq_abs] using h.trans (by linarith [show (0 : ℝ) ≤ (163 / 50000 : ℝ) ^ (2 * n) by positivity])
  · rw [abs_of_pos hpos2R]
    have hcrhs : Continuous (fun x : ℝ => (163 / 50000 : ℝ) ^ (2 * n) * (x - 4)) := by fun_prop
    have hint_le : ∫ x in (4 : ℝ)..6, balIntegrand₂ n x ≤
        ∫ x in (4 : ℝ)..6, (163 / 50000 : ℝ) ^ (2 * n) * (x - 4) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((hc2 (by norm_num)).intervalIntegrable_of_Icc (by norm_num))
        (hcrhs.intervalIntegrable _ _)
      intro x hx
      unfold balIntegrand₂
      have habs : balKernel x ^ (2 * n) = |balKernel x| ^ (2 * n) := by
        rw [pow_mul, pow_mul, sq_abs]
      have hK : balKernel x ^ (2 * n) ≤ (163 / 50000 : ℝ) ^ (2 * n) := by
        rw [habs]
        exact pow_le_pow_left₀ (abs_nonneg _) (balKernel_abs_le (by linarith [hx.1]) hx.2) (2 * n)
      exact mul_le_mul_of_nonneg_right hK (by linarith [hx.1])
    have hlin : ∫ x in (4 : ℝ)..6, (163 / 50000 : ℝ) ^ (2 * n) * (x - 4) =
        2 * (163 / 50000 : ℝ) ^ (2 * n) := by
      have hid : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 4 6 :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hid intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const]
      norm_num; ring
    linarith

/-- Unimodular transfer from the `(log(4/3), log(3/2))` basis to `(log 2, log 3)`.
Inside the wedge `K < S < 2*K`, the coordinates `m = S - K` and `n = 2*K - S` satisfy `m + n = K`. -/
theorem two_log_power_transfer_346 {F : ℕ → ℝ}
    (small : ∀ K, 0 < K → F K ≤ 1 / 5)
    (near : ∀ m n K : ℕ, 1 ≤ m → 1 ≤ n → m + n ≤ K →
      F K ≤ |m * Real.log (4 / 3) - n * Real.log (3 / 2)|)
    (S K : ℕ) (hK : 0 < K) :
    F K ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  by_cases hlow : S ≤ K
  · have hSK : (S : ℝ) ≤ K := by exact_mod_cast hlow
    have hgap : (1 / 5 : ℝ) ≤ K * Real.log 3 - S * Real.log 2 := by nlinarith
    have habs : K * Real.log 3 - S * Real.log 2 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact (small K hK).trans (hgap.trans habs)
  · by_cases hhigh : 2 * K ≤ S
    · have hSK : 2 * (K : ℝ) ≤ S := by exact_mod_cast hhigh
      have hgap : (1 / 5 : ℝ) ≤ S * Real.log 2 - K * Real.log 3 := by nlinarith
      exact (small K hK).trans (hgap.trans (le_abs_self _))
    · let m := S - K
      let n := 2 * K - S
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hmn : m + n ≤ K := by dsimp [m, n]; omega
      have hid : (m : ℝ) * Real.log (4 / 3) - n * Real.log (3 / 2) =
          (S : ℝ) * Real.log 2 - K * Real.log 3 := by
        have hm' : (m : ℝ) = (S : ℝ) - K := by dsimp [m]; rw [Nat.cast_sub (by omega)]
        have hn' : (n : ℝ) = 2 * (K : ℝ) - S := by dsimp [n]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast; ring
        have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
          Real.log_div (by norm_num) (by norm_num)
        rw [hm', hn', h43, h32]; ring
      rw [← hid]
      exact near m n K hm hn hmn

/-- General transfer from any exponential LCM bound `Nat.lcmUpto n ≤ C * L^n` to a
two-log irrationality measure via the balanced `(3, 4, 6, 5)` opposite-sign kernel. -/
theorem two_log_of_lcm_bound {C L Q ρ : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hQ : 1 ≤ Q) (hρ : 1 < ρ)
    (hlcm : ∀ n, (Nat.lcmUpto n : ℝ) ≤ C * L ^ n)
    (hQ_le : L ^ 8 * ((22579200 : ℝ) ^ 2 / 4 ^ 8) ≤ Q)
    (hρ_le : L ^ 8 * (163 / 50000 : ℝ) ^ 2 ≤ ρ⁻¹)
    {m n K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m + n ≤ K) :
    let μ := Real.log Q / Real.log ρ
    1 / (2 * (32 * C * L ^ 2) * Q * (max 1 (2 * (2 * C * L ^ 2))) ^ μ) * (K : ℝ) ^ (-μ) ≤
      |m * Real.log (4 / 3) - n * Real.log (3 / 2)| := by
  classical
  have happ (i : ℕ) : ∃ A₁ B₁ A₂ B₂ : ℤ,
      1 ≤ i →
      (balCoeff₁ i : ℝ) * Real.log (4 / 3) - A₁ =
        (Nat.lcmUpto (8 * i + 2) : ℝ) * ∫ x in (3 : ℝ)..4, balIntegrand₁ i x ∧
      (balCoeff₁ i : ℝ) * Real.log (3 / 2) - B₁ =
        (Nat.lcmUpto (8 * i + 2) : ℝ) * ∫ x in (4 : ℝ)..6, balIntegrand₁ i x ∧
      (balCoeff₂ i : ℝ) * Real.log (4 / 3) - A₂ =
        (Nat.lcmUpto (8 * i + 2) : ℝ) * ∫ x in (3 : ℝ)..4, balIntegrand₂ i x ∧
      (balCoeff₂ i : ℝ) * Real.log (3 / 2) - B₂ =
        (Nat.lcmUpto (8 * i + 2) : ℝ) * ∫ x in (4 : ℝ)..6, balIntegrand₂ i x := by
    by_cases hi : 1 ≤ i
    · obtain ⟨A₁, B₁, A₂, B₂, h1, h2, h3, h4⟩ := bal_two_row_approximants i hi
      exact ⟨A₁, B₁, A₂, B₂, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => (hi h).elim⟩
  choose A₁ B₁ A₂ B₂ hAB using happ
  apply effective_two_log_of_opposite_sign_rows (q₁ := balCoeff₁) (q₂ := balCoeff₂)
    (a₁ := A₁) (a₂ := A₂) (b₁ := B₁) (b₂ := B₂)
    (D := 32 * C * L ^ 2) (E := 2 * C * L ^ 2) (ρ := ρ) (Q := Q)
    (by positivity) hρ hQ ?_ ?_ ?_ (fun i hi => balCoeff_opposite_sign hi) hm hn hmn
  · intro i hi
    have hd : (Nat.lcmUpto (8 * i + 2) : ℝ) ≤ (C * L ^ 2) * L ^ (8 * i) := by
      have h := hlcm (8 * i + 2)
      rw [pow_add] at h
      linarith
    have hw1 : |((balPolynomial i).coeff (8 * i) : ℝ)| ≤ 8 * ((22579200 : ℝ) ^ 2 / 4 ^ 8) ^ i := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul]
      exact_mod_cast balPolynomial_weighted i (8 * i)
    have hw2 : |((balPolynomial i).coeff (8 * i - 1) : ℝ)| ≤ 32 * ((22579200 : ℝ) ^ 2 / 4 ^ 8) ^ i := by
      have h4 : (4 : ℝ) ^ (8 * i) = 4 * 4 ^ (8 * i - 1) := by
        have : 8 * i = (8 * i - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul, h4]
      have hwt : |((balPolynomial i).coeff (8 * i - 1) : ℝ)| * (4 : ℝ) ^ (8 * i - 1) ≤
          8 * (22579200 : ℝ) ^ (2 * i) := by exact_mod_cast balPolynomial_weighted i (8 * i - 1)
      linarith
    constructor
    · simp only [balCoeff₁, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
      calc (Nat.lcmUpto (8 * i + 2) : ℝ) * |((balPolynomial i).coeff (8 * i) : ℝ)|
          ≤ ((C * L ^ 2) * L ^ (8 * i)) * (8 * ((22579200 : ℝ) ^ 2 / 4 ^ 8) ^ i) :=
            mul_le_mul hd hw1 (abs_nonneg _) (by positivity)
        _ = (8 * C * L ^ 2) * (L ^ 8 * ((22579200 : ℝ) ^ 2 / 4 ^ 8)) ^ i := by
            rw [pow_mul L 8 i, mul_pow]; ring
        _ ≤ (32 * C * L ^ 2) * Q ^ i :=
            mul_le_mul (by nlinarith [sq_nonneg L]) (pow_le_pow_left₀ (by positivity) hQ_le i) (by positivity) (by positivity)
    · simp only [balCoeff₂, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
      calc (Nat.lcmUpto (8 * i + 2) : ℝ) * |((balPolynomial i).coeff (8 * i - 1) : ℝ)|
          ≤ ((C * L ^ 2) * L ^ (8 * i)) * (32 * ((22579200 : ℝ) ^ 2 / 4 ^ 8) ^ i) :=
            mul_le_mul hd hw2 (abs_nonneg _) (by positivity)
        _ = (32 * C * L ^ 2) * (L ^ 8 * ((22579200 : ℝ) ^ 2 / 4 ^ 8)) ^ i := by
            rw [pow_mul L 8 i, mul_pow]; ring
        _ ≤ (32 * C * L ^ 2) * Q ^ i :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ_le i) (by positivity)
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hAB i hi
    have hsb := bal_integrals_signs_and_bounds i
    have hd : (Nat.lcmUpto (8 * i + 2) : ℝ) ≤ (C * L ^ 2) * L ^ (8 * i) := by
      have h := hlcm (8 * i + 2)
      rw [pow_add] at h
      linarith
    have hstep {z : ℝ} (hz : |z| ≤ 2 * (163 / 50000 : ℝ) ^ (2 * i)) :
        |(Nat.lcmUpto (8 * i + 2) : ℝ) * z| ≤ 2 * C * L ^ 2 / ρ ^ i := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast Nat.lcmUpto_pos _)]
      calc (Nat.lcmUpto (8 * i + 2) : ℝ) * |z|
          ≤ ((C * L ^ 2) * L ^ (8 * i)) * (2 * (163 / 50000 : ℝ) ^ (2 * i)) :=
            mul_le_mul hd hz (abs_nonneg _) (by positivity)
        _ = 2 * C * L ^ 2 * (L ^ 8 * (163 / 50000 : ℝ) ^ 2) ^ i := by
            rw [pow_mul L 8 i, pow_mul (163 / 50000 : ℝ) 2 i, mul_pow]; ring
        _ ≤ 2 * C * L ^ 2 * (ρ⁻¹) ^ i :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_le i) (by positivity)
        _ = 2 * C * L ^ 2 / ρ ^ i := by rw [inv_pow, div_eq_mul_inv]
    rw [h1, h2, h3, h4]
    exact ⟨max_le (hstep hsb.2.2.2.2.1) (hstep hsb.2.2.2.2.2.1),
           max_le (hstep hsb.2.2.2.2.2.2.1) (hstep hsb.2.2.2.2.2.2.2)⟩
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hAB i hi
    have hsb := bal_integrals_signs_and_bounds i
    have hlpos : (0 : ℝ) < Nat.lcmUpto (8 * i + 2) := by exact_mod_cast Nat.lcmUpto_pos (8 * i + 2)
    rw [h1, h2, h3, h4]
    exact ⟨mul_neg_of_pos_of_neg hlpos hsb.1, mul_pos hlpos hsb.2.1,
           mul_neg_of_pos_of_neg hlpos hsb.2.2.1, mul_pos hlpos hsb.2.2.2.1⟩

/-- Effective all-height two-log power bound with exponent `32/3 ≈ 10.667` and prefactor `10^{-33}`,
improving T8's `10^{-69} * K^{-17}` by `6.33` in the exponent and `36` orders of magnitude in prefactor. -/
theorem two_log_power_bound_thirtytwo_thirds (S K : ℕ) (hk : 0 < K) :
    1 / ((10 : ℝ) ^ 33 * (K : ℝ) ^ (32 / 3 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  apply two_log_power_transfer_346
    (F := fun k => 1 / ((10 : ℝ) ^ 33 * (k : ℝ) ^ (32 / 3 : ℝ))) _ _ S K hk
  · intro k hk'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have hrpow : (1 : ℝ) ≤ (k : ℝ) ^ (32 / 3 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (5 : ℝ) ≤ 10 ^ 33).trans (le_mul_of_one_le_right (by positivity) hrpow)
  · intro m n k hm hn hmn
    have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    let Q : ℝ := 39 * 10 ^ 12
    let ρ : ℝ := 18809 / 1000
    let μ := Real.log Q / Real.log ρ
    have hμ : μ ≤ 32 / 3 := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < ρ))).mpr
      have hpow : Q ^ 3 ≤ ρ ^ 32 := by norm_num [Q, ρ]
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < Q ^ 3) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      have h3 : (3 : ℝ) * Real.log Q ≤ (3 : ℝ) * (32 / 3 * Real.log ρ) := by
        rw [show (3 : ℝ) * (32 / 3 * Real.log ρ) = 32 * Real.log ρ by ring]
        simpa only [Nat.cast_ofNat] using hlog
      exact le_of_mul_le_mul_left h3 (by norm_num)
    have hstep := two_log_of_lcm_bound (C := 1) (L := 29 / 10) (Q := Q) (ρ := ρ)
      (by norm_num) (by norm_num) (by norm_num [Q]) (by norm_num [ρ])
      (fun r => by simpa only [one_mul] using lcmUpto_le_sharp r)
      (by norm_num [Q]) (by norm_num [ρ]) hm hn hmn
    refine le_trans ?_ hstep
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hmax_le : max (1 : ℝ) (2 * (2 * 1 * (29 / 10 : ℝ) ^ 2)) ≤ 34 := by
      apply max_le <;> norm_num
    have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) (2 * (2 * 1 * (29 / 10 : ℝ) ^ 2)) := le_max_left _ _
    have hU : (max (1 : ℝ) (2 * (2 * 1 * (29 / 10 : ℝ) ^ 2))) ^ μ ≤ (34 : ℝ) ^ (32 / 3 : ℝ) := by
      calc (max (1 : ℝ) (2 * (2 * 1 * (29 / 10 : ℝ) ^ 2))) ^ μ
          ≤ (max (1 : ℝ) (2 * (2 * 1 * (29 / 10 : ℝ) ^ 2))) ^ (32 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hmax1 hμ
        _ ≤ (34 : ℝ) ^ (32 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hmax_le (by norm_num)
    have hKpow : (k : ℝ) ^ μ ≤ (k : ℝ) ^ (32 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 hμ
    have hc : 2 * (32 * 1 * (29 / 10 : ℝ) ^ 2) * Q * (34 : ℝ) ^ (32 / 3 : ℝ) ≤ (10 : ℝ) ^ 33 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity)
      rw [mul_pow, ← Real.rpow_natCast ((34 : ℝ) ^ (32 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
      have h32 : (32 / 3 : ℝ) * (3 : ℕ) = (32 : ℕ) := by norm_num
      rw [h32, Real.rpow_natCast]
      norm_num [Q]
    have hc' : 2 * (32 * 1 * (29 / 10 : ℝ) ^ 2) * Q *
        (max (1 : ℝ) (2 * (2 * 1 * (29 / 10 : ℝ) ^ 2))) ^ μ ≤ (10 : ℝ) ^ 33 :=
      (mul_le_mul_of_nonneg_left hU (by positivity)).trans hc
    exact mul_le_mul hc' hKpow (by positivity) (by positivity)

private theorem gap_to_twenty {S K : ℕ} (hk : 1 ≤ K) (hmax : K ≤ 20) :
    1 / (100 : ℝ) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have herr : |(65 : ℝ) * Real.log 2 - 41 * Real.log 3| ≤ 12 / 1000 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9,
      Real.log_three_lt_d9, Real.log_three_gt_d9]
  have h := finite_gap_of_coprime_approximant (P := 65) (Q := 41)
    (S := (S : ℤ)) (K := (K : ℤ)) (u := Real.log 2) (v := Real.log 3) (G := 1 / 100)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (by omega) (by omega)
    (Real.log_pos (by norm_num))
  norm_num only [Int.cast_ofNat, Int.cast_natCast] at h ⊢
  apply h
  have hb := mul_le_mul (by exact_mod_cast hmax : (K : ℝ) ≤ 20) herr (abs_nonneg _) (by norm_num)
  linarith [Real.log_two_gt_d9]

private theorem gap_to_ten_billion {S K : ℕ} (hk : 1 ≤ K) (hmax : K ≤ 10 ^ 10) :
    1 / (10 : ℝ) ^ 12 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have h2 := log_enclose_rational (u := 1 / 2) (n := 86)
    (lo := 6931471805599453094172321 / 10 ^ 25)
    (hi := 6931471805599453094172322 / 10 ^ 25)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h32 := log_enclose_rational (u := 1 / 3) (n := 55)
    (lo := 4054651081081643819780131 / 10 ^ 25)
    (hi := 4054651081081643819780132 / 10 ^ 25)
    (by norm_num) (by norm_num) (by decide +kernel)
  have e2 : -Real.log (1 - ((1 / 2 : ℚ) : ℝ)) = Real.log 2 := by
    rw [show 1 - ((1 / 2 : ℚ) : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have e32 : -Real.log (1 - ((1 / 3 : ℚ) : ℝ)) = Real.log 3 - Real.log 2 := by
    rw [show 1 - ((1 / 3 : ℚ) : ℝ) = (2 : ℝ) / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [e2] at h2; rw [e32] at h32
  norm_num at h2 h32
  have herr : |(217976794617 : ℝ) * Real.log 2 - 137528045312 * Real.log 3| ≤ 1 / 10 ^ 12 := by
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h32.1, h32.2]
  have h := finite_gap_of_coprime_approximant (P := 217976794617) (Q := 137528045312)
    (S := (S : ℤ)) (K := (K : ℤ)) (u := Real.log 2) (v := Real.log 3) (G := 1 / 10 ^ 12)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (by omega) (by omega)
    (Real.log_pos (by norm_num))
  norm_num only [Int.cast_ofNat, Int.cast_natCast] at h ⊢
  apply h
  have hb := mul_le_mul (by exact_mod_cast hmax : (K : ℝ) ≤ 10 ^ 10) herr (abs_nonneg _) (by norm_num)
  linarith [Real.log_two_gt_d9]

/-- Record unit-prefactor effective two-log bound from denominator two onward:
`1 / K^11 ≤ |S log 2 - K log 3|`, crushing T8's `18` down to `11`. -/
theorem two_log_power_bound_eleven_of_two_le (S K : ℕ) (hk : 2 ≤ K) :
    1 / (K : ℝ) ^ 11 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  by_cases h20 : K ≤ 20
  · refine le_trans ?_ (gap_to_twenty (by omega) h20)
    apply one_div_le_one_div_of_le (by norm_num)
    calc (100 : ℝ) ≤ 2 ^ 11 := by norm_num
      _ ≤ (K : ℝ) ^ 11 := by gcongr; exact_mod_cast hk
  by_cases h10 : K ≤ 10 ^ 10
  · refine le_trans ?_ (gap_to_ten_billion (by omega) h10)
    apply one_div_le_one_div_of_le (by positivity)
    calc (10 : ℝ) ^ 12 ≤ 21 ^ 11 := by norm_num
      _ ≤ (K : ℝ) ^ 11 := by gcongr; exact_mod_cast (show 21 ≤ K by omega)
  by_cases h100 : K ≤ 10 ^ 100
  · have h := log_two_log_three_finite_gap S K (by omega) (by exact_mod_cast h100)
    push_cast at h
    refine le_trans ?_ h
    apply one_div_le_one_div_of_le (by positivity)
    calc (10 : ℝ) ^ 101 ≤ ((10 : ℝ) ^ 10) ^ 11 := by norm_num
      _ ≤ (K : ℝ) ^ 11 := by gcongr; exact_mod_cast (show 10 ^ 10 ≤ K by omega)
  refine le_trans ?_ (two_log_power_bound_thirtytwo_thirds S K (by omega))
  apply one_div_le_one_div_of_le (by positivity)
  have hKpos : (0 : ℝ) < K := by positivity
  have hK100 : (10 : ℝ) ^ 100 ≤ K := by exact_mod_cast (show 10 ^ 100 ≤ K by omega)
  have h33 : (10 : ℝ) ^ 33 ≤ (K : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (10 : ℝ) ^ 33 ≤ ((10 : ℝ) ^ 100) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 100, ← Real.rpow_mul (by norm_num)]
      have : (10 : ℝ) ^ 33 = (10 : ℝ) ^ (33 : ℝ) := (Real.rpow_natCast _ 33).symm
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by positivity) hK100 (by norm_num))
  calc (10 : ℝ) ^ 33 * (K : ℝ) ^ (32 / 3 : ℝ)
      ≤ (K : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) ^ (32 / 3 : ℝ) := by gcongr
    _ = (K : ℝ) ^ ((1 / 3 : ℝ) + 32 / 3) := (Real.rpow_add hKpos _ _).symm
    _ = (K : ℝ) ^ 11 := by norm_num

/-- Record all-height effective two-log bound with optimal prefactor `log(4/3)`
(attaining equality at `(S, K) = (2, 1)`), crushing T8's `log(4/3) / K^18` down to `K^11`. -/
theorem two_log_power_bound_eleven (S K : ℕ) (hk : 0 < K) :
    Real.log (4 / 3) / (K : ℝ) ^ 11 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  rcases eq_or_ne K 1 with rfl | h1
  · simpa only [Nat.cast_one, one_pow, div_one] using
      SmoothPartsAndSUnits.two_log_power_bound_optimal S 1 (by decide)
  have hc : Real.log (4 / 3) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).trans (by norm_num)
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans
    (two_log_power_bound_eleven_of_two_le S K (by omega))

open Collatz.Wave3.TwoSidedCycles in
/-- The all-height exponent-11 linear-form bound for Wave 3/4/5 circuit-chain filters. -/
theorem sharp_linearFormBound_eleven :
    LinearFormBound (fun k => Real.log (4 / 3) / (k : ℝ) ^ 11) := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 from hg)] using
    two_log_power_bound_eleven S K hk

/-- Unconditional Weak-PNT all-height two-log bound with exponent `9` (`μ = 8.93 < 9`). -/
theorem two_log_power_bound_nine_pnt :
    ∃ C : ℝ, 0 < C ∧ ∀ S K : ℕ, 0 < K →
      C / (K : ℝ) ^ 9 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have h := Nat.tendsto_log_lcmUpto_div_atTop
  have hlog272 : (1 : ℝ) < Real.log (272 / 100) := by
    have h1 := log_small_enclosures.1
    have h3 := log_small_enclosures.2.2.1
    have h5 := log_small_enclosures.2.2.2.2.1
    -- 272 / 100 = 68 / 25; use log(272/100) >= log(e) = 1 via exp(1) < 2.7183 < 2.72
    have he := Real.exp_one_lt_d9
    have hlt : Real.exp 1 < (272 / 100 : ℝ) := by linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const hlog272)
  have hex : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ C₀ * (272 / 100 : ℝ) ^ n := by
    refine ⟨(Nat.lcmUpto N : ℝ), by exact_mod_cast Nat.lcmUpto_pos N, fun n => ?_⟩
    by_cases hn : N ≤ n
    · by_cases hn0 : n = 0
      · subst hn0; simp [Nat.lcmUpto]; exact_mod_cast Nat.lcmUpto_pos N
      · have hlt := (div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn0 : (0 : ℝ) < n)).mp (hN n hn)
        have hle : (Nat.lcmUpto n : ℝ) ≤ (272 / 100 : ℝ) ^ n := by
          apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos n) (by positivity)).mp
          rw [Real.log_pow]; linarith
        exact hle.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.lcmUpto_pos N))
    · have hmono : Nat.lcmUpto n ≤ Nat.lcmUpto N :=
        Nat.le_of_dvd (Nat.lcmUpto_pos N) (Nat.lcmUpto_dvd_lcmUpto (by omega))
      exact (by exact_mod_cast hmono : (Nat.lcmUpto n : ℝ) ≤ Nat.lcmUpto N).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  obtain ⟨C₀, hC0_1, hlcm⟩ := hex
  let Q : ℝ := 24 * 10 ^ 12
  let ρ : ℝ := 31
  let μ := Real.log Q / Real.log ρ
  have hμ : μ ≤ 9 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < ρ))).mpr
    have hpow : Q ≤ ρ ^ 9 := by norm_num [Q, ρ]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < Q) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  let L : ℝ := 272 / 100
  let C := min (1 / 5) (1 / (2 * (32 * C₀ * L ^ 2) * Q * (max 1 (2 * (2 * C₀ * L ^ 2))) ^ 9))
  refine ⟨C, by dsimp [C, L]; positivity, fun S K hk => ?_⟩
  apply two_log_power_transfer_346 (F := fun k => C / (k : ℝ) ^ 9) _ _ S K hk
  · intro k hk'
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hk')
    exact (div_le_self (by dsimp [C, L]; positivity) h1).trans (min_le_left _ _)
  · intro m n k hm hn hmn
    have hstep := two_log_of_lcm_bound (C := C₀) (L := L) (Q := Q) (ρ := ρ)
      (by linarith) (by norm_num [L]) (by norm_num [Q]) (by norm_num [ρ]) hlcm
      (by norm_num [L, Q]) (by norm_num [L, ρ]) hm hn hmn
    refine le_trans ?_ hstep
    have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hU1 : (1 : ℝ) ≤ max 1 (2 * (2 * C₀ * L ^ 2)) := le_max_left _ _
    have hU : (max 1 (2 * (2 * C₀ * L ^ 2))) ^ μ ≤ (max 1 (2 * (2 * C₀ * L ^ 2))) ^ 9 := by
      rw [← Real.rpow_natCast _ 9]; exact Real.rpow_le_rpow_of_exponent_le hU1 hμ
    have hK : (k : ℝ) ^ μ ≤ (k : ℝ) ^ 9 := by
      rw [← Real.rpow_natCast _ 9]; exact Real.rpow_le_rpow_of_exponent_le hK1 hμ
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
    calc C / (k : ℝ) ^ 9
        ≤ (1 / (2 * (32 * C₀ * L ^ 2) * Q * (max 1 (2 * (2 * C₀ * L ^ 2))) ^ 9)) / (k : ℝ) ^ 9 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (2 * (32 * C₀ * L ^ 2) * Q * (max 1 (2 * (2 * C₀ * L ^ 2))) ^ 9 * (k : ℝ) ^ 9) := by rw [div_div]
      _ ≤ 1 / (2 * (32 * C₀ * L ^ 2) * Q * (max 1 (2 * (2 * C₀ * L ^ 2))) ^ μ * (k : ℝ) ^ μ) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hU (by positivity)) hK (by positivity) (by positivity)

end BalancedLaurentTwoLog

end Collatz.Theory.HigherOrderPadeAndMeasures

/-! ## Transitive dependencies -/

#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.stirling_log_factorial_bounds
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.sylvester2310_upper_dvd
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.sylvester2310_lower_dvd
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.lcmUpto_le_sharp
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.lcmUpto_lower_sharp_of_ge
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.lcmUpto_lower_sharp
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.psi_le_log_sharp
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.theta_le_log_sharp
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.double_carry_forces_choose_carry
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.doubleCarryExp_le_factorization_Q_term
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.dvd_pade_polynomials_of_Q_terms
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54DivisorEff_pos
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54DivisorPNT_pos
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54DivisorPNT_dvd_Q_term
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54DivisorEff_dvd_PNT
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.padeScale_54_le
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54_integrand_Q_le
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54_integrand_E_le
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54_row_bounds
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54_row_separation_of_divisor
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.moving_shift_of_divisor_54
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pade54_divisor_growth_effective
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.moving_shift_effective_pow_eight
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.twoCircuit_effective_sub_delta_eight
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.multiCircuit_effective_sub_delta_eight
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.eventually_pade54_pnt_divisor_growth
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.exists_uniform_pade54_pnt_growth
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.moving_shift_pnt_pow_six
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.twoCircuit_pnt_sub_delta_six
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.multiCircuit_pnt_sub_delta_six
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.effective_two_log_of_opposite_sign_rows
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pos_root_alternating_mul
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pos_root_alternating_mul_pow
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.balPolynomial_alternating
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.balNumerator_rescale
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.balPolynomial_weighted
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.balCoeff_opposite_sign
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.balKernel_abs_le
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.bal_two_row_approximants
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.two_log_power_transfer_346
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.two_log_of_lcm_bound
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.two_log_power_bound_thirtytwo_thirds
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.two_log_power_bound_eleven_of_two_le
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.two_log_power_bound_eleven
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.sharp_linearFormBound_eleven
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.two_log_power_bound_nine_pnt
