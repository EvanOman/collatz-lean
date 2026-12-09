import Collatz.Theory.HigherOrderPadeAndMeasures

/-!
# Sylvester-30030 Chebyshev bounds, a degree-72 Rhin-type kernel, and the first completely
effective single-digit two-logarithm measure

This module (Theory Track T12) sharpens `Collatz.Theory.HigherOrderPadeAndMeasures` (T11).

1. **Sylvester-30030 Chebyshev bounds by coupled iteration (Section 1).**
   A reusable list-based Chebyshev–Sylvester *profile divisibility* engine
   (`sylvester_profile_dvd`, `sylvester_profile_log`) is applied to Sylvester's scheme
   `[1, 6, 10, 14, 105; 2, 3, 5, 7, 11, 13, 385, 1001]` (period `30030`) with an optimal
   34-jump minorant and 27-jump majorant truncated at `1000`.  Six coupled iterations starting
   from T11's `(2.9, 2.54)` give, for every `n`,
   - `ψ(n) ≤ 1.0464535 n + 5196160307 (1 + log (n + 1))` (`e^{1.0464535} < 2.8476`),
   - `ψ(n) ≥ 0.9551126 n - 5196160307 (1 + log (n + 1))` (`e^{0.9551126} > 2.5989`),
   - `lcm(1..n) ≤ e^{2·10^{11}} (57/20)^n` and `(324/125)^n ≤ e^{2·10^{11}} lcm(1..n)`.
   No base-case table and no period-30030 enumeration is used: the global range
   `-1 ≤ F ≤ 4` of the floor combination follows from a period-210 residue split.
2. **Degree-72 Rhin-type kernel (Section 2).**
   `K(x) = (x-8)^14 (x-9)^23 (x-10)^5 (3x-32)^3 (x-11) (x-12)^26 / x^36` on
   `[8, 9] ∪ [9, 12]` (logarithms `log (9/8)`, `log (4/3)`); it is the image under `x = 3y`
   of the integer-root kernel on `[24, 27] ∪ [27, 36]`, whose `3`-adic surplus `3^33` is
   absorbed by the non-monic factor `3x - 32`.  We prove `|K| ≤ 121 / 10^27` on `[8, 12]`
   (2001-cell rational certificate), strict sign alternation, and the bridge
   `two_log_of_lcm_bound_rw` from any bound `lcm(1..n) ≤ C L^n`.
3. **Two-logarithm measures (Section 3).**
   - `two_log_power_bound_effective_sub_nine`:
     `|S log 2 - K log 3| ≥ e^{-3·10^{12}} / K^{8.84}` for all `K ≥ 1` (zero PNT),
   - `two_log_power_bound_nine_effective`: the same with `K^9`
     (first completely effective single-digit exponent; T11's effective record was `11`),
   - `log_two_three_irrationality_measure_ten`: effective `μ(log₂ 3) ≤ 10`,
   - `two_log_power_bound_fortysix_fifths`: `10^{-176} / K^{9.2}` from T11's `2.9^n` alone,
   - `two_log_power_bound_eightyone_tenths_pnt`: Weak-PNT `∃ C, C / K^{8.1}` (T11: `K^9`),
   - `pade54_divisor_growth_sylvester30030`: Padé `(5 : 4)` common-divisor base `4.18`
     (T11: `3.325`).
4. **Kummer–Lucas prime-cancellation criterion (Section 4).**
   `FrobeniusSplit.coeff_dvd`: if `P ≡ R(X) G(X^p) (mod p)` with `deg R < N mod p`, then `p`
   divides every coefficient `P.coeff j` with `j ≡ N (mod p)`; for products of linear powers the
   hypothesis is `Σ (m_i mod p) < N mod p` (`FrobeniusSplit.linear_pow`, `FrobeniusSplit.mul`).
   (`scripts/theory_t12.py` shows the criterion is vacuous for every balanced near-optimal
   kernel, which is why the measures above rely on the sharper LCM base instead.)
-/

namespace Collatz.Theory.RhinWuTwoLogAndHermitePade

open Collatz.Theory.HigherOrderPadeAndMeasures

/-! ## Section 1: Sylvester-30030 Chebyshev bounds by coupled iteration -/

section Sylvester30030

open Finset
open scoped Chebyshev

/-- Number of step positions `s ∈ l` with `s ≤ k`. -/
def sylvStepCount (l : List ℕ) (k : ℕ) : ℕ := (l.map fun s => if s ≤ k then 1 else 0).sum

/-- Sum of the floors `k / d` over `d ∈ l`. -/
def sylvFloorSum (l : List ℕ) (k : ℕ) : ℕ := (l.map fun d => k / d).sum

/-- Product of `lcm(1..n/s)` over the step positions `s ∈ l`. -/
def sylvLcmProd (l : List ℕ) (n : ℕ) : ℕ := (l.map fun s => Nat.lcmUpto (n / s)).prod

/-- Product of `(n/d)!` over `d ∈ l`. -/
def sylvFacProd (l : List ℕ) (n : ℕ) : ℕ := (l.map fun d => (n / d).factorial).prod

private theorem lcmProd_ne_zero (l : List ℕ) (n : ℕ) : sylvLcmProd l n ≠ 0 := by
  induction l with
  | nil => simp [sylvLcmProd]
  | cons s l ih =>
    have : sylvLcmProd (s :: l) n = Nat.lcmUpto (n / s) * sylvLcmProd l n := by simp [sylvLcmProd]
    rw [this]; exact Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) ih

private theorem facProd_ne_zero (l : List ℕ) (n : ℕ) : sylvFacProd l n ≠ 0 := by
  induction l with
  | nil => simp [sylvFacProd]
  | cons s l ih =>
    have : sylvFacProd (s :: l) n = (n / s).factorial * sylvFacProd l n := by simp [sylvFacProd]
    rw [this]; exact Nat.mul_ne_zero (Nat.factorial_ne_zero _) ih

private theorem count_div_ge' (p n d : ℕ) (hp : p.Prime) (hd : 0 < d) (B : ℕ)
    (hB : p.log n < B) :
    (∑ i ∈ Ico 1 B, if d ≤ n / p ^ i then (1 : ℕ) else 0) = p.log (n / d) := by
  rw [sum_boole, Nat.cast_id]
  by_cases hnd : n / d = 0
  · rw [hnd, Nat.log_zero_right]
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [mem_filter, mem_Ico, notMem_empty, iff_false, not_and, not_le]
    intro _
    have hlt : n < d := (Nat.div_eq_zero_iff_lt hd).mp hnd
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

private theorem lcmProd_factorization (l : List ℕ) (hl : ∀ s ∈ l, 0 < s) (n p B : ℕ)
    (hp : p.Prime) (hB : p.log n < B) :
    (sylvLcmProd l n).factorization p = ∑ i ∈ Ico 1 B, sylvStepCount l (n / p ^ i) := by
  induction l with
  | nil => simp [sylvLcmProd, sylvStepCount]
  | cons s l ih =>
    have h1 : sylvLcmProd (s :: l) n = Nat.lcmUpto (n / s) * sylvLcmProd l n := by simp [sylvLcmProd]
    have h2 : ∀ k, sylvStepCount (s :: l) k = (if s ≤ k then 1 else 0) + sylvStepCount l k := by
      intro k; simp [sylvStepCount]
    rw [h1, Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (lcmProd_ne_zero _ _), Finsupp.add_apply,
      ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)), Nat.factorization_lcmUpto _ hp,
      ← count_div_ge' p n s hp (hl s List.mem_cons_self) B hB, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (h2 _).symm

private theorem facProd_factorization (l : List ℕ) (n p B : ℕ)
    (hp : p.Prime) (hB : p.log n < B) :
    (sylvFacProd l n).factorization p = ∑ i ∈ Ico 1 B, sylvFloorSum l (n / p ^ i) := by
  induction l with
  | nil => simp [sylvFacProd, sylvFloorSum]
  | cons d l ih =>
    have h1 : sylvFacProd (d :: l) n = (n / d).factorial * sylvFacProd l n := by simp [sylvFacProd]
    have h2 : ∀ k, sylvFloorSum (d :: l) k = k / d + sylvFloorSum l k := by
      intro k; simp [sylvFloorSum]
    rw [h1, Nat.factorization_mul (Nat.factorial_ne_zero _) (facProd_ne_zero _ _), Finsupp.add_apply,
      ih, Nat.factorization_factorial hp
        ((Nat.log_mono_right (Nat.div_le_self n d)).trans_lt hB), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [h2, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- **Generic Chebyshev–Sylvester profile divisibility (reusable).**  If the step profile `A` plus the
floor sums over `X` is pointwise dominated by the step profile `B` plus the floor sums over `Y`,
then the corresponding product of `lcmUpto`'s and factorials divides. -/
theorem sylvester_profile_dvd (A B X Y : List ℕ) (hA : ∀ s ∈ A, 0 < s) (hB : ∀ s ∈ B, 0 < s)
    (hpt : ∀ k, sylvStepCount A k + sylvFloorSum X k ≤ sylvStepCount B k + sylvFloorSum Y k) (n : ℕ) :
    sylvLcmProd A n * sylvFacProd X n ∣ sylvLcmProd B n * sylvFacProd Y n := by
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.mul_ne_zero (lcmProd_ne_zero _ _) (facProd_ne_zero _ _))
    (Nat.mul_ne_zero (lcmProd_ne_zero _ _) (facProd_ne_zero _ _))).mp
  intro p hp
  have hB' : p.log n < p.log n + 1 := Nat.lt_succ_self _
  rw [Nat.factorization_mul (lcmProd_ne_zero _ _) (facProd_ne_zero _ _),
    Nat.factorization_mul (lcmProd_ne_zero _ _) (facProd_ne_zero _ _), Finsupp.add_apply,
    Finsupp.add_apply, lcmProd_factorization A hA n p _ hp hB',
    lcmProd_factorization B hB n p _ hp hB', facProd_factorization X n p _ hp hB',
    facProd_factorization Y n p _ hp hB', ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ => hpt _

private theorem log_lcmProd (l : List ℕ) (n : ℕ) :
    Real.log (sylvLcmProd l n : ℝ) = (l.map fun s => ψ ((n / s : ℕ) : ℝ)).sum := by
  induction l with
  | nil => simp [sylvLcmProd]
  | cons s l ih =>
    have h1 : sylvLcmProd (s :: l) n = Nat.lcmUpto (n / s) * sylvLcmProd l n := by simp [sylvLcmProd]
    rw [h1, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.lcmUpto_ne_zero _)
      (by exact_mod_cast lcmProd_ne_zero _ _), ih, List.map_cons, List.sum_cons,
      Chebyshev.psi_eq_log_lcmUpto]

private theorem log_facProd (l : List ℕ) (n : ℕ) :
    Real.log (sylvFacProd l n : ℝ) = (l.map fun d => Real.log ((n / d).factorial : ℝ)).sum := by
  induction l with
  | nil => simp [sylvFacProd]
  | cons s l ih =>
    have h1 : sylvFacProd (s :: l) n = (n / s).factorial * sylvFacProd l n := by simp [sylvFacProd]
    rw [h1, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero _)
      (by exact_mod_cast facProd_ne_zero _ _), ih, List.map_cons, List.sum_cons]

/-- Logarithmic form of `sylvester_profile_dvd`: a pointwise step-profile inequality becomes a
linear inequality between values of `ψ` and logarithms of factorials. -/
theorem sylvester_profile_log (A B X Y : List ℕ) (hA : ∀ s ∈ A, 0 < s) (hB : ∀ s ∈ B, 0 < s)
    (hpt : ∀ k, sylvStepCount A k + sylvFloorSum X k ≤ sylvStepCount B k + sylvFloorSum Y k) (n : ℕ) :
    (A.map fun s => ψ ((n / s : ℕ) : ℝ)).sum +
        (X.map fun d => Real.log ((n / d).factorial : ℝ)).sum ≤
      (B.map fun s => ψ ((n / s : ℕ) : ℝ)).sum +
        (Y.map fun d => Real.log ((n / d).factorial : ℝ)).sum := by
  have hdvd := sylvester_profile_dvd A B X Y hA hB hpt n
  have hle : (sylvLcmProd A n * sylvFacProd X n : ℕ) ≤ sylvLcmProd B n * sylvFacProd Y n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mul_ne_zero (lcmProd_ne_zero _ _) (facProd_ne_zero _ _))) hdvd
  have hpos : (0 : ℝ) < (sylvLcmProd A n * sylvFacProd X n : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mul_ne_zero (lcmProd_ne_zero _ _) (facProd_ne_zero _ _))
  have hlog := Real.log_le_log hpos (by exact_mod_cast hle :
    ((sylvLcmProd A n * sylvFacProd X n : ℕ) : ℝ) ≤ (sylvLcmProd B n * sylvFacProd Y n : ℕ))
  rw [Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast lcmProd_ne_zero _ _) (by exact_mod_cast facProd_ne_zero _ _),
    Real.log_mul (by exact_mod_cast lcmProd_ne_zero _ _) (by exact_mod_cast facProd_ne_zero _ _),
    log_lcmProd, log_lcmProd, log_facProd, log_facProd] at hlog
  exact hlog

/-! ### The Sylvester-30030 scheme `[1, 6, 10, 14, 105; 2, 3, 5, 7, 11, 13, 385, 1001]` -/

private def sPos : List ℕ := [1, 6, 10, 14, 105]
private def sNeg : List ℕ := [2, 3, 5, 7, 11, 13, 385, 1001]

/-- Up-steps of the 34-jump minorant profile (truncated at `1000`). -/
private def upsGt : List ℕ :=
  [17, 19, 23, 29, 41, 47, 59, 67, 79, 107, 210, 289, 419, 521, 629, 839]
private def upsG : List ℕ := 1 :: upsGt
private def downsG : List ℕ :=
  [15, 21, 22, 26, 35, 45, 52, 65, 66, 78, 135, 275, 385, 418, 585, 795, 936, 1000]
/-- Up-steps of the 27-jump majorant profile (truncated at `1000`). -/
private def upsHt : List ℕ :=
  [17, 19, 29, 31, 43, 61, 73, 103, 229, 271, 323, 439, 493, 571, 1000]
private def upsH : List ℕ := 1 :: upsHt
private def downsH : List ℕ := [15, 21, 26, 33, 44, 63, 75, 242, 285, 385, 440, 494]

private theorem stepCount_of_le (l : List ℕ) (k : ℕ) (h : ∀ s ∈ l, s ≤ k) :
    sylvStepCount l k = l.length := by
  induction l with
  | nil => simp [sylvStepCount]
  | cons s l ih =>
    have h2 : sylvStepCount (s :: l) k = (if s ≤ k then 1 else 0) + sylvStepCount l k := by
      simp [sylvStepCount]
    have h3 : (if s ≤ k then 1 else 0) = 1 := by simp [h s List.mem_cons_self]
    rw [h2, ih (fun t ht => h t (List.mem_cons_of_mem _ ht)), h3, List.length_cons, Nat.add_comm]

private theorem split210 (k : ℕ) : ∃ q r, r < 210 ∧ k = r + 210 * q :=
  ⟨k / 210, k % 210, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div k 210).symm⟩

private theorem div_split (r q d c : ℕ) (hd : 0 < d) (h : d * c = 210) :
    (r + 210 * q) / d = r / d + c * q := by
  rw [← h, Nat.mul_assoc, Nat.add_mul_div_left _ _ hd]

/-- Global lower bound `-1 ≤ F` for the Sylvester-30030 floor combination, via the
period-210 residue split and fractional-part bounds for `11, 13, 385, 1001`. -/
private theorem sylv_tail_lower (k : ℕ) :
    k / 2 + k / 3 + k / 5 + k / 7 + k / 11 + k / 13 + k / 385 + k / 1001 ≤
      k + k / 6 + k / 10 + k / 14 + k / 105 + 1 := by
  obtain ⟨q, r, hr, rfl⟩ := split210 k
  have hcert : ∀ r < 210, 36 * r + 210 * (r / 2 + r / 3 + r / 5 + r / 7) ≤
      210 * (r + r / 6 + r / 10 + r / 14 + r / 105) + 348 := by decide +kernel
  have hc := hcert r hr
  rw [div_split r q 2 105 (by norm_num) rfl, div_split r q 3 70 (by norm_num) rfl,
    div_split r q 5 42 (by norm_num) rfl, div_split r q 7 30 (by norm_num) rfl,
    div_split r q 6 35 (by norm_num) rfl, div_split r q 10 21 (by norm_num) rfl,
    div_split r q 14 15 (by norm_num) rfl, div_split r q 105 2 (by norm_num) rfl]
  have h11 := Nat.div_mul_le_self (r + 210 * q) 11
  have h13 := Nat.div_mul_le_self (r + 210 * q) 13
  have h385 := Nat.div_mul_le_self (r + 210 * q) 385
  have h1001 := Nat.div_mul_le_self (r + 210 * q) 1001
  generalize (r + 210 * q) / 11 = t11 at *
  generalize (r + 210 * q) / 13 = t13 at *
  generalize (r + 210 * q) / 385 = t385 at *
  generalize (r + 210 * q) / 1001 = t1001 at *
  generalize r / 2 = r2 at *
  generalize r / 3 = r3 at *
  generalize r / 5 = r5 at *
  generalize r / 7 = r7 at *
  generalize r / 6 = r6 at *
  generalize r / 10 = r10 at *
  generalize r / 14 = r14 at *
  generalize r / 105 = r105 at *
  linarith

/-- Global upper bound `F ≤ 4` for the Sylvester-30030 floor combination. -/
private theorem sylv_tail_upper (k : ℕ) :
    k + k / 6 + k / 10 + k / 14 + k / 105 ≤
      k / 2 + k / 3 + k / 5 + k / 7 + k / 11 + k / 13 + k / 385 + k / 1001 + 4 := by
  obtain ⟨q, r, hr, rfl⟩ := split210 k
  have hcert : ∀ r < 210, 210 * (r + r / 6 + r / 10 + r / 14 + r / 105) ≤
      36 * r + 210 * (r / 2 + r / 3 + r / 5 + r / 7) + 174 := by decide +kernel
  have hc := hcert r hr
  rw [div_split r q 2 105 (by norm_num) rfl, div_split r q 3 70 (by norm_num) rfl,
    div_split r q 5 42 (by norm_num) rfl, div_split r q 7 30 (by norm_num) rfl,
    div_split r q 6 35 (by norm_num) rfl, div_split r q 10 21 (by norm_num) rfl,
    div_split r q 14 15 (by norm_num) rfl, div_split r q 105 2 (by norm_num) rfl]
  have h11 := Nat.lt_div_mul_add (a := r + 210 * q) (b := 11) (by norm_num)
  have h13 := Nat.lt_div_mul_add (a := r + 210 * q) (b := 13) (by norm_num)
  have h385 := Nat.lt_div_mul_add (a := r + 210 * q) (b := 385) (by norm_num)
  have h1001 := Nat.lt_div_mul_add (a := r + 210 * q) (b := 1001) (by norm_num)
  generalize (r + 210 * q) / 11 = t11 at *
  generalize (r + 210 * q) / 13 = t13 at *
  generalize (r + 210 * q) / 385 = t385 at *
  generalize (r + 210 * q) / 1001 = t1001 at *
  generalize r / 2 = r2 at *
  generalize r / 3 = r3 at *
  generalize r / 5 = r5 at *
  generalize r / 7 = r7 at *
  generalize r / 6 = r6 at *
  generalize r / 10 = r10 at *
  generalize r / 14 = r14 at *
  generalize r / 105 = r105 at *
  linarith

private theorem floorSum_sNeg (k : ℕ) :
    sylvFloorSum sNeg k = k / 2 + k / 3 + k / 5 + k / 7 + k / 11 + k / 13 + k / 385 + k / 1001 := by
  simp [sylvFloorSum, sNeg, Nat.add_assoc]

private theorem floorSum_sPos (k : ℕ) :
    sylvFloorSum sPos k = k + k / 6 + k / 10 + k / 14 + k / 105 := by
  simp [sylvFloorSum, sPos, Nat.add_assoc]

/-- The minorant profile `G ≤ F` (pointwise, all `k`). -/
private theorem sylv_minorant (k : ℕ) :
    sylvStepCount upsG k + sylvFloorSum sNeg k ≤ sylvStepCount downsG k + sylvFloorSum sPos k := by
  by_cases hk : k < 1000
  · have hcert : (List.range 1000).all (fun j =>
        decide (sylvStepCount upsG j + sylvFloorSum sNeg j ≤ sylvStepCount downsG j + sylvFloorSum sPos j)) =
        true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hcert k (List.mem_range.mpr hk))
  · have h1 : sylvStepCount upsG k = 17 :=
      stepCount_of_le _ _ (fun s hs => (show s ≤ 1000 by revert s; decide).trans (by omega))
    have h2 : sylvStepCount downsG k = 18 :=
      stepCount_of_le _ _ (fun s hs => (show s ≤ 1000 by revert s; decide).trans (by omega))
    rw [h1, h2, floorSum_sNeg, floorSum_sPos]
    have := sylv_tail_lower k
    omega

/-- The majorant profile `F ≤ H` (pointwise, all `k`). -/
private theorem sylv_majorant (k : ℕ) :
    sylvStepCount downsH k + sylvFloorSum sPos k ≤ sylvStepCount upsH k + sylvFloorSum sNeg k := by
  by_cases hk : k < 1000
  · have hcert : (List.range 1000).all (fun j =>
        decide (sylvStepCount downsH j + sylvFloorSum sPos j ≤ sylvStepCount upsH j + sylvFloorSum sNeg j)) =
        true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hcert k (List.mem_range.mpr hk))
  · have h1 : sylvStepCount upsH k = 16 :=
      stepCount_of_le _ _ (fun s hs => (show s ≤ 1000 by revert s; decide).trans (by omega))
    have h2 : sylvStepCount downsH k = 12 :=
      stepCount_of_le _ _ (fun s hs => (show s ≤ 1000 by revert s; decide).trans (by omega))
    rw [h1, h2, floorSum_sNeg, floorSum_sPos]
    have := sylv_tail_upper k
    omega

/-! ### Stirling estimate of the factorial combination -/

/-- The logarithmic error envelope `ℓ(n) = 1 + log (n + 1)`. -/
noncomputable def logEnv (n : ℕ) : ℝ := 1 + Real.log ((n : ℝ) + 1)

theorem logEnv_one_le (n : ℕ) : 1 ≤ logEnv n := by
  unfold logEnv
  have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

theorem logEnv_mono {m n : ℕ} (h : m ≤ n) : logEnv m ≤ logEnv n := by
  unfold logEnv
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have : Real.log ((m : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hm (by exact_mod_cast Nat.succ_le_succ h)
  linarith

/-- Uniform Stirling estimate for `log ⌊n / d⌋!` against `(n / d) (log n - log d - 1)`. -/
private theorem log_factorial_div_bounds {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (n : ℝ) / d * (Real.log n - Real.log d - 1) - logEnv n ≤ Real.log ((n / d).factorial : ℝ) ∧
    Real.log ((n / d).factorial : ℝ) ≤ (n : ℝ) / d * (Real.log n - Real.log d - 1) + logEnv n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set x : ℝ := (n : ℝ) / d with hx
  have hx0 : 0 < x := div_pos hn0 hd0
  have hlx : Real.log x = Real.log n - Real.log d := Real.log_div hn0.ne' hd0.ne'
  rw [← hlx]
  have hxn : x ≤ n := div_le_self hn0.le hd1
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlogn1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hn0 (by linarith)
  have henv : 1 + Real.log (n : ℝ) ≤ logEnv n := by unfold logEnv; linarith
  have hmle : ((n / d : ℕ) : ℝ) ≤ x := Nat.cast_div_le
  have hmlt : x < ((n / d : ℕ) : ℝ) + 1 := by
    rw [hx, div_lt_iff₀ hd0]
    have := Nat.lt_div_mul_add (a := n) (b := d) hd
    have h2 : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
    linarith
  rcases Nat.eq_zero_or_pos (n / d) with hm | hm
  · rw [hm] at hmlt ⊢
    simp only [Nat.cast_zero, zero_add] at hmlt
    simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one]
    have hlx0 : Real.log x ≤ 0 := Real.log_nonpos hx0.le hmlt.le
    have hlow : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx0
    have hxl : x - 1 ≤ x * Real.log x := by
      have := mul_le_mul_of_nonneg_left hlow hx0.le
      rwa [mul_sub, mul_one, mul_inv_cancel₀ hx0.ne'] at this
    have hup : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0.le hlx0
    constructor <;> nlinarith
  · set m : ℕ := n / d with hmdef
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    obtain ⟨hlo, hhi⟩ := stirling_log_factorial_bounds hm
    have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have hlmx : Real.log (m : ℝ) ≤ Real.log x := Real.log_le_log hm0 hmle
    have hlxn : Real.log x ≤ Real.log (n : ℝ) := Real.log_le_log hx0 hxn
    -- `log (x / m) ≥ 1 - m / x` and `log (x / m) ≤ x / m - 1`
    have hq0 : 0 < x / m := div_pos hx0 hm0
    have hlq : Real.log (x / m) = Real.log x - Real.log m := Real.log_div hx0.ne' hm0.ne'
    have h1 : 1 - (x / m)⁻¹ ≤ Real.log x - Real.log m := by
      rw [← hlq]; exact Real.one_sub_inv_le_log_of_pos hq0
    have h2 : Real.log x - Real.log m ≤ x / m - 1 := by
      rw [← hlq]; exact Real.log_le_sub_one_of_pos hq0
    have h1' : x - m ≤ x * (Real.log x - Real.log m) := by
      have := mul_le_mul_of_nonneg_left h1 hx0.le
      rw [mul_sub, mul_one, inv_div, mul_div_assoc', mul_comm x (m : ℝ), mul_div_assoc,
        div_self hx0.ne', mul_one] at this
      exact this
    have h2' : m * (Real.log x - Real.log m) ≤ x - m := by
      have := mul_le_mul_of_nonneg_left h2 hm0.le
      have e : (m : ℝ) * (x / m - 1) = x - m := by field_simp
      linarith
    have hxm : 0 ≤ x - m := by linarith
    have hxm1 : x - m ≤ 1 := by linarith
    have hp1 : (x - m) * Real.log (m : ℝ) ≥ 0 := mul_nonneg hxm hlm0
    have hp2 : (x - m) * Real.log x ≤ Real.log x := by
      have := mul_le_mul_of_nonneg_right hxm1 (hlm0.trans hlmx)
      linarith
    constructor <;> nlinarith

/-- The Sylvester-30030 Stirling constant
`C = Σ_{neg} log d / d - Σ_{pos} log d / d ≈ 0.98859892`, expanded over primes. -/
noncomputable def sylvConstant : ℝ :=
  17 / 105 * Real.log 2 + 11 / 70 * Real.log 3 + 43 / 462 * Real.log 5 +
    281 / 4290 * Real.log 7 + 43 / 455 * Real.log 11 + 6 / 77 * Real.log 13

private theorem log_composites :
    Real.log (6 : ℝ) = Real.log 2 + Real.log 3 ∧ Real.log (10 : ℝ) = Real.log 2 + Real.log 5 ∧
    Real.log (14 : ℝ) = Real.log 2 + Real.log 7 ∧
    Real.log (105 : ℝ) = Real.log 3 + Real.log 5 + Real.log 7 ∧
    Real.log (385 : ℝ) = Real.log 5 + Real.log 7 + Real.log 11 ∧
    Real.log (1001 : ℝ) = Real.log 7 + Real.log 11 + Real.log 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (385 : ℝ) = 5 * 7 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (1001 : ℝ) = 7 * 11 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]

/-- Stirling estimate of the Sylvester-30030 factorial combination:
`|T(n) - C n| ≤ 13 ℓ(n)`. -/
private theorem sylv_stirling (n : ℕ) :
    sylvConstant * n - 13 * logEnv n ≤
        (sPos.map fun d => Real.log ((n / d).factorial : ℝ)).sum -
          (sNeg.map fun d => Real.log ((n / d).factorial : ℝ)).sum ∧
    (sPos.map fun d => Real.log ((n / d).factorial : ℝ)).sum -
          (sNeg.map fun d => Real.log ((n / d).factorial : ℝ)).sum ≤
        sylvConstant * n + 13 * logEnv n := by
  simp only [sPos, sNeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := logEnv_one_le 0
    simp only [Nat.zero_div, Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero,
      mul_zero]
    constructor <;> linarith
  · obtain ⟨e6, e10, e14, e105, e385, e1001⟩ := log_composites
    have b1 := log_factorial_div_bounds hn (show 1 ≤ 1 by norm_num)
    have b6 := log_factorial_div_bounds hn (show 1 ≤ 6 by norm_num)
    have b10 := log_factorial_div_bounds hn (show 1 ≤ 10 by norm_num)
    have b14 := log_factorial_div_bounds hn (show 1 ≤ 14 by norm_num)
    have b105 := log_factorial_div_bounds hn (show 1 ≤ 105 by norm_num)
    have b2 := log_factorial_div_bounds hn (show 1 ≤ 2 by norm_num)
    have b3 := log_factorial_div_bounds hn (show 1 ≤ 3 by norm_num)
    have b5 := log_factorial_div_bounds hn (show 1 ≤ 5 by norm_num)
    have b7 := log_factorial_div_bounds hn (show 1 ≤ 7 by norm_num)
    have b11 := log_factorial_div_bounds hn (show 1 ≤ 11 by norm_num)
    have b13 := log_factorial_div_bounds hn (show 1 ≤ 13 by norm_num)
    have b385 := log_factorial_div_bounds hn (show 1 ≤ 385 by norm_num)
    have b1001 := log_factorial_div_bounds hn (show 1 ≤ 1001 by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one, Real.log_one, e6, e10, e14, e105, e385, e1001]
      at b1 b6 b10 b14 b105 b2 b3 b5 b7 b11 b13 b385 b1001
    unfold sylvConstant
    constructor <;> linarith [b1.1, b1.2, b6.1, b6.2, b10.1, b10.2, b14.1, b14.2, b105.1, b105.2,
      b2.1, b2.2, b3.1, b3.2, b5.1, b5.2, b7.1, b7.2, b11.1, b11.2, b13.1, b13.2,
      b385.1, b385.2, b1001.1, b1001.2]

/-! ### Rational logarithm enclosures -/

open Collatz.Theory.EffectiveIrrationality in
private theorem log_aux_enclosures :
    (1945910147 / 1000000000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1945910151 / 1000000000 ∧
    (2397895270 / 1000000000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 2397895275 / 1000000000 ∧
    (2564949354 / 1000000000 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 2564949360 / 1000000000 ∧
    Real.log (29 / 10 : ℝ) ≤ 1064714 / 1000000 ∧ (932162 / 1000000 : ℝ) ≤ Real.log (127 / 50) ∧
    (1047318993 / 1000000000 : ℝ) ≤ Real.log (57 / 20) ∧
    Real.log (324 / 125 : ℝ) ≤ 952429780 / 1000000000 := by
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  have h8 := log_enclose_rational (u := 1 / 8) (n := 10)
    (lo := 133531392 / 1000000000) (hi := 133531393 / 1000000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h12 := log_enclose_rational (u := 1 / 12) (n := 8)
    (lo := 87011376 / 1000000000) (hi := 87011378 / 1000000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h27 := log_enclose_rational (u := 1 / 27) (n := 6)
    (lo := 37740327 / 1000000000) (hi := 37740329 / 1000000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h30 := log_enclose_rational (u := 1 / 30) (n := 6)
    (lo := 33901551 / 1000000000) (hi := 33901552 / 1000000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h128 := log_enclose_rational (u := 1 / 128) (n := 4)
    (lo := 7843177 / 1000000000) (hi := 7843178 / 1000000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have h20 := log_enclose_rational (u := 1 / 20) (n := 7)
    (lo := 51293294 / 1000000000) (hi := 51293295 / 1000000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have e7 : Real.log (1 - ((1 / 8 : ℚ) : ℝ)) = Real.log 7 - 3 * Real.log 2 := by
    rw [show (1 - ((1 / 8 : ℚ) : ℝ)) = 7 / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have e11 : Real.log (1 - ((1 / 12 : ℚ) : ℝ)) = Real.log 11 - 2 * Real.log 2 - Real.log 3 := by
    rw [show (1 - ((1 / 12 : ℚ) : ℝ)) = 11 / (2 ^ 2 * 3) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num; ring
  have e13 : Real.log (1 - ((1 / 27 : ℚ) : ℝ)) = Real.log 2 + Real.log 13 - 3 * Real.log 3 := by
    rw [show (1 - ((1 / 27 : ℚ) : ℝ)) = 2 * 13 / 3 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have e29 : Real.log (1 - ((1 / 30 : ℚ) : ℝ)) = Real.log (29 / 10) - Real.log 3 := by
    rw [show (1 - ((1 / 30 : ℚ) : ℝ)) = 29 / 10 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have e127 : Real.log (1 - ((1 / 128 : ℚ) : ℝ)) =
      Real.log (127 / 50) + 2 * Real.log 5 - 6 * Real.log 2 := by
    rw [show (1 - ((1 / 128 : ℚ) : ℝ)) = 127 / 50 * 5 ^ 2 / 2 ^ 6 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  have e57 : Real.log (1 - ((1 / 20 : ℚ) : ℝ)) = Real.log (57 / 20) - Real.log 3 := by
    rw [show (1 - ((1 / 20 : ℚ) : ℝ)) = 57 / 20 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have e324 : Real.log (324 / 125 : ℝ) = 2 * Real.log 2 + 4 * Real.log 3 - 3 * Real.log 5 := by
    rw [show (324 / 125 : ℝ) = 2 ^ 2 * 3 ^ 4 / 5 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]; norm_num
  rw [e7] at h8; rw [e11] at h12; rw [e13] at h27; rw [e29] at h30; rw [e127] at h128
  rw [e57] at h20
  push_cast at h8 h12 h27 h30 h128 h20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h8.1, h8.2, h12.1, h12.2, h27.1,
    h27.2, h30.1, h30.2, h128.1, h128.2, h20.1, h20.2]

/-- Nine-digit enclosure of the Sylvester-30030 Stirling constant. -/
theorem sylvConstant_bounds :
    (98859889 / 100000000 : ℝ) ≤ sylvConstant ∧ sylvConstant ≤ 49429947 / 50000000 := by
  obtain ⟨h7l, h7u, h11l, h11u, h13l, h13u, -⟩ := log_aux_enclosures
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  unfold sylvConstant
  constructor <;> linarith

/-! ### Coupled Sylvester iteration -/

private theorem sum_psi_upper {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hup : ∀ m : ℕ, ψ (m : ℝ) ≤ a * m + B * logEnv m) (l : List ℕ) (n : ℕ) :
    (l.map fun s => ψ ((n / s : ℕ) : ℝ)).sum ≤
      a * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum + B * l.length * logEnv n := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hup (n / s)
    have h2 : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / s := Nat.cast_div_le
    have h4 : a * ((n / s : ℕ) : ℝ) ≤ a * ((n : ℝ) / s) := mul_le_mul_of_nonneg_left h2 ha
    have h5 : B * logEnv (n / s) ≤ B * logEnv n :=
      mul_le_mul_of_nonneg_left (logEnv_mono (Nat.div_le_self n s)) hB
    have e : a * n * (1 / (s : ℝ) + (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum) +
        B * ((l.length : ℝ) + 1) * logEnv n =
        (a * ((n : ℝ) / s) + B * logEnv n) +
          (a * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum + B * l.length * logEnv n) := by ring
    rw [e]; linarith

private theorem sum_psi_lower {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hlo : ∀ m : ℕ, b * m - B * logEnv m ≤ ψ (m : ℝ)) (l : List ℕ) (hl : ∀ s ∈ l, 0 < s)
    (n : ℕ) :
    b * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum - (B + b) * l.length * logEnv n ≤
      (l.map fun s => ψ ((n / s : ℕ) : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ih' := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have hs : 0 < s := hl s List.mem_cons_self
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have h1 := hlo (n / s)
    have h2 : (n : ℝ) / s < ((n / s : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hs0]
      have := Nat.lt_div_mul_add (a := n) (b := s) hs
      have h2 : (n : ℝ) < ((n / s : ℕ) : ℝ) * s + s := by exact_mod_cast this
      linarith
    have h4 : b * ((n : ℝ) / s) ≤ b * (((n / s : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h2.le hb
    have h5 : B * logEnv (n / s) ≤ B * logEnv n :=
      mul_le_mul_of_nonneg_left (logEnv_mono (Nat.div_le_self n s)) hB
    have h6 : b * 1 ≤ b * logEnv n := mul_le_mul_of_nonneg_left (logEnv_one_le n) hb
    have e : b * n * (1 / (s : ℝ) + (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum) -
        (B + b) * ((l.length : ℝ) + 1) * logEnv n =
        (b * ((n : ℝ) / s) - (B + b) * logEnv n) +
          (b * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum - (B + b) * l.length * logEnv n) := by ring
    rw [e]; linarith

private theorem sigma_bounds :
    (downsG.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤ 16632601 / 50000000 ∧
    (118856 / 390625 : ℝ) ≤ (upsGt.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ∧
    (6237983 / 25000000 : ℝ) ≤ (downsH.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ∧
    (upsHt.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤ 259463 / 1000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [downsG, upsGt, downsH, upsHt]

/-- One coupled Sylvester-30030 iteration: bounds `(a, b, B)` for `ψ` improve to
`(C + a σ↓ - b σ↑, C + b σ↓' - a σ↑', 34 B + 45)`. -/
private theorem sylv_step {a b B a' b' B' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb2 : b ≤ 2)
    (hB : 0 ≤ B)
    (hup : ∀ m : ℕ, ψ (m : ℝ) ≤ a * m + B * logEnv m)
    (hlo : ∀ m : ℕ, b * m - B * logEnv m ≤ ψ (m : ℝ))
    (ha' : 49429947 / 50000000 + a * (16632601 / 50000000) - b * (118856 / 390625) ≤ a')
    (hb' : b' ≤ 98859889 / 100000000 + b * (6237983 / 25000000) - a * (259463 / 1000000))
    (hB' : 34 * B + 45 ≤ B') :
    (∀ n : ℕ, ψ (n : ℝ) ≤ a' * n + B' * logEnv n) ∧
    (∀ n : ℕ, b' * n - B' * logEnv n ≤ ψ (n : ℝ)) := by
  obtain ⟨hC1, hC2⟩ := sylvConstant_bounds
  obtain ⟨s1, s2, s3, s4⟩ := sigma_bounds
  have hposG : ∀ s ∈ upsG, 0 < s := by decide
  have hposdG : ∀ s ∈ downsG, 0 < s := by decide
  have hposH : ∀ s ∈ upsH, 0 < s := by decide
  have hposdH : ∀ s ∈ downsH, 0 < s := by decide
  have hposGt : ∀ s ∈ upsGt, 0 < s := by decide
  have hposHt : ∀ s ∈ upsHt, 0 < s := by decide
  have l1 : (downsG.length : ℝ) = 18 := by norm_num [downsG]
  have l2 : (upsGt.length : ℝ) = 16 := by norm_num [upsGt]
  have l3 : (downsH.length : ℝ) = 12 := by norm_num [downsH]
  have l4 : (upsHt.length : ℝ) = 15 := by norm_num [upsHt]
  constructor
  · intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hl := logEnv_one_le n
    have hP := sylvester_profile_log upsG downsG sNeg sPos hposG hposdG sylv_minorant n
    simp only [upsG, List.map_cons, List.sum_cons, Nat.div_one] at hP
    have hS := (sylv_stirling n).2
    have hD := sum_psi_upper ha hB hup downsG n
    have hU := sum_psi_lower hb hB hlo upsGt hposGt n
    rw [l1] at hD; rw [l2] at hU
    have p1 : a * n * (downsG.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤ a * n * (16632601 / 50000000) :=
      mul_le_mul_of_nonneg_left s1 (mul_nonneg ha hn)
    have p2 : b * n * (118856 / 390625) ≤ b * n * (upsGt.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum :=
      mul_le_mul_of_nonneg_left s2 (mul_nonneg hb hn)
    have p3 : sylvConstant * n ≤ 49429947 / 50000000 * n := mul_le_mul_of_nonneg_right hC2 hn
    have p4 := mul_le_mul_of_nonneg_right ha' hn
    have p5 := mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ logEnv n)
    have p6 : b * logEnv n ≤ 2 * logEnv n := mul_le_mul_of_nonneg_right hb2 (by linarith)
    nlinarith
  · intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hl := logEnv_one_le n
    have hP := sylvester_profile_log downsH upsH sPos sNeg hposdH hposH sylv_majorant n
    simp only [upsH, List.map_cons, List.sum_cons, Nat.div_one] at hP
    have hS := (sylv_stirling n).1
    have hD := sum_psi_lower hb hB hlo downsH hposdH n
    have hU := sum_psi_upper ha hB hup upsHt n
    rw [l3] at hD; rw [l4] at hU
    have p1 : b * n * (6237983 / 25000000) ≤ b * n * (downsH.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum :=
      mul_le_mul_of_nonneg_left s3 (mul_nonneg hb hn)
    have p2 : a * n * (upsHt.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤ a * n * (259463 / 1000000) :=
      mul_le_mul_of_nonneg_left s4 (mul_nonneg ha hn)
    have p3 : 98859889 / 100000000 * n ≤ sylvConstant * n := mul_le_mul_of_nonneg_right hC1 hn
    have p4 := mul_le_mul_of_nonneg_right hb' hn
    have p5 := mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ logEnv n)
    have p6 : b * logEnv n ≤ 2 * logEnv n := mul_le_mul_of_nonneg_right hb2 (by linarith)
    nlinarith

private theorem sylv_iter0 :
    (∀ n : ℕ, ψ (n : ℝ) ≤ (1064714 / 1000000 : ℝ) * n + 2 * logEnv n) ∧
    (∀ n : ℕ, (932162 / 1000000 : ℝ) * n - 2 * logEnv n ≤ ψ (n : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, h29, h127, -⟩ := log_aux_enclosures
  have h5u := Real.log_five_lt_d9
  constructor
  · intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hl := logEnv_one_le n
    have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) (lcmUpto_le_sharp n)
    rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h
    have := mul_le_mul_of_nonneg_left h29 hn
    linarith
  · intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hl := logEnv_one_le n
    have h := Real.log_le_log (by positivity) (lcmUpto_lower_sharp n)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by exact_mod_cast Nat.lcmUpto_ne_zero n),
      ← Chebyshev.psi_eq_log_lcmUpto] at h
    have := mul_le_mul_of_nonneg_left h127 hn
    linarith

private theorem sylv_iter6 :
    (∀ n : ℕ, ψ (n : ℝ) ≤ (2092907 / 2000000 : ℝ) * n + 5196160307 * logEnv n) ∧
    (∀ n : ℕ, (4775563 / 5000000 : ℝ) * n - 5196160307 * logEnv n ≤ ψ (n : ℝ)) := by
  obtain ⟨u0, l0⟩ := sylv_iter0
  obtain ⟨u1, l1⟩ := sylv_step (a' := 10591481 / 10000000) (b' := 4724687 / 5000000) (B' := 113)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u0 l0
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u2, l2⟩ := sylv_step (a' := 5267047 / 5000000) (b' := 2373923 / 2500000) (B' := 3887)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u1 l1
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u3, l3⟩ := sylv_step (a' := 1050091 / 1000000) (b' := 9522139 / 10000000)
    (B' := 132203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u2 l2
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u4, l4⟩ := sylv_step (a' := 419273 / 400000) (b' := 2384337 / 2500000)
    (B' := 4494947) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u3 l3
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u5, l5⟩ := sylv_step (a' := 163607 / 156250) (b' := 1909219 / 2000000)
    (B' := 152828243) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u4 l4
    (by norm_num) (by norm_num) (by norm_num)
  exact sylv_step (by norm_num) (by norm_num) (by norm_num) (by norm_num) u5 l5
    (by norm_num) (by norm_num) (by norm_num)

/-- **Sylvester-30030 upper Chebyshev bound** (six coupled iterations, 34-jump minorant):
`ψ(n) ≤ 1.0464535 n + 5196160307 (1 + log (n + 1))`, i.e. asymptotic base `e^{1.0464535} < 2.8476`
(T11: `2.9`). -/
theorem psi_le_sylvester30030 (n : ℕ) :
    ψ (n : ℝ) ≤ (2092907 / 2000000 : ℝ) * n + 5196160307 * logEnv n := sylv_iter6.1 n

/-- **Sylvester-30030 lower Chebyshev bound** (27-jump majorant):
`ψ(n) ≥ 0.9551126 n - 5196160307 (1 + log (n + 1))`, i.e. asymptotic base `e^{0.9551126} > 2.5989`
(T11: `2.54`). -/
theorem psi_ge_sylvester30030 (n : ℕ) :
    (4775563 / 5000000 : ℝ) * n - 5196160307 * logEnv n ≤ ψ (n : ℝ) := sylv_iter6.2 n

private theorem logEnv_le_linear (n : ℕ) :
    logEnv n ≤ 31 + ((n : ℝ) + 1) / 2 ^ 44 - 1 / 2 := by
  unfold logEnv
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 2 ^ 44 := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  have h2u := Real.log_two_lt_d9
  push_cast at h
  linarith

/-- **Sylvester-30030 exponential LCM upper bound:** `lcm(1..n) ≤ e^{2·10^{11}} (57/20)^n`
(growth base `2.85`, sharpening T11's `2.9`). -/
theorem lcmUpto_le_sylvester30030 (n : ℕ) :
    (Nat.lcmUpto n : ℝ) ≤ Real.exp (2 * 10 ^ 11) * (57 / 20 : ℝ) ^ n := by
  have h := psi_le_sylvester30030 n
  have hl := logEnv_le_linear n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h57 := log_aux_enclosures.2.2.2.2.2.2.2.2.1
  have hmul := mul_le_mul_of_nonneg_right h57 hn
  have hpsi : ψ (n : ℝ) ≤ 2 * 10 ^ 11 + n * Real.log (57 / 20) := by nlinarith
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
  have hexp := Real.exp_le_exp.mpr hpsi
  rwa [Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n), Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by norm_num)] at hexp

/-- **Sylvester-30030 exponential LCM lower bound:** `(324/125)^n ≤ e^{2·10^{11}} lcm(1..n)`
(growth base `2.592`, sharpening T11's `2.54`). -/
theorem lcmUpto_ge_sylvester30030 (n : ℕ) :
    (324 / 125 : ℝ) ^ n ≤ Real.exp (2 * 10 ^ 11) * (Nat.lcmUpto n : ℝ) := by
  have h := psi_ge_sylvester30030 n
  have hl := logEnv_le_linear n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h324 := log_aux_enclosures.2.2.2.2.2.2.2.2.2
  have hmul := mul_le_mul_of_nonneg_right h324 hn
  have hpsi : n * Real.log (324 / 125) ≤ 2 * 10 ^ 11 + ψ (n : ℝ) := by nlinarith
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
  have hexp := Real.exp_le_exp.mpr hpsi
  rwa [Real.exp_add, Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n), Real.exp_nat_mul,
    Real.exp_log (by norm_num)] at hexp

end Sylvester30030

/-! ## Section 2: the degree-72 Rhin-type kernel on `[8, 9] ∪ [9, 12]` -/

section RhinKernel

open Collatz.Theory.EffectiveIrrationality
open Collatz.Theory.ChebyshevAndSharpPade
open Polynomial MeasureTheory Set Filter
open scoped Interval

/-- Strict sign alternation of coefficients is preserved under multiplication by a
non-monic linear factor `b X - a` with `a, b > 0` (positive rational root `a / b`). -/
theorem alternating_mul_linear (P : ℤ[X]) {d : ℕ}
    (hdeg : P.natDegree = d)
    (hsign : ∀ j ≤ d, 0 < (-1 : ℤ) ^ (d - j) * P.coeff j)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (P * (C b * X - C a)).natDegree = d + 1 ∧
    ∀ j ≤ d + 1, 0 < (-1 : ℤ) ^ (d + 1 - j) * (P * (C b * X - C a)).coeff j := by
  have hPne : P ≠ 0 := by
    intro h0; have := hsign 0 (Nat.zero_le d); rw [h0, coeff_zero, mul_zero] at this; omega
  have hlin : (C b * X - C a : ℤ[X]).natDegree = 1 := by
    rw [natDegree_sub_C, natDegree_C_mul_X b hb.ne']
  have hlin0 : (C b * X - C a : ℤ[X]) ≠ 0 := by
    intro h; rw [h] at hlin; simp at hlin
  have hdeg' : (P * (C b * X - C a)).natDegree = d + 1 := by
    rw [natDegree_mul hPne hlin0, hlin, hdeg]
  refine ⟨hdeg', fun j hj => ?_⟩
  rw [mul_sub, ← mul_assoc, coeff_sub, coeff_mul_C]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [coeff_mul_X_zero, zero_sub, show d + 1 - 0 = (d - 0) + 1 by omega, pow_succ]
    have h0 := hsign 0 (Nat.zero_le d)
    have heq : (-1 : ℤ) ^ (d - 0) * (-1) * -(P.coeff 0 * a) =
        a * ((-1 : ℤ) ^ (d - 0) * P.coeff 0) := by ring
    rw [heq]
    exact mul_pos ha h0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    rw [coeff_mul_X, coeff_mul_C]
    by_cases hk : k = d
    · rw [hk]
      have hzero : P.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, zero_mul, sub_zero, Nat.sub_self, pow_zero, one_mul]
      have := hsign d le_rfl
      rw [Nat.sub_self, pow_zero, one_mul] at this
      exact mul_pos this hb
    · have hklt : k < d := by omega
      have h1 := hsign k hklt.le
      have h2 := hsign (k + 1) (by omega)
      have heq : (-1 : ℤ) ^ (d + 1 - (k + 1)) * (P.coeff k * b - P.coeff (k + 1) * a) =
          b * ((-1 : ℤ) ^ (d - k) * P.coeff k) +
            a * ((-1 : ℤ) ^ (d - (k + 1)) * P.coeff (k + 1)) := by
        rw [show d + 1 - (k + 1) = (d - (k + 1)) + 1 by omega,
          show d - k = (d - (k + 1)) + 1 by omega, pow_succ]
        ring
      rw [heq]
      exact add_pos (mul_pos hb h1) (mul_pos ha h2)

theorem alternating_mul_linear_pow (P : ℤ[X]) {d : ℕ}
    (hdeg : P.natDegree = d)
    (hsign : ∀ j ≤ d, 0 < (-1 : ℤ) ^ (d - j) * P.coeff j)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (P * (C b * X - C a) ^ k).natDegree = d + k ∧
    ∀ j ≤ d + k, 0 < (-1 : ℤ) ^ (d + k - j) * (P * (C b * X - C a) ^ k).coeff j := by
  induction k with
  | zero => simpa using ⟨hdeg, hsign⟩
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact alternating_mul_linear _ ih.1 ih.2 ha hb

/-- Radius-`w` weighted coefficient bound under multiplication by `b X - a`. -/
theorem weighted_coeff_mul_linear (P : ℤ[X]) {M w : ℤ} (hw : 0 ≤ w)
    (h : ∀ j, |P.coeff j| * w ^ j ≤ M) (a b : ℤ) (j : ℕ) :
    |(P * (C b * X - C a)).coeff j| * w ^ j ≤ M * (|b| * w + |a|) := by
  rw [mul_sub, ← mul_assoc, coeff_sub, coeff_mul_C, mul_add]
  have hM : 0 ≤ M := (mul_nonneg (abs_nonneg _) (pow_nonneg hw 0)).trans (h 0)
  cases j with
  | zero =>
    simp only [coeff_mul_X_zero, zero_sub, abs_neg, abs_mul, pow_zero, mul_one]
    have h0 := h 0
    simp only [pow_zero, mul_one] at h0
    exact (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hM (mul_nonneg (abs_nonneg _) hw)))
  | succ j =>
    rw [coeff_mul_X, coeff_mul_C]
    calc
      _ ≤ (|P.coeff j * b| + |P.coeff (j + 1) * a|) * w ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hw _)
      _ = (|P.coeff j| * w ^ j) * (|b| * w) + (|P.coeff (j + 1)| * w ^ (j + 1)) * |a| := by
        rw [abs_mul, abs_mul, pow_succ]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (h j) (mul_nonneg (abs_nonneg _) hw))
        (mul_le_mul_of_nonneg_right (h (j + 1)) (abs_nonneg a))

theorem weighted_coeff_mul_linear_pow (P : ℤ[X]) {M w : ℤ} (hw : 0 ≤ w)
    (h : ∀ j, |P.coeff j| * w ^ j ≤ M) (a b : ℤ) (k j : ℕ) :
    |(P * (C b * X - C a) ^ k).coeff j| * w ^ j ≤ M * (|b| * w + |a|) ^ k := by
  induction k generalizing j with
  | zero => simpa using h j
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ (|b| * w + |a|), ← mul_assoc]
    exact weighted_coeff_mul_linear _ hw ih a b j

/-- Degree-72 numerator of the Rhin-type kernel: roots `8, 9, 10, 32/3, 11, 12` with
multiplicities `14, 23, 5, 3, 1, 26` (the image of the `3`-adically balanced integer kernel
on `[24, 27] ∪ [27, 36]` under `x = 3 y`). -/
noncomputable def rwNumerator : ℤ[X] :=
  (X - C 8) ^ 14 * (X - C 9) ^ 23 * (X - C 10) ^ 5 * (C 3 * X - C 32) ^ 3 * (X - C 11) *
    (X - C 12) ^ 26

/-- Sign-separating Laurent polynomial at index `n` on `[8, 9]` and `[9, 12]`. -/
noncomputable def rwPolynomial (n : ℕ) : ℤ[X] :=
  rwNumerator ^ (2 * n) * (X - C 9)

private theorem rwNumerator_pow_succ (k : ℕ) :
    rwNumerator ^ (k + 1) =
      rwNumerator ^ k * (X - C 8) ^ 14 * (X - C 9) ^ 23 * (X - C 10) ^ 5 *
        (C 3 * X - C 32) ^ 3 * (X - C 11) * (X - C 12) ^ 26 := by
  rw [pow_succ]
  generalize rwNumerator ^ k = t
  unfold rwNumerator
  simp only [mul_assoc]

theorem rwPolynomial_alternating (n : ℕ) :
    (rwPolynomial n).natDegree = 144 * n + 1 ∧
    ∀ j ≤ 144 * n + 1, 0 < (-1 : ℤ) ^ (144 * n + 1 - j) * (rwPolynomial n).coeff j := by
  have h1 : ∀ k : ℕ, (rwNumerator ^ k).natDegree = 72 * k ∧
      ∀ j ≤ 72 * k, 0 < (-1 : ℤ) ^ (72 * k - j) * (rwNumerator ^ k).coeff j := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, fun j hj => ?_⟩
      have : j = 0 := by omega
      subst this; simp
    | succ k ih =>
      rw [rwNumerator_pow_succ, show 72 * (k + 1) = 72 * k + 14 + 23 + 5 + 3 + 1 + 26 by omega]
      have a1 := pos_root_alternating_mul_pow (rwNumerator ^ k) ih.1 ih.2 (a := 8) (by decide) 14
      have a2 := pos_root_alternating_mul_pow _ a1.1 a1.2 (a := 9) (by decide) 23
      have a3 := pos_root_alternating_mul_pow _ a2.1 a2.2 (a := 10) (by decide) 5
      have a4 := alternating_mul_linear_pow _ a3.1 a3.2 (a := 32) (b := 3) (by decide)
        (by decide) 3
      have a5 := pos_root_alternating_mul _ a4.1 a4.2 (a := 11) (by decide)
      exact pos_root_alternating_mul_pow _ a5.1 a5.2 (a := 12) (by decide) 26
  have h2 := h1 (2 * n)
  rw [show 72 * (2 * n) = 144 * n by omega] at h2
  exact pos_root_alternating_mul _ h2.1 h2.2 (a := 9) (by decide)

/-- Rescaling `rwNumerator` at each of the three endpoints `8, 9, 12` clears `a^36`. -/
theorem rwNumerator_rescale {a : ℤ} (ha : a = 8 ∨ a = 9 ∨ a = 12) :
    ∃ R : ℤ[X], rwNumerator.comp (C a * X) = C (a ^ 36) * R := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨(X - C 1) ^ 14 * (C 8 * X - C 9) ^ 23 * (C 4 * X - C 5) ^ 5 *
      (C 3 * X - C 4) ^ 3 * (C 8 * X - C 11) * (C 2 * X - C 3) ^ 26, Polynomial.funext fun x => ?_⟩
    simp only [rwNumerator, eval_comp, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [show (8 : ℤ) * x - 8 = 8 * (x - 1) by ring, show (8 : ℤ) * x - 10 = 2 * (4 * x - 5) by ring,
      show (3 : ℤ) * (8 * x) - 32 = 8 * (3 * x - 4) by ring,
      show (8 : ℤ) * x - 12 = 4 * (2 * x - 3) by ring]
    simp only [mul_pow]
    generalize x - 1 = A
    generalize 8 * x - 9 = B
    generalize 4 * x - 5 = D
    generalize 3 * x - 4 = E
    generalize 8 * x - 11 = F
    generalize 2 * x - 3 = G
    ring
  · refine ⟨(C 9 * X - C 8) ^ 14 * (X - C 1) ^ 23 * (C 9 * X - C 10) ^ 5 *
      (C 27 * X - C 32) ^ 3 * (C 9 * X - C 11) * (C 3 * X - C 4) ^ 26, Polynomial.funext fun x => ?_⟩
    simp only [rwNumerator, eval_comp, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [show (9 : ℤ) * x - 9 = 9 * (x - 1) by ring,
      show (3 : ℤ) * (9 * x) - 32 = 27 * x - 32 by ring,
      show (9 : ℤ) * x - 12 = 3 * (3 * x - 4) by ring]
    simp only [mul_pow]
    generalize 9 * x - 8 = A
    generalize x - 1 = B
    generalize 9 * x - 10 = D
    generalize 27 * x - 32 = E
    generalize 9 * x - 11 = F
    generalize 3 * x - 4 = G
    ring
  · refine ⟨C (2 ^ 19 * 3 ^ 13) * ((C 3 * X - C 2) ^ 14 * (C 4 * X - C 3) ^ 23 *
      (C 6 * X - C 5) ^ 5 * (C 9 * X - C 8) ^ 3 * (C 12 * X - C 11) * (X - C 1) ^ 26),
      Polynomial.funext fun x => ?_⟩
    simp only [rwNumerator, eval_comp, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [show (12 : ℤ) * x - 8 = 4 * (3 * x - 2) by ring,
      show (12 : ℤ) * x - 9 = 3 * (4 * x - 3) by ring,
      show (12 : ℤ) * x - 10 = 2 * (6 * x - 5) by ring,
      show (3 : ℤ) * (12 * x) - 32 = 4 * (9 * x - 8) by ring,
      show (12 : ℤ) * x - 12 = 12 * (x - 1) by ring]
    simp only [mul_pow]
    generalize 3 * x - 2 = A
    generalize 4 * x - 3 = B
    generalize 6 * x - 5 = D
    generalize 9 * x - 8 = E
    generalize 12 * x - 11 = F
    generalize x - 1 = G
    ring

private theorem rw_endpoint {a : ℤ} (ha : a = 8 ∨ a = 9 ∨ a = 12) (n j : ℕ) :
    a ^ (72 * n - j) ∣ (rwPolynomial n).coeff j := by
  obtain ⟨R, hR⟩ := rwNumerator_rescale ha
  have h := laurent_power_endpoint_dvd rwNumerator R (X - C 9)
    (by rcases ha with rfl | rfl | rfl <;> decide) hR (2 * n) j
  simpa only [rwPolynomial, show 36 * (2 * n) = 72 * n by omega] using h

/-- The radius-10 coefficient weight `∏ (10 b + a)^α` of `rwNumerator`. -/
def rwWeight : ℤ := 18 ^ 14 * 19 ^ 23 * 20 ^ 5 * 62 ^ 3 * 21 * 22 ^ 26

theorem rwWeight_pos : 0 < rwWeight := by unfold rwWeight; positivity

/-- Radius-10 weighted coefficient bound for `rwPolynomial n`. -/
theorem rwPolynomial_weighted (n j : ℕ) :
    |(rwPolynomial n).coeff j| * (10 : ℤ) ^ j ≤ 19 * rwWeight ^ (2 * n) := by
  have e8 : (10 + |8| : ℤ) = 18 := by norm_num
  have e9 : (10 + |9| : ℤ) = 19 := by norm_num
  have e10 : (10 + |10| : ℤ) = 20 := by norm_num
  have e32 : (|3| * 10 + |32| : ℤ) = 62 := by norm_num
  have e11 : (10 + |11| : ℤ) = 21 := by norm_num
  have e12 : (10 + |12| : ℤ) = 22 := by norm_num
  have H (k j : ℕ) : |(rwNumerator ^ k).coeff j| * (10 : ℤ) ^ j ≤ rwWeight ^ k := by
    induction k generalizing j with
    | zero => by_cases hj : j = 0 <;> simp [coeff_one, hj]
    | succ k ih =>
      have a1 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 10) ih 8 14
      have a2 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 10) a1 9 23
      have a3 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 10) a2 10 5
      have a4 := weighted_coeff_mul_linear_pow _ (by decide : (0 : ℤ) ≤ 10) a3 32 3 3
      have a5 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 10) a4 11 1
      have a6 := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 10) a5 12 26 j
      rw [e8, e9, e10, e32, e11, e12, pow_one] at a6
      have hW : rwWeight ^ (k + 1) =
          rwWeight ^ k * 18 ^ 14 * 19 ^ 23 * 20 ^ 5 * 62 ^ 3 * 21 ^ 1 * 22 ^ 26 := by
        rw [pow_succ]
        generalize rwWeight ^ k = t
        unfold rwWeight
        ring
      rw [rwNumerator_pow_succ, hW]
      exact a6
  have h := weighted_coeff_mul_root_pow _ (by decide : (0 : ℤ) ≤ 10) (H (2 * n)) 9 1 j
  simpa only [rwPolynomial, pow_one, e9, mul_comm (rwWeight ^ (2 * n) : ℤ)] using h

/-- The Rhin-type Laurent kernel on `[8, 12]`. -/
noncomputable def rwKernel (x : ℝ) : ℝ :=
  (x - 8) ^ 14 * (x - 9) ^ 23 * (x - 10) ^ 5 * (3 * x - 32) ^ 3 * (x - 11) * (x - 12) ^ 26 /
    x ^ 36

noncomputable def rwIntegrand₁ (n : ℕ) (x : ℝ) : ℝ := rwKernel x ^ (2 * n) * (x - 9) / x
noncomputable def rwIntegrand₂ (n : ℕ) (x : ℝ) : ℝ := rwKernel x ^ (2 * n) * (x - 9)

noncomputable def rwCoeff₁ (n : ℕ) : ℤ :=
  (Nat.lcmUpto (72 * n + 2) : ℤ) * (rwPolynomial n).coeff (72 * n)

noncomputable def rwCoeff₂ (n : ℕ) : ℤ :=
  (Nat.lcmUpto (72 * n + 2) : ℤ) * (rwPolynomial n).coeff (72 * n - 1)

/-- The two shifted denominator sequences have strictly opposite signs at every `n ≥ 1`. -/
theorem rwCoeff_opposite_sign {n : ℕ} (hn : 1 ≤ n) :
    (rwCoeff₁ n : ℝ) * (rwCoeff₂ n : ℝ) < 0 := by
  have ⟨_, hsign⟩ := rwPolynomial_alternating n
  have h1 := hsign (72 * n) (by omega)
  have h2 := hsign (72 * n - 1) (by omega)
  have he1 : (-1 : ℤ) ^ (144 * n + 1 - 72 * n) = -1 := by
    rw [show 144 * n + 1 - 72 * n = 2 * (36 * n) + 1 by omega, pow_succ, pow_mul]; norm_num
  have he2 : (-1 : ℤ) ^ (144 * n + 1 - (72 * n - 1)) = 1 := by
    rw [show 144 * n + 1 - (72 * n - 1) = 2 * (36 * n + 1) by omega, pow_mul]; norm_num
  rw [he1] at h1
  rw [he2] at h2
  have hc1 : ((rwPolynomial n).coeff (72 * n) : ℝ) < 0 := by
    exact_mod_cast (show (rwPolynomial n).coeff (72 * n) < 0 by omega)
  have hc2 : (0 : ℝ) < ((rwPolynomial n).coeff (72 * n - 1) : ℝ) := by
    exact_mod_cast (show 0 < (rwPolynomial n).coeff (72 * n - 1) by omega)
  have hlpos : (0 : ℝ) < Nat.lcmUpto (72 * n + 2) := by
    exact_mod_cast Nat.lcmUpto_pos (72 * n + 2)
  unfold rwCoeff₁ rwCoeff₂
  push_cast
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hlpos hc1) (mul_pos hlpos hc2)

private def rwGridBound (i : ℕ) : Prop :=
  let z : ℤ := i
  10 ^ 27 * (z + 1) ^ 14 * (max (500 - z) (z + 1 - 500)) ^ 23 *
    (max (1000 - z) (z + 1 - 1000)) ^ 5 * (max (4000 - 3 * z) (3 * z + 3 - 4000)) ^ 3 *
    (max (1500 - z) (z + 1 - 1500)) * (2000 - z) ^ 26 ≤ 121 * 500 ^ 36 * (4000 + z) ^ 36

private instance (i : ℕ) : Decidable (rwGridBound i) := by unfold rwGridBound; infer_instance

private theorem rwGridBound_cert (i : ℕ) (hi : i ≤ 2000) : rwGridBound i := by
  have hcert : (List.range 2001).all (fun j => decide (rwGridBound j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcert i (List.mem_range.mpr (by omega)))

/-- Rational 2001-cell interval certificate proving `|rwKernel x| ≤ 121 / 10^27` on `[8, 12]`
(true supremum `≈ 1.1304e-25` at `x ≈ 11.1365`). -/
theorem rwKernel_abs_le {x : ℝ} (h8 : 8 ≤ x) (h12 : x ≤ 12) :
    |rwKernel x| ≤ 121 / 10 ^ 27 := by
  let i : ℕ := ⌊500 * (x - 8)⌋₊
  have hlo : (i : ℝ) ≤ 500 * (x - 8) := Nat.floor_le (by linarith)
  have hhi : 500 * (x - 8) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmax : i ≤ 2000 := by exact_mod_cast (show (i : ℝ) ≤ 2000 by linarith)
  have hb := rwGridBound_cert i hmax
  dsimp only [rwGridBound] at hb
  let z : ℝ := i
  have hcert : (10 : ℝ) ^ 27 * (z + 1) ^ 14 * (max (500 - z) (z + 1 - 500)) ^ 23 *
      (max (1000 - z) (z + 1 - 1000)) ^ 5 * (max (4000 - 3 * z) (3 * z + 3 - 4000)) ^ 3 *
      (max (1500 - z) (z + 1 - 1500)) * (2000 - z) ^ 26 ≤ 121 * 500 ^ 36 * (4000 + z) ^ 36 := by
    dsimp only [z]; exact_mod_cast hb
  change z ≤ _ at hlo; change _ < z + 1 at hhi
  have habs {c : ℝ} {u v t : ℝ} (hc : 500 * t = c) (h1 : -c ≤ u) (h2 : c ≤ v) :
      500 * |t| ≤ max u v := by
    have h5 : (500 : ℝ) * |t| = |500 * t| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 500)]
    rw [h5, hc]
    exact abs_le'.mpr ⟨h2.trans (le_max_right _ _), h1.trans (le_max_left _ _)⟩ |> fun h => h
  have h9' : 500 * |x - 9| ≤ max (500 - z) (z + 1 - 500) :=
    habs (c := 500 * (x - 9)) rfl (by linarith) (by linarith)
  have h10' : 500 * |x - 10| ≤ max (1000 - z) (z + 1 - 1000) :=
    habs (c := 500 * (x - 10)) rfl (by linarith) (by linarith)
  have h32' : 500 * |3 * x - 32| ≤ max (4000 - 3 * z) (3 * z + 3 - 4000) :=
    habs (c := 500 * (3 * x - 32)) rfl (by linarith) (by linarith)
  have h11' : 500 * |x - 11| ≤ max (1500 - z) (z + 1 - 1500) :=
    habs (c := 500 * (x - 11)) rfl (by linarith) (by linarith)
  have h8' : 500 * |x - 8| ≤ z + 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h12' : 500 * |x - 12| ≤ 2000 - z := by rw [abs_of_nonpos (by linarith)]; linarith
  have hx' : 4000 + z ≤ 500 * x := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hm9 : 0 ≤ max (500 - z) (z + 1 - 500) := le_trans (by positivity) h9'
  have hm10 : 0 ≤ max (1000 - z) (z + 1 - 1000) := le_trans (by positivity) h10'
  have hm32 : 0 ≤ max (4000 - 3 * z) (3 * z + 3 - 4000) := le_trans (by positivity) h32'
  have hm11 : 0 ≤ max (1500 - z) (z + 1 - 1500) := le_trans (by positivity) h11'
  have H : 10 ^ 27 * (500 * |x - 8|) ^ 14 * (500 * |x - 9|) ^ 23 * (500 * |x - 10|) ^ 5 *
      (500 * |3 * x - 32|) ^ 3 * (500 * |x - 11|) * (500 * |x - 12|) ^ 26 ≤
      121 * 500 ^ 36 * (500 * x) ^ 36 := by
    refine le_trans ?_ (hcert.trans ?_)
    · gcongr
    · gcongr
  have hx0 : 0 < x := by linarith
  simp only [rwKernel, abs_div, abs_mul, abs_pow, abs_of_pos hx0]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : (10 : ℝ) ^ 27 * (500 * |x - 8|) ^ 14 * (500 * |x - 9|) ^ 23 * (500 * |x - 10|) ^ 5 *
      (500 * |3 * x - 32|) ^ 3 * (500 * |x - 11|) * (500 * |x - 12|) ^ 26 =
      500 ^ 72 * (|x - 8| ^ 14 * |x - 9| ^ 23 * |x - 10| ^ 5 * |3 * x - 32| ^ 3 * |x - 11| *
        |x - 12| ^ 26 * 10 ^ 27) := by
    simp only [mul_pow]; ring
  have e2 : (121 : ℝ) * 500 ^ 36 * (500 * x) ^ 36 = 500 ^ 72 * (121 * x ^ 36) := by
    simp only [mul_pow]; ring
  rw [e1, e2] at H
  exact le_of_mul_le_mul_left H (by positivity)

private theorem rw_integrand₁_eq (n : ℕ) (x : ℝ) :
    aeval x (rwPolynomial n) / x ^ (72 * n + 1) = rwIntegrand₁ n x := by
  simp only [rwPolynomial, rwNumerator, map_pow, map_mul, map_sub, aeval_X,
    rwIntegrand₁, rwKernel, map_ofNat]
  rw [div_pow, ← pow_mul, show 36 * (2 * n) = 72 * n by omega, pow_succ x (72 * n),
    div_mul_eq_mul_div, div_div]

private theorem rw_integrand₂_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    aeval x (rwPolynomial n) / x ^ ((72 * n - 1) + 1) = rwIntegrand₂ n x := by
  rw [show (72 * n - 1) + 1 = 72 * n by omega]
  simp only [rwPolynomial, rwNumerator, map_pow, map_mul, map_sub, aeval_X,
    rwIntegrand₂, rwKernel, map_ofNat]
  rw [div_pow, ← pow_mul, show 36 * (2 * n) = 72 * n by omega]
  field_simp [hx]

/-- Simultaneous rational approximants to `(log (9/8), log (4/3))` for BOTH shifted rows. -/
theorem rw_two_row_approximants (n : ℕ) (hn : 1 ≤ n) :
    ∃ A₁ B₁ A₂ B₂ : ℤ,
      (rwCoeff₁ n : ℝ) * Real.log (9 / 8) - A₁ =
        (Nat.lcmUpto (72 * n + 2) : ℝ) * ∫ x in (8 : ℝ)..9, rwIntegrand₁ n x ∧
      (rwCoeff₁ n : ℝ) * Real.log (4 / 3) - B₁ =
        (Nat.lcmUpto (72 * n + 2) : ℝ) * ∫ x in (9 : ℝ)..12, rwIntegrand₁ n x ∧
      (rwCoeff₂ n : ℝ) * Real.log (9 / 8) - A₂ =
        (Nat.lcmUpto (72 * n + 2) : ℝ) * ∫ x in (8 : ℝ)..9, rwIntegrand₂ n x ∧
      (rwCoeff₂ n : ℝ) * Real.log (4 / 3) - B₂ =
        (Nat.lcmUpto (72 * n + 2) : ℝ) * ∫ x in (9 : ℝ)..12, rwIntegrand₂ n x := by
  have hdeg := (rwPolynomial_alternating n).1
  have hdeg1 : (rwPolynomial n).natDegree ≤ 72 * n + (72 * n + 2) := by omega
  have hdeg2 : (rwPolynomial n).natDegree ≤ (72 * n - 1) + (72 * n + 2) := by omega
  have hdiv2 {a : ℤ} (ha : a = 8 ∨ a = 9 ∨ a = 12) (j : ℕ) :
      a ^ ((72 * n - 1) - j) ∣ (rwPolynomial n).coeff j :=
    (pow_dvd_pow a (show (72 * n - 1) - j ≤ 72 * n - j by omega)).trans (rw_endpoint ha n j)
  obtain ⟨z₁, hz₁⟩ := laurent_integral_cleared (rwPolynomial n) (n := 72 * n + 2) (by omega) hdeg1
    (a := 8) (b := 9) (by decide) (by decide) (rw_endpoint (by decide) n)
    (rw_endpoint (by decide) n)
  obtain ⟨w₁, hw₁⟩ := laurent_integral_cleared (rwPolynomial n) (n := 72 * n + 2) (by omega) hdeg1
    (a := 9) (b := 12) (by decide) (by decide) (rw_endpoint (by decide) n)
    (rw_endpoint (by decide) n)
  obtain ⟨z₂, hz₂⟩ := laurent_integral_cleared (rwPolynomial n) (n := 72 * n + 2) (by omega) hdeg2
    (a := 8) (b := 9) (by decide) (by decide) (hdiv2 (by decide)) (hdiv2 (by decide))
  obtain ⟨w₂, hw₂⟩ := laurent_integral_cleared (rwPolynomial n) (n := 72 * n + 2) (by omega) hdeg2
    (a := 9) (b := 12) (by decide) (by decide) (hdiv2 (by decide)) (hdiv2 (by decide))
  simp only [Int.cast_ofNat] at hz₁ hw₁ hz₂ hw₂
  have eq1L : (∫ x in (8 : ℝ)..9, aeval x (rwPolynomial n) / x ^ (72 * n + 1)) =
      ∫ x in (8 : ℝ)..9, rwIntegrand₁ n x :=
    intervalIntegral.integral_congr fun x _ => rw_integrand₁_eq n x
  have eq1R : (∫ x in (9 : ℝ)..12, aeval x (rwPolynomial n) / x ^ (72 * n + 1)) =
      ∫ x in (9 : ℝ)..12, rwIntegrand₁ n x :=
    intervalIntegral.integral_congr fun x _ => rw_integrand₁_eq n x
  have eq2L : (∫ x in (8 : ℝ)..9, aeval x (rwPolynomial n) / x ^ ((72 * n - 1) + 1)) =
      ∫ x in (8 : ℝ)..9, rwIntegrand₂ n x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      exact rw_integrand₂_eq hn (by linarith [hx.1])
  have eq2R : (∫ x in (9 : ℝ)..12, aeval x (rwPolynomial n) / x ^ ((72 * n - 1) + 1)) =
      ∫ x in (9 : ℝ)..12, rwIntegrand₂ n x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      exact rw_integrand₂_eq hn (by linarith [hx.1])
  rw [eq1L] at hz₁; rw [eq1R] at hw₁; rw [eq2L] at hz₂; rw [eq2R] at hw₂
  have h129 : (12 : ℝ) / 9 = 4 / 3 := by norm_num
  rw [h129] at hw₁ hw₂
  refine ⟨-z₁, -w₁, -z₂, -w₂, ?_, ?_, ?_, ?_⟩
  · simpa only [rwCoeff₁, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add]
      using hz₁.symm
  · simpa only [rwCoeff₁, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add]
      using hw₁.symm
  · simpa only [rwCoeff₂, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add]
      using hz₂.symm
  · simpa only [rwCoeff₂, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add]
      using hw₂.symm

private theorem rw_integrals_signs_and_bounds (n : ℕ) :
    (∫ x in (8 : ℝ)..9, rwIntegrand₁ n x) < 0 ∧
    0 < (∫ x in (9 : ℝ)..12, rwIntegrand₁ n x) ∧
    (∫ x in (8 : ℝ)..9, rwIntegrand₂ n x) < 0 ∧
    0 < (∫ x in (9 : ℝ)..12, rwIntegrand₂ n x) ∧
    |∫ x in (8 : ℝ)..9, rwIntegrand₁ n x| ≤ 9 * (121 / 10 ^ 27 : ℝ) ^ (2 * n) ∧
    |∫ x in (9 : ℝ)..12, rwIntegrand₁ n x| ≤ 9 * (121 / 10 ^ 27 : ℝ) ^ (2 * n) ∧
    |∫ x in (8 : ℝ)..9, rwIntegrand₂ n x| ≤ 9 * (121 / 10 ^ 27 : ℝ) ^ (2 * n) ∧
    |∫ x in (9 : ℝ)..12, rwIntegrand₂ n x| ≤ 9 * (121 / 10 ^ 27 : ℝ) ^ (2 * n) := by
  have hM0 : (0 : ℝ) ≤ (121 / 10 ^ 27 : ℝ) ^ (2 * n) := by positivity
  have hcK {a b : ℝ} (ha : 0 < a) : ContinuousOn rwKernel (Icc a b) := by
    have hp : Continuous (fun x : ℝ => (x - 8) ^ 14 * (x - 9) ^ 23 * (x - 10) ^ 5 *
        (3 * x - 32) ^ 3 * (x - 11) * (x - 12) ^ 26) := by fun_prop
    exact hp.continuousOn.div (continuousOn_id.pow 36)
      (fun x hx => pow_ne_zero 36 (ha.trans_le hx.1).ne')
  have hc1 {a b : ℝ} (ha : 0 < a) : ContinuousOn (rwIntegrand₁ n) (Icc a b) :=
    (((hcK ha).pow (2 * n)).mul (continuousOn_id.sub continuousOn_const)).div continuousOn_id
      (fun x hx => (ha.trans_le hx.1).ne')
  have hc2 {a b : ℝ} (ha : 0 < a) : ContinuousOn (rwIntegrand₂ n) (Icc a b) :=
    ((hcK ha).pow (2 * n)).mul (continuousOn_id.sub continuousOn_const)
  have hker_sq (x : ℝ) : 0 ≤ rwKernel x ^ (2 * n) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  have hker_pos {x : ℝ} (hx : rwKernel x ≠ 0) : 0 < rwKernel x ^ (2 * n) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hx) n
  have hneg_int {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (8 : ℝ) 9))
      (hle : ∀ x ∈ Ioc (8 : ℝ) 9, 0 ≤ -f x) (hpt : 0 < -f (17 / 2)) :
      (∫ x in (8 : ℝ)..9, f x) < 0 := by
    have hpos : 0 < ∫ x in (8 : ℝ)..9, -f x :=
      intervalIntegral.integral_pos (by norm_num) hc.neg hle
        ⟨17 / 2, ⟨by norm_num, by norm_num⟩, hpt⟩
    rw [intervalIntegral.integral_neg] at hpos
    linarith
  have hpos_int {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (9 : ℝ) 12))
      (hle : ∀ x ∈ Ioc (9 : ℝ) 12, 0 ≤ f x) (hpt : 0 < f (21 / 2)) :
      0 < ∫ x in (9 : ℝ)..12, f x :=
    intervalIntegral.integral_pos (by norm_num) hc hle ⟨21 / 2, ⟨by norm_num, by norm_num⟩, hpt⟩
  have hk1 : rwKernel (17 / 2) ≠ 0 := by unfold rwKernel; norm_num
  have hk2 : rwKernel (21 / 2) ≠ 0 := by unfold rwKernel; norm_num
  have hbound1 {x : ℝ} (h8 : 8 ≤ x) (h12 : x ≤ 12) :
      |rwIntegrand₁ n x| ≤ (121 / 10 ^ 27 : ℝ) ^ (2 * n) := by
    have hpos : 0 < x := by linarith
    have hgap : |x - 9| ≤ x := by rw [abs_le]; constructor <;> linarith
    simp only [rwIntegrand₁, abs_div, abs_mul, abs_pow, abs_of_pos hpos]
    rw [div_le_iff₀ hpos]
    have hK := pow_le_pow_left₀ (abs_nonneg _) (rwKernel_abs_le h8 h12) (2 * n)
    exact mul_le_mul hK hgap (abs_nonneg _) (by positivity)
  have hbound2 {x : ℝ} (h8 : 8 ≤ x) (h12 : x ≤ 12) :
      |rwIntegrand₂ n x| ≤ 3 * (121 / 10 ^ 27 : ℝ) ^ (2 * n) := by
    have hgap : |x - 9| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    simp only [rwIntegrand₂, abs_mul, abs_pow]
    have hK := pow_le_pow_left₀ (abs_nonneg _) (rwKernel_abs_le h8 h12) (2 * n)
    have := mul_le_mul hK hgap (abs_nonneg _) (by positivity)
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hneg_int (hc1 (by norm_num))
    · intro x hx
      unfold rwIntegrand₁
      rw [← neg_div, ← mul_neg]
      exact div_nonneg (mul_nonneg (hker_sq x) (by linarith [hx.2])) (by linarith [hx.1])
    · unfold rwIntegrand₁
      rw [← neg_div, ← mul_neg]
      exact div_pos (mul_pos (hker_pos hk1) (by norm_num)) (by norm_num)
  · apply hpos_int (hc1 (by norm_num))
    · intro x hx
      unfold rwIntegrand₁
      exact div_nonneg (mul_nonneg (hker_sq x) (by linarith [hx.1])) (by linarith [hx.1])
    · unfold rwIntegrand₁
      exact div_pos (mul_pos (hker_pos hk2) (by norm_num)) (by norm_num)
  · apply hneg_int (hc2 (by norm_num))
    · intro x hx
      unfold rwIntegrand₂
      rw [← mul_neg]
      exact mul_nonneg (hker_sq x) (by linarith [hx.2])
    · unfold rwIntegrand₂
      rw [← mul_neg]
      exact mul_pos (hker_pos hk1) (by norm_num)
  · apply hpos_int (hc2 (by norm_num))
    · intro x hx
      unfold rwIntegrand₂
      exact mul_nonneg (hker_sq x) (by linarith [hx.1])
    · unfold rwIntegrand₂
      exact mul_pos (hker_pos hk2) (by norm_num)
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (8 : ℝ)) (b := 9)
      (f := rwIntegrand₁ n) (C := (121 / 10 ^ 27 : ℝ) ^ (2 * n)) (fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        simpa [Real.norm_eq_abs] using hbound1 hx.1.le (by linarith [hx.2]))
    rw [show |(9 : ℝ) - 8| = 1 by norm_num, mul_one, Real.norm_eq_abs] at h
    linarith
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (9 : ℝ)) (b := 12)
      (f := rwIntegrand₁ n) (C := (121 / 10 ^ 27 : ℝ) ^ (2 * n)) (fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        simpa [Real.norm_eq_abs] using hbound1 (by linarith [hx.1]) hx.2)
    rw [show |(12 : ℝ) - 9| = 3 by norm_num, Real.norm_eq_abs] at h
    linarith
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (8 : ℝ)) (b := 9)
      (f := rwIntegrand₂ n) (C := 3 * (121 / 10 ^ 27 : ℝ) ^ (2 * n)) (fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        simpa [Real.norm_eq_abs] using hbound2 hx.1.le (by linarith [hx.2]))
    rw [show |(9 : ℝ) - 8| = 1 by norm_num, mul_one, Real.norm_eq_abs] at h
    linarith
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (9 : ℝ)) (b := 12)
      (f := rwIntegrand₂ n) (C := 3 * (121 / 10 ^ 27 : ℝ) ^ (2 * n)) (fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        simpa [Real.norm_eq_abs] using hbound2 (by linarith [hx.1]) hx.2)
    rw [show |(12 : ℝ) - 9| = 3 by norm_num, Real.norm_eq_abs] at h
    linarith

/-- Unimodular transfer from the `(log (9/8), log (4/3))` basis to `(log 2, log 3)`.
Inside the wedge `3K < 2S < 4K`, the coordinates `m = 2K - S`, `n = 2S - 3K` satisfy
`m + n = S - K ≤ K` and `m log (9/8) - n log (4/3) = K log 3 - S log 2`. -/
theorem two_log_power_transfer_8912 {F : ℕ → ℝ}
    (small : ∀ K, 0 < K → F K ≤ 1 / 20)
    (near : ∀ m n K : ℕ, 1 ≤ m → 1 ≤ n → m + n ≤ K →
      F K ≤ |m * Real.log (9 / 8) - n * Real.log (4 / 3)|)
    (S K : ℕ) (hK : 0 < K) :
    F K ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  by_cases hlow : 2 * S ≤ 3 * K
  · have hSK : 2 * (S : ℝ) ≤ 3 * K := by exact_mod_cast hlow
    have hgap : (1 / 20 : ℝ) ≤ K * Real.log 3 - S * Real.log 2 := by nlinarith
    have habs : K * Real.log 3 - S * Real.log 2 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact (small K hK).trans (hgap.trans habs)
  · by_cases hhigh : 2 * K ≤ S
    · have hSK : 2 * (K : ℝ) ≤ S := by exact_mod_cast hhigh
      have hgap : (1 / 20 : ℝ) ≤ S * Real.log 2 - K * Real.log 3 := by nlinarith
      exact (small K hK).trans (hgap.trans (le_abs_self _))
    · let m := 2 * K - S
      let n := 2 * S - 3 * K
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hmn : m + n ≤ K := by dsimp [m, n]; omega
      have hid : (m : ℝ) * Real.log (9 / 8) - n * Real.log (4 / 3) =
          -((S : ℝ) * Real.log 2 - K * Real.log 3) := by
        have hm' : (m : ℝ) = 2 * (K : ℝ) - S := by
          dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hn' : (n : ℝ) = 2 * (S : ℝ) - 3 * K := by
          dsimp [n]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h98 : Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
          push_cast; ring
        have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.log_pow]
          push_cast; ring
        rw [hm', hn', h98, h43]; ring
      rw [← abs_neg, ← hid]
      exact near m n K hm hn hmn

set_option maxRecDepth 8000 in
/-- General transfer from any exponential LCM bound `Nat.lcmUpto n ≤ C * L^n` to a
two-log irrationality measure via the degree-72 Rhin-type opposite-sign kernel. -/
theorem two_log_of_lcm_bound_rw {C L Q ρ : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hQ : 1 ≤ Q) (hρ : 1 < ρ)
    (hlcm : ∀ n, (Nat.lcmUpto n : ℝ) ≤ C * L ^ n)
    (hQ_le : L ^ 72 * ((rwWeight : ℝ) ^ 2 / 10 ^ 72) ≤ Q)
    (hρ_le : L ^ 72 * (121 / 10 ^ 27 : ℝ) ^ 2 ≤ ρ⁻¹)
    {m n K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m + n ≤ K) :
    let μ := Real.log Q / Real.log ρ
    1 / (2 * (190 * C * L ^ 2) * Q * (max 1 (2 * (9 * C * L ^ 2))) ^ μ) * (K : ℝ) ^ (-μ) ≤
      |m * Real.log (9 / 8) - n * Real.log (4 / 3)| := by
  classical
  have happ (i : ℕ) : ∃ A₁ B₁ A₂ B₂ : ℤ,
      1 ≤ i →
      (rwCoeff₁ i : ℝ) * Real.log (9 / 8) - A₁ =
        (Nat.lcmUpto (72 * i + 2) : ℝ) * ∫ x in (8 : ℝ)..9, rwIntegrand₁ i x ∧
      (rwCoeff₁ i : ℝ) * Real.log (4 / 3) - B₁ =
        (Nat.lcmUpto (72 * i + 2) : ℝ) * ∫ x in (9 : ℝ)..12, rwIntegrand₁ i x ∧
      (rwCoeff₂ i : ℝ) * Real.log (9 / 8) - A₂ =
        (Nat.lcmUpto (72 * i + 2) : ℝ) * ∫ x in (8 : ℝ)..9, rwIntegrand₂ i x ∧
      (rwCoeff₂ i : ℝ) * Real.log (4 / 3) - B₂ =
        (Nat.lcmUpto (72 * i + 2) : ℝ) * ∫ x in (9 : ℝ)..12, rwIntegrand₂ i x := by
    by_cases hi : 1 ≤ i
    · obtain ⟨A₁, B₁, A₂, B₂, h1, h2, h3, h4⟩ := rw_two_row_approximants i hi
      exact ⟨A₁, B₁, A₂, B₂, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => (hi h).elim⟩
  choose A₁ B₁ A₂ B₂ hAB using happ
  have hWpos : (0 : ℝ) < (rwWeight : ℝ) := by exact_mod_cast rwWeight_pos
  set V : ℝ := (rwWeight : ℝ) ^ 2 / 10 ^ 72 with hV
  have hVpos : 0 < V := by positivity
  have hd (i : ℕ) : (Nat.lcmUpto (72 * i + 2) : ℝ) ≤ (C * L ^ 2) * L ^ (72 * i) := by
    have h := hlcm (72 * i + 2)
    rw [pow_add] at h
    linarith
  apply effective_two_log_of_opposite_sign_rows (q₁ := rwCoeff₁) (q₂ := rwCoeff₂)
    (a₁ := A₁) (a₂ := A₂) (b₁ := B₁) (b₂ := B₂)
    (D := 190 * C * L ^ 2) (E := 9 * C * L ^ 2) (ρ := ρ) (Q := Q)
    (by positivity) hρ hQ ?_ ?_ ?_ (fun i hi => rwCoeff_opposite_sign hi) hm hn hmn
  · intro i hi
    have hw1 : |((rwPolynomial i).coeff (72 * i) : ℝ)| ≤ 19 * V ^ i := by
      rw [hV, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul]
      exact_mod_cast rwPolynomial_weighted i (72 * i)
    have hw2 : |((rwPolynomial i).coeff (72 * i - 1) : ℝ)| ≤ 190 * V ^ i := by
      have h10 : (10 : ℝ) ^ (72 * i) = 10 * 10 ^ (72 * i - 1) := by
        have : 72 * i = (72 * i - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hV, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul, h10]
      have hwt : |((rwPolynomial i).coeff (72 * i - 1) : ℝ)| * (10 : ℝ) ^ (72 * i - 1) ≤
          19 * (rwWeight : ℝ) ^ (2 * i) := by
        exact_mod_cast rwPolynomial_weighted i (72 * i - 1)
      linarith
    have hQi : (L ^ 72 * V) ^ i ≤ Q ^ i := pow_le_pow_left₀ (by positivity) hQ_le i
    constructor
    · simp only [rwCoeff₁, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
      calc (Nat.lcmUpto (72 * i + 2) : ℝ) * |((rwPolynomial i).coeff (72 * i) : ℝ)|
          ≤ ((C * L ^ 2) * L ^ (72 * i)) * (19 * V ^ i) :=
            mul_le_mul (hd i) hw1 (abs_nonneg _) (by positivity)
        _ = (19 * C * L ^ 2) * (L ^ 72 * V) ^ i := by
            rw [pow_mul L 72 i, mul_pow]; ring
        _ ≤ (190 * C * L ^ 2) * Q ^ i :=
            mul_le_mul (by have h := mul_pos hC (pow_pos hL 2); linarith) hQi
              (by positivity) (by positivity)
    · simp only [rwCoeff₂, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
      calc (Nat.lcmUpto (72 * i + 2) : ℝ) * |((rwPolynomial i).coeff (72 * i - 1) : ℝ)|
          ≤ ((C * L ^ 2) * L ^ (72 * i)) * (190 * V ^ i) :=
            mul_le_mul (hd i) hw2 (abs_nonneg _) (by positivity)
        _ = (190 * C * L ^ 2) * (L ^ 72 * V) ^ i := by
            rw [pow_mul L 72 i, mul_pow]; ring
        _ ≤ (190 * C * L ^ 2) * Q ^ i :=
            mul_le_mul_of_nonneg_left hQi (by positivity)
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hAB i hi
    have hsb := rw_integrals_signs_and_bounds i
    have hstep {z : ℝ} (hz : |z| ≤ 9 * (121 / 10 ^ 27 : ℝ) ^ (2 * i)) :
        |(Nat.lcmUpto (72 * i + 2) : ℝ) * z| ≤ 9 * C * L ^ 2 / ρ ^ i := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast Nat.lcmUpto_pos _)]
      calc (Nat.lcmUpto (72 * i + 2) : ℝ) * |z|
          ≤ ((C * L ^ 2) * L ^ (72 * i)) * (9 * (121 / 10 ^ 27 : ℝ) ^ (2 * i)) :=
            mul_le_mul (hd i) hz (abs_nonneg _) (by positivity)
        _ = 9 * C * L ^ 2 * (L ^ 72 * (121 / 10 ^ 27 : ℝ) ^ 2) ^ i := by
            rw [pow_mul L 72 i, pow_mul (121 / 10 ^ 27 : ℝ) 2 i, mul_pow]; ring
        _ ≤ 9 * C * L ^ 2 * (ρ⁻¹) ^ i :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_le i) (by positivity)
        _ = 9 * C * L ^ 2 / ρ ^ i := by rw [inv_pow, div_eq_mul_inv]
    rw [h1, h2, h3, h4]
    exact ⟨max_le (hstep hsb.2.2.2.2.1) (hstep hsb.2.2.2.2.2.1),
           max_le (hstep hsb.2.2.2.2.2.2.1) (hstep hsb.2.2.2.2.2.2.2)⟩
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hAB i hi
    have hsb := rw_integrals_signs_and_bounds i
    have hlpos : (0 : ℝ) < Nat.lcmUpto (72 * i + 2) := by
      exact_mod_cast Nat.lcmUpto_pos (72 * i + 2)
    rw [h1, h2, h3, h4]
    exact ⟨mul_neg_of_pos_of_neg hlpos hsb.1, mul_pos hlpos hsb.2.1,
           mul_neg_of_pos_of_neg hlpos hsb.2.2.1, mul_pos hlpos hsb.2.2.2.1⟩

end RhinKernel

/-! ## Section 3: single-digit effective two-logarithm measures -/

section Results

open Collatz.Theory.EffectiveIrrationality
open Filter

private theorem rwWeight_cast :
    (rwWeight : ℝ) = 18 ^ 14 * 19 ^ 23 * 20 ^ 5 * 62 ^ 3 * 21 * 22 ^ 26 := by
  norm_num [rwWeight]

/-- Exponent comparison: `Q^b ≤ ρ^a` gives `log Q / log ρ ≤ a / b`. -/
private theorem log_ratio_le {Q ρ : ℝ} (hQ : 0 < Q) (hρ : 1 < ρ) {a b : ℕ} (hb : 0 < b)
    (h : Q ^ b ≤ ρ ^ a) : Real.log Q / Real.log ρ ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog := Real.log_le_log (pow_pos hQ b) h
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_le_iff₀ (Real.log_pos hρ), div_mul_eq_mul_div, le_div_iff₀ hb']
  linarith

/-- **Completely effective sub-9 two-log measure (zero PNT).**
For all `S` and all `K ≥ 1`,
`|S log 2 - K log 3| ≥ e^{-3·10^{12}} / K^{8.84}`.
Ingredients: the Sylvester-30030 bound `lcm(1..n) ≤ e^{2·10^{11}} (57/20)^n` and the degree-72
Rhin-type kernel (`Q = 8594·10^{147}`, `ρ = 1217·10^{14}`, `log Q / log ρ ≈ 8.8342`). -/
theorem two_log_power_bound_effective_sub_nine (S K : ℕ) (hk : 0 < K) :
    1 / (Real.exp (3 * 10 ^ 12) * (K : ℝ) ^ (221 / 25 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hexp20 : (20 : ℝ) ≤ Real.exp (3 * 10 ^ 12) := by
    have := Real.add_one_le_exp (3 * 10 ^ 12 : ℝ)
    linarith [show (20 : ℝ) ≤ 3 * 10 ^ 12 + 1 by norm_num]
  apply two_log_power_transfer_8912
    (F := fun k => 1 / (Real.exp (3 * 10 ^ 12) * (k : ℝ) ^ (221 / 25 : ℝ))) _ _ S K hk
  · intro k hk'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (221 / 25 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    apply one_div_le_one_div_of_le (by norm_num)
    exact hexp20.trans (le_mul_of_one_le_right (Real.exp_pos _).le h1)
  · intro m n k hm hn hmn
    have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (2 * 10 ^ 11) := ⟨_, rfl⟩
    have hc1 : 1 ≤ c := by rw [hc]; exact Real.one_le_exp (by positivity)
    have hlcm : ∀ n, (Nat.lcmUpto n : ℝ) ≤ c * (57 / 20 : ℝ) ^ n := by
      rw [hc]; exact lcmUpto_le_sylvester30030
    let Q : ℝ := 8594 * 10 ^ 147
    let ρ : ℝ := 1217 * 10 ^ 14
    let μ := Real.log Q / Real.log ρ
    have hμ : μ ≤ 221 / 25 :=
      (log_ratio_le (a := 221) (b := 25) (by norm_num [Q]) (by norm_num [ρ]) (by norm_num)
        (by norm_num [Q, ρ])).trans_eq (by norm_num)
    have hstep := two_log_of_lcm_bound_rw (C := c) (L := 57 / 20) (Q := Q) (ρ := ρ)
      (by positivity) (by norm_num) (by norm_num [Q]) (by norm_num [ρ]) hlcm
      (by rw [rwWeight_cast]; norm_num [Q]) (by norm_num [ρ]) hm hn hmn
    refine le_trans ?_ hstep
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hE1 : (1 : ℝ) ≤ 2 * (9 * c * (57 / 20 : ℝ) ^ 2) := by nlinarith
    have hmax : max (1 : ℝ) (2 * (9 * c * (57 / 20 : ℝ) ^ 2)) = 2 * (9 * c * (57 / 20) ^ 2) :=
      max_eq_right hE1
    have hU : (max (1 : ℝ) (2 * (9 * c * (57 / 20 : ℝ) ^ 2))) ^ μ ≤
        (2 * (9 * c * (57 / 20 : ℝ) ^ 2)) ^ 9 := by
      rw [hmax, ← Real.rpow_natCast _ 9]
      exact Real.rpow_le_rpow_of_exponent_le hE1 (hμ.trans (by norm_num))
    have hKpow : (k : ℝ) ^ μ ≤ (k : ℝ) ^ (221 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 hμ
    have hconst : 2 * (190 * c * (57 / 20 : ℝ) ^ 2) * Q * (2 * (9 * c * (57 / 20 : ℝ) ^ 2)) ^ 9 ≤
        Real.exp (3 * 10 ^ 12) := by
      have e : 2 * (190 * c * (57 / 20 : ℝ) ^ 2) * Q * (2 * (9 * c * (57 / 20 : ℝ) ^ 2)) ^ 9 =
          (380 * 18 ^ 9 * (57 / 20 : ℝ) ^ 20 * Q) * c ^ 10 := by ring
      have h2 : (380 * 18 ^ 9 * (57 / 20 : ℝ) ^ 20 * Q) ≤ 16 ^ 150 := by norm_num [Q]
      have h3 : (16 : ℝ) ^ 150 ≤ Real.exp 600 := by
        have h := Real.exp_one_gt_d9
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
        have h16 : (16 : ℝ) ≤ Real.exp 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc (16 : ℝ) ^ 150 ≤ (Real.exp 4) ^ 150 := pow_le_pow_left₀ (by norm_num) h16 150
          _ = Real.exp 600 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : c ^ 10 = Real.exp (2 * 10 ^ 12) := by
        rw [hc, ← Real.exp_nat_mul]; norm_num
      rw [e, h4]
      calc (380 * 18 ^ 9 * (57 / 20 : ℝ) ^ 20 * Q) * Real.exp (2 * 10 ^ 12)
          ≤ Real.exp 600 * Real.exp (2 * 10 ^ 12) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
        _ = Real.exp (600 + 2 * 10 ^ 12) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (3 * 10 ^ 12) := Real.exp_le_exp.mpr (by norm_num)
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hU (by positivity)).trans hconst) hKpow
      (by positivity) (by positivity)

/-- **First completely effective single-digit unconditional two-log bound (all heights):**
`|S log 2 - K log 3| ≥ e^{-3·10^{12}} / K^9` for all `S` and all `K ≥ 1`
(zero PNT; T11's effective exponent was `11`, its `K^9` needed Mathlib's Weak PNT). -/
theorem two_log_power_bound_nine_effective (S K : ℕ) (hk : 0 < K) :
    1 / (Real.exp (3 * 10 ^ 12) * (K : ℝ) ^ 9) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  refine le_trans ?_ (two_log_power_bound_effective_sub_nine S K hk)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hpow : (K : ℝ) ^ (221 / 25 : ℝ) ≤ (K : ℝ) ^ 9 := by
    rw [← Real.rpow_natCast _ 9]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have hpos : (0 : ℝ) < (K : ℝ) ^ (221 / 25 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  exact one_div_le_one_div_of_le (mul_pos (Real.exp_pos _) hpos)
    (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)

open Collatz.Wave3.TwoSidedCycles in
/-- The effective exponent-9 linear-form bound packaged for the circuit-chain filters. -/
theorem sharp_linearFormBound_nine_effective :
    LinearFormBound (fun k => 1 / (Real.exp (3 * 10 ^ 12) * (k : ℝ) ^ 9)) := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 from hg)] using
    two_log_power_bound_nine_effective S K hk

/-- **Effective irrationality measure of `log₂ 3`:** `μ(log 3 / log 2) ≤ 10` with a completely
explicit constant, `|log 3 / log 2 - S / K| ≥ e^{-3·10^{12}} / K^{10}`. -/
theorem log_two_three_irrationality_measure_ten (S K : ℕ) (hk : 0 < K) :
    1 / (Real.exp (3 * 10 ^ 12) * (K : ℝ) ^ 10) ≤ |Real.log 3 / Real.log 2 - (S : ℝ) / K| := by
  have h := two_log_power_bound_nine_effective S K hk
  have hK : (0 : ℝ) < K := by exact_mod_cast hk
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hid : Real.log 3 / Real.log 2 - (S : ℝ) / K =
      -((S : ℝ) * Real.log 2 - K * Real.log 3) / (K * Real.log 2) := by
    field_simp; ring
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos hK h2)]
  rw [le_div_iff₀ (mul_pos hK h2)]
  have hE : 0 < Real.exp (3 * 10 ^ 12) := Real.exp_pos _
  calc 1 / (Real.exp (3 * 10 ^ 12) * (K : ℝ) ^ 10) * (K * Real.log 2)
      = 1 / (Real.exp (3 * 10 ^ 12) * (K : ℝ) ^ 9) * Real.log 2 := by
        field_simp
    _ ≤ 1 / (Real.exp (3 * 10 ^ 12) * (K : ℝ) ^ 9) * 1 :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
    _ ≤ _ := by rw [mul_one]; exact h

/-- **Practical-constant effective bound from T11's `lcm(1..n) ≤ 2.9^n`:**
`|S log 2 - K log 3| ≥ 10^{-176} / K^{9.2}` for all `K ≥ 1`
(T11: `10^{-33} / K^{10.667}`), using only the new kernel (`log Q / log ρ ≈ 9.1574`). -/
theorem two_log_power_bound_fortysix_fifths (S K : ℕ) (hk : 0 < K) :
    1 / ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  apply two_log_power_transfer_8912
    (F := fun k => 1 / ((10 : ℝ) ^ 176 * (k : ℝ) ^ (46 / 5 : ℝ))) _ _ S K hk
  · intro k hk'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have hrpow : (1 : ℝ) ≤ (k : ℝ) ^ (46 / 5 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (20 : ℝ) ≤ 10 ^ 176).trans
      (le_mul_of_one_le_right (by positivity) hrpow)
  · intro m n k hm hn hmn
    have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    let Q : ℝ := 3007 * 10 ^ 148
    let ρ : ℝ := 3481 * 10 ^ 13
    let μ := Real.log Q / Real.log ρ
    have hμ : μ ≤ 46 / 5 :=
      (log_ratio_le (a := 46) (b := 5) (by norm_num [Q]) (by norm_num [ρ]) (by norm_num)
        (by norm_num [Q, ρ])).trans_eq (by norm_num)
    have hstep := two_log_of_lcm_bound_rw (C := 1) (L := 29 / 10) (Q := Q) (ρ := ρ)
      (by norm_num) (by norm_num) (by norm_num [Q]) (by norm_num [ρ])
      (fun r => by simpa only [one_mul] using lcmUpto_le_sharp r)
      (by rw [rwWeight_cast]; norm_num [Q]) (by norm_num [ρ]) hm hn hmn
    refine le_trans ?_ hstep
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hmax_le : max (1 : ℝ) (2 * (9 * 1 * (29 / 10 : ℝ) ^ 2)) ≤ 152 := by
      apply max_le <;> norm_num
    have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) (2 * (9 * 1 * (29 / 10 : ℝ) ^ 2)) := le_max_left _ _
    have hU : (max (1 : ℝ) (2 * (9 * 1 * (29 / 10 : ℝ) ^ 2))) ^ μ ≤ (152 : ℝ) ^ (46 / 5 : ℝ) := by
      calc (max (1 : ℝ) (2 * (9 * 1 * (29 / 10 : ℝ) ^ 2))) ^ μ
          ≤ (max (1 : ℝ) (2 * (9 * 1 * (29 / 10 : ℝ) ^ 2))) ^ (46 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hmax1 hμ
        _ ≤ (152 : ℝ) ^ (46 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hmax_le (by norm_num)
    have hKpow : (k : ℝ) ^ μ ≤ (k : ℝ) ^ (46 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 hμ
    have hc : 2 * (190 * 1 * (29 / 10 : ℝ) ^ 2) * Q * (152 : ℝ) ^ (46 / 5 : ℝ) ≤
        (10 : ℝ) ^ 176 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity)
      rw [mul_pow, ← Real.rpow_natCast ((152 : ℝ) ^ (46 / 5 : ℝ)) 5,
        ← Real.rpow_mul (by norm_num)]
      have h46 : (46 / 5 : ℝ) * (5 : ℕ) = (46 : ℕ) := by norm_num
      rw [h46, Real.rpow_natCast]
      norm_num [Q]
    have hc' : 2 * (190 * 1 * (29 / 10 : ℝ) ^ 2) * Q *
        (max (1 : ℝ) (2 * (9 * 1 * (29 / 10 : ℝ) ^ 2))) ^ μ ≤ (10 : ℝ) ^ 176 :=
      (mul_le_mul_of_nonneg_left hU (by positivity)).trans hc
    exact mul_le_mul hc' hKpow (by positivity) (by positivity)

set_option maxRecDepth 8000 in
/-- **Unconditional Weak-PNT two-log bound with exponent `8.1`** (`μ ≈ 8.0599`; T11: `9`):
`∃ C > 0, ∀ S, ∀ K ≥ 1, |S log 2 - K log 3| ≥ C / K^{8.1}`. -/
theorem two_log_power_bound_eightyone_tenths_pnt :
    ∃ C : ℝ, 0 < C ∧ ∀ S K : ℕ, 0 < K →
      C / (K : ℝ) ^ (81 / 10 : ℝ) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have h := Nat.tendsto_log_lcmUpto_div_atTop
  have hlog272 : (1 : ℝ) < Real.log (272 / 100) := by
    have he := Real.exp_one_lt_d9
    have hlt : Real.exp 1 < (272 / 100 : ℝ) := by linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const hlog272)
  have hex : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ C₀ * (272 / 100 : ℝ) ^ n := by
    refine ⟨(Nat.lcmUpto N : ℝ), by exact_mod_cast Nat.lcmUpto_pos N, fun n => ?_⟩
    by_cases hn : N ≤ n
    · by_cases hn0 : n = 0
      · subst hn0; simp [Nat.lcmUpto]; exact_mod_cast Nat.lcmUpto_pos N
      · have hlt := (div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn0 : (0 : ℝ) < n)).mp
          (hN n hn)
        have hle : (Nat.lcmUpto n : ℝ) ≤ (272 / 100 : ℝ) ^ n := by
          apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos n) (by positivity)).mp
          rw [Real.log_pow]; linarith
        exact hle.trans (le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.lcmUpto_pos N))
    · have hmono : Nat.lcmUpto n ≤ Nat.lcmUpto N :=
        Nat.le_of_dvd (Nat.lcmUpto_pos N) (Nat.lcmUpto_dvd_lcmUpto (by omega))
      exact (by exact_mod_cast hmono : (Nat.lcmUpto n : ℝ) ≤ Nat.lcmUpto N).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  obtain ⟨C₀, hC0_1, hlcm⟩ := hex
  let Q : ℝ := 2981 * 10 ^ 146
  let ρ : ℝ := 3511 * 10 ^ 15
  let μ := Real.log Q / Real.log ρ
  have hμ : μ ≤ 81 / 10 :=
    (log_ratio_le (a := 81) (b := 10) (by norm_num [Q]) (by norm_num [ρ]) (by norm_num)
      (by norm_num [Q, ρ])).trans_eq (by norm_num)
  let L : ℝ := 272 / 100
  let U : ℝ := max 1 (2 * (9 * C₀ * L ^ 2))
  let C := min (1 / 20) (1 / (2 * (190 * C₀ * L ^ 2) * Q * U ^ (81 / 10 : ℝ)))
  have hU1 : (1 : ℝ) ≤ U := le_max_left _ _
  have hC0pos : 0 < C₀ := by linarith
  have hQpos : (0 : ℝ) < Q := by norm_num [Q]
  have hLpos : (0 : ℝ) < L := by norm_num [L]
  have hUr : 0 < U ^ (81 / 10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hden : 0 < 2 * (190 * C₀ * L ^ 2) * Q * U ^ (81 / 10 : ℝ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hC0pos)
      (pow_pos hLpos 2))) hQpos) hUr
  have hCpos : 0 < C := lt_min (by norm_num) (one_div_pos.mpr hden)
  refine ⟨C, hCpos, fun S K hk => ?_⟩
  apply two_log_power_transfer_8912 (F := fun k => C / (k : ℝ) ^ (81 / 10 : ℝ)) _ _ S K hk
  · intro k hk'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (81 / 10 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    exact (div_le_self hCpos.le h1).trans (min_le_left _ _)
  · intro m n k hm hn hmn
    have hstep := two_log_of_lcm_bound_rw (C := C₀) (L := L) (Q := Q) (ρ := ρ)
      (by linarith) (by norm_num [L]) (by norm_num [Q]) (by norm_num [ρ]) hlcm
      (by rw [rwWeight_cast]; norm_num [L, Q]) (by norm_num [L, ρ]) hm hn hmn
    refine le_trans ?_ hstep
    have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hUμ : U ^ μ ≤ U ^ (81 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1 hμ
    have hK : (k : ℝ) ^ μ ≤ (k : ℝ) ^ (81 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 hμ
    have hUpos : 0 < U ^ μ := Real.rpow_pos_of_pos (by linarith) _
    have hKpos : 0 < (k : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) _
    have hk0 : (0 : ℝ) < k := by linarith
    have hkr : 0 < (k : ℝ) ^ (81 / 10 : ℝ) := Real.rpow_pos_of_pos hk0 _
    have hden' : 0 < 2 * (190 * C₀ * L ^ 2) * Q * U ^ μ :=
      mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hC0pos)
        (pow_pos hLpos 2))) hQpos) hUpos
    rw [Real.rpow_neg hk0.le, ← div_eq_mul_inv, div_div]
    calc C / (k : ℝ) ^ (81 / 10 : ℝ)
        ≤ (1 / (2 * (190 * C₀ * L ^ 2) * Q * U ^ (81 / 10 : ℝ))) / (k : ℝ) ^ (81 / 10 : ℝ) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hkr.le
      _ = 1 / (2 * (190 * C₀ * L ^ 2) * Q * U ^ (81 / 10 : ℝ) * (k : ℝ) ^ (81 / 10 : ℝ)) := by
          rw [div_div]
      _ ≤ 1 / (2 * (190 * C₀ * L ^ 2) * Q * U ^ μ * (k : ℝ) ^ μ) := by
          apply one_div_le_one_div_of_le (mul_pos hden' hKpos)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hUμ
            (mul_pos (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hC0pos)
              (pow_pos hLpos 2))) hQpos).le) hK hKpos.le hden.le

/-- **Sharper effective Kummer common-divisor growth for the `(5 : 4)` Padé rows** from the
Sylvester-30030 LCM bounds: growth base `4.18` (T11: `3.325`).  The moving-shift exponent `7`
would need base `≥ 5.2966` (`u = 5.0976 L`, `u^6 ≥ 9^9`), which no Sylvester-type bound reaches. -/
theorem pade54_divisor_growth_sylvester30030 (r : ℕ) :
    (209 / 50 : ℝ) ^ r ≤ Real.exp (4 * 10 ^ 11 + 1) * (pade54DivisorEff r : ℝ) := by
  have hE : 0 < Real.exp (2 * 10 ^ 11) := Real.exp_pos _
  have hsplit : Real.exp (4 * 10 ^ 11 + 1) =
      Real.exp (2 * 10 ^ 11) * Real.exp (2 * 10 ^ 11) * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : (1 : ℝ) ≤ Real.exp (4 * 10 ^ 11 + 1) := Real.one_le_exp (by positivity)
    simpa [pade54DivisorEff] using this
  have hup := lcmUpto_le_sylvester30030 (5 * r)
  have hlo := lcmUpto_ge_sylvester30030 (7 * r - 1)
  have pr : (0 : ℝ) < Nat.lcmUpto (5 * r) := by exact_mod_cast Nat.lcmUpto_pos (5 * r)
  have heq : (Nat.lcmUpto (7 * r - 1) : ℝ) = (pade54DivisorEff r : ℝ) * Nat.lcmUpto (5 * r) := by
    unfold pade54DivisorEff
    rw [ite_eq_right hr.ne']
    exact_mod_cast (Nat.div_mul_cancel
      (Nat.lcmUpto_dvd_lcmUpto (show 5 * r ≤ 7 * r - 1 by omega))).symm
  have he1 : (324 / 125 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hpow : (209 / 50 : ℝ) ^ r * (57 / 20 : ℝ) ^ (5 * r) ≤
      Real.exp 1 * (324 / 125 : ℝ) ^ (7 * r - 1) := by
    have h1 : (209 / 50 : ℝ) * (57 / 20) ^ 5 ≤ (324 / 125) ^ 7 := by norm_num
    have h7 : (324 / 125 : ℝ) ^ (7 * r) = (324 / 125 : ℝ) * (324 / 125 : ℝ) ^ (7 * r - 1) := by
      have : 7 * r = (7 * r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    calc (209 / 50 : ℝ) ^ r * (57 / 20 : ℝ) ^ (5 * r)
        = ((209 / 50 : ℝ) * (57 / 20) ^ 5) ^ r := by rw [pow_mul, ← mul_pow]
      _ ≤ ((324 / 125 : ℝ) ^ 7) ^ r := pow_le_pow_left₀ (by norm_num) h1 r
      _ = (324 / 125 : ℝ) * (324 / 125 : ℝ) ^ (7 * r - 1) := by rw [← pow_mul, h7]
      _ ≤ Real.exp 1 * (324 / 125 : ℝ) ^ (7 * r - 1) :=
        mul_le_mul_of_nonneg_right he1 (by positivity)
  apply le_of_mul_le_mul_right (a := (Nat.lcmUpto (5 * r) : ℝ)) _ pr
  calc (209 / 50 : ℝ) ^ r * Nat.lcmUpto (5 * r)
      ≤ (209 / 50 : ℝ) ^ r * (Real.exp (2 * 10 ^ 11) * (57 / 20 : ℝ) ^ (5 * r)) := by gcongr
    _ = Real.exp (2 * 10 ^ 11) * ((209 / 50 : ℝ) ^ r * (57 / 20 : ℝ) ^ (5 * r)) := by ring
    _ ≤ Real.exp (2 * 10 ^ 11) * (Real.exp 1 * (324 / 125 : ℝ) ^ (7 * r - 1)) := by gcongr
    _ ≤ Real.exp (2 * 10 ^ 11) *
          (Real.exp 1 * (Real.exp (2 * 10 ^ 11) * (Nat.lcmUpto (7 * r - 1) : ℝ))) := by gcongr
    _ = Real.exp (4 * 10 ^ 11 + 1) * (pade54DivisorEff r : ℝ) * Nat.lcmUpto (5 * r) := by
        rw [heq, hsplit]; ring

end Results

/-! ## Section 4: Kummer–Lucas (Frobenius) prime-cancellation criterion -/

section KummerLucas

open Polynomial

/-- `P` splits modulo `p` as `R(X) · G(X^p)` with `deg R ≤ d` (a *Frobenius split*). -/
def FrobeniusSplit (p : ℕ) (P : ℤ[X]) (d : ℕ) : Prop :=
  ∃ R G : (ZMod p)[X],
    P.map (Int.castRingHom (ZMod p)) = R * expand (ZMod p) p G ∧ R.natDegree ≤ d

/-- Frobenius splits multiply, adding the degree budgets. -/
theorem FrobeniusSplit.mul {p : ℕ} {P₁ P₂ : ℤ[X]} {d₁ d₂ : ℕ}
    (h₁ : FrobeniusSplit p P₁ d₁) (h₂ : FrobeniusSplit p P₂ d₂) :
    FrobeniusSplit p (P₁ * P₂) (d₁ + d₂) := by
  obtain ⟨R₁, G₁, e₁, hd₁⟩ := h₁
  obtain ⟨R₂, G₂, e₂, hd₂⟩ := h₂
  refine ⟨R₁ * R₂, G₁ * G₂, ?_, natDegree_mul_le.trans (Nat.add_le_add hd₁ hd₂)⟩
  rw [Polynomial.map_mul, e₁, e₂, map_mul]
  ring

/-- Lucas/Frobenius: `(bX - a)^m ≡ (bX - a)^{m mod p} · ((bX - a)^{⌊m/p⌋})(X^p) (mod p)`. -/
theorem FrobeniusSplit.linear_pow (p : ℕ) [Fact p.Prime] (a b : ℤ) (m : ℕ) :
    FrobeniusSplit p ((C b * X - C a) ^ m) (m % p) := by
  set ℓ : (ZMod p)[X] := (C b * X - C a : ℤ[X]).map (Int.castRingHom (ZMod p)) with hℓ
  have hdeg : ℓ.natDegree ≤ 1 := by
    refine (natDegree_map_le).trans ?_
    rw [natDegree_sub_C]
    exact (natDegree_C_mul_le b X).trans natDegree_X_le
  refine ⟨ℓ ^ (m % p), ℓ ^ (m / p), ?_, ?_⟩
  · rw [Polynomial.map_pow, ← hℓ, map_pow, ZMod.expand_card, ← pow_mul, ← pow_add,
      Nat.mod_add_div]
  · calc (ℓ ^ (m % p)).natDegree ≤ (m % p) * ℓ.natDegree := natDegree_pow_le
      _ ≤ (m % p) * 1 := Nat.mul_le_mul_left _ hdeg
      _ = m % p := Nat.mul_one _

/-- **Kummer–Lucas prime-cancellation criterion for Laurent integrals.**
If `P ≡ R(X) G(X^p) (mod p)` with `deg R < N mod p`, then `p` divides every coefficient
`P.coeff j` with `j ≡ N (mod p)`: the prime `p` cancels from the denominators `j - N` of
`∫ P(x) x^{-N-1} dx`.  For `P = ∏ (b_i X - a_i)^{m_i}` the hypothesis is
`Σ (m_i mod p) < N mod p`. -/
theorem FrobeniusSplit.coeff_dvd {p : ℕ} [Fact p.Prime] {P : ℤ[X]} {d N j : ℕ}
    (h : FrobeniusSplit p P d) (hd : d < N % p) (hj : j % p = N % p) :
    (p : ℤ) ∣ P.coeff j := by
  obtain ⟨R, G, e, hR⟩ := h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc : ((P.coeff j : ℤ) : ZMod p) = (P.map (Int.castRingHom (ZMod p))).coeff j := by
    rw [coeff_map]; rfl
  rw [hc, e, coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases hx1 : R.natDegree < x.1
  · rw [coeff_eq_zero_of_natDegree_lt hx1, zero_mul]
  · have hx1' : x.1 < N % p := lt_of_le_of_lt (le_trans (not_lt.mp hx1) hR) hd
    rw [coeff_expand hp]
    split_ifs with hdvd
    · exfalso
      obtain ⟨t, ht⟩ := hdvd
      have hlt : x.1 < p := hx1'.trans (Nat.mod_lt _ hp)
      have : j % p = x.1 := by
        rw [← hsum, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      omega
    · rw [mul_zero]

/-- Two-factor instance: if `(m₁ mod p) + (m₂ mod p) < N mod p`, then `p` divides the
coefficient of `X^j` in `(b₁X - a₁)^{m₁} (b₂X - a₂)^{m₂}` for every `j ≡ N (mod p)`. -/
theorem kummer_lucas_two_factor (p : ℕ) [Fact p.Prime] (a₁ b₁ a₂ b₂ : ℤ) {m₁ m₂ N j : ℕ}
    (hd : m₁ % p + m₂ % p < N % p) (hj : j % p = N % p) :
    (p : ℤ) ∣ ((C b₁ * X - C a₁) ^ m₁ * (C b₂ * X - C a₂) ^ m₂ : ℤ[X]).coeff j :=
  ((FrobeniusSplit.linear_pow p a₁ b₁ m₁).mul (FrobeniusSplit.linear_pow p a₂ b₂ m₂)).coeff_dvd
    hd hj

end KummerLucas

end Collatz.Theory.RhinWuTwoLogAndHermitePade

/-! ## Axiom audit -/

#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.sylvester_profile_dvd
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.sylvester_profile_log
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.logEnv_one_le
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.logEnv_mono
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.sylvConstant_bounds
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.psi_le_sylvester30030
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.psi_ge_sylvester30030
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.lcmUpto_le_sylvester30030
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.lcmUpto_ge_sylvester30030
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.alternating_mul_linear
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.alternating_mul_linear_pow
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.weighted_coeff_mul_linear
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.weighted_coeff_mul_linear_pow
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.rwPolynomial_alternating
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.rwNumerator_rescale
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.rwWeight_pos
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.rwPolynomial_weighted
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.rwCoeff_opposite_sign
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.rwKernel_abs_le
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.rw_two_row_approximants
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_transfer_8912
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_of_lcm_bound_rw
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_bound_effective_sub_nine
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_bound_nine_effective
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.sharp_linearFormBound_nine_effective
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.log_two_three_irrationality_measure_ten
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_bound_fortysix_fifths
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_bound_eightyone_tenths_pnt
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.pade54_divisor_growth_sylvester30030
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.FrobeniusSplit.mul
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.FrobeniusSplit.linear_pow
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.FrobeniusSplit.coeff_dvd
#print axioms Collatz.Theory.RhinWuTwoLogAndHermitePade.kummer_lucas_two_factor
