import Collatz.Theory.EffectiveLinearFormsAndPade
import Collatz.Theory.InterpolationDeterminantTwoLogs

/-!
# Theory Track T14: symmetric moving shift, sharper unit-constant Sylvester, three-log determinants

Everything here is completely effective and uses no Prime Number Theorem.

## Section 1 — the two-sided moving shift at exponent `7`

* `sunit_block_cap`: the two adjacent `(5:4)` Padé rows of T11/T13 bound the common block
  exponent `r` of *any* pair `3^k d`, `2^m e` at distance at most `M`, whatever the sign of the
  difference. No mirrored rows are needed.
* `symmetric_sunit_gap_pow_seven`, `symmetric_sunit_gap_pow_seven_abs`:
  `max (3^k d) (2^m e) ≤ 2^400 M^7` whenever `|3^k d - 2^m e|, d, e ≤ M`.
* `moving_shift_effective_pow_seven_down`: the mirrored case `3^k d = 2^m e + D` of T13's
  `moving_shift_effective_pow_seven`.
* `inhomogeneous_three_log_two_sided`: `|m log 2 + log e - k log 3 - log d|^7 ≥ 1 / (2^400 X^6)`
  for `X = max (3^k d) (2^m e)`, both signs.

## Section 2 — unit-constant Sylvester-30030 bounds at `2.85` and `2.5968`

* `log_factorial_div_sharp`: Stirling for `⌊n/d⌋!` with the exact `(1/2 - {n/d}) log n` term.
* `lcmUpto_le_unit_sharp`: `lcm(1..n) ≤ (57/20)^n` for all `n` (T13: `2.86^n`).
* `lcmUpto_ge_unit_sharp`: `(1623/625)^n ≤ lcm(1..n)` for `n ≥ 223` (T13: `2.588^n` for
  `n ≥ 101`), with the lossy forms `lcmUpto_ge_unit_sharp_of_ge`, `lcmUpto_ge_unit_sharp_all`.
* `psi_le_unit_sharp`, `psi_ge_unit_sharp`: the Chebyshev forms.

## Section 3 — usable two-logarithm measures at exponent `8.84`

* `two_log_power_bound_884`: `|S log 2 - K log 3| ≥ 1 / (10^174 K^8.84)` (T13: `10^-177 K^-8.91`).
* `two_log_power_bound_889`: `|S log 2 - K log 3| ≥ log (4/3) / K^8.89` for all `K ≥ 1`.
* `twoLogFloorSharp`, `twoLogFloorSharp_linearFormBound`,
  `log_two_three_irrationality_measure_989`.

## Section 4 — moving-shift exponent `6.8 < 7`

* `kummerDivisor_growth_sharp`: `5.94^r ≤ 2^27 kummerDivisor r` (T13: `(16/3)^r`).
* `symmetric_sunit_gap_frac`: `max (3^k d) (2^m e)^5 ≤ 2^2083 M^34`, with the one-sided forms
  `moving_shift_effective_frac_up`, `moving_shift_effective_frac_down`.
* `twoCircuit_effective_frac`, `multiCircuit_effective_frac`: circuit slope `2.4261`.

## Section 5 — keyed Schwarz lemma for interpolation determinants in several variables

* `det_keyed_mode_sums_le`, `det_keyed_series_add_error_le`: determinants of rows expanded in
  modes labelled by keys of a weight function; at most `N T` keys below weight `T`.
* `schwarzExponent₂`, `det_exp_polynomial_two_var_add_error_le`: the two-variable
  exponential-polynomial case, gaining `q ^ ∑_{T ≤ W} (n - T (T + 1) / 2)`.

## Section 6 — the three-logarithm determinant

* `threeLogMatrix`, `threeLog_factorization`, `threeLog_entry_error`: the matrix for
  `Λ = b₁ log α₁ + b₂ log α₂ + b₃ log α₃` and its exact splitting along `Λ`.
* `det_liouville_of_column_denominators`, `threeLog_liouville`: exact Liouville lower bounds.
* `three_log_of_nonvanishing_det`: the conditional lower bound `|Λ| > q^W b₃ / (2 L R₃)`.
* `ThreeLogZeroEstimate`, `threeLog_minor_of_zero_estimate`, `three_log_of_zero_estimate`,
  `three_log_collatz_of_zero_estimate`: the same bound with the polynomial zero estimate as
  the only non-numerical hypothesis.
* `threeLogZeroEstimate_of_large_grid`: the zero estimate proved on grids with
  `K₁ L ≤ R₁ + 1`, `K₂ ≤ R₂ + 1` — too large for the analytic budget, which is the gap left
  for T15.
-/

namespace Collatz.Theory.SymmetricPadeAndThreeVarDet

open Finset

/-! ## Section 1: the two-sided (symmetric) moving shift -/

section SymmetricShift

open Collatz.Theory.EffectiveLinearFormsAndPade

/-- Block decomposition for a pair `3^k d`, `2^m e` at distance at most `M`: both are multiples of
`(3^18)^r`, `(2^27)^r`, and both are at most `(3^18)^r · 2^28 M`. -/
private theorem factor_blocks_two_sided {k m d e M : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdM : d ≤ M) (heM : e ≤ M)
    (h1 : 3 ^ k * d ≤ 2 ^ m * e + M) (h2 : 2 ^ m * e ≤ 3 ^ k * d + M) :
    ∃ r a b : ℕ, 0 < a ∧ 0 < b ∧ 3 ^ k * d = 387420489 ^ r * a ∧
      2 ^ m * e = 134217728 ^ r * b ∧
      3 ^ k * d ≤ 387420489 ^ r * (2 ^ 27 * M) + M ∧
      2 ^ m * e ≤ 387420489 ^ r * (2 ^ 27 * M) + M := by
  let r := min (k / 18) (m / 27)
  let a := 3 ^ (k - 18 * r) * d
  let b := 2 ^ (m - 27 * r) * e
  have ha : 0 < a := Nat.mul_pos (by positivity) hd
  have hb : 0 < b := Nat.mul_pos (by positivity) he
  have rk : r ≤ k / 18 := min_le_left _ _
  have rm : r ≤ m / 27 := min_le_right _ _
  have ht' : 3 ^ k * d = 387420489 ^ r * a := by
    calc 3 ^ k * d = (3 ^ 18) ^ r * (3 ^ (k - 18 * r) * d) := by
          rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by norm_num [a]
  have hV' : 2 ^ m * e = 134217728 ^ r * b := by
    calc 2 ^ m * e = (2 ^ 27) ^ r * (2 ^ (m - 27 * r) * e) := by
          rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = _ := by norm_num [b]
  refine ⟨r, a, b, ha, hb, ht', hV', ?_⟩
  rcases le_total (k / 18) (m / 27) with hk | hm
  · have r' : r = k / 18 := min_eq_left hk
    have ha' : a ≤ 2 ^ 27 * M := Nat.mul_le_mul
      ((Nat.pow_le_pow_right (n := 3) (by decide) (show k - 18 * r ≤ 17 by omega)).trans
        (by decide)) hdM
    have ht : 3 ^ k * d ≤ 387420489 ^ r * (2 ^ 27 * M) := by
      rw [ht']; exact Nat.mul_le_mul_left _ ha'
    exact ⟨by omega, by omega⟩
  · have r' : r = m / 27 := min_eq_right hm
    have hb' : b ≤ 2 ^ 27 * M := Nat.mul_le_mul
      ((Nat.pow_le_pow_right (n := 2) (by decide) (show m - 27 * r ≤ 26 by omega)).trans
        (by decide)) heM
    have hV : 2 ^ m * e ≤ 387420489 ^ r * (2 ^ 27 * M) := by
      rw [hV']; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hb'
    exact ⟨by omega, by omega⟩

/-- **Sign-free block cap.**  For any common divisor `G r` of the unsigned `Q`-coefficients of the
`(5:4)` rows with growth `L^r ≤ 2^N G r`, and any pair `3^k d ≠ 2^m e` whose distance and whose
cofactors are at most `M`, the block count `r` satisfies `u^r ≤ 2^(40+N) M`, while both numbers
are at most `(3^18)^r · 2^28 M`.  The sign of `3^k d - 2^m e` is never used: the same two adjacent
rows serve both directions. -/
theorem sunit_block_cap {G : ℕ → ℕ} {L u : ℝ} {N : ℕ}
    (hL : 0 < L) (hu : 0 ≤ u)
    (h1 : u * 76000000 ≤ L * 387420489) (h2 : u * 22800000 ≤ L * 134217728)
    (growth : ∀ r, 1 ≤ r → L ^ r ≤ (2 : ℝ) ^ N * G r)
    (hdiv : ∀ r n b j, 1 ≤ r → n ≤ 5 * r → b ≤ 4 * r → 14 * r - 1 ≤ 2 * n + b + 1 → j ≤ n →
      G r ∣ (b + j).choose j * (2 * n - j).choose n)
    {k m d e M : ℕ} (hd : 0 < d) (he : 0 < e) (hdM : d ≤ M) (heM : e ≤ M)
    (hM1 : 3 ^ k * d ≤ 2 ^ m * e + M) (hM2 : 2 ^ m * e ≤ 3 ^ k * d + M) :
    ∃ r : ℕ, ((3 ^ k * d : ℕ) : ℝ) ≤ 387420489 ^ r * (2 ^ 28 * (M : ℝ)) ∧
      ((2 ^ m * e : ℕ) : ℝ) ≤ 387420489 ^ r * (2 ^ 28 * (M : ℝ)) ∧
      u ^ r ≤ (2 : ℝ) ^ (40 + N) * M := by
  obtain ⟨r, a, b, ha, hb, ht', hV', hts, hVs⟩ := factor_blocks_two_sided hd he hdM heM hM1 hM2
  have hM : 1 ≤ M := hd.trans_le hdM
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hTr : (1 : ℝ) ≤ 387420489 ^ r := one_le_pow₀ (by norm_num)
  have hpad : (M : ℝ) ≤ 387420489 ^ r * (2 ^ 27 * (M : ℝ)) := by
    have : (M : ℝ) ≤ 2 ^ 27 * (M : ℝ) := by nlinarith
    exact this.trans (le_mul_of_one_le_left (by positivity) hTr)
  have hts' : ((3 ^ k * d : ℕ) : ℝ) ≤ 387420489 ^ r * (2 ^ 27 * (M : ℝ)) + M := by
    exact_mod_cast hts
  have hVs' : ((2 ^ m * e : ℕ) : ℝ) ≤ 387420489 ^ r * (2 ^ 27 * (M : ℝ)) + M := by
    exact_mod_cast hVs
  have hdouble : 387420489 ^ r * (2 ^ 27 * (M : ℝ)) + M ≤ 387420489 ^ r * (2 ^ 28 * (M : ℝ)) := by
    have e : (387420489 : ℝ) ^ r * (2 ^ 28 * (M : ℝ)) =
        387420489 ^ r * (2 ^ 27 * (M : ℝ)) + 387420489 ^ r * (2 ^ 27 * (M : ℝ)) := by ring
    rw [e]; linarith
  refine ⟨r, hts'.trans hdouble, hVs'.trans hdouble, ?_⟩
  by_cases hr : r = 0
  · rw [hr, pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hm
  obtain ⟨P, Q, E, hn, hE, hQ, he'⟩ :=
    pade54_row_separation_of_Q_divisor hdiv r a b (by omega) ha hb
  -- the signed shift
  set Dz : ℤ := (134217728 : ℤ) ^ r * b - 387420489 ^ r * a with hDz
  have hDabs : |Dz| ≤ (M : ℤ) := by
    have e1 : ((3 ^ k * d : ℕ) : ℤ) = 387420489 ^ r * a := by rw [ht']; push_cast; ring
    have e2 : ((2 ^ m * e : ℕ) : ℤ) = 134217728 ^ r * b := by rw [hV']; push_cast; ring
    have i1 : ((3 ^ k * d : ℕ) : ℤ) ≤ ((2 ^ m * e : ℕ) : ℤ) + M := by exact_mod_cast hM1
    have i2 : ((2 ^ m * e : ℕ) : ℤ) ≤ ((3 ^ k * d : ℕ) : ℤ) + M := by exact_mod_cast hM2
    rw [abs_le, hDz]
    constructor <;> linarith
  have hid : (387420489 : ℤ) ^ r * ((b : ℤ) * P - a * Q) = E * b + Dz * Q := by
    rw [hDz]; linear_combination (b : ℤ) * hE
  have hlow : (1 : ℤ) ≤ |(b : ℤ) * P - a * Q| := by
    have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)); omega
  have hgapZ : (G r : ℤ) * 387420489 ^ r ≤
      4096 * ((M : ℤ) * 76000000 ^ r + b * 22800000 ^ r) := by
    have h1' : (387420489 : ℤ) ^ r ≤ |E| * b + M * |Q| := by
      have h := congrArg abs hid
      rw [abs_mul, abs_of_nonneg (by positivity)] at h
      calc (387420489 : ℤ) ^ r = (387420489 : ℤ) ^ r * 1 := (mul_one _).symm
        _ ≤ (387420489 : ℤ) ^ r * |(b : ℤ) * P - a * Q| :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = _ := h
        _ ≤ |E * b| + |Dz * Q| := abs_add_le _ _
        _ = |E| * b + |Dz| * |Q| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg b)]
        _ ≤ |E| * b + M * |Q| := by
            have := mul_le_mul_of_nonneg_right hDabs (abs_nonneg Q)
            linarith
    calc (G r : ℤ) * 387420489 ^ r
        ≤ (G r : ℤ) * (|E| * b + M * |Q|) := by gcongr
      _ = (G r * |E|) * b + M * (G r * |Q|) := by ring
      _ ≤ (4096 * 22800000 ^ r) * b + M * (4096 * 76000000 ^ r) := by gcongr
      _ = _ := by ring
  have hgap : (G r : ℝ) * 387420489 ^ r ≤
      4096 * ((M : ℝ) * 76000000 ^ r + b * 22800000 ^ r) := by
    exact_mod_cast hgapZ
  have hVb : (134217728 : ℝ) ^ r * b ≤ 387420489 ^ r * (2 ^ 27 * (M : ℝ)) + M := by
    have : ((2 ^ m * e : ℕ) : ℝ) = 134217728 ^ r * b := by rw [hV']; push_cast; ring
    rw [← this]; exact hVs'
  have q1 := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h1 r
  have e1 := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h2 r
  rw [mul_pow, mul_pow] at q1 e1
  have main : L ^ r * (387420489 ^ r * u ^ r) ≤
      L ^ r * ((2 : ℝ) ^ N * 4096 * (M * 387420489 ^ r + 134217728 ^ r * b)) := calc
    _ ≤ ((2 : ℝ) ^ N * G r) * (387420489 ^ r * u ^ r) :=
      mul_le_mul_of_nonneg_right (growth r (by omega)) (by positivity)
    _ = (2 : ℝ) ^ N * u ^ r * ((G r : ℝ) * 387420489 ^ r) := by ring
    _ ≤ (2 : ℝ) ^ N * u ^ r * (4096 * (M * 76000000 ^ r + b * 22800000 ^ r)) := by gcongr
    _ = (2 : ℝ) ^ N * 4096 * (M * (u ^ r * 76000000 ^ r) + b * (u ^ r * 22800000 ^ r)) := by
      ring
    _ ≤ (2 : ℝ) ^ N * 4096 * (M * (L ^ r * 387420489 ^ r) + b * (L ^ r * 134217728 ^ r)) := by
      gcongr
    _ = _ := by ring
  have small := le_of_mul_le_mul_left main (pow_pos hL r)
  apply le_of_mul_le_mul_left (a := (387420489 : ℝ) ^ r) _ (by positivity)
  calc _ ≤ _ := small
    _ ≤ (2 : ℝ) ^ N * 4096 *
        (M * 387420489 ^ r + (387420489 ^ r * (2 ^ 27 * (M : ℝ)) + 387420489 ^ r * M)) := by
        have : (M : ℝ) ≤ 387420489 ^ r * M := le_mul_of_one_le_left (by positivity) hTr
        gcongr
        linarith
    _ ≤ _ := by
        rw [pow_add]
        have h : (0 : ℝ) ≤ 2 ^ N * M * 387420489 ^ r := by positivity
        norm_num
        nlinarith only [h]

/-- **Two-sided transfer** of common-divisor growth to a symmetric `S`-unit gap, for any divisor of
the unsigned `Q`-coefficients of the `(5:4)` rows (T13's `moving_shift_of_Q_divisor` is the
one-sided case `3^k d < 2^m e`). -/
theorem moving_shift_two_sided_of_Q_divisor {G : ℕ → ℕ} {L u : ℝ} {J N : ℕ}
    (hL : 0 < L) (hu : 0 ≤ u)
    (h1 : u * 76000000 ≤ L * 387420489) (h2 : u * 22800000 ≤ L * 134217728)
    (hJ : 387420489 ≤ u ^ J)
    (growth : ∀ r, 1 ≤ r → L ^ r ≤ (2 : ℝ) ^ N * G r)
    (hdiv : ∀ r n b j, 1 ≤ r → n ≤ 5 * r → b ≤ 4 * r → 14 * r - 1 ≤ 2 * n + b + 1 → j ≤ n →
      G r ∣ (b + j).choose j * (2 * n - j).choose n)
    {k m d e M : ℕ} (hd : 0 < d) (he : 0 < e) (hdM : d ≤ M) (heM : e ≤ M)
    (hM1 : 3 ^ k * d ≤ 2 ^ m * e + M) (hM2 : 2 ^ m * e ≤ 3 ^ k * d + M) :
    max (3 ^ k * d) (2 ^ m * e) ≤ 2 ^ (28 + (40 + N) * J) * M ^ (J + 1) := by
  obtain ⟨r, ht, hV, cap⟩ := sunit_block_cap hL hu h1 h2 growth hdiv hd he hdM heM hM1 hM2
  have capJ := pow_le_pow_left₀ (pow_nonneg hu _) cap J
  have rowJ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 387420489) hJ r
  rw [← pow_mul, Nat.mul_comm J r, pow_mul] at rowJ
  have res : (387420489 : ℝ) ^ r * (2 ^ 28 * (M : ℝ)) ≤
      2 ^ (28 + (40 + N) * J) * (M : ℝ) ^ (J + 1) := calc
    _ ≤ ((2 : ℝ) ^ (40 + N) * M) ^ J * (2 ^ 28 * (M : ℝ)) :=
      mul_le_mul (rowJ.trans capJ) le_rfl (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add 2 28, pow_succ]; ring
  apply max_le
  · exact_mod_cast ht.trans res
  · exact_mod_cast hV.trans res

/-- **Two-sided transfer with a rational exponent.**  If `(3^18)^q ≤ u^p`, the symmetric gap holds
with exponent `(p + q) / q`:  `max (3^k d, 2^m e)^q ≤ 2^(28 q + (40 + N) p) · M^(p + q)`. -/
theorem moving_shift_two_sided_frac_of_Q_divisor {G : ℕ → ℕ} {L u : ℝ} {p q N : ℕ}
    (hL : 0 < L) (hu : 0 ≤ u)
    (h1 : u * 76000000 ≤ L * 387420489) (h2 : u * 22800000 ≤ L * 134217728)
    (hJ : (387420489 : ℝ) ^ q ≤ u ^ p)
    (growth : ∀ r, 1 ≤ r → L ^ r ≤ (2 : ℝ) ^ N * G r)
    (hdiv : ∀ r n b j, 1 ≤ r → n ≤ 5 * r → b ≤ 4 * r → 14 * r - 1 ≤ 2 * n + b + 1 → j ≤ n →
      G r ∣ (b + j).choose j * (2 * n - j).choose n)
    {k m d e M : ℕ} (hd : 0 < d) (he : 0 < e) (hdM : d ≤ M) (heM : e ≤ M)
    (hM1 : 3 ^ k * d ≤ 2 ^ m * e + M) (hM2 : 2 ^ m * e ≤ 3 ^ k * d + M) :
    (max (3 ^ k * d) (2 ^ m * e)) ^ q ≤ 2 ^ (28 * q + (40 + N) * p) * M ^ (p + q) := by
  obtain ⟨r, ht, hV, cap⟩ := sunit_block_cap hL hu h1 h2 growth hdiv hd he hdM heM hM1 hM2
  have capJ := pow_le_pow_left₀ (pow_nonneg hu _) cap p
  have rowJ := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 387420489 ^ q) hJ r
  rw [← pow_mul, ← pow_mul, Nat.mul_comm q r, Nat.mul_comm p r, pow_mul, pow_mul u] at rowJ
  have res : ((387420489 : ℝ) ^ r * (2 ^ 28 * (M : ℝ))) ^ q ≤
      2 ^ (28 * q + (40 + N) * p) * (M : ℝ) ^ (p + q) := calc
    _ = ((387420489 : ℝ) ^ r) ^ q * (2 ^ 28 * (M : ℝ)) ^ q := mul_pow _ _ _
    _ ≤ ((2 : ℝ) ^ (40 + N) * M) ^ p * (2 ^ 28 * (M : ℝ)) ^ q :=
      mul_le_mul (rowJ.trans capJ) le_rfl (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add 2, pow_add (M : ℝ)]; ring
  have hmax : ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ≤ 387420489 ^ r * (2 ^ 28 * (M : ℝ)) := by
    rcases le_total (3 ^ k * d) (2 ^ m * e) with h | h
    · rw [max_eq_right h]; exact hV
    · rw [max_eq_left h]; exact ht
  have := (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax q).trans res
  exact_mod_cast this

/-- **Symmetric effective `S`-unit gap with exponent seven.**  For positive `d, e ≤ M` with
`|3^k d - 2^m e| ≤ M` (either sign, or zero), `max (3^k d, 2^m e) ≤ 2^400 M^7`.  No PNT. -/
theorem symmetric_sunit_gap_pow_seven {k m d e M : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdM : d ≤ M) (heM : e ≤ M)
    (hM1 : 3 ^ k * d ≤ 2 ^ m * e + M) (hM2 : 2 ^ m * e ≤ 3 ^ k * d + M) :
    max (3 ^ k * d) (2 ^ m * e) ≤ 2 ^ 400 * M ^ 7 := by
  have h := moving_shift_two_sided_of_Q_divisor (G := kummerDivisor) (L := 16 / 3) (u := 27)
    (J := 6) (N := 22) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hr => kummerDivisor_growth hr)
    (fun r n b j hr hn hb hsum hj => kummerDivisor_dvd_Q_term hr hn hb hsum hj)
    hd he hdM heM hM1 hM2
  simpa only [show 28 + (40 + 22) * 6 = 400 by decide, show 6 + 1 = 7 by decide] using h

/-- The same statement with the canonical height
`M = max (|3^k d - 2^m e|, d, e)`. -/
theorem symmetric_sunit_gap_pow_seven_abs {k m d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    max (3 ^ k * d) (2 ^ m * e) ≤
      2 ^ 400 * (max (Int.natAbs (((3 ^ k * d : ℕ) : ℤ) - ((2 ^ m * e : ℕ) : ℤ))) (max d e)) ^ 7 := by
  apply symmetric_sunit_gap_pow_seven hd he
    ((le_max_left d e).trans (le_max_right _ _)) ((le_max_right d e).trans (le_max_right _ _))
  · have := le_max_left (Int.natAbs (((3 ^ k * d : ℕ) : ℤ) - ((2 ^ m * e : ℕ) : ℤ))) (max d e)
    omega
  · have := le_max_left (Int.natAbs (((3 ^ k * d : ℕ) : ℤ) - ((2 ^ m * e : ℕ) : ℤ))) (max d e)
    omega

/-- **Mirrored effective moving shift (downward case):** if `t = 3^k d` and `t = 2^m e + D`, then
`t ≤ 2^400 · max(D, d, e)^7`.  (T13 proved the upward case `t + D = 2^m e` with `2^399`.) -/
theorem moving_shift_effective_pow_seven_down {t D k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (ht : t = 3 ^ k * d) (hV : t = 2 ^ m * e + D) :
    t ≤ 2 ^ 400 * (max D (max d e)) ^ 7 := by
  have h := symmetric_sunit_gap_pow_seven (k := k) (m := m) (M := max D (max d e)) hd he
    ((le_max_left d e).trans (le_max_right _ _)) ((le_max_right d e).trans (le_max_right _ _))
    (by have := le_max_left D (max d e); omega) (by omega)
  rw [ht]
  exact (le_max_left _ _).trans h

private theorem inv_sixth_le {c X D : ℝ} (hc : 0 < c) (hX : 0 < X) (h : X ≤ c * D ^ 7) :
    1 / (c * X ^ 6) ≤ (D / X) ^ 7 := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have e := mul_le_mul_of_nonneg_right h (pow_pos hX 6).le
  calc X ^ 7 = X * X ^ 6 := by ring
    _ ≤ c * D ^ 7 * X ^ 6 := e
    _ = D ^ 7 * (c * X ^ 6) := by ring

/-- **Two-sided effective inhomogeneous (three-logarithm) bound of Ridout–Padé type.**
For `Λ = m log 2 + log e - k log 3 - log d ≠ 0` of either sign, with `X = max (3^k d, 2^m e)`
and `2^400 max(d, e)^7 < X`:  `|Λ|^7 ≥ 1 / (2^400 X^6)`. -/
theorem inhomogeneous_three_log_two_sided {k m d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hne : 3 ^ k * d ≠ 2 ^ m * e)
    (hsmall : 2 ^ 400 * (max d e) ^ 7 < max (3 ^ k * d) (2 ^ m * e)) :
    1 / (2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| ^ 7 := by
  have hΛ : (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d =
      Real.log (((2 ^ m * e : ℕ) : ℝ) / ((3 ^ k * d : ℕ) : ℝ)) := by
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have he' : (e : ℝ) ≠ 0 := by positivity
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) he',
      Real.log_mul (by positivity) hd', Real.log_pow, Real.log_pow]
    ring
  rw [hΛ]
  have htpos : 0 < 3 ^ k * d := by positivity
  have hVpos : 0 < 2 ^ m * e := by positivity
  set t := 3 ^ k * d with ht
  set V := 2 ^ m * e with hV
  set D : ℕ := max t V - min t V with hD
  have hgap := symmetric_sunit_gap_pow_seven (k := k) (m := m) (d := d) (e := e)
    (M := max D (max d e)) hd he
    ((le_max_left d e).trans (le_max_right _ _)) ((le_max_right d e).trans (le_max_right _ _))
    (by have := le_max_left D (max d e); omega) (by have := le_max_left D (max d e); omega)
  rw [← ht, ← hV] at hgap
  have hDmax : max D (max d e) = D := by
    apply max_eq_left
    by_contra hcon
    rw [max_eq_right (not_le.mp hcon).le] at hgap
    exact absurd hgap (not_le.mpr hsmall)
  rw [hDmax] at hgap
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hVpos
  have hXpos : (0 : ℝ) < ((max t V : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le htpos (le_max_left t V)
  have hgapR : ((max t V : ℕ) : ℝ) ≤ 2 ^ 400 * (D : ℝ) ^ 7 := by exact_mod_cast hgap
  have hlow : (D : ℝ) / ((max t V : ℕ) : ℝ) ≤ |Real.log ((V : ℝ) / (t : ℝ))| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmax : max t V = V := max_eq_right hlt.le
      have hDe : (D : ℝ) = (V : ℝ) - t := by
        have : D = V - t := by omega
        rw [this, Nat.cast_sub hlt.le]
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hVR htR)
      rw [inv_div] at h
      rw [hmax, hDe]
      have e1 : ((V : ℝ) - t) / V = 1 - (t : ℝ) / V := by field_simp
      rw [e1]
      exact h.trans (le_abs_self _)
    · have hmax : max t V = t := max_eq_left hgt.le
      have hDe : (D : ℝ) = (t : ℝ) - V := by
        have : D = t - V := by omega
        rw [this, Nat.cast_sub hgt.le]
      have h := Real.one_sub_inv_le_log_of_pos (div_pos htR hVR)
      rw [inv_div] at h
      have hneg : Real.log ((V : ℝ) / t) = -Real.log ((t : ℝ) / V) := by
        rw [← Real.log_inv, inv_div]
      rw [hmax, hDe, hneg, abs_neg]
      have e1 : ((t : ℝ) - V) / t = 1 - (V : ℝ) / t := by field_simp
      rw [e1]
      exact h.trans (le_abs_self _)
  have hDX : (0 : ℝ) ≤ (D : ℝ) / ((max t V : ℕ) : ℝ) := by positivity
  exact (inv_sixth_le (by positivity) hXpos hgapR).trans (pow_le_pow_left₀ hDX hlow 7)

end SymmetricShift

/-! ## Section 2: sharper unit-constant Sylvester-30030 bounds `2.5968^n ≤ lcm(1..n) ≤ 2.85^n` -/

section SylvesterSharp

open scoped Chebyshev
open Collatz.Theory.RhinWuTwoLogAndHermitePade
open Collatz.Theory.HigherOrderPadeAndMeasures
open Collatz.Theory.EffectiveLinearFormsAndPade

open private sylv_minorant sylv_majorant sigma_bounds sylv_tail_lower sylv_tail_upper
  log_composites log_aux_enclosures upsG downsG upsGt upsH upsHt downsH sPos sNeg
  from Collatz.Theory.RhinWuTwoLogAndHermitePade

/-- **Sharp Stirling estimate for `log ⌊n/d⌋!`**, keeping the fractional part `{n/d}`:
with `x = n/d` and `m = ⌊x⌋ ≥ 100`,
`log m! = x (log x - 1) + (1/2 - {x}) log n + O(log d)`, with explicit constants. -/
theorem log_factorial_div_sharp {n d : ℕ} (hd : 1 ≤ d) (hm : 100 * d ≤ n) :
    (n : ℝ) / d * (Real.log n - Real.log d - 1) +
        (1 / 2 - (n : ℝ) / d + ((n / d : ℕ) : ℝ)) * Real.log n - 1 / 2 * Real.log d
        + 547 / 600 ≤ Real.log ((n / d).factorial : ℝ) ∧
    Real.log ((n / d).factorial : ℝ) ≤
      (n : ℝ) / d * (Real.log n - Real.log d - 1) +
        (1 / 2 - (n : ℝ) / d + ((n / d : ℕ) : ℝ)) * Real.log n + 1 / 2 * Real.log d
        + 201 / 200 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hld : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hm100 : 100 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr hm
  have hmlt : (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd0]
    have := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
    have h2 : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
    linarith
  have hmle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  have hlx : Real.log ((n : ℝ) / d) = Real.log n - Real.log d := Real.log_div hn0.ne' hd0.ne'
  obtain ⟨hlo, hhi⟩ := stirling_log_factorial_bounds (m := n / d) (by omega)
  generalize (n / d).factorial = fac at *
  generalize n / d = m at *
  generalize (n : ℝ) / d = x at *
  have hm100R : (100 : ℝ) ≤ m := by exact_mod_cast hm100
  have hm0 : (0 : ℝ) < m := by linarith
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < x / m := div_pos hx0 hm0
  have hlq : Real.log (x / m) = Real.log x - Real.log m := Real.log_div hx0.ne' hm0.ne'
  have h1 : 1 - (x / m)⁻¹ ≤ Real.log x - Real.log m := by
    rw [← hlq]; exact Real.one_sub_inv_le_log_of_pos hq0
  have h2 : Real.log x - Real.log m ≤ x / m - 1 := by
    rw [← hlq]; exact Real.log_le_sub_one_of_pos hq0
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.log x - Real.log m := ⟨_, rfl⟩
  rw [← hg] at h1 h2
  have h1' : x - m ≤ x * g := by
    have := mul_le_mul_of_nonneg_left h1 hx0.le
    rw [mul_sub, mul_one, inv_div, mul_div_assoc', mul_comm x (m : ℝ), mul_div_assoc,
      div_self hx0.ne', mul_one] at this
    exact this
  have h2' : m * g ≤ x - m := by
    have := mul_le_mul_of_nonneg_left h2 hm0.le
    have e : (m : ℝ) * (x / m - 1) = x - m := by field_simp
    linarith
  have hg0 : 0 ≤ g := by rw [hg]; linarith [Real.log_le_log hm0 hmle]
  have hg100 : 100 * g ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hm100R hg0
    linarith
  have p3 : 0 ≤ (x - m) * Real.log d := mul_nonneg (by linarith) hld
  have p4 : 0 ≤ (1 - (x - m)) * Real.log d := mul_nonneg (by linarith) hld
  have p5 : 0 ≤ (1 - (x - m)) * g := mul_nonneg (by linarith) hg0
  have hlm : Real.log (m : ℝ) = Real.log n - Real.log d - g := by rw [hg, hlx]; ring
  rw [hlm] at hlo hhi
  constructor
  · linarith only [hlo, p3, h2', hg100]
  · linarith only [hhi, p4, p5, h1', hg100]

/-- **Stirling estimate of the Sylvester-30030 factorial combination with the sharp logarithmic
term:** `|T(n) - C n| ≤ (5/2) log n + O(1)`, from `T(n) = C n + (F(n) - 3/2) log n + O(1)` and
`-1 ≤ F ≤ 4`.  (T12: `13 (1 + log (n + 1))`.) -/
private theorem sylv_stirling_sharp {n : ℕ} (hn : 100100 ≤ n) :
    sylvConstant * n - 5 / 2 * Real.log n - 2077 / 100 ≤
        (sPos.map fun d => Real.log ((n / d).factorial : ℝ)).sum -
          (sNeg.map fun d => Real.log ((n / d).factorial : ℝ)).sum ∧
    (sPos.map fun d => Real.log ((n / d).factorial : ℝ)).sum -
          (sNeg.map fun d => Real.log ((n / d).factorial : ℝ)).sum ≤
        sylvConstant * n + 5 / 2 * Real.log n + 1502 / 100 := by
  simp only [sPos, sNeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.div_one]
  obtain ⟨e6, e10, e14, e105, e385, e1001⟩ := log_composites
  obtain ⟨h7l, h7u, h11l, h11u, h13l, h13u, -⟩ := log_aux_enclosures
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have b1 := log_factorial_div_sharp (n := n) (d := 1) (by norm_num) (by omega)
  have b6 := log_factorial_div_sharp (n := n) (d := 6) (by norm_num) (by omega)
  have b10 := log_factorial_div_sharp (n := n) (d := 10) (by norm_num) (by omega)
  have b14 := log_factorial_div_sharp (n := n) (d := 14) (by norm_num) (by omega)
  have b105 := log_factorial_div_sharp (n := n) (d := 105) (by norm_num) (by omega)
  have b2 := log_factorial_div_sharp (n := n) (d := 2) (by norm_num) (by omega)
  have b3 := log_factorial_div_sharp (n := n) (d := 3) (by norm_num) (by omega)
  have b5 := log_factorial_div_sharp (n := n) (d := 5) (by norm_num) (by omega)
  have b7 := log_factorial_div_sharp (n := n) (d := 7) (by norm_num) (by omega)
  have b11 := log_factorial_div_sharp (n := n) (d := 11) (by norm_num) (by omega)
  have b13 := log_factorial_div_sharp (n := n) (d := 13) (by norm_num) (by omega)
  have b385 := log_factorial_div_sharp (n := n) (d := 385) (by norm_num) (by omega)
  have b1001 := log_factorial_div_sharp (n := n) (d := 1001) (by norm_num) (by omega)
  have hFl : (((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) + ((n / 7 : ℕ) : ℝ) +
      ((n / 11 : ℕ) : ℝ) + ((n / 13 : ℕ) : ℝ) + ((n / 385 : ℕ) : ℝ) + ((n / 1001 : ℕ) : ℝ)) ≤
      (n : ℝ) + ((n / 6 : ℕ) : ℝ) + ((n / 10 : ℕ) : ℝ) + ((n / 14 : ℕ) : ℝ) +
        ((n / 105 : ℕ) : ℝ) + 1 := by exact_mod_cast sylv_tail_lower n
  have hFu : (n : ℝ) + ((n / 6 : ℕ) : ℝ) + ((n / 10 : ℕ) : ℝ) + ((n / 14 : ℕ) : ℝ) +
        ((n / 105 : ℕ) : ℝ) ≤
      (((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) + ((n / 7 : ℕ) : ℝ) +
      ((n / 11 : ℕ) : ℝ) + ((n / 13 : ℕ) : ℝ) + ((n / 385 : ℕ) : ℝ) + ((n / 1001 : ℕ) : ℝ)) + 4 := by
    exact_mod_cast sylv_tail_upper n
  have hFl' := mul_le_mul_of_nonneg_right hFl hln
  have hFu' := mul_le_mul_of_nonneg_right hFu hln
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.log_one, Nat.div_one, div_one, e6, e10, e14, e105,
    e385, e1001] at b1 b6 b10 b14 b105 b2 b3 b5 b7 b11 b13 b385 b1001
  unfold sylvConstant
  constructor
  · linarith only [b1.1, b6.1, b10.1, b14.1, b105.1, b2.2, b3.2, b5.2, b7.2, b11.2, b13.2, b385.2,
      b1001.2, hFl', h2l, h2u, h3l, h3u, h5l, h5u, h7l, h7u, h11l, h11u, h13l, h13u]
  · linarith only [b1.2, b6.2, b10.2, b14.2, b105.2, b2.1, b3.1, b5.1, b7.1, b11.1, b13.1, b385.1,
      b1001.1, hFu', h2l, h2u, h3l, h3u, h5l, h5u, h7l, h7u, h11l, h11u, h13l, h13u]

private theorem sum_psi_le' {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (hup : ∀ m : ℕ, m < n → ψ (m : ℝ) ≤ a * m) (l : List ℕ) (hl : ∀ s ∈ l, 2 ≤ s) :
    (l.map fun s => ψ ((n / s : ℕ) : ℝ)).sum ≤
      a * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs : 2 ≤ s := hl s List.mem_cons_self
    have h1 := hup (n / s) (Nat.div_lt_self hn hs)
    have h2 : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / s := Nat.cast_div_le
    have h4 : a * ((n / s : ℕ) : ℝ) ≤ a * ((n : ℝ) / s) := mul_le_mul_of_nonneg_left h2 ha
    have ih' := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have e : a * n * (1 / (s : ℝ) + (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum) =
        a * ((n : ℝ) / s) + a * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum := by ring
    rw [e]; linarith

/-- Lower sum over a step list, with threshold `n0` and additive loss `c` in the hypothesis. -/
private theorem sum_psi_ge' {b c : ℝ} (hb : 0 ≤ b) {n n0 : ℕ} (hn0 : 1 ≤ n0)
    (hlo : ∀ m : ℕ, n0 ≤ m → m < n → b * m - c ≤ ψ (m : ℝ)) (l : List ℕ)
    (hl : ∀ s ∈ l, 2 ≤ s ∧ n0 * s ≤ n) :
    b * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum - (b + c) * l.length ≤
      (l.map fun s => ψ ((n / s : ℕ) : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    obtain ⟨hs2, hs101⟩ := hl s List.mem_cons_self
    have hs : 0 < s := by omega
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have hn : 1 ≤ n := by nlinarith
    have hm101 : n0 ≤ n / s := (Nat.le_div_iff_mul_le hs).mpr hs101
    have h1 := hlo (n / s) hm101 (Nat.div_lt_self hn hs2)
    have h2 : (n : ℝ) / s < ((n / s : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hs0]
      have := Nat.lt_div_mul_add (a := n) (b := s) hs
      have h2 : (n : ℝ) < ((n / s : ℕ) : ℝ) * s + s := by exact_mod_cast this
      linarith
    have h4 : b * ((n : ℝ) / s) ≤ b * (((n / s : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h2.le hb
    have ih' := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have e : b * n * (1 / (s : ℝ) + (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum) -
        (b + c) * ((l.length : ℝ) + 1) =
        (b * ((n : ℝ) / s) - b - c) +
          (b * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum - (b + c) * l.length) := by ring
    rw [e]; linarith

private theorem log_le_dyadic {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (n : ℝ) / 131072 + 107836 / 10000 := by
  have hpos : (0 : ℝ) < (n : ℝ) / 2 ^ 17 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by exact_mod_cast (show n ≠ 0 by omega)) (by positivity), Real.log_pow] at h
  have h2u := Real.log_two_lt_d9
  push_cast at h
  norm_num at h ⊢
  linarith

private def upsGtA : List ℕ := [17, 19, 23, 29, 41, 47, 59, 67, 79, 107, 210, 289, 419]
private def upsGtB : List ℕ := [521, 629, 839]
private def downsHA : List ℕ := [15, 21, 26, 33, 44, 63, 75, 242, 285, 385, 440]
private def downsHB : List ℕ := [494]

private theorem upsGt_split (g : ℕ → ℝ) :
    (upsGt.map g).sum = (upsGtA.map g).sum + (upsGtB.map g).sum := by
  rw [show upsGt = upsGtA ++ upsGtB from rfl, List.map_append, List.sum_append]

private theorem downsH_split (g : ℕ → ℝ) :
    (downsH.map g).sum = (downsHA.map g).sum + (downsHB.map g).sum := by
  rw [show downsH = downsHA ++ downsHB from rfl, List.map_append, List.sum_append]

/-- One coupled induction step with the sharp Stirling term: above `n = 101000` the
Sylvester-30030 profile inequalities reproduce `b m ≤ ψ(m) ≤ a m` for `a ≈ log 2.85`,
`b ≈ log 2.5968`.  The lower hypothesis is exact from `223` on and loses `c0` on `[101, 223)`. -/
private theorem sylv_unit_step_sharp {a b c0 : ℝ}
    (ha1 : 1047318967 / 1000000000 ≤ a) (ha2 : a ≤ 1047319040 / 1000000000)
    (hb1 : 954279891 / 1000000000 ≤ b) (hb2 : b ≤ 954279962 / 1000000000)
    (hc1 : c0 ≤ 41 / 100)
    {n : ℕ} (hn : 101000 ≤ n)
    (hup : ∀ m : ℕ, m < n → ψ (m : ℝ) ≤ a * m)
    (hlo : ∀ m : ℕ, 223 ≤ m → m < n → b * m ≤ ψ (m : ℝ))
    (hlo' : ∀ m : ℕ, 101 ≤ m → m < n → b * m - c0 ≤ ψ (m : ℝ)) :
    ψ (n : ℝ) ≤ a * n ∧ b * n ≤ ψ (n : ℝ) := by
  obtain ⟨hC1, hC2⟩ := sylvConstant_bounds
  obtain ⟨s1, s2, s3, s4⟩ := sigma_bounds
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hposG : ∀ s ∈ upsG, 0 < s := by decide
  have hposdG : ∀ s ∈ downsG, 0 < s := by decide
  have hposH : ∀ s ∈ upsH, 0 < s := by decide
  have hposdH : ∀ s ∈ downsH, 0 < s := by decide
  have hnR : (101000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hE := log_le_dyadic (n := n) (by omega)
  obtain ⟨hSl, hSu⟩ := sylv_stirling_sharp (n := n) (by omega)
  have hlo0 : ∀ m : ℕ, 223 ≤ m → m < n → b * m - 0 ≤ ψ (m : ℝ) := fun m h1 h2 => by
    simpa using hlo m h1 h2
  have pa1 : 1047318967 / 1000000000 * (n : ℝ) ≤ a * n := mul_le_mul_of_nonneg_right ha1 hn0
  have pa2 : a * n ≤ 1047319040 / 1000000000 * (n : ℝ) := mul_le_mul_of_nonneg_right ha2 hn0
  have pb1 : 954279891 / 1000000000 * (n : ℝ) ≤ b * n := mul_le_mul_of_nonneg_right hb1 hn0
  have pb2 : b * n ≤ 954279962 / 1000000000 * (n : ℝ) := mul_le_mul_of_nonneg_right hb2 hn0
  constructor
  · have hP := sylvester_profile_log upsG downsG sNeg sPos hposG hposdG sylv_minorant n
    simp only [upsG, List.map_cons, List.sum_cons, Nat.div_one] at hP
    have hD := sum_psi_le' ha (by omega : 1 ≤ n) hup downsG (by decide)
    have hUA := sum_psi_ge' hb (by norm_num) hlo0 upsGtA (fun s hs => by
      have : 2 ≤ s ∧ s ≤ 419 := by revert s; decide
      omega)
    have hUB := sum_psi_ge' hb (by norm_num) hlo' upsGtB (fun s hs => by
      have : 2 ≤ s ∧ s ≤ 1000 := by revert s; decide
      omega)
    have lA : (upsGtA.length : ℝ) = 13 := by norm_num [upsGtA]
    have lB : (upsGtB.length : ℝ) = 3 := by norm_num [upsGtB]
    rw [lA] at hUA
    rw [lB] at hUB
    have hsp := upsGt_split fun s => ψ ((n / s : ℕ) : ℝ)
    have hsσ := upsGt_split fun s : ℕ => (1 : ℝ) / (s : ℝ)
    have p1 : a * n * (downsG.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤
        a * n * (16632601 / 50000000) := mul_le_mul_of_nonneg_left s1 (mul_nonneg ha hn0)
    have p2 : b * n * (118856 / 390625) ≤
        b * n * ((upsGtA.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum +
          (upsGtB.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum) := by
      rw [← hsσ]; exact mul_le_mul_of_nonneg_left s2 (mul_nonneg hb hn0)
    have p3 : sylvConstant * n ≤ 49429947 / 50000000 * n := mul_le_mul_of_nonneg_right hC2 hn0
    rw [hsp] at hP
    linarith
  · have hP := sylvester_profile_log downsH upsH sPos sNeg hposdH hposH sylv_majorant n
    simp only [upsH, List.map_cons, List.sum_cons, Nat.div_one] at hP
    have hDA := sum_psi_ge' hb (by norm_num) hlo0 downsHA (fun s hs => by
      have : 2 ≤ s ∧ s ≤ 440 := by revert s; decide
      omega)
    have hDB := sum_psi_ge' hb (by norm_num) hlo' downsHB (fun s hs => by
      have : 2 ≤ s ∧ s ≤ 1000 := by revert s; decide
      omega)
    have hU := sum_psi_le' ha (by omega : 1 ≤ n) hup upsHt (by decide)
    have lA : (downsHA.length : ℝ) = 11 := by norm_num [downsHA]
    have lB : (downsHB.length : ℝ) = 1 := by norm_num [downsHB]
    rw [lA] at hDA
    rw [lB] at hDB
    have hsp := downsH_split fun s => ψ ((n / s : ℕ) : ℝ)
    have hsσ := downsH_split fun s : ℕ => (1 : ℝ) / (s : ℝ)
    have p1 : b * n * (6237983 / 25000000) ≤
        b * n * ((downsHA.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum +
          (downsHB.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum) := by
      rw [← hsσ]; exact mul_le_mul_of_nonneg_left s3 (mul_nonneg hb hn0)
    have p2 : a * n * (upsHt.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤
        a * n * (259463 / 1000000) := mul_le_mul_of_nonneg_left s4 (mul_nonneg ha hn0)
    have p3 : 98859889 / 100000000 * n ≤ sylvConstant * n := mul_le_mul_of_nonneg_right hC1 hn0
    rw [hsp] at hP
    linarith

private theorem lcmUpto_succ_t14 (n : ℕ) : Nat.lcmUpto (n + 1) = (n + 1).lcm (Nat.lcmUpto n) := by
  unfold Nat.lcmUpto
  have he : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [he, lcm_insert]; rfl

/-- Dense per-`n` check of `ub^n lcm(1..n) ≤ ua^n`, `la^n ≤ c8 lb^n lcm(1..n)`, from `n1` on
`cd la^n ≤ cn lb^n lcm(1..n)`, and from `n2` on `la^n ≤ lb^n lcm(1..n)`. -/
def lcmTinyCheck2 (ua ub la lb c8 n1 cn cd n2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | k + 1, n, l, pua, pub, pla, plb =>
    decide (pub * l ≤ pua) && decide (pla ≤ c8 * plb * l) &&
      (decide (n < n1) || decide (cd * pla ≤ cn * plb * l)) &&
      (decide (n < n2) || decide (pla ≤ plb * l)) &&
      lcmTinyCheck2 ua ub la lb c8 n1 cn cd n2 k (n + 1) ((n + 1).lcm l) (pua * ua) (pub * ub)
        (pla * la) (plb * lb)

theorem lcmTinyCheck2_sound {ua ub la lb c8 n1 cn cd n2 : ℕ} (k n : ℕ)
    (h : lcmTinyCheck2 ua ub la lb c8 n1 cn cd n2 k n (Nat.lcmUpto n) (ua ^ n) (ub ^ n) (la ^ n)
      (lb ^ n) = true)
    {j : ℕ} (h1 : n ≤ j) (h2 : j < n + k) :
    ub ^ j * Nat.lcmUpto j ≤ ua ^ j ∧ la ^ j ≤ c8 * lb ^ j * Nat.lcmUpto j ∧
      (n1 ≤ j → cd * la ^ j ≤ cn * lb ^ j * Nat.lcmUpto j) ∧
      (n2 ≤ j → la ^ j ≤ lb ^ j * Nat.lcmUpto j) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [lcmTinyCheck2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      ← lcmUpto_succ_t14, ← pow_succ] at h
    rcases eq_or_lt_of_le h1 with rfl | hj
    · exact ⟨h.1.1.1.1, h.1.1.1.2, fun hn1 => h.1.1.2.resolve_left (by omega),
        fun hn2 => h.1.2.resolve_left (by omega)⟩
    · exact ih (n + 1) h.2 hj (by omega)

/-- Checkpoint gaps from `n = 300` to `n = 101010` for the bases `57/20` and `1623/625`
(found by `scripts/theory_t14.py`). -/
private noncomputable def lcmGapsSharp : List ℕ :=
  [12, 13, 12, 12, 15, 15, 17, 14, 19, 13, 18, 18, 20, 21, 20, 16, 14, 19, 20, 27, 23, 24,
   36, 28, 35, 35, 28, 38, 43, 36, 40, 43, 46, 38, 58, 49, 60, 60, 55, 49, 69, 68, 70, 74,
   82, 81, 91, 80, 88, 110, 99, 101, 129, 107, 110, 120, 140, 142, 137, 144, 149, 170, 178,
   178, 186, 204, 215, 204, 225, 246, 254, 274, 281, 297, 300, 324, 336, 327, 365, 364, 369,
   418, 421, 456, 468, 528, 507, 515, 559, 597, 634, 672, 665, 685, 770, 780, 790, 918, 856,
   976, 970, 998, 990, 1140, 1176, 1276, 1268, 1408, 1408, 1475, 1509, 1688, 1702, 1800,
   1915, 1981, 2101, 2172, 2244, 2423, 2488, 2534, 2664, 2896, 2997, 3142, 3286, 3447, 3628,
   3728, 3970, 4176, 4208, 4522, 518]

set_option maxRecDepth 100000 in
private theorem lcm_base_sharp {n : ℕ} (hn : n < 101000) :
    (Nat.lcmUpto n : ℝ) ≤ (57 / 20 : ℝ) ^ n ∧
      (223 ≤ n → (1623 / 625 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ)) ∧
      (101 ≤ n → (1623 / 625 : ℝ) ^ n ≤ 3 / 2 * (Nat.lcmUpto n : ℝ)) ∧
      (1623 / 625 : ℝ) ^ n ≤ 9 * (Nat.lcmUpto n : ℝ) := by
  by_cases h300 : n < 300
  · have hcert : lcmTinyCheck2 57 20 1623 625 9 101 3 2 223 300 0 1 1 1 1 1 = true := by
      decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := lcmTinyCheck2_sound 300 0 (by simpa [Nat.lcmUpto] using hcert)
      (Nat.zero_le n) (by omega : n < 0 + 300)
    refine ⟨?_, fun h223 => ?_, fun h101 => ?_, ?_⟩
    · rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast (show Nat.lcmUpto n * 20 ^ n ≤ 57 ^ n by rw [mul_comm]; exact h1)
    · rw [div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast (show 1623 ^ n ≤ Nat.lcmUpto n * 625 ^ n by rw [mul_comm]; exact h4 h223)
    · rw [div_pow, div_le_iff₀ (by positivity)]
      have h3' : (2 : ℝ) * 1623 ^ n ≤ 3 * 625 ^ n * (Nat.lcmUpto n : ℝ) := by
        exact_mod_cast h3 h101
      linarith
    · rw [div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast (show 1623 ^ n ≤ 9 * Nat.lcmUpto n * 625 ^ n by
        rw [mul_assoc, mul_comm (Nat.lcmUpto n), ← mul_assoc]; exact h2)
  · have hcert : lcmCheckpointCheck 57 20 1623 625 lcmGapsSharp 300 (lcmRun 300 0 1) = true := by
      decide +kernel
    have h300eq : lcmRun 300 0 1 = Nat.lcmUpto 300 := by
      simpa [Nat.lcmUpto] using lcmRun_eq 300 0
    rw [h300eq] at hcert
    have hsum : lcmGapsSharp.sum = 100710 := by decide
    have ⟨hu, hl⟩ := lcmCheckpointCheck_sound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) lcmGapsSharp 300 hcert (j := n) (by omega) (by omega)
    norm_num at hu hl
    have hpos : (0 : ℝ) ≤ (Nat.lcmUpto n : ℝ) := Nat.cast_nonneg _
    exact ⟨hu, fun _ => hl, fun _ => by linarith, by linarith⟩

private theorem log_base_enclosures_sharp :
    (1047318967 / 1000000000 : ℝ) ≤ Real.log (57 / 20) ∧
      Real.log (57 / 20) ≤ 1047319040 / 1000000000 ∧
      (954279891 / 1000000000 : ℝ) ≤ Real.log (1623 / 625) ∧
      Real.log (1623 / 625) ≤ 954279962 / 1000000000 := by
  obtain ⟨a1, a2⟩ := logSeries_enclosure (a := 37) (b := 57) (by norm_num) 60 9
  obtain ⟨b1, b2⟩ := logSeries_enclosure (a := 998) (b := 1623) (by norm_num) 60 9
  have ca : 1047318967 ≤ logSeriesLo 37 57 60 9 ∧ logSeriesHi 37 57 60 9 ≤ 1047319040 := by
    decide +kernel
  have cb : 954279891 ≤ logSeriesLo 998 1623 60 9 ∧ logSeriesHi 998 1623 60 9 ≤ 954279962 := by
    decide +kernel
  have eA : -Real.log (1 - ((37 : ℕ) : ℝ) / ((57 : ℕ) : ℝ)) = Real.log (57 / 20) := by
    rw [show (1 - ((37 : ℕ) : ℝ) / ((57 : ℕ) : ℝ)) = (57 / 20 : ℝ)⁻¹ by norm_num, Real.log_inv,
      neg_neg]
  have eB : -Real.log (1 - ((998 : ℕ) : ℝ) / ((1623 : ℕ) : ℝ)) = Real.log (1623 / 625) := by
    rw [show (1 - ((998 : ℕ) : ℝ) / ((1623 : ℕ) : ℝ)) = (1623 / 625 : ℝ)⁻¹ by norm_num,
      Real.log_inv, neg_neg]
  rw [eA] at a1 a2
  rw [eB] at b1 b2
  have c1 : (1047318967 : ℝ) ≤ (logSeriesLo 37 57 60 9 : ℝ) := by exact_mod_cast ca.1
  have c2 : (logSeriesHi 37 57 60 9 : ℝ) ≤ 1047319040 := by exact_mod_cast ca.2
  have c3 : (954279891 : ℝ) ≤ (logSeriesLo 998 1623 60 9 : ℝ) := by exact_mod_cast cb.1
  have c4 : (logSeriesHi 998 1623 60 9 : ℝ) ≤ 954279962 := by exact_mod_cast cb.2
  norm_num at a1 a2 b1 b2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem lcmUpto_sharp_coupled (n : ℕ) :
    (Nat.lcmUpto n : ℝ) ≤ (57 / 20 : ℝ) ^ n ∧
      (223 ≤ n → (1623 / 625 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ)) ∧
      (101 ≤ n → (1623 / 625 : ℝ) ^ n ≤ 3 / 2 * (Nat.lcmUpto n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n < 101000
    · exact ⟨(lcm_base_sharp hsmall).1, (lcm_base_sharp hsmall).2.1, (lcm_base_sharp hsmall).2.2.1⟩
    · obtain ⟨ha1, ha2, hb1, hb2⟩ := log_base_enclosures_sharp
      have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
        Real.log_div (by norm_num) (by norm_num)
      have hc1 : Real.log (3 / 2 : ℝ) ≤ 41 / 100 := by
        have := Real.log_three_lt_d9
        have := Real.log_two_gt_d9
        rw [h32]; linarith
      have hup : ∀ m : ℕ, m < n → ψ (m : ℝ) ≤ Real.log (57 / 20) * m := by
        intro m hm
        have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos m) (ih m hm).1
        rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h
        linarith
      have hlo : ∀ m : ℕ, 223 ≤ m → m < n → Real.log (1623 / 625) * m ≤ ψ (m : ℝ) := by
        intro m hm1 hm
        have h := Real.log_le_log (by positivity) ((ih m hm).2.1 hm1)
        rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h
        linarith
      have hlo' : ∀ m : ℕ, 101 ≤ m → m < n →
          Real.log (1623 / 625) * m - Real.log (3 / 2) ≤ ψ (m : ℝ) := by
        intro m hm1 hm
        have hpos : (0 : ℝ) < (Nat.lcmUpto m : ℝ) := by exact_mod_cast Nat.lcmUpto_pos m
        have h := Real.log_le_log (by positivity) ((ih m hm).2.2 hm1)
        rw [Real.log_pow, Real.log_mul (by norm_num) hpos.ne',
          ← Chebyshev.psi_eq_log_lcmUpto] at h
        linarith
      obtain ⟨hU, hL⟩ := sylv_unit_step_sharp ha1 ha2 hb1 hb2 hc1 (by omega : 101000 ≤ n)
        hup hlo hlo'
      rw [Chebyshev.psi_eq_log_lcmUpto] at hU hL
      have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
      have hLe : (1623 / 625 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ) := by
        have h := Real.exp_le_exp.mpr hL
        rwa [Real.exp_log hpos, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
      refine ⟨?_, fun _ => hLe, fun _ => by linarith⟩
      have h := Real.exp_le_exp.mpr hU
      rwa [Real.exp_log hpos, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h

/-- **Sharper unit-constant Sylvester-30030 upper bound:** `lcm(1..n) ≤ 2.85^n` for every `n`
(T13: `2.86^n`; T12 reached `2.85` only with the constant `e^(2·10^11)`). -/
theorem lcmUpto_le_unit_sharp (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ (57 / 20 : ℝ) ^ n :=
  (lcmUpto_sharp_coupled n).1

/-- **Sharper unit-constant Sylvester-30030 lower bound:** `2.5968^n ≤ lcm(1..n)` for every
`n ≥ 223` (T13: `2.588^n` for `n ≥ 101`).  The only failure in `[101, 223)` is `n = 222`. -/
theorem lcmUpto_ge_unit_sharp {n : ℕ} (hn : 223 ≤ n) :
    (1623 / 625 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ) :=
  (lcmUpto_sharp_coupled n).2.1 hn

/-- From `n = 101` on: `2.5968^n ≤ (3/2) lcm(1..n)`. -/
theorem lcmUpto_ge_unit_sharp_of_ge {n : ℕ} (hn : 101 ≤ n) :
    (1623 / 625 : ℝ) ^ n ≤ 3 / 2 * (Nat.lcmUpto n : ℝ) :=
  (lcmUpto_sharp_coupled n).2.2 hn

/-- All-`n` form of the lower bound: `2.5968^n ≤ 9 lcm(1..n)`. -/
theorem lcmUpto_ge_unit_sharp_all (n : ℕ) : (1623 / 625 : ℝ) ^ n ≤ 9 * (Nat.lcmUpto n : ℝ) := by
  by_cases hn : n < 101000
  · exact (lcm_base_sharp hn).2.2.2
  · have h := lcmUpto_ge_unit_sharp (by omega : 223 ≤ n)
    have hpos : (0 : ℝ) ≤ (Nat.lcmUpto n : ℝ) := Nat.cast_nonneg _
    linarith

/-- Chebyshev form: `ψ(n) ≤ n log 2.85` for all `n`. -/
theorem psi_le_unit_sharp (n : ℕ) : ψ (n : ℝ) ≤ n * Real.log (57 / 20) := by
  have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) (lcmUpto_le_unit_sharp n)
  rwa [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h

/-- Chebyshev form: `ψ(n) ≥ n log 2.5968` for `n ≥ 223`. -/
theorem psi_ge_unit_sharp {n : ℕ} (hn : 223 ≤ n) : n * Real.log (1623 / 625) ≤ ψ (n : ℝ) := by
  have h := Real.log_le_log (by positivity) (lcmUpto_ge_unit_sharp hn)
  rwa [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h

end SylvesterSharp

/-! ## Section 3: usable-prefactor two-logarithm measures at exponent `8.84` -/

section TwoLogSharp

open Collatz.Theory.RhinWuTwoLogAndHermitePade
open Collatz.Theory.HigherOrderPadeAndMeasures
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.EffectiveIrrationality

private theorem rwWeight_cast' :
    (rwWeight : ℝ) = 18 ^ 14 * 19 ^ 23 * 20 ^ 5 * 62 ^ 3 * 21 * 22 ^ 26 := by
  norm_num [rwWeight]

private theorem log_ratio_le' {Q ρ : ℝ} (hQ : 0 < Q) (hρ : 1 < ρ) {a b : ℕ} (hb : 0 < b)
    (h : Q ^ b ≤ ρ ^ a) : Real.log Q / Real.log ρ ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog := Real.log_le_log (pow_pos hQ b) h
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_le_iff₀ (Real.log_pos hρ), div_mul_eq_mul_div, le_div_iff₀ hb']
  linarith

/-- **Usable-prefactor effective two-log record (zero PNT):**
`|S log 2 - K log 3| ≥ 10^{-174} / K^{8.84}` for all `K ≥ 1`, from the unit-constant bound
`lcm(1..n) ≤ 2.85^n` and T12's degree-72 kernel (`log Q / log ρ ≈ 8.8342`).
T12 had this exponent only with the prefactor `e^{-3·10^{12}}`; T13 had `10^{-174} / K^{8.9}`. -/
theorem two_log_power_bound_884 (S K : ℕ) (hk : 0 < K) :
    1 / ((10 : ℝ) ^ 174 * (K : ℝ) ^ (221 / 25 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  apply two_log_power_transfer_8912
    (F := fun k => 1 / ((10 : ℝ) ^ 174 * (k : ℝ) ^ (221 / 25 : ℝ))) _ _ S K hk
  · intro k hk'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have hrpow : (1 : ℝ) ≤ (k : ℝ) ^ (221 / 25 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (20 : ℝ) ≤ 10 ^ 174).trans
      (le_mul_of_one_le_right (by positivity) hrpow)
  · intro m n k hm hn hmn
    have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    let Q : ℝ := 8594 * 10 ^ 147
    let ρ : ℝ := 1217 * 10 ^ 14
    let μ := Real.log Q / Real.log ρ
    have hμ : μ ≤ 221 / 25 :=
      (log_ratio_le' (a := 221) (b := 25) (by norm_num [Q]) (by norm_num [ρ]) (by norm_num)
        (by norm_num [Q, ρ])).trans_eq (by norm_num)
    have hstep := two_log_of_lcm_bound_rw (C := 1) (L := 57 / 20) (Q := Q) (ρ := ρ)
      (by norm_num) (by norm_num) (by norm_num [Q]) (by norm_num [ρ])
      (fun r => by simpa only [one_mul] using lcmUpto_le_unit_sharp r)
      (by rw [rwWeight_cast']; norm_num [Q]) (by norm_num [ρ]) hm hn hmn
    refine le_trans ?_ hstep
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hmax_le : max (1 : ℝ) (2 * (9 * 1 * (57 / 20 : ℝ) ^ 2)) ≤ 147 := by
      apply max_le <;> norm_num
    have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) (2 * (9 * 1 * (57 / 20 : ℝ) ^ 2)) := le_max_left _ _
    have hU : (max (1 : ℝ) (2 * (9 * 1 * (57 / 20 : ℝ) ^ 2))) ^ μ ≤
        (147 : ℝ) ^ (221 / 25 : ℝ) := by
      calc (max (1 : ℝ) (2 * (9 * 1 * (57 / 20 : ℝ) ^ 2))) ^ μ
          ≤ (max (1 : ℝ) (2 * (9 * 1 * (57 / 20 : ℝ) ^ 2))) ^ (221 / 25 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hmax1 hμ
        _ ≤ (147 : ℝ) ^ (221 / 25 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hmax_le (by norm_num)
    have hKpow : (k : ℝ) ^ μ ≤ (k : ℝ) ^ (221 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 hμ
    have hc : 2 * (190 * 1 * (57 / 20 : ℝ) ^ 2) * Q * (147 : ℝ) ^ (221 / 25 : ℝ) ≤
        (10 : ℝ) ^ 174 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 25 ≠ 0) (by positivity)
      rw [mul_pow, ← Real.rpow_natCast ((147 : ℝ) ^ (221 / 25 : ℝ)) 25,
        ← Real.rpow_mul (by norm_num)]
      have h221 : (221 / 25 : ℝ) * (25 : ℕ) = (221 : ℕ) := by norm_num
      rw [h221, Real.rpow_natCast]
      norm_num [Q]
    have hc' : 2 * (190 * 1 * (57 / 20 : ℝ) ^ 2) * Q *
        (max (1 : ℝ) (2 * (9 * 1 * (57 / 20 : ℝ) ^ 2))) ^ μ ≤ (10 : ℝ) ^ 174 :=
      (mul_le_mul_of_nonneg_left hU (by positivity)).trans hc
    exact mul_le_mul hc' hKpow (by positivity) (by positivity)

private theorem pow_le_rpow_of_le' {K : ℕ} (hK : 1 ≤ K) {e : ℕ} {x : ℝ} (hx : (e : ℝ) ≤ x) :
    (K : ℝ) ^ e ≤ (K : ℝ) ^ x := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) hx

/-- **Unit-prefactor effective bound at exponent `8.89`, all heights `K ≥ 2`, zero PNT:**
`|S log 2 - K log 3| ≥ 1 / K^{8.89}` (T13: `8.95`).  Glues T13's exponent-one windows through
`10^3500` with `two_log_power_bound_884` beyond. -/
theorem two_log_power_bound_889_of_two_le (S K : ℕ) (hk : 2 ≤ K) :
    1 / (K : ℝ) ^ (889 / 100 : ℝ) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < K := by linarith
  have hK0 : 0 < K := Nat.lt_of_lt_of_le (by norm_num) hk
  have h8 : (K : ℝ) ^ 8 ≤ (K : ℝ) ^ (889 / 100 : ℝ) := pow_le_rpow_of_le' hK0 (by norm_num)
  by_cases h105 : K ≤ 10 ^ 105
  · refine le_trans ?_ (two_log_window_sharp_nat S K (by omega) h105)
    apply one_div_le_one_div_of_le (by positivity)
    have h7 : (2 : ℝ) ^ 7 ≤ (K : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hK2 7
    calc 82 * (K : ℝ) ≤ (K : ℝ) ^ 7 * K := by nlinarith
      _ = (K : ℝ) ^ 8 := by ring
      _ ≤ _ := h8
  by_cases h3500 : K ≤ 10 ^ 3500
  · refine le_trans ?_ (two_log_window_large_nat S K hK0 h3500)
    apply one_div_le_one_div_of_le (by positivity)
    have hK14 : (14 : ℝ) ≤ K := by
      have h1 : (10 : ℕ) ^ 105 < K := Nat.lt_of_not_ge h105
      have h2 : (14 : ℕ) ≤ 10 ^ 105 := by norm_num
      exact_mod_cast h2.trans h1.le
    have h4 : (14 : ℝ) ^ 4 ≤ (K : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hK14 4
    have h3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ (le_trans (by norm_num) hK2)
    calc 12000 * (K : ℝ) ≤ (K : ℝ) ^ 4 * K :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) h4) hKpos.le
      _ ≤ (K : ℝ) ^ 4 * K * (K : ℝ) ^ 3 := le_mul_of_one_le_right (by positivity) h3
      _ = (K : ℝ) ^ 8 := by ring
      _ ≤ _ := h8
  refine le_trans ?_ (two_log_power_bound_884 S K hK0)
  apply one_div_le_one_div_of_le (by positivity)
  have hKbig : (10 : ℝ) ^ 3500 ≤ K := by
    have h' : ((10 ^ 3500 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.lt_of_not_ge h3500).le
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
  have h174 : (10 : ℝ) ^ 174 ≤ (K : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : (10 : ℝ) ^ 174 ≤ ((10 : ℝ) ^ 3500) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 3500, ← Real.rpow_mul (by norm_num)]
      have : (10 : ℝ) ^ 174 = (10 : ℝ) ^ (174 : ℝ) := (Real.rpow_natCast _ 174).symm
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by positivity) hKbig (by norm_num))
  calc (10 : ℝ) ^ 174 * (K : ℝ) ^ (221 / 25 : ℝ)
      ≤ (K : ℝ) ^ (1 / 20 : ℝ) * (K : ℝ) ^ (221 / 25 : ℝ) := by gcongr
    _ = (K : ℝ) ^ ((1 / 20 : ℝ) + 221 / 25) := (Real.rpow_add hKpos _ _).symm
    _ = (K : ℝ) ^ (889 / 100 : ℝ) := by norm_num

/-- **All-height effective bound with the optimal prefactor and exponent `8.89`:**
`|S log 2 - K log 3| ≥ log (4/3) / K^{8.89}` for every `K ≥ 1` (equality at `(S, K) = (2, 1)`). -/
theorem two_log_power_bound_889 (S K : ℕ) (hk : 0 < K) :
    Real.log (4 / 3) / (K : ℝ) ^ (889 / 100 : ℝ) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  rcases eq_or_ne K 1 with rfl | h1
  · simpa only [Nat.cast_one, one_pow, Real.one_rpow, div_one] using
      SmoothPartsAndSUnits.two_log_power_bound_optimal S 1 (by decide)
  have hc : Real.log (4 / 3) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).trans (by norm_num)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hk
  exact (div_le_div_of_nonneg_right hc (Real.rpow_nonneg hKpos.le _)).trans
    (two_log_power_bound_889_of_two_le S K (by omega))

/-- The sharpened three-regime floor: exponent one through `10^3500`, exponent `8.84` beyond. -/
noncomputable def twoLogFloorSharp (K : ℕ) : ℝ :=
  if K ≤ 10 ^ 105 then 1 / (82 * (K : ℝ))
  else if K ≤ 10 ^ 3500 then 1 / (12000 * (K : ℝ))
  else 1 / ((10 : ℝ) ^ 174 * (K : ℝ) ^ (221 / 25 : ℝ))

theorem twoLogFloorSharp_pos {K : ℕ} (hK : 0 < K) : 0 < twoLogFloorSharp K := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  unfold twoLogFloorSharp
  split_ifs <;> positivity

/-- **Pareto-optimal floor at every height** (T13's `twoLogFloor` with the last regime sharpened
from `K^{-8.9}` to `K^{-8.84}`). -/
theorem two_log_floor_sharp_bound (S K : ℕ) (hk : 0 < K) :
    twoLogFloorSharp K ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  unfold twoLogFloorSharp
  split_ifs with h1 h2
  · exact two_log_window_sharp_nat S K hk h1
  · exact two_log_window_large_nat S K hk h2
  · exact two_log_power_bound_884 S K hk

open Collatz.Wave3.TwoSidedCycles in
/-- `twoLogFloorSharp` packaged as a `LinearFormBound`. -/
theorem twoLogFloorSharp_linearFormBound : LinearFormBound twoLogFloorSharp := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 from hg)] using
    two_log_floor_sharp_bound S K hk

/-- **Effective irrationality measure of `log₂ 3` with exponent `9.89`:**
`|log 3 / log 2 - S / K| ≥ log (4/3) / K^{9.89}` for every `K ≥ 1`. -/
theorem log_two_three_irrationality_measure_989 (S K : ℕ) (hk : 0 < K) :
    Real.log (4 / 3) / (K : ℝ) ^ (989 / 100 : ℝ) ≤ |Real.log 3 / Real.log 2 - (S : ℝ) / K| := by
  have h := two_log_power_bound_889 S K hk
  have hK : (0 : ℝ) < K := by exact_mod_cast hk
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h43 : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
  have hid : Real.log 3 / Real.log 2 - (S : ℝ) / K =
      -((S : ℝ) * Real.log 2 - K * Real.log 3) / (K * Real.log 2) := by
    field_simp; ring
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos hK h2), le_div_iff₀ (mul_pos hK h2)]
  have hsplit : (K : ℝ) ^ (989 / 100 : ℝ) = (K : ℝ) ^ (889 / 100 : ℝ) * K := by
    rw [show (989 / 100 : ℝ) = 889 / 100 + 1 by norm_num, Real.rpow_add hK, Real.rpow_one]
  have hpos : 0 < (K : ℝ) ^ (889 / 100 : ℝ) := Real.rpow_pos_of_pos hK _
  calc Real.log (4 / 3) / (K : ℝ) ^ (989 / 100 : ℝ) * (K * Real.log 2)
      = Real.log (4 / 3) / (K : ℝ) ^ (889 / 100 : ℝ) * Real.log 2 := by
        rw [hsplit]; field_simp
    _ ≤ Real.log (4 / 3) / (K : ℝ) ^ (889 / 100 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h2' (div_nonneg h43 hpos.le)
    _ ≤ _ := by rw [mul_one]; exact h

end TwoLogSharp

/-! ## Section 4: effective moving-shift exponent `6.8 < 7` from the sharper Sylvester bounds -/

section KummerSharp

open Collatz.Theory.RhinWuTwoLogAndHermitePade
open Collatz.Theory.HigherOrderPadeAndMeasures
open Collatz.Theory.EffectiveLinearFormsAndPade

open private log_aux_enclosures from Collatz.Theory.RhinWuTwoLogAndHermitePade

private theorem lcm_ratio_pos' {a c : ℕ} (hac : a ≤ c) : 0 < Nat.lcmUpto c / Nat.lcmUpto a := by
  have hd := Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hac)
  by_contra! h0
  rw [Nat.le_zero.mp h0, zero_mul] at hd
  exact Nat.lcmUpto_ne_zero _ hd.symm

private theorem log_tangent256 {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / 256 + 8 * Real.log 2 - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 256))
  rw [Real.log_div hx.ne' (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow] at h
  push_cast at h
  linarith

private theorem log_lcm_ge' (n : ℕ) :
    (n : ℝ) * Real.log (1623 / 625) - 2 * Real.log 3 ≤ Real.log (Nat.lcmUpto n : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have h := Real.log_le_log (by positivity) (lcmUpto_ge_unit_sharp_all n)
  rw [Real.log_pow, Real.log_mul (by norm_num) hpos.ne', show (9 : ℝ) = 3 ^ 2 by norm_num,
    Real.log_pow] at h
  push_cast at h
  linarith

private theorem log_lcm_le' (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ (n : ℝ) * Real.log (57 / 20) := by
  have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) (lcmUpto_le_unit_sharp n)
  rwa [Real.log_pow] at h

private theorem log_lcm_ratio' {a c : ℕ} (hac : a ≤ c) :
    Real.log ((Nat.lcmUpto c / Nat.lcmUpto a : ℕ) : ℝ) =
      Real.log (Nat.lcmUpto c : ℝ) - Real.log (Nat.lcmUpto a : ℝ) := by
  have ha : (Nat.lcmUpto a : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero a
  have hc : (Nat.lcmUpto c : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero c
  rw [Nat.cast_div (Nat.lcmUpto_dvd_lcmUpto hac) ha, Real.log_div hc ha]

private theorem log_factorial_pred' {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m - 1).factorial : ℝ) = Real.log (m.factorial : ℝ) - Real.log (m : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk hf]
  ring

/-- **Sharper effective growth of T13's Kummer divisor:** `5.94^r ≤ 2^27 · kummerDivisor r`
(T13: `(16/3)^r ≤ 2^22 · kummerDivisor r`; exponential rate now `e^1.7950 ≈ 6.02` before
rounding).  Same divisor, same proof, with `lcm(1..n) ≤ 2.85^n` and `2.5968^n ≤ 9 lcm(1..n)`. -/
theorem kummerDivisor_growth_sharp {r : ℕ} (hr : 1 ≤ r) :
    (297 / 50 : ℝ) ^ r ≤ 2 ^ 27 * (kummerDivisor r : ℝ) := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := log_base_enclosures_sharp
  obtain ⟨h7l, h7u, h11l, h11u, -⟩ := log_aux_enclosures
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  have hR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hlr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hR1
  have htan := log_tangent256 hR0
  have s7 := (stirling_log_factorial_bounds (m := 7 * r) (by omega)).1
  have s2 := (stirling_log_factorial_bounds (m := 2 * r) (by omega)).1
  have s5 := (stirling_log_factorial_bounds (m := 5 * r) (by omega)).2
  have s4 := (stirling_log_factorial_bounds (m := 4 * r) (by omega)).2
  have p7 := log_factorial_pred' (m := 7 * r) (by omega)
  have p2 := log_factorial_pred' (m := 2 * r) (by omega)
  have l7r : Real.log ((7 * r : ℕ) : ℝ) = Real.log 7 + Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hR0.ne']; norm_num
  have l2r : Real.log ((2 * r : ℕ) : ℝ) = Real.log 2 + Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hR0.ne']; norm_num
  have l5r : Real.log ((5 * r : ℕ) : ℝ) = Real.log 5 + Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hR0.ne']; norm_num
  have l4r : Real.log ((4 * r : ℕ) : ℝ) = 2 * Real.log 2 + Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hR0.ne', Nat.cast_ofNat,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [l7r] at s7 p7
  rw [l2r] at s2 p2
  rw [l5r] at s5
  rw [l4r] at s4
  push_cast at s7 s2 s5 s4
  have w1 := log_lcm_ratio' (show 7 * r / 2 ≤ 4 * r - 1 by omega)
  have w2 := log_lcm_ratio' (show 7 * r / 3 ≤ (14 * r - 1) / 5 by omega)
  have u1 := log_lcm_ge' (4 * r - 1)
  have u2 := log_lcm_ge' ((14 * r - 1) / 5)
  have v1 := log_lcm_le' (7 * r / 2)
  have v2 := log_lcm_le' (7 * r / 3)
  have c1 : ((4 * r - 1 : ℕ) : ℝ) = 4 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : 14 * (r : ℝ) / 5 - 1 ≤ (((14 * r - 1) / 5 : ℕ) : ℝ) := by
    have h : 14 * r ≤ 5 * ((14 * r - 1) / 5) + 5 := by omega
    have h' : 14 * (r : ℝ) ≤ 5 * (((14 * r - 1) / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast h
    linarith
  have c3 : ((7 * r / 2 : ℕ) : ℝ) ≤ 7 * (r : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := 7 * r) (n := 2)
    push_cast at this; linarith
  have c4 : ((7 * r / 3 : ℕ) : ℝ) ≤ 7 * (r : ℝ) / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 7 * r) (n := 3)
    push_cast at this; linarith
  have ha0 : 0 ≤ Real.log (57 / 20 : ℝ) := by linarith
  have hb0 : 0 ≤ Real.log (1623 / 625 : ℝ) := by linarith
  rw [c1] at u1
  have u2' := mul_le_mul_of_nonneg_right c2 hb0
  have v1' := mul_le_mul_of_nonneg_right c3 ha0
  have v2' := mul_le_mul_of_nonneg_right c4 ha0
  have q2l := mul_le_mul_of_nonneg_left h2l.le hR0.le
  have q2u := mul_le_mul_of_nonneg_left h2u.le hR0.le
  have q3l := mul_le_mul_of_nonneg_left h3l.le hR0.le
  have q3u := mul_le_mul_of_nonneg_left h3u.le hR0.le
  have q5l := mul_le_mul_of_nonneg_left h5l.le hR0.le
  have q5u := mul_le_mul_of_nonneg_left h5u.le hR0.le
  have q7l := mul_le_mul_of_nonneg_left h7l hR0.le
  have q11u := mul_le_mul_of_nonneg_left h11u hR0.le
  have qal := mul_le_mul_of_nonneg_left ha2 hR0.le
  have qbl := mul_le_mul_of_nonneg_left hb1 hR0.le
  have hNpos : (0 : ℝ) < (kummerNum r : ℝ) := by exact_mod_cast kummerNum_pos hr
  have hDpos : (0 : ℝ) < (kummerDen r : ℝ) := by exact_mod_cast kummerDen_pos r
  have hlogN : Real.log (kummerNum r : ℝ) =
      Real.log ((7 * r - 1).factorial : ℝ) + Real.log ((2 * r - 1).factorial : ℝ) +
        Real.log ((Nat.lcmUpto (4 * r - 1) / Nat.lcmUpto (7 * r / 2) : ℕ) : ℝ) +
        Real.log ((Nat.lcmUpto ((14 * r - 1) / 5) / Nat.lcmUpto (7 * r / 3) : ℕ) : ℝ) := by
    have f1 : ((7 * r - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ((2 * r - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have g1 : ((Nat.lcmUpto (4 * r - 1) / Nat.lcmUpto (7 * r / 2) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (lcm_ratio_pos' (show 7 * r / 2 ≤ 4 * r - 1 by omega)).ne'
    have g2 : ((Nat.lcmUpto ((14 * r - 1) / 5) / Nat.lcmUpto (7 * r / 3) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (lcm_ratio_pos' (show 7 * r / 3 ≤ (14 * r - 1) / 5 by omega)).ne'
    unfold kummerNum
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) g2,
      Real.log_mul (by positivity) g1, Real.log_mul f1 f2]
  have hlogD : Real.log (kummerDen r : ℝ) =
      Real.log ((5 * r).factorial : ℝ) + Real.log ((4 * r).factorial : ℝ) := by
    have f1 : ((5 * r).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ((4 * r).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    unfold kummerDen
    rw [Nat.cast_mul, Real.log_mul f1 f2]
  have hlogL : Real.log (297 / 50 : ℝ) =
      3 * Real.log 3 + Real.log 11 - Real.log 2 - 2 * Real.log 5 := by
    rw [show (297 / 50 : ℝ) = 3 ^ 3 * 11 / (2 * 5 ^ 2) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    ring
  have hmain : (r : ℝ) * Real.log (297 / 50) ≤
      27 * Real.log 2 + Real.log (kummerNum r : ℝ) - Real.log (kummerDen r : ℝ) := by
    rw [hlogN, hlogD, w1, w2, p7, p2, hlogL]
    linarith only [s7, s2, s5, s4, u1, u2, u2', v1, v1', v2, v2', q2l, q2u, q3l, q3u, q5l, q5u,
      q7l, q11u, qal, qbl, htan, hlr0, h2l, h2u, h3l, h3u, h5l, h5u, h7l, h7u, hb1, hb2, hR1]
  have e27 : Real.exp (27 * Real.log 2) = 2 ^ 27 := by
    rw [show (27 : ℝ) * Real.log 2 = ((27 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have eL : Real.exp ((r : ℝ) * Real.log (297 / 50)) = (297 / 50 : ℝ) ^ r := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp := Real.exp_le_exp.mpr hmain
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hNpos, Real.exp_log hDpos, e27, eL] at hexp
  have hG : (kummerNum r : ℝ) ≤ (kummerDivisor r : ℝ) * (kummerDen r : ℝ) := by
    have hg : Nat.gcd (kummerNum r) (kummerDen r) ≤ kummerDen r :=
      Nat.le_of_dvd (kummerDen_pos r) (Nat.gcd_dvd_right _ _)
    have h1 : kummerNum r = kummerDivisor r * Nat.gcd (kummerNum r) (kummerDen r) :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have h2 : kummerNum r ≤ kummerDivisor r * kummerDen r := by
      calc kummerNum r = kummerDivisor r * Nat.gcd (kummerNum r) (kummerDen r) := h1
        _ ≤ kummerDivisor r * kummerDen r := Nat.mul_le_mul_left _ hg
    exact_mod_cast h2
  calc (297 / 50 : ℝ) ^ r ≤ (2 : ℝ) ^ 27 * (kummerNum r : ℝ) / (kummerDen r : ℝ) := hexp
    _ ≤ (2 : ℝ) ^ 27 * ((kummerDivisor r : ℝ) * (kummerDen r : ℝ)) / (kummerDen r : ℝ) := by
        gcongr
    _ = 2 ^ 27 * (kummerDivisor r : ℝ) := by field_simp

/-- **Symmetric effective `S`-unit gap with exponent `6.8 = 34/5 < 7`** (no PNT):
for positive `d, e ≤ M` with `|3^k d - 2^m e| ≤ M`,
`max (3^k d, 2^m e)^5 ≤ 2^2083 · M^34`, i.e. `max (3^k d, 2^m e) ≤ 2^416.6 · M^6.8`.
Same `(5:4)` rows and the same `kummerDivisor`; only the Chebyshev input is sharper. -/
theorem symmetric_sunit_gap_frac {k m d e M : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdM : d ≤ M) (heM : e ≤ M)
    (hM1 : 3 ^ k * d ≤ 2 ^ m * e + M) (hM2 : 2 ^ m * e ≤ 3 ^ k * d + M) :
    (max (3 ^ k * d) (2 ^ m * e)) ^ 5 ≤ 2 ^ 2083 * M ^ 34 := by
  have h := moving_shift_two_sided_frac_of_Q_divisor (G := kummerDivisor) (L := 297 / 50)
    (u := 121 / 4) (p := 29) (q := 5) (N := 27) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun r hr => kummerDivisor_growth_sharp hr)
    (fun r n b j hr hn hb hsum hj => kummerDivisor_dvd_Q_term hr hn hb hsum hj)
    hd he hdM heM hM1 hM2
  simpa only [show 28 * 5 + (40 + 27) * 29 = 2083 by decide, show 29 + 5 = 34 by decide] using h

/-- One-sided forms of the exponent-`6.8` gap, in T13's moving-shift shape (both directions). -/
theorem moving_shift_effective_frac_up {t D k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (ht : t = 3 ^ k * d) (hV : t + D = 2 ^ m * e) :
    t ^ 5 ≤ 2 ^ 2083 * (max D (max d e)) ^ 34 := by
  have h := symmetric_sunit_gap_frac (k := k) (m := m) (M := max D (max d e)) hd he
    ((le_max_left d e).trans (le_max_right _ _)) ((le_max_right d e).trans (le_max_right _ _))
    (by omega) (by have := le_max_left D (max d e); omega)
  rw [ht]
  exact (Nat.pow_le_pow_left (le_max_left _ _) 5).trans h

theorem moving_shift_effective_frac_down {t D k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (ht : t = 3 ^ k * d) (hV : t = 2 ^ m * e + D) :
    t ^ 5 ≤ 2 ^ 2083 * (max D (max d e)) ^ 34 := by
  have h := symmetric_sunit_gap_frac (k := k) (m := m) (M := max D (max d e)) hd he
    ((le_max_left d e).trans (le_max_right _ _)) ((le_max_right d e).trans (le_max_right _ _))
    (by have := le_max_left D (max d e); omega) (by omega)
  rw [ht]
  exact (Nat.pow_le_pow_left (le_max_left _ _) 5).trans h

open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth PadeSmoothSeparation

private theorem logb_of_product_frac {A J q t d : ℕ} (ht : 0 < t) (hd : 0 < d) (hq : 0 < q)
    (bound : t ^ q ≤ 2 ^ A * d ^ J) :
    Real.logb 2 t ≤ (A : ℝ) / q + (J : ℝ) / q * Real.logb 2 d := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have cap := Real.logb_le_logb_of_le base (by positivity : 0 < ((t : ℝ)) ^ q)
    (show (t : ℝ) ^ q ≤ (2 : ℝ) ^ A * (d : ℝ) ^ J by exact_mod_cast bound)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one base, mul_one] at cap
  have e : (A : ℝ) / q + (J : ℝ) / q * Real.logb 2 d = ((A : ℝ) + J * Real.logb 2 d) / q := by
    ring
  rw [e, le_div_iff₀ hqR]
  linarith

private theorem delta_bounds_t14 : 1584962 / 1000000 < delta ∧ delta < 1584963 / 1000000 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold delta
  constructor
  · exact (lt_div_iff₀ htwo).mpr (by linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9])
  · exact (div_lt_iff₀ htwo).mpr (by linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9])

private theorem bitHeight_nonneg_t14 (v : ℕ) : 0 ≤ bitHeight v :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) v] : 1 ≤ (v : ℝ) + 1)

/-- Effective two-circuit affine slope `2.4261 = δ² - (δ - 1)/6.8` (T13: `2.4286`), i.e.
per-circuit base `√2.4261 ≈ 1.55759` (T13: `1.55840`). -/
theorem twoCircuit_effective_frac {x y z : ℕ} {a b : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight z ≤ (24261 / 10000 : ℝ) * bitHeight x + 38 := by
  have win : bitHeight x ≤ (2083 / 5 : ℝ) + (34 / 5 : ℝ) * a.fall ∨
      bitHeight x ≤ (2083 / 5 : ℝ) + (34 / 5 : ℝ) * max (cofactorBits a x) (cofactorBits b y) := by
    refine circuitWindow_of_movingShift (by norm_num) ?_ f g
    intro t D k m d e ht hD _ _ hd he hT hV
    have h := moving_shift_effective_frac_up hd he hT hV
    rcases le_total (max d e) D with h₁ | h₁
    · rw [max_eq_left h₁] at h
      left
      have := logb_of_product_frac ht hD (by norm_num : 0 < 5) h
      norm_num at this ⊢
      exact this
    · rw [max_eq_right h₁] at h
      right
      rcases le_total d e with h₂ | h₂
      · rw [max_eq_right h₂] at h
        have := logb_of_product_frac ht he (by norm_num : 0 < 5) h
        norm_num at this ⊢
        exact this.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))
      · rw [max_eq_left h₂] at h
        have := logb_of_product_frac ht hd (by norm_num : 0 < 5) h
        norm_num at this ⊢
        exact this.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)))
  have cap := twoCircuit_of_separation_window (A := 2083 / 5) (L := 34 / 5) (by norm_num) f g win
  have ⟨lo, hi⟩ := delta_bounds_t14
  have hs : delta ^ 2 - (delta - 1) / (34 / 5) ≤ 24261 / 10000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  linarith only [cap, mul_le_mul_of_nonneg_right hs (bitHeight_nonneg_t14 x), hi]

/-- **Effective multi-circuit odd-step ceiling with per-circuit base `√2.4261 ≈ 1.55759`**
(T13: `41 · m · h · (√2.4286)^m`). -/
theorem multiCircuit_effective_frac {x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (hx : 0 < x) :
    (circuitOdds cs : ℝ) ≤ 44 * cs.length * bitHeight x *
      (Real.sqrt (24261 / 10000)) ^ cs.length := by
  have cap := affine_pair_odd_ceiling (by norm_num) (by norm_num)
    (@twoCircuit_effective_frac) p hx
  have h : delta * (1 + 38 / (24261 / 10000 - 1)) ≤ 44 := by
    have := delta_bounds_t14.2
    nlinarith only [this]
  exact cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
      (bitHeight_nonneg_t14 x)) (pow_nonneg (Real.sqrt_nonneg _) _))

end KummerSharp

/-! ## Section 5: keyed interpolation determinants in several variables (Schwarz lemma) -/

section KeyedDet

open Finset Filter
open scoped Topology

/-- Counting core of the multi-variable Schwarz lemma: if at most `N T` rows have
weight below `T`, the total weight is at least `∑_{T=1}^{W} (n - N T)`. -/
private theorem sum_trunc_le_sum {n W : ℕ} (e : Fin n → ℕ) (N : ℕ → ℕ)
    (hcount : ∀ T, T ≤ W → (univ.filter fun i => e i < T).card ≤ N T) :
    ∑ T ∈ Icc 1 W, (n - N T) ≤ ∑ i, e i := by
  calc ∑ T ∈ Icc 1 W, (n - N T)
      ≤ ∑ T ∈ Icc 1 W, (univ.filter fun i : Fin n => T ≤ e i).card := by
        apply sum_le_sum
        intro T hT
        have h1 := hcount T (mem_Icc.mp hT).2
        have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i => e i < T)
        simp only [not_lt, card_univ, Fintype.card_fin] at h2
        omega
    _ = ∑ T ∈ Icc 1 W, ∑ i : Fin n, if T ≤ e i then 1 else 0 := by
        simp only [card_filter]
    _ = ∑ i : Fin n, ∑ T ∈ Icc 1 W, if T ≤ e i then 1 else 0 := sum_comm
    _ ≤ ∑ i, e i := by
        apply sum_le_sum
        intro i _
        rw [← card_filter]
        calc _ ≤ (Icc 1 (e i)).card := card_le_card (by
              intro T hT
              simp only [mem_filter, mem_Icc] at hT ⊢
              omega)
          _ = e i := by simp

private theorem det_keyed_modes_le {n W : ℕ} {P : Type*} (wt : P → ℕ) (N : ℕ → ℕ)
    (hN : ∀ T, T ≤ W → ∀ s : Finset P, (∀ x ∈ s, wt x < T) → s.card ≤ N T)
    (e : Fin n → ℕ) (v : P → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hA : ∀ i j, |A i j| ≤ q ^ e i)
    (hrow : ∀ i, e i < W → ∃ x : P, wt x = e i ∧ A i = v x) :
    |A.det| ≤ n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T)) := by
  classical
  by_cases hdet : A.det = 0
  · rw [hdet, abs_zero]
    positivity
  · have hcount : ∀ T, T ≤ W → (univ.filter fun i => e i < T).card ≤ N T := by
      intro T hT
      set S := univ.filter fun i => e i < T with hS
      have hlow : ∀ i : S, e i.1 < W := fun i => lt_of_lt_of_le (mem_filter.mp i.2).2 hT
      let f : S → P := fun i => Classical.choose (hrow i.1 (hlow i))
      have hf : ∀ i : S, wt (f i) = e i.1 ∧ A i.1 = v (f i) :=
        fun i => Classical.choose_spec (hrow i.1 (hlow i))
      have hinj : Function.Injective f := by
        intro i j h
        apply Subtype.ext
        by_contra hne
        exact hdet (Matrix.det_zero_of_row_eq hne (by rw [(hf i).2, (hf j).2, h]))
      calc S.card = (S.attach.image f).card := by
            rw [card_image_of_injective _ hinj, card_attach]
        _ ≤ N T := hN T hT _ (by
            intro x hx
            obtain ⟨i, -, rfl⟩ := mem_image.mp hx
            rw [(hf i).1]
            exact (mem_filter.mp i.2).2)
    calc
      |A.det| ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, |A (σ i) i| := by
        rw [Matrix.det_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        apply sum_congr rfl
        intro σ _
        change (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) _ = _
        rw [AbsoluteValue.map_units_int_smul, map_prod]
        rfl
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), q ^ (∑ i, e i) := by
        apply sum_le_sum
        intro σ _
        rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hA (σ i) i)
      _ ≤ n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T)) := by
        simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'
          (sum_trunc_le_sum e N hcount)) (by positivity)

/-- **Keyed multi-variable Schwarz lemma, finite form.** Each row is a finite combination
of modes of size `q ^ e`. Modes of weight below `W` are pure: they are one of the shapes
`v x`, `x : P`, with `wt x` equal to their weight. If at most `N T` keys have weight below
`T`, the determinant gains the factor `q ^ ∑_{T=1}^{W} (n - N T)`. -/
theorem det_keyed_mode_sums_le {n W : ℕ} {P κ : Type*} [Fintype κ] (wt : P → ℕ) (N : ℕ → ℕ)
    (hN : ∀ T, T ≤ W → ∀ s : Finset P, (∀ x ∈ s, wt x < T) → s.card ≤ N T)
    (c : Fin n → κ → ℝ) (e : Fin n → κ → ℕ) (u : Fin n → κ → Fin n → ℝ)
    (v : P → Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ i k j, |u i k j| ≤ q ^ e i k)
    (hv : ∀ i k, e i k < W → ∃ x : P, wt x = e i k ∧ u i k = v x) :
    |(Matrix.of fun i j => ∑ k, c i k * u i k j).det| ≤
      (n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T))) * ∏ i, ∑ k, |c i k| := by
  classical
  let row (i : Fin n) (k : κ) (j : Fin n) := c i k * u i k j
  let D := (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap
  have hexpand : (Matrix.of fun i j => ∑ k, c i k * u i k j).det =
      ∑ r : Fin n → κ, (Matrix.of fun i j => row i (r i) j).det := by
    convert D.map_sum row using 1
    · change Matrix.det _ = Matrix.det _
      congr 1
      ext i j
      simp [row]
    · rfl
  rw [hexpand]
  calc
    _ ≤ ∑ r : Fin n → κ, |(Matrix.of fun i j => row i (r i) j).det| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n → κ, (n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T))) *
          ∏ i, |c i (r i)| := by
      apply sum_le_sum
      intro r _
      change |(Matrix.of fun i j => c i (r i) * (Matrix.of fun i j => u i (r i) j) i j).det| ≤ _
      rw [Matrix.det_mul_column, abs_mul, Finset.abs_prod, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine det_keyed_modes_le wt N hN (fun i => e i (r i)) v _ hq hq'
        (fun i j => hu i (r i) j) ?_
      intro i hlt
      exact hv i (r i) hlt
    _ = _ := by rw [← mul_sum, Fintype.prod_sum]

/-- **Keyed multi-variable Schwarz lemma for absolutely convergent row series** over an
arbitrary index type, with an entrywise perturbation of relative size `q ^ W`. -/
theorem det_keyed_series_add_error_le {n W : ℕ} {P κ : Type*} (wt : P → ℕ) (N : ℕ → ℕ)
    (hN : ∀ T, T ≤ W → ∀ s : Finset P, (∀ x ∈ s, wt x < T) → s.card ≤ N T)
    (c : Fin n → κ → ℝ) (p : Fin n → κ → P) (u : Fin n → κ → Fin n → ℝ)
    (v : P → Fin n → ℝ) (H B : Fin n → ℝ) (F E : Matrix (Fin n) (Fin n) ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hu : ∀ i k j, |u i k j| ≤ q ^ wt (p i k))
    (hv : ∀ i k, u i k = v (p i k))
    (hF : ∀ i j, HasSum (fun k => c i k * u i k j) (F i j))
    (hH : ∀ i, HasSum (fun k => |c i k|) (H i))
    (hE : ∀ i j, |E i j| ≤ B i * q ^ W) :
    |(F + E).det| ≤
      (n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T))) * ∏ i, (H i + B i) := by
  classical
  let Pm (s : Finset κ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k ∈ s, c i k * u i k j
  have hP : Tendsto Pm atTop (𝓝 F) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hF i j
  have hcont : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => |(A + E).det| :=
    (continuous_id.add continuous_const).matrix_det.abs
  refine le_of_tendsto' (hcont.continuousAt.tendsto.comp hP) fun s => ?_
  let coeff (i : Fin n) : Option s → ℝ
    | none => B i
    | some k => c i k
  let deg (i : Fin n) : Option s → ℕ
    | none => W
    | some k => wt (p i k)
  let shape (i : Fin n) : Option s → Fin n → ℝ
    | none => fun j => E i j / B i
    | some k => u i k
  have hu' (i k j) : |shape i k j| ≤ q ^ deg i k := by
    cases k with
    | none =>
      change |E i j / B i| ≤ q ^ W
      rcases (hB i).eq_or_lt with h | h
      · simp [← h, hq]
      · rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm]
        exact hE i j
    | some k => exact hu i k j
  have havg := det_keyed_mode_sums_le wt N hN coeff deg shape v hq hq' hu'
    (by intro i k hk; cases k with
        | none => exact (Nat.lt_irrefl W hk).elim
        | some k => exact ⟨p i k, rfl, hv i k⟩)
  have hrec (i j) : B i * (E i j / B i) = E i j := by
    rcases (hB i).eq_or_lt with h | h
    · have hz := hE i j
      simp [← h] at hz ⊢
      exact hz.symm
    · field_simp
  have hmat : (Matrix.of fun i j => ∑ k, coeff i k * shape i k j) = Pm s + E := by
    ext i j
    rw [Matrix.of_apply, Fintype.sum_option]
    change B i * (E i j / B i) + (∑ k : s, c i k * u i k j) =
      (∑ k ∈ s, c i k * u i k j) + E i j
    rw [hrec, Finset.sum_coe_sort s (fun k => c i k * u i k j)]
    exact add_comm _ _
  rw [hmat] at havg
  apply havg.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => abs_nonneg _)
  intro i _
  rw [Fintype.sum_option]
  change |B i| + ∑ k : s, |c i k| ≤ H i + B i
  rw [abs_of_nonneg (hB i), add_comm, Finset.sum_coe_sort s (fun k => |c i k|)]
  exact add_le_add_left (sum_le_hasSum _ (fun _ _ => abs_nonneg _) (hH i)) _

/-- The Schwarz exponent of an `n × n` interpolation determinant in two variables with
vanishing order `W`: there are `T (T + 1) / 2` monomials of total degree below `T`. For
`W ≈ √(2 n)` it is `≈ (2 √2 / 3) n ^ (3/2)`. -/
def schwarzExponent₂ (n W : ℕ) : ℕ := ∑ T ∈ Finset.Icc 1 W, (n - (T + 1).choose 2)

/-- At most `T (T + 1) / 2` bidegrees have total degree below `T`. -/
theorem card_bidegree_lt_le {T : ℕ} (s : Finset (ℕ × ℕ)) (hs : ∀ x ∈ s, x.1 + x.2 < T) :
    s.card ≤ (T + 1).choose 2 := by
  classical
  calc s.card ≤ ((range T).biUnion fun m => antidiagonal m).card := card_le_card (by
        intro x hx
        rw [mem_biUnion]
        exact ⟨x.1 + x.2, mem_range.mpr (hs x hx), mem_antidiagonal.mpr rfl⟩)
    _ ≤ ∑ m ∈ range T, (antidiagonal m).card := card_biUnion_le
    _ = ∑ m ∈ range T, (m + 1) := by simp
    _ = ∑ m ∈ range (T + 1), m := by rw [sum_range_succ' (fun m => m)]; simp
    _ = (T + 1).choose 2 := by rw [sum_range_id, Nat.choose_two_right]

/-- **Two-variable exponential-polynomial Schwarz bound.** For nodes `(x j, y j)` in the
polydisc of radius `q R`, the interpolation determinant of the exponential monomials
`x ^ a y ^ b exp (λ x + μ y)`, perturbed entrywise by `B i q ^ W`, gains the factor
`q ^ schwarzExponent₂ n W` over the product of the row majorants at radius `R`. -/
theorem det_exp_polynomial_two_var_add_error_le {n W : ℕ} (a b : Fin n → ℕ)
    (lam mu B : Fin n → ℝ) (x y : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) {q R : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hR : 0 < R) (hx : ∀ j, |x j| ≤ q * R)
    (hy : ∀ j, |y j| ≤ q * R) (hB : ∀ i, 0 ≤ B i) (hE : ∀ i j, |E i j| ≤ B i * q ^ W) :
    |(Matrix.of fun i j =>
        x j ^ a i * y j ^ b i * Real.exp (lam i * x j + mu i * y j) + E i j).det| ≤
      (n.factorial * q ^ schwarzExponent₂ n W) *
        ∏ i, (R ^ (a i + b i) * Real.exp ((|lam i| + |mu i|) * R) + B i) := by
  let c (i : Fin n) (kl : ℕ × ℕ) : ℝ := R ^ (a i + b i) *
    ((lam i * R) ^ kl.1 / kl.1.factorial * ((mu i * R) ^ kl.2 / kl.2.factorial))
  let X (j : Fin n) := x j / R
  let Y (j : Fin n) := y j / R
  have hX (j) : |X j| ≤ q := by
    rw [show |X j| = |x j| / R by simp [X, abs_div, abs_of_pos hR], div_le_iff₀ hR]
    exact hx j
  have hY (j) : |Y j| ≤ q := by
    rw [show |Y j| = |y j| / R by simp [Y, abs_div, abs_of_pos hR], div_le_iff₀ hR]
    exact hy j
  have hexp (z : ℝ) : HasSum (fun k : ℕ => z ^ k / k.factorial) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hnorm (z : ℝ) : Summable fun k : ℕ => ‖z ^ k / (k.factorial : ℝ)‖ := by
    simpa [abs_div, abs_pow] using Real.summable_pow_div_factorial |z|
  have hsum (z w : ℝ) : Summable fun kl : ℕ × ℕ =>
      z ^ kl.1 / kl.1.factorial * (w ^ kl.2 / kl.2.factorial) :=
    summable_mul_of_summable_norm (R := ℝ) (f := fun k : ℕ => z ^ k / (k.factorial : ℝ))
      (g := fun k : ℕ => w ^ k / (k.factorial : ℝ)) (hnorm z) (hnorm w)
  have hu (i : Fin n) (kl : ℕ × ℕ) (j : Fin n) :
      |X j ^ (a i + kl.1) * Y j ^ (b i + kl.2)| ≤ q ^ ((a i + kl.1) + (b i + kl.2)) := by
    rw [abs_mul, abs_pow, abs_pow, pow_add q (a i + kl.1)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hX j) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hY j) _) (by positivity) (by positivity)
  have hF (i j : Fin n) : HasSum
      (fun kl : ℕ × ℕ => c i kl * (X j ^ (a i + kl.1) * Y j ^ (b i + kl.2)))
      (x j ^ a i * y j ^ b i * Real.exp (lam i * x j + mu i * y j)) := by
    rw [Real.exp_add]
    apply (((hexp (lam i * x j)).mul (hexp (mu i * y j)) (hsum _ _)).mul_left
      (x j ^ a i * y j ^ b i)).congr_fun
    intro kl
    simp only [c, X, Y, pow_add, div_pow, mul_pow]
    field_simp
  have hH (i : Fin n) : HasSum (fun kl : ℕ × ℕ => |c i kl|)
      (R ^ (a i + b i) * Real.exp ((|lam i| + |mu i|) * R)) := by
    rw [add_mul, Real.exp_add]
    apply (((hexp (|lam i| * R)).mul (hexp (|mu i| * R)) (hsum _ _)).mul_left
      (R ^ (a i + b i))).congr_fun
    intro kl
    simp [c, abs_div, abs_mul, abs_pow, abs_of_pos hR]
  exact det_keyed_series_add_error_le (P := ℕ × ℕ) (κ := ℕ × ℕ) (fun z => z.1 + z.2)
    (fun T => (T + 1).choose 2) (fun T _ s hs => card_bidegree_lt_le s hs) c
    (fun i kl => (a i + kl.1, b i + kl.2))
    (fun i kl j => X j ^ (a i + kl.1) * Y j ^ (b i + kl.2))
    (fun z j => X j ^ z.1 * Y j ^ z.2)
    (fun i => R ^ (a i + b i) * Real.exp ((|lam i| + |mu i|) * R)) B
    (Matrix.of fun i j => x j ^ a i * y j ^ b i * Real.exp (lam i * x j + mu i * y j)) E
    hq.le hq' hB hu (fun _ _ => rfl) hF hH hE

end KeyedDet

/-! ## Section 6: the three-logarithm interpolation determinant and its zero estimate -/

section ThreeLog

open Finset Matrix

/-- **Exact Liouville bound for column denominators.** If scaling column `c` of a rational
matrix by the positive integer `D c` makes every entry an integer, a nonzero determinant
is at least `1 / ∏ D c` in absolute value. -/
theorem det_liouville_of_column_denominators {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ)
    (D : Fin N → ℕ) (hD : ∀ c, 0 < D c) (hint : ∀ i c, ∃ z : ℤ, A i c * D c = z)
    (hne : A.det ≠ 0) : 1 ≤ |A.det| * ∏ c, (D c : ℚ) := by
  choose M hM using hint
  have hdet : (((Matrix.of M).det : ℤ) : ℚ) = (∏ c, (D c : ℚ)) * A.det := by
    rw [← Matrix.det_mul_row, Int.cast_det]
    congr 1
    ext i c
    simp only [Matrix.map_apply, Matrix.of_apply, ← hM, mul_comm]
  have hD0 : (0 : ℚ) < ∏ c, (D c : ℚ) := prod_pos fun c _ => by exact_mod_cast hD c
  have hz : (Matrix.of M).det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet
    exact (mul_ne_zero hD0.ne' hne) hdet.symm
  have h1 : (1 : ℚ) ≤ |(((Matrix.of M).det : ℤ) : ℚ)| := by
    have : 1 ≤ |(Matrix.of M).det| := Int.one_le_abs hz
    exact_mod_cast this
  rwa [hdet, abs_mul, abs_of_pos hD0, mul_comm] at h1

/-- The three-logarithm interpolation matrix. Its columns are the group points
`α₁ ^ r α₂ ^ s α₃ ^ t`, its rows the monomials `u ^ k v ^ m Y ^ l` in the two additive
coordinates `u = r b₃ - t b₁`, `v = s b₃ - t b₂` and the multiplicative coordinate `Y`. -/
def threeLogMatrix (α₁ α₂ α₃ : ℚ) (b₁ b₂ b₃ : ℤ) {N : ℕ} (k m l r s t : Fin N → ℕ) :
    Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i c => ((r c : ℚ) * b₃ - t c * b₁) ^ k i * ((s c : ℚ) * b₃ - t c * b₂) ^ m i *
    (α₁ ^ r c * α₂ ^ s c * α₃ ^ t c) ^ l i

/-- **Exact Liouville lower bound for the three-logarithm determinant**: a nonzero
determinant with `αᵢ = pᵢ / dᵢ` is at least `(d₁ ^ R₁ d₂ ^ R₂ d₃ ^ R₃) ^ (-L N)`. -/
theorem threeLog_liouville {N L R₁ R₂ R₃ p₁ p₂ p₃ d₁ d₂ d₃ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (b₁ b₂ b₃ : ℤ)
    (k m l r s t : Fin N → ℕ) (hl : ∀ i, l i ≤ L)
    (hr : ∀ c, r c ≤ R₁) (hs : ∀ c, s c ≤ R₂) (ht : ∀ c, t c ≤ R₃)
    (hnz : (threeLogMatrix (p₁ / d₁) (p₂ / d₂) (p₃ / d₃) b₁ b₂ b₃ k m l r s t).det ≠ 0) :
    1 ≤ |(threeLogMatrix (p₁ / d₁) (p₂ / d₂) (p₃ / d₃) b₁ b₂ b₃ k m l r s t).det| *
      ((d₁ : ℚ) ^ R₁ * d₂ ^ R₂ * d₃ ^ R₃) ^ (L * N) := by
  have h1 : (1 : ℚ) ≤ d₁ := by exact_mod_cast hd₁
  have h2 : (1 : ℚ) ≤ d₂ := by exact_mod_cast hd₂
  have h3 : (1 : ℚ) ≤ d₃ := by exact_mod_cast hd₃
  have e1 : (d₁ : ℚ) ≠ 0 := by positivity
  have e2 : (d₂ : ℚ) ≠ 0 := by positivity
  have e3 : (d₃ : ℚ) ≠ 0 := by positivity
  have hbase := det_liouville_of_column_denominators _
    (fun c => (d₁ ^ r c * d₂ ^ s c * d₃ ^ t c) ^ L)
    (fun c => pow_pos (mul_pos (mul_pos (pow_pos hd₁ _) (pow_pos hd₂ _)) (pow_pos hd₃ _)) _)
    ?_ hnz
  · refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    calc ∏ c : Fin N, (((d₁ ^ r c * d₂ ^ s c * d₃ ^ t c) ^ L : ℕ) : ℚ)
        ≤ ∏ _c : Fin N, ((d₁ : ℚ) ^ R₁ * d₂ ^ R₂ * d₃ ^ R₃) ^ L := by
          apply Finset.prod_le_prod₀ (fun c _ => by positivity)
          intro c _
          push_cast
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ h1 (hr c))
            (pow_le_pow_right₀ h2 (hs c)) (by positivity) (by positivity))
            (pow_le_pow_right₀ h3 (ht c)) (by positivity) (by positivity)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  · intro i c
    refine ⟨((r c : ℤ) * b₃ - t c * b₁) ^ k i * ((s c : ℤ) * b₃ - t c * b₂) ^ m i *
      ((p₁ : ℤ) ^ r c * p₂ ^ s c * p₃ ^ t c) ^ l i *
      ((d₁ : ℤ) ^ r c * d₂ ^ s c * d₃ ^ t c) ^ (L - l i), ?_⟩
    have hsplit : ((d₁ : ℚ) ^ r c * d₂ ^ s c * d₃ ^ t c) ^ L =
        ((d₁ : ℚ) ^ r c * d₂ ^ s c * d₃ ^ t c) ^ l i *
          ((d₁ : ℚ) ^ r c * d₂ ^ s c * d₃ ^ t c) ^ (L - l i) := by
      rw [← pow_add, Nat.add_sub_cancel' (hl i)]
    have hα : ((p₁ : ℚ) / d₁) ^ r c * (p₂ / d₂) ^ s c * (p₃ / d₃) ^ t c =
        ((p₁ : ℚ) ^ r c * p₂ ^ s c * p₃ ^ t c) / ((d₁ : ℚ) ^ r c * d₂ ^ s c * d₃ ^ t c) := by
      simp only [div_pow]
      field_simp
    simp only [threeLogMatrix, Matrix.of_apply]
    push_cast
    rw [hsplit, hα, div_pow]
    field_simp

/-- Exact splitting of a group point into its value on the two-parameter exponential
surface and a factor carrying the linear form. -/
theorem threeLog_factorization {α₁ α₂ α₃ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (h₃ : 0 < α₃)
    {b₁ b₂ b₃ : ℝ} (hb₃ : b₃ ≠ 0) (r s t l : ℕ) :
    (α₁ ^ r * α₂ ^ s * α₃ ^ t) ^ l =
      Real.exp (l * Real.log α₁ / b₃ * (r * b₃ - t * b₁) +
        l * Real.log α₂ / b₃ * (s * b₃ - t * b₂)) *
      Real.exp (l * t * (b₁ * Real.log α₁ + b₂ * Real.log α₂ + b₃ * Real.log α₃) / b₃) := by
  rw [← Real.exp_add]
  have h : l * Real.log α₁ / b₃ * (r * b₃ - t * b₁) +
      l * Real.log α₂ / b₃ * (s * b₃ - t * b₂) +
      l * t * (b₁ * Real.log α₁ + b₂ * Real.log α₂ + b₃ * Real.log α₃) / b₃ =
      (l : ℝ) * (r * Real.log α₁ + s * Real.log α₂ + t * Real.log α₃) := by
    field_simp
    ring
  rw [h, Real.exp_nat_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log h₁, Real.exp_log h₂, Real.exp_log h₃]

/-- An entry of the three-logarithm matrix is within relative error `ε` of the
two-variable exponential monomial, as soon as `2 |w| ≤ ε ≤ 1` for the form factor
`exp w`. -/
theorem threeLog_entry_error {x y lam mu w R ε : ℝ} (k m : ℕ) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hε : ε ≤ 1) (hw : 2 * |w| ≤ ε) :
    |x ^ k * y ^ m * (Real.exp (lam * x + mu * y) * Real.exp w) -
        x ^ k * y ^ m * Real.exp (lam * x + mu * y)| ≤
      R ^ (k + m) * Real.exp ((|lam| + |mu|) * R) * ε := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hv : |w| ≤ 1 := by linarith [abs_nonneg w]
  have he : |Real.exp w - 1| ≤ ε := (Real.abs_exp_sub_one_le hv).trans hw
  have hlx : lam * x ≤ |lam| * R := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hmy : mu * y ≤ |mu| * R := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  rw [show x ^ k * y ^ m * (Real.exp (lam * x + mu * y) * Real.exp w) -
      x ^ k * y ^ m * Real.exp (lam * x + mu * y) =
      (x ^ k * y ^ m * Real.exp (lam * x + mu * y)) * (Real.exp w - 1) by ring,
    abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _), pow_add]
  exact mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx k)
    (pow_le_pow_left₀ (abs_nonneg _) hy m) (by positivity) (by positivity))
    (Real.exp_le_exp.mpr (by rw [add_mul]; linarith)) (Real.exp_pos _).le (by positivity))
    he (abs_nonneg _) (by positivity)

/-- **Conditional three-logarithm lower bound.** Let `αᵢ = pᵢ / dᵢ` and
`Λ = b₁ log α₁ + b₂ log α₂ + b₃ log α₃` with `b₃ > 0`. If one `N × N` interpolation
determinant with row degrees `k + m ≤ K`, `l ≤ L` and column exponents `r ≤ R₁`, `s ≤ R₂`,
`t ≤ R₃` is nonzero, and the Schwarz majorant times the Liouville denominator is below
one, then `|Λ| > q ^ W b₃ / (2 L R₃)`. -/
theorem three_log_of_nonvanishing_det {N K L R₁ R₂ R₃ W p₁ p₂ p₃ d₁ d₂ d₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    {b₁ b₂ b₃ : ℤ} (hb₃ : 0 < b₃) (k m l r s t : Fin N → ℕ)
    (hkm : ∀ i, k i + m i ≤ K) (hl : ∀ i, l i ≤ L)
    (hr : ∀ c, r c ≤ R₁) (hs : ∀ c, s c ≤ R₂) (ht : ∀ c, t c ≤ R₃)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * b₃ + R₃ * |(b₁ : ℝ)| ≤ q * Rad)
    (hv : (R₂ : ℝ) * b₃ + R₃ * |(b₂ : ℝ)| ≤ q * Rad)
    (hnz : (threeLogMatrix (p₁ / d₁) (p₂ / d₂) (p₃ / d₃) b₁ b₂ b₃ k m l r s t).det ≠ 0)
    (hbudget : (N.factorial : ℝ) * q ^ schwarzExponent₂ N W *
        (2 * Rad ^ K * Real.exp (L * (|Real.log (p₁ / d₁)| + |Real.log (p₂ / d₂)|) *
          Rad / b₃)) ^ N *
        ((d₁ : ℝ) ^ R₁ * d₂ ^ R₂ * d₃ ^ R₃) ^ (L * N) < 1) :
    q ^ W * b₃ < 2 * L * R₃ *
      |b₁ * Real.log (p₁ / d₁) + b₂ * Real.log (p₂ / d₂) + b₃ * Real.log (p₃ / d₃)| := by
  classical
  by_contra! h
  have hb : (0 : ℝ) < b₃ := by exact_mod_cast hb₃
  have hα₁ : (0 : ℝ) < (p₁ : ℝ) / d₁ :=
    div_pos (by exact_mod_cast hp₁) (by exact_mod_cast hd₁)
  have hα₂ : (0 : ℝ) < (p₂ : ℝ) / d₂ :=
    div_pos (by exact_mod_cast hp₂) (by exact_mod_cast hd₂)
  have hα₃ : (0 : ℝ) < (p₃ : ℝ) / d₃ :=
    div_pos (by exact_mod_cast hp₃) (by exact_mod_cast hd₃)
  let Λ : ℝ := b₁ * Real.log (p₁ / d₁) + b₂ * Real.log (p₂ / d₂) + b₃ * Real.log (p₃ / d₃)
  let x (c : Fin N) : ℝ := (r c : ℝ) * b₃ - t c * b₁
  let y (c : Fin N) : ℝ := (s c : ℝ) * b₃ - t c * b₂
  let lam (i : Fin N) : ℝ := l i * Real.log (p₁ / d₁) / b₃
  let mu (i : Fin N) : ℝ := l i * Real.log (p₂ / d₂) / b₃
  let w (i c : Fin N) : ℝ := l i * t c * Λ / b₃
  let B (i : Fin N) : ℝ := Rad ^ (k i + m i) * Real.exp ((|lam i| + |mu i|) * Rad)
  let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i c =>
    x c ^ k i * y c ^ m i * (Real.exp (lam i * x c + mu i * y c) * Real.exp (w i c)) -
      x c ^ k i * y c ^ m i * Real.exp (lam i * x c + mu i * y c)
  have hR0 : 0 < Rad := lt_of_lt_of_le one_pos hRad
  have hqW : q ^ W ≤ 1 := pow_le_one₀ hq.le hq'
  have hqR : q * Rad ≤ Rad := mul_le_of_le_one_left hR0.le hq'
  have hcoord (ρ τ : ℕ) (β : ℝ) (Rρ Rτ : ℕ) (hρ : ρ ≤ Rρ) (hτ : τ ≤ Rτ)
      (hbound : (Rρ : ℝ) * b₃ + Rτ * |β| ≤ q * Rad) : |(ρ : ℝ) * b₃ - τ * β| ≤ q * Rad := by
    have hρ' : (ρ : ℝ) ≤ Rρ := by exact_mod_cast hρ
    have hτ' : (τ : ℝ) ≤ Rτ := by exact_mod_cast hτ
    have h1 : |(τ : ℝ) * β| ≤ Rτ * |β| := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right hτ' (abs_nonneg _)
    have h2 : (0 : ℝ) ≤ ρ * b₃ := by positivity
    have h3 : (ρ : ℝ) * b₃ ≤ Rρ * b₃ := mul_le_mul_of_nonneg_right hρ' hb.le
    have h4 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2]
  have hxq (c) : |x c| ≤ q * Rad := hcoord (r c) (t c) b₁ R₁ R₃ (hr c) (ht c) hu
  have hyq (c) : |y c| ≤ q * Rad := hcoord (s c) (t c) b₂ R₂ R₃ (hs c) (ht c) hv
  have hw (i c) : 2 * |w i c| ≤ q ^ W := by
    have hl' : (l i : ℝ) ≤ L := by exact_mod_cast hl i
    have ht' : (t c : ℝ) ≤ R₃ := by exact_mod_cast ht c
    have h1 : (l i : ℝ) * t c ≤ L * R₃ := mul_le_mul hl' ht' (by positivity) (by positivity)
    have h2 : (l i : ℝ) * t c * |Λ| ≤ L * R₃ * |Λ| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h3 : 2 * (L : ℝ) * R₃ * |Λ| ≤ q ^ W * b₃ := h
    change 2 * |(l i : ℝ) * t c * Λ / b₃| ≤ q ^ W
    rw [abs_div, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_of_pos hb, ← mul_div_assoc,
      div_le_iff₀ hb]
    linarith
  have hB (i) : 0 ≤ B i := by positivity
  have hE (i c) : |E i c| ≤ B i * q ^ W :=
    threeLog_entry_error (k i) (m i) ((hxq c).trans hqR) ((hyq c).trans hqR) hqW (hw i c)
  have heval := det_exp_polynomial_two_var_add_error_le (W := W) k m lam mu B x y E hq hq' hR0
    hxq hyq hB hE
  have hentry (i c) :
      ((threeLogMatrix (p₁ / d₁) (p₂ / d₂) (p₃ / d₃) b₁ b₂ b₃ k m l r s t i c : ℚ) : ℝ) =
        x c ^ k i * y c ^ m i * (Real.exp (lam i * x c + mu i * y c) * Real.exp (w i c)) := by
    rw [show Real.exp (lam i * x c + mu i * y c) * Real.exp (w i c) = _ from
      (threeLog_factorization hα₁ hα₂ hα₃ (b₁ := (b₁ : ℝ)) (b₂ := (b₂ : ℝ)) hb.ne'
        (r c) (s c) (t c) (l i)).symm]
    simp [threeLogMatrix, x, y]
  have heq : (Matrix.of fun i c =>
      x c ^ k i * y c ^ m i * Real.exp (lam i * x c + mu i * y c) + E i c) =
      (threeLogMatrix (p₁ / d₁) (p₂ / d₂) (p₃ / d₃) b₁ b₂ b₃ k m l r s t).map
        (Rat.castHom ℝ) := by
    ext i c
    refine Eq.trans ?_ (hentry i c).symm
    change x c ^ k i * y c ^ m i * Real.exp (lam i * x c + mu i * y c) +
      (x c ^ k i * y c ^ m i * (Real.exp (lam i * x c + mu i * y c) * Real.exp (w i c)) -
        x c ^ k i * y c ^ m i * Real.exp (lam i * x c + mu i * y c)) = _
    ring
  rw [heq, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at heval
  have hliou : (1 : ℝ) ≤
      |((threeLogMatrix (p₁ / d₁) (p₂ / d₂) (p₃ / d₃) b₁ b₂ b₃ k m l r s t).det : ℝ)| *
        ((d₁ : ℝ) ^ R₁ * d₂ ^ R₂ * d₃ ^ R₃) ^ (L * N) := by
    exact_mod_cast threeLog_liouville hd₁ hd₂ hd₃ b₁ b₂ b₃ k m l r s t hl hr hs ht hnz
  have hrow (i) : Rad ^ (k i + m i) * Real.exp ((|lam i| + |mu i|) * Rad) + B i ≤
      2 * Rad ^ K * Real.exp (L * (|Real.log (p₁ / d₁)| + |Real.log (p₂ / d₂)|) *
        Rad / b₃) := by
    have hl' : (l i : ℝ) ≤ L := by exact_mod_cast hl i
    have e1 : |lam i| = l i * |Real.log (p₁ / d₁)| / b₃ := by
      change |(l i : ℝ) * Real.log (p₁ / d₁) / b₃| = _
      rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hb]
    have e2 : |mu i| = l i * |Real.log (p₂ / d₂)| / b₃ := by
      change |(l i : ℝ) * Real.log (p₂ / d₂) / b₃| = _
      rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hb]
    have hfreq : (|lam i| + |mu i|) * Rad ≤
        L * (|Real.log (p₁ / d₁)| + |Real.log (p₂ / d₂)|) * Rad / b₃ := by
      rw [e1, e2, ← add_div, ← mul_add, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hb.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl' (by positivity)) hR0.le
    have hb' := mul_le_mul (pow_le_pow_right₀ hRad (hkm i)) (Real.exp_le_exp.mpr hfreq)
      (Real.exp_pos _).le (pow_nonneg hR0.le K)
    change _ + Rad ^ (k i + m i) * Real.exp ((|lam i| + |mu i|) * Rad) ≤ _
    linarith
  have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N)))
    (fun i _ => add_nonneg (hB i) (hB i)) (fun i _ => hrow i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hD0 : (0 : ℝ) ≤ ((d₁ : ℝ) ^ R₁ * d₂ ^ R₂ * d₃ ^ R₃) ^ (L * N) := by positivity
  exact not_lt.mpr (hliou.trans (mul_le_mul_of_nonneg_right
    (heval.trans (mul_le_mul_of_nonneg_left hprod (by positivity))) hD0)) hbudget

/-- **The three-logarithm zero estimate** (the one algebraic statement left for T15): no
nonzero polynomial of degree below `K₁`, `K₂`, `L` in `(u, v, Y)` vanishes at every point
`(r b₃ - t b₁, s b₃ - t b₂, α₁ ^ r α₂ ^ s α₃ ^ t)` with `r ≤ R₁`, `s ≤ R₂`, `t ≤ R₃`. -/
def ThreeLogZeroEstimate (α₁ α₂ α₃ : ℚ) (b₁ b₂ b₃ : ℤ) (K₁ K₂ L R₁ R₂ R₃ : ℕ) : Prop :=
  ∀ g : Fin K₁ × Fin K₂ × Fin L → ℚ,
    (∀ (r : Fin (R₁ + 1)) (s : Fin (R₂ + 1)) (t : Fin (R₃ + 1)),
      ∑ i, g i * ((((r : ℕ) : ℚ) * b₃ - (t : ℕ) * b₁) ^ (i.1 : ℕ) *
        (((s : ℕ) : ℚ) * b₃ - (t : ℕ) * b₂) ^ (i.2.1 : ℕ) *
        (α₁ ^ (r : ℕ) * α₂ ^ (s : ℕ) * α₃ ^ (t : ℕ)) ^ (i.2.2 : ℕ)) = 0) → g = 0

/-- A zero estimate yields a nonvanishing square interpolation determinant. -/
theorem threeLog_minor_of_zero_estimate {α₁ α₂ α₃ : ℚ} {b₁ b₂ b₃ : ℤ}
    {K₁ K₂ L R₁ R₂ R₃ : ℕ}
    (hz : ThreeLogZeroEstimate α₁ α₂ α₃ b₁ b₂ b₃ K₁ K₂ L R₁ R₂ R₃) :
    ∃ k m l r s t : Fin (K₁ * (K₂ * L)) → ℕ,
      (∀ i, k i < K₁) ∧ (∀ i, m i < K₂) ∧ (∀ i, l i < L) ∧
      (∀ c, r c ≤ R₁) ∧ (∀ c, s c ≤ R₂) ∧ (∀ c, t c ≤ R₃) ∧
      (threeLogMatrix α₁ α₂ α₃ b₁ b₂ b₃ k m l r s t).det ≠ 0 := by
  classical
  let A : Matrix (Fin K₁ × Fin K₂ × Fin L) (Fin (R₁ + 1) × Fin (R₂ + 1) × Fin (R₃ + 1)) ℚ :=
    Matrix.of fun i c => (((c.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₁) ^ (i.1 : ℕ) *
      (((c.2.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₂) ^ (i.2.1 : ℕ) *
      (α₁ ^ (c.1 : ℕ) * α₂ ^ (c.2.1 : ℕ) * α₃ ^ (c.2.2 : ℕ)) ^ (i.2.2 : ℕ)
  have hind : LinearIndependent ℚ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 := hz g (fun r s t => by
      have h := congrFun hg (r, s, t)
      simpa [Matrix.row, A] using h)
    intro i
    exact congrFun hg0 i
  obtain ⟨e, he⟩ :=
    Collatz.Theory.InterpolationDeterminantTwoLogs.exists_nonzero_column_minor A hind
  let φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  refine ⟨fun i => (φ i).1, fun i => (φ i).2.1, fun i => (φ i).2.2,
    fun c => (e (φ c)).1, fun c => (e (φ c)).2.1, fun c => (e (φ c)).2.2,
    fun i => (φ i).1.isLt, fun i => (φ i).2.1.isLt, fun i => (φ i).2.2.isLt,
    fun c => Nat.lt_succ_iff.mp (e (φ c)).1.isLt, fun c => Nat.lt_succ_iff.mp (e (φ c)).2.1.isLt,
    fun c => Nat.lt_succ_iff.mp (e (φ c)).2.2.isLt, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self φ] at he
  exact he

/-- **Three-logarithm lower bound from the zero estimate alone.** The only hypothesis
that is not a numerical inequality between the parameters is `ThreeLogZeroEstimate`. -/
theorem three_log_of_zero_estimate {K₁ K₂ L R₁ R₂ R₃ W p₁ p₂ p₃ d₁ d₂ d₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    {b₁ b₂ b₃ : ℤ} (hb₃ : 0 < b₃)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * b₃ + R₃ * |(b₁ : ℝ)| ≤ q * Rad)
    (hv : (R₂ : ℝ) * b₃ + R₃ * |(b₂ : ℝ)| ≤ q * Rad)
    (hz : ThreeLogZeroEstimate (p₁ / d₁) (p₂ / d₂) (p₃ / d₃) b₁ b₂ b₃ K₁ K₂ L R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (|Real.log (p₁ / d₁)| + |Real.log (p₂ / d₂)|) * Rad / b₃)) ^
            (K₁ * (K₂ * L)) *
        ((d₁ : ℝ) ^ R₁ * d₂ ^ R₂ * d₃ ^ R₃) ^ (L * (K₁ * (K₂ * L))) < 1) :
    q ^ W * b₃ < 2 * L * R₃ *
      |b₁ * Real.log (p₁ / d₁) + b₂ * Real.log (p₂ / d₂) + b₃ * Real.log (p₃ / d₃)| := by
  obtain ⟨k, m, l, r, s, t, hk, hm, hl, hr, hs, ht, hnz⟩ := threeLog_minor_of_zero_estimate hz
  exact three_log_of_nonvanishing_det hp₁ hp₂ hp₃ hd₁ hd₂ hd₃ hb₃ k m l r s t
    (fun i => by have := hk i; have := hm i; omega) (fun i => (hl i).le) hr hs ht
    hq hq' hRad hu hv hnz hbudget

/-- **An unconditional (weak) zero estimate.** On grids with `K₁ L ≤ R₁ + 1` and
`K₂ ≤ R₂ + 1` the zero estimate holds for every `α₁ ≠ 1`: already the slice `t = 0`
separates the monomials, by the two-block estimate of T10 in `r` and a Vandermonde
argument in `s`. This shows that `ThreeLogZeroEstimate` is a genuine, satisfiable
statement; the analytic budget needs the much smaller grids `K₁ K₂ L ≈ R₁ R₂ R₃`. -/
theorem threeLogZeroEstimate_of_large_grid {α₁ α₂ α₃ : ℚ} {b₁ b₂ b₃ : ℤ}
    {K₁ K₂ L R₁ R₂ R₃ : ℕ} (hα₁ : 0 < α₁) (hα₁' : α₁ ≠ 1) (hα₂ : α₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (h₁ : K₁ * L ≤ R₁ + 1) (h₂ : K₂ ≤ R₂ + 1) :
    ThreeLogZeroEstimate α₁ α₂ α₃ b₁ b₂ b₃ K₁ K₂ L R₁ R₂ R₃ := by
  classical
  intro g hg
  funext ⟨k, m, l⟩
  have hK₁ : 0 < K₁ := k.pos
  have hK₂ : 0 < K₂ := m.pos
  have hb : (b₃ : ℚ) ≠ 0 := by exact_mod_cast hb₃
  have h0 (r : Fin (R₁ + 1)) (s : Fin (R₂ + 1)) :
      ∑ i : Fin K₁ × Fin K₂ × Fin L, g i * ((((r : ℕ) : ℚ) * b₃) ^ (i.1 : ℕ) *
        (((s : ℕ) : ℚ) * b₃) ^ (i.2.1 : ℕ) *
        (α₁ ^ (r : ℕ) * α₂ ^ (s : ℕ)) ^ (i.2.2 : ℕ)) = 0 := by
    have h := hg r s 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one] at h
    exact h
  let X : Fin (R₁ + 1) → ℚ := fun r => ((r : ℕ) : ℚ) * b₃
  let Y : Fin (R₁ + 1) → ℚ := fun r => α₁ ^ (r : ℕ)
  have hli : LinearIndependent ℚ
      (Collatz.Theory.InterpolationDeterminantTwoLogs.gridInterpolationMatrix K₁ L X Y).row := by
    refine Collatz.Theory.InterpolationDeterminantTwoLogs.gridInterpolation_independent
      (T := Fin (R₁ + 2 - L)) X Y (fun i : Fin L => ((i : ℕ) : ℚ) * b₃)
      (fun i : Fin L => α₁ ^ (i : ℕ)) (fun τ : Fin (R₁ + 2 - L) => ((τ : ℕ) : ℚ) * b₃)
      (fun τ => α₁ ^ (τ : ℕ))
      (fun i τ => ⟨τ.val + i.val, by have := i.isLt; have := τ.isLt; omega⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i τ
      simp only [X]
      push_cast
      ring
    · intro i τ
      simp only [Y]
      rw [pow_add]
      ring
    · intro i j h
      exact Fin.ext (pow_right_injective₀ hα₁ hα₁' h)
    · intro i
      exact pow_ne_zero _ hα₁.ne'
    · intro i j h
      exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hb h)
    · intro τ
      exact pow_ne_zero _ hα₁.ne'
    · rw [Fintype.card_fin]
      have e : (K₁ - 1) * L = K₁ * L - L := by rw [Nat.sub_mul, one_mul]
      have : L ≤ K₁ * L := Nat.le_mul_of_pos_left L hK₁
      have := l.pos
      omega
  have hc (s : Fin (R₂ + 1)) (kl : Fin K₁ × Fin L) :
      ∑ m' : Fin K₂, g (kl.1, m', kl.2) *
        ((((s : ℕ) : ℚ) * b₃) ^ (m' : ℕ) * (α₂ ^ (s : ℕ)) ^ (kl.2 : ℕ)) = 0 := by
    refine Fintype.linearIndependent_iff.mp hli (fun kl => ∑ m' : Fin K₂, g (kl.1, m', kl.2) *
        ((((s : ℕ) : ℚ) * b₃) ^ (m' : ℕ) * (α₂ ^ (s : ℕ)) ^ (kl.2 : ℕ))) ?_ kl
    funext r
    have h := h0 r s
    simp only [Fintype.sum_prod_type] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
      Collatz.Theory.InterpolationDeterminantTwoLogs.gridInterpolationMatrix, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.sum_mul, X, Y]
    rw [← h]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [mul_pow]
    ring
  have hpoly (s : Fin (R₂ + 1)) :
      ∑ m' : Fin K₂, g (k, m', l) * (((s : ℕ) : ℚ) * b₃) ^ (m' : ℕ) = 0 := by
    have h := hc s (k, l)
    simp only [← mul_assoc, ← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (pow_ne_zero _ hα₂))
  let p : Polynomial ℚ := ∑ m' : Fin K₂, Polynomial.monomial (m' : ℕ) (g (k, m', l))
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun s : Fin (R₂ + 1) => ((s : ℕ) : ℚ) * b₃)
    · intro i j h
      exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hb h)
    · intro s
      simpa [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using hpoly s
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := K₂ - 1)
        fun m' _ => (Polynomial.natDegree_monomial_le _).trans
          (by have := m'.isLt; omega)) (by omega)
  change g (k, m, l) = 0
  simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Fin.val_inj,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Polynomial.coeff_zero] using
    congrArg (fun p : Polynomial ℚ => p.coeff (m : ℕ)) hp

/-- **The Collatz three-logarithm form.** For `Λ = m log 2 + log e - k log 3 - log d`, the
inhomogeneous form of the moving-shift problem, the zero estimate for the group points
`3 ^ r (e / d) ^ s 2 ^ t` yields `|Λ| > q ^ W m / (2 L R₃)`. Normalising by the largest
coefficient `m` keeps the analytic radius free of `k` and `m` up to the factor
`Rad ^ (K₁ + K₂)`. -/
theorem three_log_collatz_of_zero_estimate {K₁ K₂ L R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hm : 0 < m)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad)
    (hz : ThreeLogZeroEstimate 3 (e / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    q ^ W * m < 2 * L * R₃ *
      |m * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hlog3 : |Real.log 3| = Real.log 3 := abs_of_pos (Real.log_pos (by norm_num))
  have h := three_log_of_zero_estimate (p₁ := 3) (p₂ := e) (p₃ := 2) (d₁ := 1) (d₂ := d)
    (d₃ := 1) (b₁ := -(k : ℤ)) (b₂ := 1) (b₃ := (m : ℤ)) (K₁ := K₁) (K₂ := K₂) (L := L)
    (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) (W := W)
    (by norm_num) he (by norm_num) (by norm_num) hd (by norm_num) (by exact_mod_cast hm)
    hq hq' hRad (by simpa using hu) (by simpa using hv) (by simpa using hz)
    (by simpa [hlog3] using hbudget)
  have hlog : Real.log ((e : ℝ) / d) = Real.log e - Real.log d :=
    Real.log_div (by positivity) (by positivity)
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_one, Nat.cast_ofNat, Nat.cast_one,
    div_one, one_mul, hlog] at h
  convert h using 3
  ring

end ThreeLog

/-! ## Axiom audit -/

#print axioms sunit_block_cap
#print axioms moving_shift_two_sided_of_Q_divisor
#print axioms moving_shift_two_sided_frac_of_Q_divisor
#print axioms symmetric_sunit_gap_pow_seven
#print axioms symmetric_sunit_gap_pow_seven_abs
#print axioms moving_shift_effective_pow_seven_down
#print axioms inhomogeneous_three_log_two_sided
#print axioms log_factorial_div_sharp
#print axioms lcmTinyCheck2_sound
#print axioms lcmUpto_le_unit_sharp
#print axioms lcmUpto_ge_unit_sharp
#print axioms lcmUpto_ge_unit_sharp_of_ge
#print axioms lcmUpto_ge_unit_sharp_all
#print axioms psi_le_unit_sharp
#print axioms psi_ge_unit_sharp
#print axioms two_log_power_bound_884
#print axioms two_log_power_bound_889_of_two_le
#print axioms two_log_power_bound_889
#print axioms twoLogFloorSharp_pos
#print axioms two_log_floor_sharp_bound
#print axioms twoLogFloorSharp_linearFormBound
#print axioms log_two_three_irrationality_measure_989
#print axioms kummerDivisor_growth_sharp
#print axioms symmetric_sunit_gap_frac
#print axioms moving_shift_effective_frac_up
#print axioms moving_shift_effective_frac_down
#print axioms twoCircuit_effective_frac
#print axioms multiCircuit_effective_frac
#print axioms det_keyed_mode_sums_le
#print axioms det_keyed_series_add_error_le
#print axioms card_bidegree_lt_le
#print axioms det_exp_polynomial_two_var_add_error_le
#print axioms det_liouville_of_column_denominators
#print axioms threeLog_liouville
#print axioms threeLog_factorization
#print axioms threeLog_entry_error
#print axioms three_log_of_nonvanishing_det
#print axioms threeLog_minor_of_zero_estimate
#print axioms three_log_of_zero_estimate
#print axioms threeLogZeroEstimate_of_large_grid
#print axioms three_log_collatz_of_zero_estimate

end Collatz.Theory.SymmetricPadeAndThreeVarDet
