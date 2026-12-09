import Collatz.Theory.RhinWuTwoLogAndHermitePade
import Collatz.Theory.InterpolationDeterminantTwoLogs

/-!
# Theory Track T13: usable-prefactor two-logarithm measures and a beyond-Sylvester Kummer divisor

Everything here is completely effective, uses no Prime Number Theorem, and has small explicit
constants.

## Section 1 — kernel-evaluated logarithms and continued-fraction windows

* `serLoop`, `logSeriesLo`, `logSeriesHi`, `logSeries_enclosure`: an interval evaluation of
  `10^D · (-log (1 - a/b))` carried out by the kernel in `ℕ`, to any number of digits.
* `best_approx_of_adjacent`: best approximation of the second kind from two adjacent approximants.
* `cfLoop`, `cfCheck`, `cfLoop_sound`, `two_log_window_of_cfCheck`: a continued-fraction chain
  certificate that proves `|S log 2 - K log 3| ≥ 1 / (c K)` on a whole window `1 ≤ K ≤ Kmax`.

## Section 2 — unit-constant Sylvester-30030 bounds

* `lcmUpto_le_unit`: `lcm(1..n) ≤ 2.86^n` for all `n` (T11: `2.9^n`; T12: `e^(2·10^11) · 2.85^n`).
* `lcmUpto_ge_unit`: `2.588^n ≤ lcm(1..n)` for `n ≥ 101`; `lcmUpto_ge_unit_all`: with a factor `8`
  for all `n`.  Proof: T12's step profiles in a coupled induction with **no additive error**,
  closed at `n ≥ 101000`, with the base range verified by a running-LCM kernel certificate.

## Section 3 — two-logarithm measures

* `two_log_window_sharp`: `|S log 2 - K log 3| ≥ 1 / (82 K)` for `1 ≤ K ≤ 10^105`.
* `two_log_window_large`: `|S log 2 - K log 3| ≥ 1 / (12000 K)` for `1 ≤ K ≤ 10^3500`.
* `two_log_power_bound_eightynine_tenths`: `≥ 10^-174 / K^8.9` for all `K ≥ 1`
  (T12: `10^-176 / K^9.2` and `e^(-3·10^12) / K^8.84`).
* `two_log_power_bound_sub_nine`: `≥ log (4/3) / K^8.95` for **all** `K ≥ 1`;
  `two_log_power_bound_nine`: `≥ log (4/3) / K^9` (T11: `log (4/3) / K^11`);
  `two_log_power_bound_nine_of_two_le`: `≥ 1 / K^9` for `K ≥ 2`.
* `twoLogFloor`, `two_log_floor_bound`, `twoLogFloor_linearFormBound`: the three-regime floor.
* `window_closes_at_two_pow_71`: with the sharp window, the fixed-base circuit exclusion of
  Wave 12D closes for every `m ≤ 82` at the valley floor `2^71`.

## Section 4 — tailored Chebyshev scheme for the `(5:4)` Kummer divisor

* `kummerDivisor`: `(7r-1)! (2r-1)! W₁ W₂ / ((5r)! (4r)!)` in lowest terms, where `W₁, W₂` are the
  products of prime powers in `(7r/2, 4r-1]` and `(7r/3, (14r-1)/5]`.
* `kummerDivisor_dvd_Q_term`: it divides every coefficient of both adjacent `(5:4)` Padé rows.
* `kummerDivisor_growth`: `(16/3)^r ≤ 2^22 · kummerDivisor r`.
* `moving_shift_effective_pow_seven`: `t ≤ 2^399 · max(D, d, e)^7` (T11: `2^335 · M^8`).
* `multiCircuit_effective_sub_delta_seven`: per-circuit base `√2.4286 ≈ 1.55840`.
* `sunit_gap_pow_seven`, `inhomogeneous_three_log_bound`: the same statement as an effective
  inhomogeneous lower bound of Ridout–Padé type.

**Scope.**  A Baker / Laurent–Mignotte–Nesterenko bound for the *homogeneous* form is already in
T10 (`two_log_interpolation_bound`), and for fixed bases `2, 3` it is weaker than every power
bound above.  No Baker-type bound for the inhomogeneous form is proved here.
-/

namespace Collatz.Theory.EffectiveLinearFormsAndPade

open Finset

/-! ## Section 1: kernel-evaluated logarithm enclosures and continued-fraction windows -/

section ContinuedFractionWindow

/-- Fused interval evaluation of `T * ∑ x^(i+1)/(i+1)` for `x = a / b`, entirely in `ℕ`. -/
def serLoop (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, _, thi, slo, shi => (slo, shi, thi)
  | f + 1, i, tlo, thi, slo, shi =>
    if tlo * a / b ≤ (thi * a + (b - 1)) / b ∧
        slo + tlo * a / b / (i + 1) ≤ shi + ((thi * a + (b - 1)) / b + i) / (i + 1) then
      serLoop a b f (i + 1) (tlo * a / b) ((thi * a + (b - 1)) / b)
        (slo + tlo * a / b / (i + 1)) (shi + ((thi * a + (b - 1)) / b + i) / (i + 1))
    else (0, 0, 0)

private theorem cast_div_le_ceil (m b : ℕ) (hb : 0 < b) :
    (m : ℝ) / b ≤ (((m + (b - 1)) / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h := Nat.lt_div_mul_add (a := m + (b - 1)) hb
  have h2 : m ≤ (m + (b - 1)) / b * b := by omega
  exact_mod_cast h2

private theorem cast_div_le_floor_succ (m b : ℕ) (hb : 0 < b) :
    (m : ℝ) / b ≤ ((m / b : ℕ) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h := Nat.lt_div_mul_add (a := m) hb
  have h2 : (m : ℝ) ≤ ((m / b : ℕ) : ℝ) * b + b := by exact_mod_cast h.le
  linarith

/-- Soundness of `serLoop`: the three outputs enclose the partial sum and dominate the last power. -/
theorem serLoop_spec {a b : ℕ} (hb : 0 < b) {T : ℝ} :
    ∀ (f i tlo thi slo shi : ℕ) (σ : ℝ),
      (tlo : ℝ) ≤ T * ((a : ℝ) / b) ^ i → T * ((a : ℝ) / b) ^ i ≤ thi →
      (slo : ℝ) ≤ σ → σ ≤ shi →
      ((serLoop a b f i tlo thi slo shi).1 : ℝ) ≤
          σ + T * ∑ j ∈ range f, ((a : ℝ) / b) ^ (i + j + 1) / ((i + j + 1 : ℕ) : ℝ) ∧
        σ + T * ∑ j ∈ range f, ((a : ℝ) / b) ^ (i + j + 1) / ((i + j + 1 : ℕ) : ℝ) ≤
          ((serLoop a b f i tlo thi slo shi).2.1 : ℝ) ∧
        T * ((a : ℝ) / b) ^ (i + f) ≤ ((serLoop a b f i tlo thi slo shi).2.2 : ℝ) := by
  intro f
  induction f with
  | zero =>
    intro i tlo thi slo shi σ h1 h2 h3 h4
    simp only [serLoop, range_zero, sum_empty, mul_zero, add_zero]
    exact ⟨h3, h4, h2⟩
  | succ f ih =>
    intro i tlo thi slo shi σ h1 h2 h3 h4
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hx0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have t1 : ((tlo * a / b : ℕ) : ℝ) ≤ T * ((a : ℝ) / b) ^ (i + 1) := by
      calc ((tlo * a / b : ℕ) : ℝ) ≤ ((tlo * a : ℕ) : ℝ) / b := Nat.cast_div_le
        _ = tlo * ((a : ℝ) / b) := by push_cast; ring
        _ ≤ (T * ((a : ℝ) / b) ^ i) * ((a : ℝ) / b) := mul_le_mul_of_nonneg_right h1 hx0
        _ = T * ((a : ℝ) / b) ^ (i + 1) := by ring
    have t2 : T * ((a : ℝ) / b) ^ (i + 1) ≤ (((thi * a + (b - 1)) / b : ℕ) : ℝ) := by
      calc T * ((a : ℝ) / b) ^ (i + 1) = (T * ((a : ℝ) / b) ^ i) * ((a : ℝ) / b) := by ring
        _ ≤ thi * ((a : ℝ) / b) := mul_le_mul_of_nonneg_right h2 hx0
        _ = ((thi * a : ℕ) : ℝ) / b := by push_cast; ring
        _ ≤ _ := cast_div_le_ceil _ _ hb
    have c1 : ((slo + tlo * a / b / (i + 1) : ℕ) : ℝ) =
        (slo : ℝ) + ((tlo * a / b / (i + 1) : ℕ) : ℝ) := Nat.cast_add _ _
    have c2 : ((shi + ((thi * a + (b - 1)) / b + i) / (i + 1) : ℕ) : ℝ) =
        (shi : ℝ) + ((((thi * a + (b - 1)) / b + i) / (i + 1) : ℕ) : ℝ) := Nat.cast_add _ _
    have s1 : ((slo + tlo * a / b / (i + 1) : ℕ) : ℝ) ≤
        σ + T * (((a : ℝ) / b) ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) := by
      have e : ((tlo * a / b / (i + 1) : ℕ) : ℝ) ≤ ((tlo * a / b : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have e2 : ((tlo * a / b : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) ≤
          T * ((a : ℝ) / b) ^ (i + 1) / ((i + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right t1 hi1.le
      rw [c1, ← mul_div_assoc]
      linarith
    have s2 : σ + T * (((a : ℝ) / b) ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) ≤
        ((shi + ((thi * a + (b - 1)) / b + i) / (i + 1) : ℕ) : ℝ) := by
      have e := cast_div_le_ceil ((thi * a + (b - 1)) / b) (i + 1) (Nat.succ_pos i)
      rw [Nat.add_sub_cancel] at e
      have e2 : T * ((a : ℝ) / b) ^ (i + 1) / ((i + 1 : ℕ) : ℝ) ≤
          (((thi * a + (b - 1)) / b : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right t2 hi1.le
      rw [c2, ← mul_div_assoc]
      linarith
    have g1 : tlo * a / b ≤ (thi * a + (b - 1)) / b := by exact_mod_cast t1.trans t2
    have g2 : slo + tlo * a / b / (i + 1) ≤ shi + ((thi * a + (b - 1)) / b + i) / (i + 1) := by
      exact_mod_cast s1.trans s2
    have hsum : ∑ j ∈ range (f + 1), ((a : ℝ) / b) ^ (i + j + 1) / ((i + j + 1 : ℕ) : ℝ) =
        ((a : ℝ) / b) ^ (i + 1) / ((i + 1 : ℕ) : ℝ) +
          ∑ j ∈ range f, ((a : ℝ) / b) ^ (i + 1 + j + 1) / ((i + 1 + j + 1 : ℕ) : ℝ) := by
      rw [sum_range_succ', add_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [show i + (j + 1) + 1 = i + 1 + j + 1 by omega]
    have key := ih (i + 1) _ _ _ _ (σ + T * (((a : ℝ) / b) ^ (i + 1) / ((i + 1 : ℕ) : ℝ)))
      t1 t2 s1 s2
    simp only [serLoop, g1, g2, and_self, ↓reduceIte]
    rw [hsum, mul_add, ← add_assoc, show i + (f + 1) = i + 1 + f by omega]
    exact key

/-- Certified integer lower bound for `10^D * (-log (1 - a/b))` from `n` series terms. -/
def logSeriesLo (a b n D : ℕ) : ℕ :=
  (serLoop a b n 0 (10 ^ D) (10 ^ D) 0 0).1 -
    ((serLoop a b n 0 (10 ^ D) (10 ^ D) 0 0).2.2 * a / (b - a) + 1)

/-- Certified integer upper bound for `10^D * (-log (1 - a/b))` from `n` series terms. -/
def logSeriesHi (a b n D : ℕ) : ℕ :=
  (serLoop a b n 0 (10 ^ D) (10 ^ D) 0 0).2.1 +
    ((serLoop a b n 0 (10 ^ D) (10 ^ D) 0 0).2.2 * a / (b - a) + 1)

/-- **Arbitrary-precision logarithm enclosure, evaluated by the kernel in `ℕ`.** -/
theorem logSeries_enclosure {a b : ℕ} (hab : a < b) (n D : ℕ) :
    (logSeriesLo a b n D : ℝ) ≤ 10 ^ D * (-Real.log (1 - (a : ℝ) / b)) ∧
    10 ^ D * (-Real.log (1 - (a : ℝ) / b)) ≤ (logSeriesHi a b n D : ℝ) := by
  have hb : 0 < b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hba : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  have hbae : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab.le
  set x : ℝ := (a : ℝ) / b with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hb']; exact_mod_cast hab
  have hT : (0 : ℝ) < 10 ^ D := by positivity
  obtain ⟨hlo, hhi, hpow⟩ := serLoop_spec (a := a) (T := (10 : ℝ) ^ D) hb n 0 (10 ^ D) (10 ^ D) 0 0 0
    (by simp) (by simp) (by simp) (by simp)
  set r := serLoop a b n 0 (10 ^ D) (10 ^ D) 0 0 with hr
  have hsum : ∑ j ∈ range n, x ^ (0 + j + 1) / ((0 + j + 1 : ℕ) : ℝ) =
      ∑ j ∈ range n, x ^ (j + 1) / ((j : ℝ) + 1) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add]; push_cast; rfl
  rw [hsum, zero_add] at hlo hhi
  rw [Nat.zero_add] at hpow
  have habs := Real.abs_log_sub_add_sum_range_le (x := x) (by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0, abs_le] at habs
  rw [← hx] at hpow
  have hbx : (0 : ℝ) < (b : ℝ) - a := by rw [← hbae]; exact hba
  have htail : (10 : ℝ) ^ D * (x ^ (n + 1) / (1 - x)) ≤ ((r.2.2 * a / (b - a) : ℕ) : ℝ) + 1 := by
    have h1x : (0 : ℝ) < 1 - x := by linarith
    have e0 : x / (1 - x) = a / ((b : ℝ) - a) := by
      rw [div_eq_div_iff h1x.ne' hbx.ne', hx]
      field_simp
    have e3 := cast_div_le_floor_succ (r.2.2 * a) (b - a) (Nat.sub_pos_of_lt hab)
    rw [hbae, Nat.cast_mul] at e3
    calc (10 : ℝ) ^ D * (x ^ (n + 1) / (1 - x)) = ((10 : ℝ) ^ D * x ^ n) * (x / (1 - x)) := by
          rw [pow_succ]; ring
      _ ≤ (r.2.2 : ℝ) * (x / (1 - x)) :=
          mul_le_mul_of_nonneg_right hpow (div_nonneg hx0 (by linarith))
      _ = (r.2.2 : ℝ) * a / ((b : ℝ) - a) := by rw [e0]; ring
      _ ≤ _ := e3
  have hneg : 0 ≤ -Real.log (1 - x) := by
    have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith)
    linarith
  have hmul1 := mul_le_mul_of_nonneg_left habs.1 hT.le
  have hmul2 := mul_le_mul_of_nonneg_left habs.2 hT.le
  constructor
  · unfold logSeriesLo
    rw [← hr]
    rcases le_total (r.2.2 * a / (b - a) + 1) r.1 with hle | hle
    · rw [Nat.cast_sub hle]; push_cast; nlinarith
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact mul_nonneg hT.le hneg
  · unfold logSeriesHi
    rw [← hr]; push_cast; nlinarith

/-- Lower/upper integer enclosures of `10^D log 2` and `10^D log 3` through the unimodular basis
`log (9/8) = -log (1 - 1/9)`, `log (256/243) = -log (1 - 13/256)`. -/
def log2Lo (D n1 n2 : ℕ) : ℕ := 5 * logSeriesLo 1 9 n1 D + 2 * logSeriesLo 13 256 n2 D
def log2Hi (D n1 n2 : ℕ) : ℕ := 5 * logSeriesHi 1 9 n1 D + 2 * logSeriesHi 13 256 n2 D
def log3Lo (D n1 n2 : ℕ) : ℕ := 8 * logSeriesLo 1 9 n1 D + 3 * logSeriesLo 13 256 n2 D
def log3Hi (D n1 n2 : ℕ) : ℕ := 8 * logSeriesHi 1 9 n1 D + 3 * logSeriesHi 13 256 n2 D

theorem log_two_three_enclosure (D n1 n2 : ℕ) :
    (log2Lo D n1 n2 : ℝ) ≤ 10 ^ D * Real.log 2 ∧ 10 ^ D * Real.log 2 ≤ (log2Hi D n1 n2 : ℝ) ∧
    (log3Lo D n1 n2 : ℝ) ≤ 10 ^ D * Real.log 3 ∧ 10 ^ D * Real.log 3 ≤ (log3Hi D n1 n2 : ℝ) := by
  obtain ⟨a1, a2⟩ := logSeries_enclosure (a := 1) (b := 9) (by norm_num) n1 D
  obtain ⟨b1, b2⟩ := logSeries_enclosure (a := 13) (b := 256) (by norm_num) n2 D
  have eA : -Real.log (1 - ((1 : ℕ) : ℝ) / ((9 : ℕ) : ℝ)) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (1 - ((1 : ℕ) : ℝ) / ((9 : ℕ) : ℝ)) = 2 ^ 3 / 3 ^ 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have eB : -Real.log (1 - ((13 : ℕ) : ℝ) / ((256 : ℕ) : ℝ)) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (1 - ((13 : ℕ) : ℝ) / ((256 : ℕ) : ℝ)) = 3 ^ 5 / 2 ^ 8 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [eA] at a1 a2
  rw [eB] at b1 b2
  unfold log2Lo log2Hi log3Lo log3Hi
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Best approximation of the second kind from two adjacent approximants.**  If
`P₁ Q₂ - P₂ Q₁ = ±1` and the two residuals `Pᵢ u - Qᵢ v` have opposite signs, then no
denominator `0 < K < Q₂` beats the first residual. -/
theorem best_approx_of_adjacent {u v : ℝ} {P1 Q1 P2 Q2 S K : ℤ}
    (hdet : P1 * Q2 - P2 * Q1 = 1 ∨ P1 * Q2 - P2 * Q1 = -1)
    (hQ1 : 1 ≤ Q1) (hK : 0 < K) (hKQ : K < Q2)
    (hsign : ((P1 : ℝ) * u - Q1 * v) * ((P2 : ℝ) * u - Q2 * v) ≤ 0) :
    |(P1 : ℝ) * u - Q1 * v| ≤ |(S : ℝ) * u - K * v| := by
  obtain ⟨a, b, hS, hKe⟩ : ∃ a b : ℤ, S = a * P1 + b * P2 ∧ K = a * Q1 + b * Q2 := by
    rcases hdet with h | h
    · exact ⟨S * Q2 - K * P2, K * P1 - S * Q1, by linear_combination (-S) * h,
        by linear_combination (-K) * h⟩
    · exact ⟨-(S * Q2 - K * P2), -(K * P1 - S * Q1), by linear_combination S * h,
        by linear_combination K * h⟩
  have hQ2 : 0 < Q2 := hK.trans hKQ
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : 0 < b := by
      by_contra hb
      have : b * Q2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) hQ2.le
      omega
    have : Q2 ≤ b * Q2 := le_mul_of_one_le_left hQ2.le hb
    omega
  have hab : a * b ≤ 0 := by
    by_contra h
    rcases mul_pos_iff.mp (not_le.mp h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : Q1 ≤ a * Q1 := le_mul_of_one_le_left (by omega) h1
      have e2 : Q2 ≤ b * Q2 := le_mul_of_one_le_left hQ2.le h2
      omega
    · have e1 : a * Q1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1.le (by omega)
      have e2 : b * Q2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2.le hQ2.le
      omega
  set l1 : ℝ := (P1 : ℝ) * u - Q1 * v with hl1
  set l2 : ℝ := (P2 : ℝ) * u - Q2 * v with hl2
  have hΛ : (S : ℝ) * u - K * v = a * l1 + b * l2 := by
    rw [hS, hKe, hl1, hl2]; push_cast; ring
  have habR : (a : ℝ) * b ≤ 0 := by exact_mod_cast hab
  have hprod : 0 ≤ ((a : ℝ) * l1) * ((b : ℝ) * l2) := by
    have := mul_nonneg_of_nonpos_of_nonpos habR hsign
    nlinarith
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  rw [hΛ]
  calc |l1| = 1 * |l1| := (one_mul _).symm
    _ ≤ |(a : ℝ)| * |l1| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    _ = |(a : ℝ) * l1| := (abs_mul _ _).symm
    _ ≤ |(a : ℝ) * l1 + (b : ℝ) * l2| := by
        apply sq_le_sq.mp
        nlinarith [sq_nonneg ((b : ℝ) * l2)]

/-- Continued-fraction chain check.  State: two consecutive denominators `Q0, Q1` and integer
enclosures `[m0lo, m0hi]`, `[m1lo, m1hi]` of the scaled absolute residuals `T |P_i u - Q_i v|`.
Partial quotients are the base-`B` digits of `w`.  Each step checks `T ≤ c Q₂ m₂lo`. -/
def cfLoop (c T B Kmax : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, Q1, _, _, _, _ => decide (Kmax < Q1)
  | f + 1, w, Q0, Q1, m0lo, m0hi, m1lo, m1hi =>
    decide (T ≤ c * (w % B * Q1 + Q0) * (m0lo - w % B * m1hi)) &&
      cfLoop c T B Kmax f (w / B) Q1 (w % B * Q1 + Q0) m1lo m1hi
        (m0lo - w % B * m1hi) (m0hi - w % B * m1lo)

/-- Soundness of `cfLoop` for arbitrary real `u, v`: every denominator between the current one and
`Kmax` satisfies `|S u - K v| ≥ 1 / (c K)`. -/
theorem cfLoop_sound {u v : ℝ} {c T B Kmax : ℕ} (hc : 0 < c) (hT : 0 < T) :
    ∀ (f w Q0 Q1 m0lo m0hi m1lo m1hi : ℕ) (P0 P1 : ℤ) (σ : ℝ),
      cfLoop c T B Kmax f w Q0 Q1 m0lo m0hi m1lo m1hi = true →
      (σ = 1 ∨ σ = -1) →
      (P0 * (Q1 : ℤ) - P1 * (Q0 : ℤ) = 1 ∨ P0 * (Q1 : ℤ) - P1 * (Q0 : ℤ) = -1) →
      1 ≤ Q0 → 1 ≤ Q1 →
      (m0lo : ℝ) ≤ -σ * (T * ((P0 : ℝ) * u - Q0 * v)) →
      -σ * (T * ((P0 : ℝ) * u - Q0 * v)) ≤ m0hi →
      (m1lo : ℝ) ≤ σ * (T * ((P1 : ℝ) * u - Q1 * v)) →
      σ * (T * ((P1 : ℝ) * u - Q1 * v)) ≤ m1hi →
      T ≤ c * Q1 * m1lo →
      ∀ S K : ℤ, (Q1 : ℤ) ≤ K → K ≤ Kmax → 1 / ((c : ℝ) * K) ≤ |(S : ℝ) * u - K * v| := by
  intro f
  induction f with
  | zero =>
    intro w Q0 Q1 m0lo m0hi m1lo m1hi P0 P1 σ h _ _ _ _ _ _ _ _ _ S K hK1 hK2
    simp only [cfLoop, decide_eq_true_eq] at h
    have : (Kmax : ℤ) < Q1 := by exact_mod_cast h
    omega
  | succ f ih =>
    intro w Q0 Q1 m0lo m0hi m1lo m1hi P0 P1 σ h hσ hdet hQ0 hQ1 b0l b0h b1l b1h hchk S K hK1 hK2
    simp only [cfLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hstep, hrest⟩ := h
    set a : ℕ := w % B with ha
    set Q2 : ℕ := a * Q1 + Q0 with hQ2
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    have hm2pos : 0 < m0lo - a * m1hi := by
      rcases Nat.eq_zero_or_pos (m0lo - a * m1hi) with h0 | h0
      · rw [h0, Nat.mul_zero] at hstep; omega
      · exact h0
    have hcast_lo : ((m0lo - a * m1hi : ℕ) : ℝ) = (m0lo : ℝ) - a * m1hi := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast_hi : (m0hi : ℝ) - a * m1lo ≤ ((m0hi - a * m1lo : ℕ) : ℝ) := by
      have : m0hi ≤ (m0hi - a * m1lo) + a * m1lo := by omega
      have h' : (m0hi : ℝ) ≤ ((m0hi - a * m1lo : ℕ) : ℝ) + a * m1lo := by exact_mod_cast this
      linarith
    set l0 : ℝ := (P0 : ℝ) * u - Q0 * v with hl0
    set l1 : ℝ := (P1 : ℝ) * u - Q1 * v with hl1
    have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hl2 : (((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v = a * l1 + l0 := by
      rw [hQ2, hl0, hl1]; push_cast; ring
    have e2 : -σ * (T * (a * l1 + l0)) = -σ * (T * l0) - a * (σ * (T * l1)) := by ring
    have n0l : ((m0lo - a * m1hi : ℕ) : ℝ) ≤
        -σ * (T * ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v)) := by
      rw [hl2, hcast_lo, e2]
      have := mul_le_mul_of_nonneg_left b1h haR
      linarith
    have n0h : -σ * (T * ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v)) ≤
        ((m0hi - a * m1lo : ℕ) : ℝ) := by
      rw [hl2, e2]
      have := mul_le_mul_of_nonneg_left b1l haR
      linarith
    have hdet' : P1 * (Q2 : ℤ) - ((a : ℤ) * P1 + P0) * (Q1 : ℤ) = 1 ∨
        P1 * (Q2 : ℤ) - ((a : ℤ) * P1 + P0) * (Q1 : ℤ) = -1 := by
      have e : P1 * (Q2 : ℤ) - ((a : ℤ) * P1 + P0) * (Q1 : ℤ) = -(P0 * (Q1 : ℤ) - P1 * (Q0 : ℤ)) := by
        rw [hQ2]; push_cast; ring
      rw [e]
      rcases hdet with h | h <;> rw [h] <;> simp
    have hQ2pos : 1 ≤ Q2 := by rw [hQ2]; omega
    by_cases hlt : K < (Q2 : ℤ)
    · have hKpos : 0 < K := by omega
      have m1pos : (0 : ℝ) ≤ m1lo := Nat.cast_nonneg _
      have m2pos : (0 : ℝ) < ((m0lo - a * m1hi : ℕ) : ℝ) := by exact_mod_cast hm2pos
      have hsign : l1 * ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v) ≤ 0 := by
        have hA : 0 ≤ σ * (T * l1) := m1pos.trans b1l
        have hB : 0 < -σ * (T * ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v)) :=
          m2pos.trans_le n0l
        rcases hσ with rfl | rfl
        · have h1 : 0 ≤ l1 := by
            have : 0 ≤ T * l1 := by simpa using hA
            exact nonneg_of_mul_nonneg_right this hTR
          have h2 : ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v) < 0 := by
            have : (T : ℝ) * ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v) < 0 := by
              linarith
            exact neg_of_mul_neg_right this hTR.le
          exact mul_nonpos_of_nonneg_of_nonpos h1 h2.le
        · have h1 : l1 ≤ 0 := by
            have : 0 ≤ T * (-l1) := by linarith
            linarith [nonneg_of_mul_nonneg_right this hTR]
          have h2 : 0 < ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v) := by
            have : 0 < (T : ℝ) * ((((a : ℤ) * P1 + P0 : ℤ) : ℝ) * u - ((Q2 : ℕ) : ℝ) * v) := by
              linarith
            exact pos_of_mul_pos_right this hTR.le
          exact mul_nonpos_of_nonpos_of_nonneg h1 h2.le
      have hBA := best_approx_of_adjacent (u := u) (v := v) (P1 := P1) (Q1 := (Q1 : ℤ))
        (P2 := (a : ℤ) * P1 + P0) (Q2 := (Q2 : ℤ)) (S := S) (K := K) hdet'
        (by exact_mod_cast hQ1) hKpos hlt (by simpa using hsign)
      have hQ1R : (0 : ℝ) < Q1 := by exact_mod_cast hQ1
      have hKR : (Q1 : ℝ) ≤ K := by exact_mod_cast hK1
      have hl1abs : (m1lo : ℝ) / T ≤ |l1| := by
        rw [div_le_iff₀ hTR]
        have h1 : σ * (T * l1) ≤ |l1| * T := by
          rcases hσ with rfl | rfl
          · have := le_abs_self l1
            nlinarith
          · have := neg_le_abs l1
            nlinarith
        linarith
      have hchkR : (T : ℝ) ≤ c * Q1 * m1lo := by exact_mod_cast hchk
      have h3 : 1 / ((c : ℝ) * Q1) ≤ (m1lo : ℝ) / T := by
        rw [div_le_div_iff₀ (by positivity) hTR]
        linarith
      have h4 : 1 / ((c : ℝ) * K) ≤ 1 / ((c : ℝ) * Q1) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hKR hcR.le)
      have hBA' : |l1| ≤ |(S : ℝ) * u - K * v| := by simpa using hBA
      linarith
    · exact ih (w / B) Q1 Q2 m1lo m1hi _ _ P1 ((a : ℤ) * P1 + P0) (-σ) hrest
        (by rcases hσ with rfl | rfl <;> simp) hdet' hQ1 hQ2pos
        (by simpa using b1l) (by simpa using b1h) n0l n0h hstep S K (by omega) hK2

/-- Full continued-fraction window certificate for `log 3 / log 2`: enclosures of `log 2, log 3` to
`D` digits, the initial pair `1/1, 2/1`, then `fuel` partial quotients read from `w`. -/
def cfCheck (c D n1 n2 B Kmax fuel w : ℕ) : Bool :=
  decide (10 ^ D ≤ c * 1 * (2 * log2Lo D n1 n2 - log3Hi D n1 n2)) &&
    cfLoop c (10 ^ D) B Kmax fuel w 1 1
      (log3Lo D n1 n2 - log2Hi D n1 n2) (log3Hi D n1 n2 - log2Lo D n1 n2)
      (2 * log2Lo D n1 n2 - log3Hi D n1 n2) (2 * log2Hi D n1 n2 - log3Lo D n1 n2)

private theorem cast_tsub_le (x y : ℕ) {z : ℝ} (hz : 0 ≤ z) (h : (x : ℝ) - y ≤ z) :
    ((x - y : ℕ) : ℝ) ≤ z := by
  rcases le_total y x with hle | hle
  · rw [Nat.cast_sub hle]; exact h
  · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact hz

private theorem le_cast_tsub (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  have : x ≤ (x - y) + y := by omega
  have h' : (x : ℝ) ≤ ((x - y : ℕ) : ℝ) + y := by exact_mod_cast this
  linarith

/-- **Continued-fraction window theorem.**  A successful kernel run of `cfCheck` proves the
essentially optimal bound `|S log 2 - K log 3| ≥ 1 / (c K)` for every `1 ≤ K ≤ Kmax`. -/
theorem two_log_window_of_cfCheck {c D n1 n2 B Kmax fuel w : ℕ} (hc : 0 < c)
    (h : cfCheck c D n1 n2 B Kmax fuel w = true) (S K : ℤ) (hK : 1 ≤ K) (hmax : K ≤ Kmax) :
    1 / ((c : ℝ) * K) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  obtain ⟨u1, u2, v1, v2⟩ := log_two_three_enclosure D n1 n2
  simp only [cfCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, hloop⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : (0 : ℝ) < (10 : ℝ) ^ D := by positivity
  have h32 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h43 : 0 < 2 * Real.log 2 - Real.log 3 := by
    have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  refine cfLoop_sound (u := Real.log 2) (v := Real.log 3) hc (by positivity : 0 < 10 ^ D)
    fuel w 1 1 _ _ _ _ 1 2 1 hloop (Or.inl rfl) (Or.inr (by norm_num)) le_rfl le_rfl
    ?_ ?_ ?_ ?_ (by simpa using h0) S K (by simpa using hK) hmax
  · apply cast_tsub_le
    · push_cast; nlinarith
    · push_cast; nlinarith
  · refine le_trans ?_ (le_cast_tsub _ _)
    push_cast; nlinarith
  · apply cast_tsub_le
    · push_cast; nlinarith
    · push_cast; nlinarith
  · refine le_trans ?_ (le_cast_tsub _ _)
    push_cast; nlinarith

end ContinuedFractionWindow

/-! ## Section 2: unit-constant Sylvester-30030 LCM bounds `2.588^n ≤ lcm(1..n) ≤ 2.86^n` -/

section SylvesterUnit

open scoped Chebyshev
open Collatz.Theory.RhinWuTwoLogAndHermitePade
open Collatz.Theory.HigherOrderPadeAndMeasures

open private sylv_minorant sylv_majorant sylv_stirling sigma_bounds upsG downsG upsGt upsH upsHt
  downsH sPos sNeg from Collatz.Theory.RhinWuTwoLogAndHermitePade

private theorem lcmUpto_succ'' (n : ℕ) : Nat.lcmUpto (n + 1) = (n + 1).lcm (Nat.lcmUpto n) := by
  unfold Nat.lcmUpto
  have he : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [he, lcm_insert]; rfl

private theorem lcm_eq_mul_div (m l : ℕ) (hm : 0 < m) : m.lcm l = l * (m / Nat.gcd m l) := by
  have hg : 0 < Nat.gcd m l := Nat.gcd_pos_of_pos_left l hm
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [Nat.gcd_mul_lcm, Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left m l), Nat.mul_comm]

/-- Kernel-friendly running LCM: only genuinely new prime powers create a new big numeral. -/
def lcmRun : ℕ → ℕ → ℕ → ℕ
  | 0, _, l => l
  | k + 1, n, l =>
    if Nat.gcd (n + 1) l = n + 1 then lcmRun k (n + 1) l
    else lcmRun k (n + 1) (l * ((n + 1) / Nat.gcd (n + 1) l))

theorem lcmRun_eq (k n : ℕ) : lcmRun k n (Nat.lcmUpto n) = Nat.lcmUpto (n + k) := by
  induction k generalizing n with
  | zero => simp [lcmRun]
  | succ k ih =>
    have hstep : Nat.lcmUpto (n + 1) =
        Nat.lcmUpto n * ((n + 1) / Nat.gcd (n + 1) (Nat.lcmUpto n)) := by
      rw [lcmUpto_succ'', lcm_eq_mul_div _ _ (Nat.succ_pos n)]
    simp only [lcmRun]
    split_ifs with hg
    · have : Nat.lcmUpto (n + 1) = Nat.lcmUpto n := by
        rw [hstep, hg, Nat.div_self (Nat.succ_pos n), Nat.mul_one]
      rw [← this, ih, show n + 1 + k = n + (k + 1) by omega]
    · rw [← hstep, ih, show n + 1 + k = n + (k + 1) by omega]

/-- Dense per-`n` check of `ub^n lcm(1..n) ≤ ua^n`, `la^n ≤ 8 lb^n lcm(1..n)` and, from `n = 101`
on, `la^n ≤ lb^n lcm(1..n)`. -/
def lcmTinyCheck (ua ub la lb : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | k + 1, n, l, pua, pub, pla, plb =>
    decide (pub * l ≤ pua) && decide (pla ≤ 8 * plb * l) &&
      (decide (n < 101) || decide (pla ≤ plb * l)) &&
      lcmTinyCheck ua ub la lb k (n + 1) ((n + 1).lcm l) (pua * ua) (pub * ub) (pla * la) (plb * lb)

theorem lcmTinyCheck_sound {ua ub la lb : ℕ} (k n : ℕ)
    (h : lcmTinyCheck ua ub la lb k n (Nat.lcmUpto n) (ua ^ n) (ub ^ n) (la ^ n) (lb ^ n) = true)
    {j : ℕ} (h1 : n ≤ j) (h2 : j < n + k) :
    ub ^ j * Nat.lcmUpto j ≤ ua ^ j ∧ la ^ j ≤ 8 * lb ^ j * Nat.lcmUpto j ∧
      (101 ≤ j → la ^ j ≤ lb ^ j * Nat.lcmUpto j) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [lcmTinyCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      ← lcmUpto_succ'', ← pow_succ] at h
    rcases eq_or_lt_of_le h1 with rfl | hj
    · exact ⟨h.1.1.1, h.1.1.2, fun h101 => h.1.2.resolve_left (by omega)⟩
    · exact ih (n + 1) h.2 hj (by omega)

/-- Sparse checkpoint check: between consecutive checkpoints `n` and `n + d` monotonicity of
`lcm(1..·)` transfers both bounds. -/
def lcmCheckpointCheck (ua ub la lb : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | d :: ds, n, l =>
    decide (ub ^ n * lcmRun d n l ≤ ua ^ n) && decide (la ^ (n + d) ≤ lb ^ (n + d) * l) &&
      lcmCheckpointCheck ua ub la lb ds (n + d) (lcmRun d n l)

theorem lcmCheckpointCheck_sound {ua ub la lb : ℕ} (hub : 0 < ub) (hu : ub ≤ ua) (hlb : 0 < lb)
    (hl : lb ≤ la) (ds : List ℕ) (n : ℕ)
    (h : lcmCheckpointCheck ua ub la lb ds n (Nat.lcmUpto n) = true)
    {j : ℕ} (h1 : n ≤ j) (h2 : j < n + ds.sum) :
    (Nat.lcmUpto j : ℝ) ≤ ((ua : ℝ) / ub) ^ j ∧ ((la : ℝ) / lb) ^ j ≤ (Nat.lcmUpto j : ℝ) := by
  have hubR : (0 : ℝ) < ub := by exact_mod_cast hub
  have hlbR : (0 : ℝ) < lb := by exact_mod_cast hlb
  have hu1 : (1 : ℝ) ≤ (ua : ℝ) / ub := by rw [one_le_div hubR]; exact_mod_cast hu
  have hl1 : (1 : ℝ) ≤ (la : ℝ) / lb := by rw [one_le_div hlbR]; exact_mod_cast hl
  induction ds generalizing n with
  | nil =>
    simp only [List.sum_nil, add_zero] at h2
    omega
  | cons d ds ih =>
    simp only [lcmCheckpointCheck, lcmRun_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.sum_cons] at h2
    by_cases hjd : j ≤ n + d
    · have hmono1 : Nat.lcmUpto j ≤ Nat.lcmUpto (n + d) :=
        Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hjd)
      have hmono2 : Nat.lcmUpto n ≤ Nat.lcmUpto j :=
        Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto h1)
      constructor
      · have hup : (Nat.lcmUpto (n + d) : ℝ) ≤ ((ua : ℝ) / ub) ^ n := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          exact_mod_cast (show Nat.lcmUpto (n + d) * ub ^ n ≤ ua ^ n by rw [mul_comm]; exact h.1.1)
        exact (by exact_mod_cast hmono1 : (Nat.lcmUpto j : ℝ) ≤ Nat.lcmUpto (n + d)).trans
          (hup.trans (pow_le_pow_right₀ hu1 h1))
      · have hlo : ((la : ℝ) / lb) ^ (n + d) ≤ (Nat.lcmUpto n : ℝ) := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          exact_mod_cast (show la ^ (n + d) ≤ Nat.lcmUpto n * lb ^ (n + d) by
            rw [mul_comm]; exact h.1.2)
        exact (pow_le_pow_right₀ hl1 hjd).trans
          (hlo.trans (by exact_mod_cast hmono2))
    · exact ih (n + d) h.2 (by omega) (by omega)

private theorem sum_psi_le {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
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

private theorem sum_psi_ge {b : ℝ} (hb : 0 ≤ b) {n : ℕ}
    (hlo : ∀ m : ℕ, 101 ≤ m → m < n → b * m ≤ ψ (m : ℝ)) (l : List ℕ)
    (hl : ∀ s ∈ l, 2 ≤ s ∧ 101 * s ≤ n) :
    b * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum - b * l.length ≤
      (l.map fun s => ψ ((n / s : ℕ) : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    obtain ⟨hs2, hs101⟩ := hl s List.mem_cons_self
    have hs : 0 < s := by omega
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have hn : 1 ≤ n := by omega
    have hm101 : 101 ≤ n / s := (Nat.le_div_iff_mul_le hs).mpr hs101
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
        b * ((l.length : ℝ) + 1) =
        (b * ((n : ℝ) / s) - b) +
          (b * n * (l.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum - b * l.length) := by ring
    rw [e]; linarith

private theorem logEnv_le_dyadic (n : ℕ) :
    logEnv n ≤ ((n : ℝ) + 1) / 131072 + 117836 / 10000 := by
  unfold logEnv
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 2 ^ 17 := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  have h2u := Real.log_two_lt_d9
  push_cast at h
  norm_num at h ⊢
  linarith

/-- One coupled induction step with **no additive error**: above `n = 101000` the
Sylvester-30030 profile inequalities reproduce the linear bounds `b m ≤ ψ(m) ≤ a m`. -/
private theorem sylv_unit_step {a b : ℝ}
    (ha1 : 1050821598 / 1000000000 ≤ a) (ha2 : a ≤ 1050821672 / 1000000000)
    (hb1 : 950885354 / 1000000000 ≤ b) (hb2 : b ≤ 950885426 / 1000000000)
    {n : ℕ} (hn : 101000 ≤ n)
    (hup : ∀ m : ℕ, m < n → ψ (m : ℝ) ≤ a * m)
    (hlo : ∀ m : ℕ, 101 ≤ m → m < n → b * m ≤ ψ (m : ℝ)) :
    ψ (n : ℝ) ≤ a * n ∧ b * n ≤ ψ (n : ℝ) := by
  obtain ⟨hC1, hC2⟩ := sylvConstant_bounds
  obtain ⟨s1, s2, s3, s4⟩ := sigma_bounds
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hposG : ∀ s ∈ upsG, 0 < s := by decide
  have hposdG : ∀ s ∈ downsG, 0 < s := by decide
  have hposH : ∀ s ∈ upsH, 0 < s := by decide
  have hposdH : ∀ s ∈ downsH, 0 < s := by decide
  have l2 : (upsGt.length : ℝ) = 16 := by norm_num [upsGt]
  have l3 : (downsH.length : ℝ) = 12 := by norm_num [downsH]
  have hnR : (101000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hE := logEnv_le_dyadic n
  have hE1 := logEnv_one_le n
  have pa1 : 1050821598 / 1000000000 * (n : ℝ) ≤ a * n := mul_le_mul_of_nonneg_right ha1 hn0
  have pa2 : a * n ≤ 1050821672 / 1000000000 * (n : ℝ) := mul_le_mul_of_nonneg_right ha2 hn0
  have pb1 : 950885354 / 1000000000 * (n : ℝ) ≤ b * n := mul_le_mul_of_nonneg_right hb1 hn0
  have pb2 : b * n ≤ 950885426 / 1000000000 * (n : ℝ) := mul_le_mul_of_nonneg_right hb2 hn0
  constructor
  · have hP := sylvester_profile_log upsG downsG sNeg sPos hposG hposdG sylv_minorant n
    simp only [upsG, List.map_cons, List.sum_cons, Nat.div_one] at hP
    have hS := (sylv_stirling n).2
    have hD := sum_psi_le ha (by omega : 1 ≤ n) hup downsG (by decide)
    have hU := sum_psi_ge hb hlo upsGt (fun s hs => by
      have : 2 ≤ s ∧ s ≤ 1000 := by revert s; decide
      omega)
    rw [l2] at hU
    have p1 : a * n * (downsG.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤
        a * n * (16632601 / 50000000) := mul_le_mul_of_nonneg_left s1 (mul_nonneg ha hn0)
    have p2 : b * n * (118856 / 390625) ≤
        b * n * (upsGt.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum :=
      mul_le_mul_of_nonneg_left s2 (mul_nonneg hb hn0)
    have p3 : sylvConstant * n ≤ 49429947 / 50000000 * n := mul_le_mul_of_nonneg_right hC2 hn0
    linarith
  · have hP := sylvester_profile_log downsH upsH sPos sNeg hposdH hposH sylv_majorant n
    simp only [upsH, List.map_cons, List.sum_cons, Nat.div_one] at hP
    have hS := (sylv_stirling n).1
    have hD := sum_psi_ge hb hlo downsH (fun s hs => by
      have : 2 ≤ s ∧ s ≤ 1000 := by revert s; decide
      omega)
    have hU := sum_psi_le ha (by omega : 1 ≤ n) hup upsHt (by decide)
    rw [l3] at hD
    have p1 : b * n * (6237983 / 25000000) ≤
        b * n * (downsH.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum :=
      mul_le_mul_of_nonneg_left s3 (mul_nonneg hb hn0)
    have p2 : a * n * (upsHt.map fun s : ℕ => (1 : ℝ) / (s : ℝ)).sum ≤
        a * n * (259463 / 1000000) := mul_le_mul_of_nonneg_left s4 (mul_nonneg ha hn0)
    have p3 : 98859889 / 100000000 * n ≤ sylvConstant * n := mul_le_mul_of_nonneg_right hC1 hn0
    linarith

/-- Checkpoint gaps from `n = 300` to `n = 101010` (found by `scripts/theory_t13.py`). -/
private noncomputable def lcmGaps : List ℕ :=
  [12, 14, 12, 13, 14, 15, 19, 19, 13, 19, 16, 24, 24, 27, 23, 20, 20, 27, 27, 24, 36, 30, 36,
   35, 28, 35, 47, 43, 47, 43, 46, 54, 55, 60, 49, 79, 52, 68, 75, 68, 78, 93, 87, 91, 104,
   105, 105, 105, 120, 129, 115, 126, 152, 153, 155, 162, 170, 192, 188, 184, 224, 221, 240,
   244, 265, 266, 299, 287, 330, 318, 356, 358, 402, 402, 399, 449, 448, 476, 504, 550, 575,
   561, 606, 658, 714, 703, 739, 796, 824, 844, 986, 932, 1031, 1059, 1148, 1174, 1262, 1320,
   1378, 1482, 1516, 1582, 1636, 1782, 1872, 1955, 1995, 2128, 2288, 2394, 2494, 2664, 2702,
   2766, 3052, 3170, 3388, 3512, 3748, 3920, 4060, 4376, 4446, 4762, 2690]

set_option maxRecDepth 100000 in
private theorem lcm_base {n : ℕ} (hn : n < 101000) :
    (Nat.lcmUpto n : ℝ) ≤ (143 / 50 : ℝ) ^ n ∧
      (101 ≤ n → (647 / 250 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ)) ∧
      (647 / 250 : ℝ) ^ n ≤ 8 * (Nat.lcmUpto n : ℝ) := by
  by_cases h300 : n < 300
  · have hcert : lcmTinyCheck 143 50 647 250 300 0 1 1 1 1 1 = true := by decide +kernel
    obtain ⟨h1, h2, h3⟩ := lcmTinyCheck_sound 300 0 (by simpa [Nat.lcmUpto] using hcert)
      (Nat.zero_le n) (by omega : n < 0 + 300)
    refine ⟨?_, fun h101 => ?_, ?_⟩
    · rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast (show Nat.lcmUpto n * 50 ^ n ≤ 143 ^ n by rw [mul_comm]; exact h1)
    · rw [div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast (show 647 ^ n ≤ Nat.lcmUpto n * 250 ^ n by rw [mul_comm]; exact h3 h101)
    · rw [div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast (show 647 ^ n ≤ 8 * Nat.lcmUpto n * 250 ^ n by
        rw [mul_assoc, mul_comm (Nat.lcmUpto n), ← mul_assoc]; exact h2)
  · have hcert : lcmCheckpointCheck 143 50 647 250 lcmGaps 300 (lcmRun 300 0 1) = true := by
      decide +kernel
    have h300eq : lcmRun 300 0 1 = Nat.lcmUpto 300 := by
      simpa [Nat.lcmUpto] using lcmRun_eq 300 0
    rw [h300eq] at hcert
    have hsum : lcmGaps.sum = 100710 := by decide
    have ⟨hu, hl⟩ := lcmCheckpointCheck_sound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) lcmGaps 300 hcert (j := n) (by omega) (by omega)
    norm_num at hu hl
    have hpos : (0 : ℝ) ≤ (Nat.lcmUpto n : ℝ) := Nat.cast_nonneg _
    exact ⟨hu, fun _ => hl, by linarith⟩

private theorem log_base_enclosures :
    (1050821598 / 1000000000 : ℝ) ≤ Real.log (143 / 50) ∧
      Real.log (143 / 50) ≤ 1050821672 / 1000000000 ∧
      (950885354 / 1000000000 : ℝ) ≤ Real.log (647 / 250) ∧
      Real.log (647 / 250) ≤ 950885426 / 1000000000 := by
  obtain ⟨a1, a2⟩ := logSeries_enclosure (a := 93) (b := 143) (by norm_num) 60 9
  obtain ⟨b1, b2⟩ := logSeries_enclosure (a := 397) (b := 647) (by norm_num) 60 9
  have ca : 1050821598 ≤ logSeriesLo 93 143 60 9 ∧ logSeriesHi 93 143 60 9 ≤ 1050821672 := by
    decide +kernel
  have cb : 950885354 ≤ logSeriesLo 397 647 60 9 ∧ logSeriesHi 397 647 60 9 ≤ 950885426 := by
    decide +kernel
  have eA : -Real.log (1 - ((93 : ℕ) : ℝ) / ((143 : ℕ) : ℝ)) = Real.log (143 / 50) := by
    rw [show (1 - ((93 : ℕ) : ℝ) / ((143 : ℕ) : ℝ)) = (143 / 50 : ℝ)⁻¹ by norm_num, Real.log_inv,
      neg_neg]
  have eB : -Real.log (1 - ((397 : ℕ) : ℝ) / ((647 : ℕ) : ℝ)) = Real.log (647 / 250) := by
    rw [show (1 - ((397 : ℕ) : ℝ) / ((647 : ℕ) : ℝ)) = (647 / 250 : ℝ)⁻¹ by norm_num, Real.log_inv,
      neg_neg]
  rw [eA] at a1 a2
  rw [eB] at b1 b2
  have c1 : (1050821598 : ℝ) ≤ (logSeriesLo 93 143 60 9 : ℝ) := by exact_mod_cast ca.1
  have c2 : (logSeriesHi 93 143 60 9 : ℝ) ≤ 1050821672 := by exact_mod_cast ca.2
  have c3 : (950885354 : ℝ) ≤ (logSeriesLo 397 647 60 9 : ℝ) := by exact_mod_cast cb.1
  have c4 : (logSeriesHi 397 647 60 9 : ℝ) ≤ 950885426 := by exact_mod_cast cb.2
  norm_num at a1 a2 b1 b2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem lcmUpto_unit_coupled (n : ℕ) :
    (Nat.lcmUpto n : ℝ) ≤ (143 / 50 : ℝ) ^ n ∧
      (101 ≤ n → (647 / 250 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n < 101000
    · exact ⟨(lcm_base hsmall).1, (lcm_base hsmall).2.1⟩
    · obtain ⟨ha1, ha2, hb1, hb2⟩ := log_base_enclosures
      have hup : ∀ m : ℕ, m < n → ψ (m : ℝ) ≤ Real.log (143 / 50) * m := by
        intro m hm
        have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos m) (ih m hm).1
        rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h
        linarith
      have hlo : ∀ m : ℕ, 101 ≤ m → m < n → Real.log (647 / 250) * m ≤ ψ (m : ℝ) := by
        intro m hm1 hm
        have h := Real.log_le_log (by positivity) ((ih m hm).2 hm1)
        rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h
        linarith
      obtain ⟨hU, hL⟩ := sylv_unit_step ha1 ha2 hb1 hb2 (by omega : 101000 ≤ n) hup hlo
      rw [Chebyshev.psi_eq_log_lcmUpto] at hU hL
      have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
      constructor
      · have h := Real.exp_le_exp.mpr hU
        rwa [Real.exp_log hpos, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
      · intro _
        have h := Real.exp_le_exp.mpr hL
        rwa [Real.exp_log hpos, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h

/-- **Unit-constant Sylvester-30030 upper bound:** `lcm(1..n) ≤ 2.86^n` for every `n`
(T11: `2.9^n`; T12: `e^(2·10^11) · 2.85^n`). -/
theorem lcmUpto_le_unit (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ (143 / 50 : ℝ) ^ n :=
  (lcmUpto_unit_coupled n).1

/-- **Unit-constant Sylvester-30030 lower bound:** `2.588^n ≤ lcm(1..n)` for every `n ≥ 101`
(T11: `2.54^n` for `n ≥ 97`; T12: `2.592^n / e^(2·10^11)`). -/
theorem lcmUpto_ge_unit {n : ℕ} (hn : 101 ≤ n) : (647 / 250 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ) :=
  (lcmUpto_unit_coupled n).2 hn

/-- All-`n` form of the lower bound: `2.588^n ≤ 8 lcm(1..n)`. -/
theorem lcmUpto_ge_unit_all (n : ℕ) : (647 / 250 : ℝ) ^ n ≤ 8 * (Nat.lcmUpto n : ℝ) := by
  by_cases hn : n < 101000
  · exact (lcm_base hn).2.2
  · have h := lcmUpto_ge_unit (by omega : 101 ≤ n)
    have hpos : (0 : ℝ) ≤ (Nat.lcmUpto n : ℝ) := Nat.cast_nonneg _
    linarith

/-- Chebyshev form: `ψ(n) ≤ n log 2.86` for all `n`, and `ψ(n) ≥ n log 2.588` for `n ≥ 101`. -/
theorem psi_le_unit (n : ℕ) : ψ (n : ℝ) ≤ n * Real.log (143 / 50) := by
  have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) (lcmUpto_le_unit n)
  rwa [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h

theorem psi_ge_unit {n : ℕ} (hn : 101 ≤ n) : n * Real.log (647 / 250) ≤ ψ (n : ℝ) := by
  have h := Real.log_le_log (by positivity) (lcmUpto_ge_unit hn)
  rwa [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h

end SylvesterUnit

/-! ## Section 3: two-logarithm measures — exponent-one windows, `10^-174 / K^8.9`, and
`log (4/3) / K^8.95` at all heights -/

section TwoLogMeasures

open Collatz.Theory.RhinWuTwoLogAndHermitePade
open Collatz.Theory.HigherOrderPadeAndMeasures
open Collatz.Theory.EffectiveIrrationality

open private log_ratio_le rwWeight_cast from Collatz.Theory.RhinWuTwoLogAndHermitePade

/-- Partial quotients `a₂, a₃, …` of `log 3 / log 2` (base-`10^5` digits) up to the last
convergent denominator below `10^106` whose normalised residual stays above `1/82`. -/
private noncomputable def cfWordSmall : ℕ :=
  20000200018000040000100007000090001400004000010000800001000520000600001000210000100002000030000100029000010000100001000010000300002000020003300005000060000600002000010000100001000080000100003000010000200005000020000300001000180000100001000010003200001000030000500007000030000400001000020000100001000010000100005000030000100001000010000800004000010000400001000020000200001000030000200014000010000100014000010000500001000030001200001000120000200001000010001200001000010001200002000060000100001000010001200001000010000200006000050000100009000010000100001000010001000018000020000100001000010000200025000010001000008000160000200002000020000400005000010000100001000010000300003000010000100002000010000100007000080000200001000020000500001000010000100001000010000300002000160000500001000030000300002000030000100004000010000100001000490000100001000550000400037000010000100001000010000100004000010001000001000020002000001000110000100008000040000100001000070000500002000090000100015000010000100003000040000100055000010000100002000020002300002000050000100003000020000200001

/-- Partial quotients `a₂, a₃, …` of `log 3 / log 2` (base-`10^5` digits) past denominator
`10^3500`. -/
private noncomputable def cfWordLarge : ℕ :=
  150000700002000120000600001000010002100002000020000400001000010000100004000120000100001000010000300001000020000200014000010000400003000100000100039000010000300002000010000500003000020000100006000010000100004000010000400017000080000100002000020000200002000030001100020000150008000021000050000400005000010000100001000040000100001000020000200003000010000100001000030000100001000060000100037000010000100034000020001100001000010000300018000010000200005000010004000001000010000200007000010000100002000010000800001000010000100001000010000100001000010000200001000030000900001002520000100002000010000100003000030000200001000050000100001000010000100003000010000100055000020000400001000010000100005000010000400002000010001100007000010000100001000120000100001000060000400001000220001200001000050000100365000020000100007000020000300007000030000800004000100001500001000010000200002000020000400001000020000200002000110000100006000980000100037000020000300019000040000200001001370000100025000080000300001000010000400001000050001700001000020000700003000010000100016000010006800001023190000200003000020000100002000010000200001000160000100006000040000200001000280000100002000010002700001000010002500004000030014100001000060000100006000010000300001000030000200006000010000100006000050000100001000020000400003000010000100002000030000100004000010001200008000010000400001000020000300002000010000300002000010000200018000010000200001000030000100002000130000100011000050001200002000060000100001000020000100001000010000100002000010000700001000130000100002000020000100007000010000400003000010000600001001950000400006000010000100004000010000100001000060000200004000010000300001000030000100001000070000300001000130000100003000010000400001000020000300033000010000700008000010001200002000010000100002000010000100003000010000100001000080001100003000020000400008000020000200001000020000100002000040000100019000010001100005000010000100003000010000100002000020000400002000040000700001000010000200001000060000200001000050000200013000010000300001000080000100001000040000100006000010001500002000020002400001000050000500001000130000200004000020001100002000030000100004000010002500001000050000200001000200000500019000020000100004000010001900001000040000100001000170000300005000020000200037000180000100003000010000500001000050006600001000060000100005000010000300041000010000200005000040001000001000010001700004000010000800002000010000200001000260000100001000050000100001000010000500002000030000500003000010000100001000010000100008000040000300002000100000300002000040111600002000010000200001000040000300001000170000400004000010000200003000010000100001000060000100011000030000100002000110000100001000020000500001000020000300002000010000200001000060000100006000010000100001000020000100001000010000300001000020000300001000010000600005000010000200003000010000100002000010000900001000080000600003000020000100002000060000500001000010003600001000050000200001000090000200001000060000100005000050001400001000020000200002000100000100001000030000100001000030000100002000030000200002000030000300001000050000200026000030000200005000010000100007000120000200002000010000600008000010000100005000020000100001000020000600003000040000600003000020001600001000010000200001000010000100004000020003400001000020000200001000020015100001000010000200001000020000100001000020000300001000020000100061000130000100005000010000100001000010000300001000020000900002000010000200002000200000100006000040001500001000070000200003000030006800002000010000200003000030000500005000010000800003000020000300001000010000100003000060002300001000660000200042000020000100001000010000200003000010000100002000010000700003000010000100001000040000100002000010000600001000010000100017000010002200004000020000100002000010000100001000120001800003000020004000002000010000100001000010000100012000030000200001000060000100036000010000400013000010000400116000010000200003000020000200006000030000100001000010000400007000040000100006000040000100025000040000100002000230000200002000010000100004000010000200001001050000700003000010000200001000100000300001000020000300007000010000100001000010000900001000010000800001000680000100001000010000100001000010000100003000020000700001000030000100005000200000100001000010000200009000040000100010000020000100001000050000100004000010002800003000100000200002000170000500031000010000600004000020000400001000040000100003000030000700001000020000100002000020008900030000020000600001000010000400001000160000100001000150000400002000010000100003000010000100001000660000100035000010000300002000020000100001000010001200008000090000100003000010000200002000020000200017000010000300001000010000200001000070000100008000010000100004000010000100003000010000100005000010000200002000010000200009000010000300018000110000100005000070000100001000010000100003000170001400004000030000100004000010000500002000080000100004000010000100001000430000100003000010000200002000040000100001000020000200002000010000100001000040000200016000010002100001000010000100001000010000200002000080000200002000020001100049000010000300001000020000300012000010000100001003590000100009000130000200002000010001100010000020000100002000450000200001001400000800001000140000100001000010000400013000230000700010000040001800001000110000100001000020003800042000010000100001000010001200023000010002000896000070000200051000010005000001000040000100002000030000100001000770000600004000080000100061000040000300001000230000500001000010000200002000150000200001000040000400004000010000100001000020000300002000020000100001000130000100001000120000100002000050000300001000010000100001000070000100002000020000500010000020000500001000130000200006000020000100001000010002300001000590000200021000050000100001000410000800006000020001400001000100000100003000010000200006000020000100002000110000900002000010000200001000010000100003000010000100048000020001400001000020000400001000160000100003000010000100001000030000100002000010003300001000010001200001000010000900001000010000200006000080000300001000020000100003000010000500004000040000200006000010000100086000010000200001000010000200002000010000100003000010000100002000020000500018000020000100015000010000400002000060000100001000030000300001000050000200001000090000200001000020001000001000010000100002000200000300007000010001000001000010001400006000010001300002000040000600001000010000600003000060000100002000020000400001000050000100002000010000100001000030000100008000010000100032000020000100002000020000100086000730000100001000060000200001000010000800001000160000500001000010000200001000030002200001000020000100002000070000300001000020000800002000010000100007000020000100001000010000200001000020000100004003250000100007000020000100002000040002100086000410000100003000060000300001000080000200016000300000100004000020000100010000010000100001000060000100001000020001400001000050002000002000020000400005000010001100001000020001000001000010000200001000010000100002000010000700013000010000200005000020000400001000010001700001000030000100001000230000100002000030000400002000010000500001000010000200001000010000300007000040038700001000690000300001000020000300001000010000200006000020000100001000010000100003000040000100009000010001800001000050000400013000010000100002000020000100002000020000200002000010000100001000020000200001000380000100022000020000100001000160011600002000040004300001000110000100001000050000100006000030000900002001270000600001000060000200001000010000500001000050001500007000010000100005000010000100007000010000200001000010001500001000020000100007000030000100002000020000200003000130000200005000010000300002000500000200001000010000500001000010000100001000010000100001000090000100038000030002300001000120000100001000020000200002000010000800004000230000200001000340000100002000070000100007000070001100001000010000200007000320000100005000500000100002000010000100004000010000400001000010000100001000060001300002000770000100001000390000100001000040000500001000010000100001000070000100002000010000100008000010000600223000050000400001000030000100001000020000300003000030000500132000010000100001000070000100004000010001700005000010000100006000010001900037000030000100010000020000300007000010000300015000030000100008000010000500012000010000100002000010001200005000010000900001000010000700997001350000200005000010000200002000010000200001000100000400011000010000500001000010001500001000010000100002000030003900002000010000600002000010000400002000040000300001000010000700006000060000100004000100000100001000010000600003000060000300001000050000600002000030002900001000010000100021000010000800002000020000400003000010000100026000050000200003000010000100003000020000600010000060000100038000020000200001000050001200002000030000100005000010000400001000020000400002000040000900001000030000100001000010000300005000050000100001000030000200002000010000600003000040000100004000020000700002000010002700001000040000100006000010000300002000010001500001000010000100002000020000100002000010000200002000010000100002000140000300042000010000100001000010000100001000010000100014000010000300008000020001100001000010000300001000080000100002000030000100004000010000100001000010000200001000020000200002000010002300001000020000200001000160000100001000080012500001000080000100001000020000100001000030000100001000020000600001000020000200004000030000400005000020000200003000010085800001000020007000001000010000200004000010000200001000010000100002000240000100007000010000200003000010000700001000020000100033000050000100001000010000400002000010000100001000020000300003000010000200001000010000100003000030002000001000010000100002000010000200004000100000200001000100001200001000020000500003000010000300002000100000200004000030001200001000030000100003000060000100001000020000200164000300000100036000010000100002000010001000003000020000100001000010000100004000210000100006000010000100001000010003000001000040006500011000050000100028000010001100001000470000600002000050000900012000010000100002000030000200004000020000200002012850000300049000020000300001000010000100003000040000200001000010000201026000010000100001000310000300001000060000300001000010000100002008620000200005000010000600001000020000200001000060000200002000110000100001000030000200004000090000100007000100000700001000220001200002000010001500009000020000500001001860001500002000010000300009000010000700002000190000800004000080000100004000030001100002000010000100207000040000800002000010000100001000240000100001000010000100007000010000100003000030000200001000010020800002000010000100001000010000100002000060000400004000030000100002000010000300001000010000100002000020000300006000100000100002000020000500002000010000400002000020000600105000010000300001000010000200001000030000200001000010000100013000030000100001000020000100001000120000100003000060000100002000420000100007000010000700001000010000500002000050000200003000020000700016000010000200004000100000100003000010001600001000010000400001000030000100007000010003000001000050000300002000040002200016000020000500002000060000100002000010000300009000030000100001000010000200001000010014200004000010002500012000010000700024000010000600006000010000100003001050001100001000010004200009000020001800001000350000500001000160001000002000010000100004000040000200001000040000300001000020004400002000040000200013000010000200001000100000100001000010001700003000020000100002000050000100003000140000100001000060005100027000010000100001000010001300006000100000100005000010005900002000030000100002000010000300003000060000100002000030000100001000120000100011000010000100003000060000200006000010001300001000010001300005000020000200001000010001700001000100000100123000030000100011000670000100019000050000100001000040000100003000010000100005000030000200001000030000100001000020000200001000010001200001000070000100002000020000100005000010000400002000020000100001000030000400001000010000700006000010000500001000010000100001000010000200001000010000500005000020000100001000010000200006000020000700001000020001400004000020000100001000130000100002000020000100001000030000100028000010000300007000020000100017000010000800004000010000100001000020000200024000010000200003000020000100008000030000400001000050000100022000100000400001000010000100001000040000600005000070000800001000060000900003000010002700002000020000200001000110003600003000020000100002082280004400091000010000100004000060000100004000020000200001000020000100001000020001600004000030000200037000020002200005000010000100022000140000400002000020000200003000020000100001000040000200001000050001300002000030000100001000020000100003000020000100002000010000300001000010000200001000020001000002000070000400001001950000100001000010003200001000070000700002000230000100391000040000100003000030000300001000050000100001000010013700001000610000100001000010000700001000040000200002000010000300005002030000100002000010000100003000010000100005000010000200001001660000100002000040000100004000070005400001000590000200010000010000600001000240000100003000380000100003000020001000002000240000200011000010000800005000180000400002000010006100002000530000100001000010000100006000030002100001000400000100003000030000200001000090000600002000010000800003000010000200008000010000100003000150000500002000010000300002000550000100006000010000600024000100000400001010530000200003000010000200009000090001500001001340001700001000030000100001000190000400001000280000100003000020000700015000010000300003000010001100001000010000100001000020000200002000010000100001000020000800001000010000100001000010000300016000010000100001000010000100001000040000100001000620000100005000180000400011000010000400001000010001300001000060001100069000010000100008000760000100003000110000100001000030000100006000010000400005000010000100001000100000100010000030001500001000020000200001000010000100001000130000700004000020000200005000280000800001000020006500001000030004100008000010037700003000250003900002000010000100002000020000700001000180000200003003450000300001005800000100005000010000200001000070000100004000130000200001000040000400011000020000100017000010000700001000020000800001000010000300007000010000600001000130000200003000010000300001000030000100002000040000200078000010000300002000020006000001000020031200002000010000100003000020000300011000010000300005000010001600001000030000100001000010000100002000010000100001000010000100002000020000700003000010000100002000010000100017000030000200003000010008400001000010000100002000070000100001000010000300001000060000100002001380000100001000010000100005000040000100041000010000200016000050000101943000010000200008000010001500001000200000300001000020000100010000010000500001000040000300002000030000100047000010000100001000010001500001000020000100001000120000100002000020000600001000010000100001000010000100002000020000200004000010000100008000010000900001000070003900004000040000100006000010001700002000030000100085000160001000002000010000100001000130000100001000010000100001000050000100001000030000100003000010000200006000010000100006000010000200009000010000100001000050001200003000010000100013000030000100007000030000100014000040000500004000020000100001000010000400003000040000300003000010000100036000020000400001000130000100015000020000100002000240000200017000490000100002000060000100002000010000200001000010000100014000050000900003000010000300001000040000100006000030000200026000080000500001000010022100001000020000100011000020000100001000020000100001000040000400009000010001000001000030000100017000010000100001000180000200006000010000200002000030000200001000010000100002000020000200009000010002000001000180001300005000010000100003000100000500001000220000100001000030000100001000020000200003000260000300006000010000200001000030000100001000040000300002000130001300002000020000200001000010000900003000680001100001000010000100001000010000400002000020001700009000050000300006000040001800010000460001500001000350000500002000010000400001000130000300001000030000100005000020000100002000010000100010000070000100001000060000100002000010048600002000010000100009000010001200001000010000100002000030000100010000010000100023000010000400014000030000200001000030000200001000090000200003000030000100001000010000100001000020000100003000040000100001000050000100001000020000400001000020000300003000010000100023000010000100002000010000100001000030000100001000010001400002000010000800002000010000100001000010001800001000010001300001000260000200005000090000100002000040000300001000040000100001000070004100048000010000300003000030000100003000030000100882000050000100007000410000100002000030000100003000660001100010000010000300001000100000100011000020000200579000020000100003000010000900001000060000100006000030000900001000060000200001000020000300001000010000400001000010000400004000030000200003000010000100001000010000100007000010001800001000010000100007000010000200001000020000300002000010000500001000020000100317000020000100005000040000100002000010000100002000010000100009000010001500001000030000400004000010000503095000010000300001000010000100004000030000100001000050000100001000020000200007000010000100140000010003000002000080000200001000090000100004000010001000011000010000800010000010000100001000080000100001000030000100003000020000100001000020000400001000010000100004000080000300002000110000400005000020000100002000700000100002000030000300001000010001000001000880000100002000020001000001000010000200085000010000100188000040000100002000030000100001000010000100003000310000100001000010000600001000030000100002000010000100003000020000200001000050000200001000010000200004000020000100004000030000200001000140000200007000010000100001000030000100018000010000200002000220000100001000010000200001000080000500002000080000100002000020000100011000020000100005000010000400014003060000200102000030000100001000170000200008000010001400001000040000100001000010000100001000020000100001000010000400001000010000100006000010000600002000010000300002000070000200001000010000100001000010000200001000160000300013000010000100005000020017900001000020000200002000080000600001000150000100009000010000500001000010001200001000020000300002000340000100008000020000200001000030009400011000030000100001000010000100005000130000100045000200003000001000050000200001000040001000001000010000200007000020000800001000030000300003000010000800001000050000100010000010000200001000010000200004000020000400001000020000200003000020019700001000010000300001000020010200001000130000100012000020000100008000020000100024000040000100001000040000100001000020004600001000010000100005000020000100005000010000600007000010000500007000010000100004000050000400001000010000300001000130000200001000010000100002000030005400004000070000900001000020000400001000030001800002000050000500297000010000600002000010000200014000020000500001000010000100092000140000400001000010000100041000020012700002000010000700003000050000100001000020000100001000050000300001000010000300003001260000100010000080000100002000050000100007000010000100050000010001700004000010001300007000010000100001000040000700001000040000300001000020000200001000020000100046000030007900002000010000100001000010000100018000010000100008000060000200001000050000300005000010000200002000010000300002000080000100001000020000100013000010000100001000030000800012000020000100001000020000100002000010001900001000250000300003000010000100007000010000100006000820000200003000010000200018000130000400005000180000200015000020000800004000010000100002000030000100003000090000100002000010000100004000070000100001000020000600001000010000400004000010002600001000070000100003000030001200013000030000400001000030000200003000140000200001000040000200002000020003200217000020000200002000200000900001000010000300003000170000100007000010000400003000010000100001000020000100018000070000100001002020000100008000010001900005000080000300003000010000100003000050000100001000380000200004000030000200001000010000200002000060000200006000010000100001000010000200002000020000100010000020000100002000020000100002000010001600002000030000100024000010000100008000030000100007000020000100002000060001100002000060000100001000010000100020000020000100001000070000100010000010000700003000020002000001048780000200008000010000200001000010001700003000070001600004000020000100002000060000100001000040000100031000010000400008000020000400030000010000300002000010000500003000010000100002000080000100002000010001700004000110000100003000010000100002000010000100002000040000100009000110000100008000040000200003000010000100002000010000400001000230000100003000030001100006000100000400001000050000300001000190000800001000010000100006000010000100002000070000200002000010000200001000050000100001000080000100002000010001300001000010000300005000050000300001000010000500005000030000300061000010000100001000010000300003000010000700001000010000100001000010001300001000010000400002001170000100003000010007300001000170000300009000010000100001000050000500017000030000300006000010000100020000010003100005000050000200005000040000100001000020000900001000030000400001000040000100073000070000100002000020000200002000020000100001000020001100002000010000200001000080000500001000110000100001000030000100001000010001100004000050000100008001820000200007000010000100001000010000100007000020000200006000010000200003000040000100002000010000100001000010000100003000020000400006000010000200001000010009500002000010000100004000110000200001000250009900001000090000200001000020000100003000020000300001000010000500001000030000100001000020000200022000020000200001000210000100020000020000100001000020000400007000010000300048000010000100001000040000100001000010000700001000080000200002000060000500001000010003300003000030000100001000020000400005000010000400003000010000400011000010000100019000010001200006000010000100021000020000500004000050001700001000060000400003000010006000002000010000100001000010000500001000010000100005000060000100002000010000500002000010001000008000050000100001000020000100001000010000200004000040000100011000010000100002000010000100011000020000200003000060000100001000010002000001000020000100001000010000300002000020000100007000020000300002000640003700003000040000100004000020002600003000020000200004000050000400001000010000100001000010000200001000050000500002000010000400009000010000100031000010000100003000030000700002000030000200003000010000100002000130000100001000010000800001000010000100002000010000400003000010000100181000090000200002000010000200002000010000200005000030000100001000010002800001000010001000029000040000300001000190000100004000070000500002000010000200004000060000300001000130000100002000010002100002000010001100001000210000100002000020000100006000350000200020000010002100001000020000400014000040001500007000040000200001000010000500002000010000300001000010000100002000010000100001000010000900001000050000100001000200000100002000160002000002000020000200002000040000100006000010000100032000020000200001000020000300004000100000100006000010000100002000010000200005000010000100045000010001500003000070000100005000050000100001000070000100004000010000100001000010000500002000300000100003000120000100011000040000200005000010001300002000050000100001000040000200002000030000100001000010001900001000020000100019000010000100001000020000100001000120000300001000010000600002000010000200001000010005000001000050000100001000070000200001000010000200012000040000100002000220002000001000260000100001000030000100035000100000100001000040000100001000020000200001000030000200001000010000200001000030000100064000040000300001000010000100005000010000100001000110000300366000010000700002000040001100002000050000200001000010000300001000010000200003000010000100001000030003100002000020000200001000010000900001000020000100002000330000100005000010000200001000030000100001000020000200002000010001400001000020000100001000040000100007000010000400001000050000600005000020000100010000330000100013000010000300029000010000700001000010000100006000080000400001000110000100001000060000100001000030000200001000010004300001000010000200003000010000200001000010000100001000070001400001000010000600001000030002700002000010000100013000030000400003000040000100002000010000400009000010000100055000030000200002000030000100005000070000100002000090000400001000130000200022000010000100004000030005000001000020000900001000020000200002000020000200001000010000200004000030000200002000060002600001000050000300001000020000100002000020000100033000020000200004000060000700001000150000100002000050001000004000010000200002000030000200002000010000400001000020000100003000010000300004000010000100001000010000100001000030000100001000030003200001000010000900002000020000900049000070000100008000010000900002000570000900001000010000300001000030000200003000010000100002000070000200002000010001100050000010000600003000010000200005000280000200004000030000100001000040000200001000010000700002000020000400009000280000800001000010000100002000040000700001000010000300006000010002600011000030004400001000060000200009000010000400003000010000100008001840000100002000010000100003000010000100013000010000200023000010000100007000020000300001000090003500002000020003500001000050000100004000010000100001000040000100002000080008700001000020000200003000020000800001000010000100003000040000100005000050000200001000100002400003000010000200001000040000200056000020000400002000020001100005000690000100001000020000100001000020000400001000010000100002000030000300015000010000100009000070000100001000040000100001000020000200006000010000100004000040000500001000020000800004000050000100002000010000200003000190000100007000010000400001000030000100002000010000100002000020000100002000010000100011000010000100014000030000300001000060000101924000050000600008000010000100001000080000100043000010003200001000020000100262000010000700011000010000200009000020000400003000010000100003000020002200002000030000600001000010000200001000170000200001000010000200001000010000200001000010000100004000070000100007000010000100001000010000100256000010000300002000140000100002000110000200002000070000100003000010000201192000010000300004000030000100003000010000200002000010000200014000160000600002000020000100014000010000100001000010003000002000010000100001000010000200023000080000100001000020000300003000010003100005000010001000009000110000100001000010000100001000060000300001000010000100012000010000300004000010000500001000020000100001000010000100497000010000300001000010000100002000010000100002000020000100004000010001100001000010000400001000390000100022000120000200001000030002400003000010000300001000060003700003000040000100004000010000600001000010001200001000030000200002000370000100001000010000300006000010000100001000940000500012000010000100004000010000100028000020000500001000330001200001000010000100001000060000100004000010000900001000010001600001000020000100004000010000400002000020000500003000020015100002000010000100005000030000200001000010000100001000020000200002000010000100006000010001300001000250000200002000010000100007001010000100005000030000100001000010000300001000040000400001000020000500005000010000300001000140000100002000700000200002000010000100003000020000100002000010000400001000040000100003000010000500001000020000100002000050000200001000020000100001000010000100001000010000200016000010000800001000010000100001000030000200001000060000100003000020000100029000020000600001000030034300008000160000100005000830000200003000030000100004000050000100001000010000200003000080000600001000010000200001000020000600010000010000100001000030000100002000020000100001002950000300002000010000100001000040007500005000030000700008000010001300001000010000100001000010000300001000030000100001000130009100001000110001000001000020000700003001390000100002000010000800002000100000400009000070009000007000030000100003000040000300014000010003300002000030000100019000010000100001000010000300006000010000100003000040000400002000040000700001000010000100004000010000300007000050000700001000340000100001000010000500003000060001100001000020000200009000010000200003000030000200001000030000100003000010000200001000180000300001000010000700001000120000600009000010000200001000010000100001000050000200001000010000100002000040000200005000180000100010005650000300010000210000100001000010000300001000330000200001000020000100087000010000100001000010000100003000020000200008000250000100001000010000400001000010000100002000020000100003000020000100001002710000100001000010000100010000150000100006000010000300001000410000100001000010000300001000020000100035000010000800001000010001400006000010000100001000030000100001000010000100001000080000100001000130000400002000020000100089000030000100002000070000500007000040000200002000050000200001000010000900001000030000100002000020001900004000030000100002000010000600001000020000200001000230000100003000030000100002000010000100001000010000300003000010000200001000010000100001000050000100004000020000400029000010000200001000050001600010000030000100005000090000300001000010000100002000080000100008000010000100002000040000100002000010000100003000060000200003000040000200002000030000100002000030000400005000010001400001000010000100012000010000500002000140000100003000010002100001000040000500006000030000300003000110000100001000010007700011000060002400001000010001900001000020000500003000060000100003000050000100004000020000400001000040000100004000010000100002000010024000003000020000100001000020000100001000060000100004000100000100001000020000300003000030000100006000010000300003000030000100006000020000500004000010000300002000010000900001000040000400008000010000100001000150000100002000120000100012000020000700017000010000200001000140000800001000670000400001000270000800016000010048800006000020000200003000010001100001000010000300001000050000200081000460000100010000010001200005000010000100003000020000500006000010000200002000090000900001000010000100013000010000300002000020000300002000040000100002000020000400001000030000400005000020000300001000040000100004000130000100002000010000100004000020000100008000030000100001000090000100001000140000300002000010000400001000570000100001000010000400008000010000100001000010000100006000010000200043000030000300001000010000100002000010000200001000110000400002000030000300052000150000100001000080000100001000010001400001000030000200003000060000200024000010000200001000160000400001000010000300001000210000200002000020000100001000010000100003000010000100010000010000200016000060000100010000020000100001000010000100004000010003400002000100000500001000010000200004000030000300001000010000100024000770000100001000260000100001000020000100004000010000100001000050001000007000030000100004000020000600001000030000100006000010000400001000450000100015000190000100002000030000100001000020000200001000140000700001000020000700001000090001100001000030007300002000010000200003000010000200003000030000500002000010000400013000240000100041000020001200002000020000100003000050000500020000010000200001000060000100021000020000100004000010002300005000400000100001000060000200005000010000100002000010000300008000020000100001000010000100001000210000200075000030000400001000040000100002000540001900001000010000200001000010000200001000470000200003000200000700001000010000300001000050000200002000170000100093000010000100004000020000200092000010003600013000010000300031000010003100001000010000100001000010007100004000010000900001000010000100001000010000100001000070000100001000010000100002000010000100001000090004700004000040000100001000020000100001000070000100004000010330800001000080000100006000030000700001000020000100001000010000400007000100000100006000690000100001000020000100007000100002200010000010000500003000080000100001000030000300010000030000500001000020000100001000040000100005000050000200019000020000100001000020000100003000100001100001000050000100001000020002800001000070000900001000010000100001000360000200003000010000300001000030000500001000050000200003000010000100001000020000100002000010000100013000020000200001000300000600001000020000100001000020000100001000010000300001001630000100010000020000100002000020000500007000020000400003000010000200013000050000100002000010001100001000010000500004000080000400002000060000600002000040000400001000780000100001000020000500004000090000100007000010008500003000060000300001000200000200003000010000100014000030000100011000030000100001000040019600031000460000300001000010000200001000020000200001000020000100006000040000100003000010000100003000020000100002000010000300001000050000100010000090000100002000010243600012000070000100002000020000200009000070000200004000010000100002000080000100008000060000300001000010000200001000020000300005000010000100004000010001000001000010000100024000010000200017000010000700001000030000600001000230000100001000070000400002000100000100034000030000100003000050000200017000110000100002000010007500001000020000400001000050000100003000040000100001000020000100001000010001100023000010001100001000030000100002000010008800001000030000500001000010000100001000390000100001000010000500964000030000100009000050000100019000010000100002000010003900100000020000100001000020000200018000040000100007000090001400004000010000800001000520000600001000210000100002000030000100029000010000100001000010000300002000020003300005000060000600002000010000100001000080000100003000010000200005000020000300001000180000100001000010003200001000030000500007000030000400001000020000100001000010000100005000030000100001000010000800004000010000400001000020000200001000030000200014000010000100014000010000500001000030001200001000120000200001000010001200001000010001200002000060000100001000010001200001000010000200006000050000100009000010000100001000010001000018000020000100001000010000200025000010001000008000160000200002000020000400005000010000100001000010000300003000010000100002000010000100007000080000200001000020000500001000010000100001000010000300002000160000500001000030000300002000030000100004000010000100001000490000100001000550000400037000010000100001000010000100004000010001000001000020002000001000110000100008000040000100001000070000500002000090000100015000010000100003000040000100055000010000100002000020002300002000050000100003000020000200001

/-- **Exponent-one window (sharp constant).**  For every `1 ≤ K ≤ 10^105` and every integer `S`,
`|S log 2 - K log 3| ≥ 1 / (82 K)`.  (`82` is forced by the partial quotient `55`.) -/
theorem two_log_window_sharp (S K : ℤ) (hK : 1 ≤ K) (hmax : K ≤ 10 ^ 105) :
    1 / (82 * (K : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hcert : cfCheck 82 230 248 183 100000 (10 ^ 105) 213 cfWordSmall = true := by
    decide +kernel
  have h := two_log_window_of_cfCheck (by norm_num) hcert S K hK (by exact_mod_cast hmax)
  simpa using h

/-- **Exponent-one window through height `10^3500`.**  For every `1 ≤ K ≤ 10^3500` and every
integer `S`, `|S log 2 - K log 3| ≥ 1 / (12000 K)`. -/
theorem two_log_window_large (S K : ℤ) (hK : 1 ≤ K) (hmax : K ≤ 10 ^ 3500) :
    1 / (12000 * (K : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hcert : cfCheck 12000 7020 7364 5429 100000 (10 ^ 3500) 6753 cfWordLarge = true := by
    decide +kernel
  have h := two_log_window_of_cfCheck (by norm_num) hcert S K hK
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hmax)
  rwa [Nat.cast_ofNat] at h

/-- Natural-number form of `two_log_window_sharp`. -/
theorem two_log_window_sharp_nat (S K : ℕ) (hK : 0 < K) (hmax : K ≤ 10 ^ 105) :
    1 / (82 * (K : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have h := two_log_window_sharp (S : ℤ) (K : ℤ) (by exact_mod_cast hK) (by exact_mod_cast hmax)
  simpa using h

/-- Natural-number form of `two_log_window_large`. -/
theorem two_log_window_large_nat (S K : ℕ) (hK : 0 < K) (hmax : K ≤ 10 ^ 3500) :
    1 / (12000 * (K : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hm : (K : ℤ) ≤ ((10 ^ 3500 : ℕ) : ℤ) := Int.ofNat_le.mpr hmax
  rw [Nat.cast_pow, Nat.cast_ofNat] at hm
  have h := two_log_window_large (S : ℤ) (K : ℤ) (by exact_mod_cast hK) hm
  simpa using h

/-- **Practical single-digit bound (zero PNT):**
`|S log 2 - K log 3| ≥ 10^{-174} / K^{8.9}` for all `K ≥ 1`, from the unit-constant bound
`lcm(1..n) ≤ 2.86^n` and T12's degree-72 kernel (`log Q / log ρ ≈ 8.8975`). -/
theorem two_log_power_bound_eightynine_tenths (S K : ℕ) (hk : 0 < K) :
    1 / ((10 : ℝ) ^ 174 * (K : ℝ) ^ (89 / 10 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  apply two_log_power_transfer_8912
    (F := fun k => 1 / ((10 : ℝ) ^ 174 * (k : ℝ) ^ (89 / 10 : ℝ))) _ _ S K hk
  · intro k hk'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have hrpow : (1 : ℝ) ≤ (k : ℝ) ^ (89 / 10 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (20 : ℝ) ≤ 10 ^ 174).trans
      (le_mul_of_one_le_right (by positivity) hrpow)
  · intro m n k hm hn hmn
    have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    let Q : ℝ := 1106 * 10 ^ 148
    let ρ : ℝ := 9464 * 10 ^ 13
    let μ := Real.log Q / Real.log ρ
    have hμ : μ ≤ 89 / 10 :=
      (log_ratio_le (a := 89) (b := 10) (by norm_num [Q]) (by norm_num [ρ]) (by norm_num)
        (by norm_num [Q, ρ])).trans_eq (by norm_num)
    have hstep := two_log_of_lcm_bound_rw (C := 1) (L := 143 / 50) (Q := Q) (ρ := ρ)
      (by norm_num) (by norm_num) (by norm_num [Q]) (by norm_num [ρ])
      (fun r => by simpa only [one_mul] using lcmUpto_le_unit r)
      (by rw [rwWeight_cast]; norm_num [Q]) (by norm_num [ρ]) hm hn hmn
    refine le_trans ?_ hstep
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hmax_le : max (1 : ℝ) (2 * (9 * 1 * (143 / 50 : ℝ) ^ 2)) ≤ 148 := by
      apply max_le <;> norm_num
    have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) (2 * (9 * 1 * (143 / 50 : ℝ) ^ 2)) := le_max_left _ _
    have hU : (max (1 : ℝ) (2 * (9 * 1 * (143 / 50 : ℝ) ^ 2))) ^ μ ≤ (148 : ℝ) ^ (89 / 10 : ℝ) := by
      calc (max (1 : ℝ) (2 * (9 * 1 * (143 / 50 : ℝ) ^ 2))) ^ μ
          ≤ (max (1 : ℝ) (2 * (9 * 1 * (143 / 50 : ℝ) ^ 2))) ^ (89 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hmax1 hμ
        _ ≤ (148 : ℝ) ^ (89 / 10 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hmax_le (by norm_num)
    have hKpow : (k : ℝ) ^ μ ≤ (k : ℝ) ^ (89 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 hμ
    have hc : 2 * (190 * 1 * (143 / 50 : ℝ) ^ 2) * Q * (148 : ℝ) ^ (89 / 10 : ℝ) ≤
        (10 : ℝ) ^ 174 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity)
      rw [mul_pow, ← Real.rpow_natCast ((148 : ℝ) ^ (89 / 10 : ℝ)) 10,
        ← Real.rpow_mul (by norm_num)]
      have h89 : (89 / 10 : ℝ) * (10 : ℕ) = (89 : ℕ) := by norm_num
      rw [h89, Real.rpow_natCast]
      norm_num [Q]
    have hc' : 2 * (190 * 1 * (143 / 50 : ℝ) ^ 2) * Q *
        (max (1 : ℝ) (2 * (9 * 1 * (143 / 50 : ℝ) ^ 2))) ^ μ ≤ (10 : ℝ) ^ 174 :=
      (mul_le_mul_of_nonneg_left hU (by positivity)).trans hc
    exact mul_le_mul hc' hKpow (by positivity) (by positivity)

private theorem pow_le_rpow_of_le {K : ℕ} (hK : 1 ≤ K) {e : ℕ} {x : ℝ} (hx : (e : ℝ) ≤ x) :
    (K : ℝ) ^ e ≤ (K : ℝ) ^ x := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) hx

/-- **Unit-prefactor effective bound below exponent nine, all heights `K ≥ 2`, zero PNT:**
`|S log 2 - K log 3| ≥ 1 / K^{8.95}`. -/
theorem two_log_power_bound_sub_nine_of_two_le (S K : ℕ) (hk : 2 ≤ K) :
    1 / (K : ℝ) ^ (179 / 20 : ℝ) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < K := by linarith
  have hK0 : 0 < K := Nat.lt_of_lt_of_le (by norm_num) hk
  have h8 : (K : ℝ) ^ 8 ≤ (K : ℝ) ^ (179 / 20 : ℝ) := pow_le_rpow_of_le hK0 (by norm_num)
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
  refine le_trans ?_ (two_log_power_bound_eightynine_tenths S K hK0)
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
  calc (10 : ℝ) ^ 174 * (K : ℝ) ^ (89 / 10 : ℝ)
      ≤ (K : ℝ) ^ (1 / 20 : ℝ) * (K : ℝ) ^ (89 / 10 : ℝ) := by gcongr
    _ = (K : ℝ) ^ ((1 / 20 : ℝ) + 89 / 10) := (Real.rpow_add hKpos _ _).symm
    _ = (K : ℝ) ^ (179 / 20 : ℝ) := by norm_num

/-- **All-height effective bound with the optimal prefactor and exponent `8.95 < 9`:**
`|S log 2 - K log 3| ≥ log (4/3) / K^{8.95}` for every `K ≥ 1` (equality at `(S, K) = (2, 1)`). -/
theorem two_log_power_bound_sub_nine (S K : ℕ) (hk : 0 < K) :
    Real.log (4 / 3) / (K : ℝ) ^ (179 / 20 : ℝ) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  rcases eq_or_ne K 1 with rfl | h1
  · simpa only [Nat.cast_one, one_pow, Real.one_rpow, div_one] using
      SmoothPartsAndSUnits.two_log_power_bound_optimal S 1 (by decide)
  have hc : Real.log (4 / 3) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).trans (by norm_num)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hk
  exact (div_le_div_of_nonneg_right hc (Real.rpow_nonneg hKpos.le _)).trans
    (two_log_power_bound_sub_nine_of_two_le S K (by omega))

/-- **Single-digit integer exponent, unit prefactor:** `|S log 2 - K log 3| ≥ 1 / K^9`, `K ≥ 2`. -/
theorem two_log_power_bound_nine_of_two_le (S K : ℕ) (hk : 2 ≤ K) :
    1 / (K : ℝ) ^ 9 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  refine le_trans ?_ (two_log_power_bound_sub_nine_of_two_le S K hk)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h := pow_le_rpow_of_le (K := K) (by omega) (e := 9) (x := 9) (by norm_num)
  have hle : (K : ℝ) ^ (179 / 20 : ℝ) ≤ (K : ℝ) ^ (9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K by omega)) (by norm_num)
  rw [show (K : ℝ) ^ (9 : ℝ) = (K : ℝ) ^ (9 : ℕ) from Real.rpow_natCast _ 9] at hle
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hKpos _) hle

/-- **All-height single-digit record with the optimal prefactor (T11: exponent `11`):**
`|S log 2 - K log 3| ≥ log (4/3) / K^9` for every `K ≥ 1`, with zero PNT. -/
theorem two_log_power_bound_nine (S K : ℕ) (hk : 0 < K) :
    Real.log (4 / 3) / (K : ℝ) ^ 9 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  rcases eq_or_ne K 1 with rfl | h1
  · simpa only [Nat.cast_one, one_pow, div_one] using
      SmoothPartsAndSUnits.two_log_power_bound_optimal S 1 (by decide)
  have hc : Real.log (4 / 3) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).trans (by norm_num)
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans
    (two_log_power_bound_nine_of_two_le S K (by omega))

open Collatz.Wave3.TwoSidedCycles in
/-- The all-height exponent-9 linear-form bound for the circuit-chain filters. -/
theorem sharp_linearFormBound_nine :
    LinearFormBound (fun k => Real.log (4 / 3) / (k : ℝ) ^ 9) := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 from hg)] using
    two_log_power_bound_nine S K hk

/-- The three-regime floor: exponent one through `10^3500`, exponent `8.9` beyond. -/
noncomputable def twoLogFloor (K : ℕ) : ℝ :=
  if K ≤ 10 ^ 105 then 1 / (82 * (K : ℝ))
  else if K ≤ 10 ^ 3500 then 1 / (12000 * (K : ℝ))
  else 1 / ((10 : ℝ) ^ 174 * (K : ℝ) ^ (89 / 10 : ℝ))

theorem twoLogFloor_pos {K : ℕ} (hK : 0 < K) : 0 < twoLogFloor K := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  unfold twoLogFloor
  split_ifs <;> positivity

/-- **Pareto-optimal floor at every height.** -/
theorem two_log_floor_bound (S K : ℕ) (hk : 0 < K) :
    twoLogFloor K ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  unfold twoLogFloor
  split_ifs with h1 h2
  · exact two_log_window_sharp_nat S K hk h1
  · exact two_log_window_large_nat S K hk h2
  · exact two_log_power_bound_eightynine_tenths S K hk

open Collatz.Wave3.TwoSidedCycles in
/-- `twoLogFloor` packaged as a `LinearFormBound`. -/
theorem twoLogFloor_linearFormBound : LinearFormBound twoLogFloor := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 from hg)] using
    two_log_floor_bound S K hk

/-- **Effective irrationality measure of `log₂ 3` below ten with a unit-scale constant:**
`|log 3 / log 2 - S / K| ≥ log (4/3) / K^{9.95}` for every `K ≥ 1`. -/
theorem log_two_three_irrationality_measure_sub_ten (S K : ℕ) (hk : 0 < K) :
    Real.log (4 / 3) / (K : ℝ) ^ (199 / 20 : ℝ) ≤ |Real.log 3 / Real.log 2 - (S : ℝ) / K| := by
  have h := two_log_power_bound_sub_nine S K hk
  have hK : (0 : ℝ) < K := by exact_mod_cast hk
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h43 : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
  have hid : Real.log 3 / Real.log 2 - (S : ℝ) / K =
      -((S : ℝ) * Real.log 2 - K * Real.log 3) / (K * Real.log 2) := by
    field_simp; ring
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos hK h2), le_div_iff₀ (mul_pos hK h2)]
  have hsplit : (K : ℝ) ^ (199 / 20 : ℝ) = (K : ℝ) ^ (179 / 20 : ℝ) * K := by
    rw [show (199 / 20 : ℝ) = 179 / 20 + 1 by norm_num, Real.rpow_add hK, Real.rpow_one]
  have hpos : 0 < (K : ℝ) ^ (179 / 20 : ℝ) := Real.rpow_pos_of_pos hK _
  calc Real.log (4 / 3) / (K : ℝ) ^ (199 / 20 : ℝ) * (K * Real.log 2)
      = Real.log (4 / 3) / (K : ℝ) ^ (179 / 20 : ℝ) * Real.log 2 := by
        rw [hsplit]; field_simp
    _ ≤ Real.log (4 / 3) / (K : ℝ) ^ (179 / 20 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h2' (div_nonneg h43 hpos.le)
    _ ≤ _ := by rw [mul_one]; exact h

/-- **Wave 12D closing inequality with the sharp window.**  With exponent `1`, constant `1/82`
and base `1.54812`, `m (B^m log₂ X) < X / 82` holds at the floor `X = 2^71` for every `m ≤ 82`
(T12's exponent with unit constant: `m ≤ 2`; with its actual constant: never).  The heights
involved satisfy `K ≤ B^82 · 71 < 10^18`, well inside `two_log_window_sharp`. -/
theorem window_closes_at_two_pow_71 {m : ℕ} (hm : m ≤ 82) :
    (m : ℝ) * ((154812 / 100000 : ℝ) ^ m * 71) < 1 / 82 * 2 ^ 71 := by
  have hm' : (m : ℝ) ≤ 82 := by exact_mod_cast hm
  have hpow : (154812 / 100000 : ℝ) ^ m ≤ (154812 / 100000 : ℝ) ^ 82 :=
    pow_le_pow_right₀ (by norm_num) hm
  have hpos : (0 : ℝ) ≤ (154812 / 100000 : ℝ) ^ m := by positivity
  calc (m : ℝ) * ((154812 / 100000 : ℝ) ^ m * 71)
      ≤ 82 * ((154812 / 100000 : ℝ) ^ 82 * 71) := by gcongr
    _ < 1 / 82 * 2 ^ 71 := by norm_num

/-- The same inequality fails at `m = 83`. -/
theorem window_fails_at_eighty_three :
    ¬ ((83 : ℝ) * ((154812 / 100000 : ℝ) ^ 83 * 71) < 1 / 82 * 2 ^ 71) := by
  norm_num

end TwoLogMeasures

/-! ## Section 4: a tailored Chebyshev scheme for the `(5:4)` Kummer divisor and effective `M^7` -/

section KummerChebyshev

open scoped Chebyshev
open Polynomial PadeSmoothSeparation ChebyshevAndSharpPade
open Collatz.Theory.HigherOrderPadeAndMeasures
open Collatz.Theory.RhinWuTwoLogAndHermitePade
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth

open private lcm_interval_card divided_54_row factor_blocks_54 delta_bounds' bitHeight_nonneg''
  from Collatz.Theory.HigherOrderPadeAndMeasures
open private log_aux_enclosures from Collatz.Theory.RhinWuTwoLogAndHermitePade

/-- The 280-case table behind the tailored scheme: with `A' = ⌊(140 r - 1) / q⌋` and
`A = ⌊140 r / q⌋ = A' + d`, the floor function of `(7r-1)! (2r-1)! / ((5r)! (4r)!)` plus the two
prime-power windows is dominated by the double-carry indicator. -/
private theorem kummer_table : ∀ a < 140, ∀ d < 2,
    a / 20 + a / 70 + (if 35 ≤ a ∧ a + d < 40 then 1 else 0) +
        (if 50 ≤ a ∧ a + d < 60 then 1 else 0) ≤
      (a + d) / 28 + (a + d) / 35 +
        (if 2 * ((a + d) / 28) + (a + d) / 35 + 2 ≤ a / 10 then 1 else 0) := by
  decide +kernel

private theorem div_split140 (a t d c : ℕ) (hd : 0 < d) (h : d * c = 140) :
    (a + 140 * t) / d = a / d + c * t := by
  rw [← h, Nat.mul_assoc, Nat.add_mul_div_left _ _ hd]

private theorem kummer_pointwise_abs {A' A : ℕ} (h1 : A' ≤ A) (h2 : A ≤ A' + 1) :
    A' / 20 + A' / 70 + (if 35 ≤ A' ∧ A < 40 then 1 else 0) +
        (if 50 ≤ A' ∧ A < 60 then 1 else 0) ≤
      A / 28 + A / 35 + (if 2 * (A / 28) + A / 35 + 2 ≤ A' / 10 then 1 else 0) := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, d < 2 ∧ A = A' + d := ⟨A - A', by omega, by omega⟩
  by_cases hsmall : A' < 140
  · exact kummer_table A' hsmall d hd
  · obtain ⟨t, a, ha, rfl⟩ : ∃ t a, a < 140 ∧ A' = a + 140 * t :=
      ⟨A' / 140, A' % 140, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div A' 140).symm⟩
    have ht := kummer_table a ha d hd
    have hi1 : ¬ (35 ≤ a + 140 * t ∧ a + 140 * t + d < 40) := by omega
    have hi2 : ¬ (50 ≤ a + 140 * t ∧ a + 140 * t + d < 60) := by omega
    rw [ite_eq_right hi1, ite_eq_right hi2, show a + 140 * t + d = (a + d) + 140 * t by omega,
      div_split140 a t 20 7 (by norm_num) rfl, div_split140 a t 70 2 (by norm_num) rfl,
      div_split140 a t 10 14 (by norm_num) rfl, div_split140 (a + d) t 28 5 (by norm_num) rfl,
      div_split140 (a + d) t 35 4 (by norm_num) rfl]
    generalize a / 20 = x20 at *
    generalize a / 70 = x70 at *
    generalize a / 10 = x10 at *
    generalize (a + d) / 28 = y28 at *
    generalize (a + d) / 35 = y35 at *
    have e1 : (0 : ℕ) ≤ (if 35 ≤ a ∧ a + d < 40 then 1 else 0) := Nat.zero_le _
    have e2 : (0 : ℕ) ≤ (if 50 ≤ a ∧ a + d < 60 then 1 else 0) := Nat.zero_le _
    generalize (if 35 ≤ a ∧ a + d < 40 then 1 else 0) = i1 at *
    generalize (if 50 ≤ a ∧ a + d < 60 then 1 else 0) = i2 at *
    by_cases hc : 2 * y28 + y35 + 2 ≤ x10
    · rw [ite_eq_left hc] at ht
      rw [ite_eq_left (by omega)]
      omega
    · rw [ite_eq_right hc] at ht
      rw [ite_eq_right (by omega)]
      omega

private theorem div_div_swap (x d q : ℕ) : x / d / q = x / q / d := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- **Pointwise Kummer–Legendre inequality.**  For every `r ≥ 1` and every modulus `q ≥ 1`. -/
private theorem kummer_pointwise {r q : ℕ} (hr : 1 ≤ r) (hq : 0 < q) :
    (7 * r - 1) / q + (2 * r - 1) / q + (if 7 * r / 2 < q ∧ q ≤ 4 * r - 1 then 1 else 0) +
        (if 7 * r / 3 < q ∧ q ≤ (14 * r - 1) / 5 then 1 else 0) ≤
      5 * r / q + 4 * r / q +
        (if 2 * (5 * r / q) + 4 * r / q + 2 ≤ (14 * r - 1) / q then 1 else 0) := by
  have hA1 : (140 * r - 1) / q ≤ 140 * r / q := Nat.div_le_div_right (by omega)
  have hA2 : 140 * r / q ≤ (140 * r - 1) / q + 1 := by
    rw [← Nat.add_div_right _ hq]
    exact Nat.div_le_div_right (by omega)
  have e7 : (7 * r - 1) / q = (140 * r - 1) / q / 20 := by
    rw [← div_div_swap (140 * r - 1) 20 q, show (140 * r - 1) / 20 = 7 * r - 1 by omega]
  have e2 : (2 * r - 1) / q = (140 * r - 1) / q / 70 := by
    rw [← div_div_swap (140 * r - 1) 70 q, show (140 * r - 1) / 70 = 2 * r - 1 by omega]
  have e14 : (14 * r - 1) / q = (140 * r - 1) / q / 10 := by
    rw [← div_div_swap (140 * r - 1) 10 q, show (140 * r - 1) / 10 = 14 * r - 1 by omega]
  have e41 : (4 * r - 1) / q = (140 * r - 1) / q / 35 := by
    rw [← div_div_swap (140 * r - 1) 35 q, show (140 * r - 1) / 35 = 4 * r - 1 by omega]
  have e145 : (14 * r - 1) / 5 / q = (140 * r - 1) / q / 50 := by
    rw [← div_div_swap (140 * r - 1) 50 q, show (140 * r - 1) / 50 = (14 * r - 1) / 5 by omega]
  have e5 : 5 * r / q = 140 * r / q / 28 := by
    rw [← div_div_swap (140 * r) 28 q, show 140 * r / 28 = 5 * r by omega]
  have e4 : 4 * r / q = 140 * r / q / 35 := by
    rw [← div_div_swap (140 * r) 35 q, show 140 * r / 35 = 4 * r by omega]
  have e72 : 7 * r / 2 / q = 140 * r / q / 40 := by
    rw [← div_div_swap (140 * r) 40 q, show 140 * r / 40 = 7 * r / 2 by omega]
  have e73 : 7 * r / 3 / q = 140 * r / q / 60 := by
    rw [← div_div_swap (140 * r) 60 q, show 140 * r / 60 = 7 * r / 3 by omega]
  have key := kummer_pointwise_abs hA1 hA2
  rw [← e7, ← e2, ← e5, ← e4, ← e14] at key
  have i1 : (if 7 * r / 2 < q ∧ q ≤ 4 * r - 1 then 1 else 0) ≤
      (if 35 ≤ (140 * r - 1) / q ∧ 140 * r / q < 40 then 1 else 0) := by
    by_cases h : 7 * r / 2 < q ∧ q ≤ 4 * r - 1
    · have h35 : 35 ≤ (140 * r - 1) / q := by
        have : 1 ≤ (4 * r - 1) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
        rw [e41] at this
        omega
      have h40 : 140 * r / q < 40 := by
        have : 7 * r / 2 / q = 0 := Nat.div_eq_of_lt h.1
        rw [e72] at this
        omega
      rw [ite_eq_left h, ite_eq_left ⟨h35, h40⟩]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have i2 : (if 7 * r / 3 < q ∧ q ≤ (14 * r - 1) / 5 then 1 else 0) ≤
      (if 50 ≤ (140 * r - 1) / q ∧ 140 * r / q < 60 then 1 else 0) := by
    by_cases h : 7 * r / 3 < q ∧ q ≤ (14 * r - 1) / 5
    · have h50 : 50 ≤ (140 * r - 1) / q := by
        have : 1 ≤ (14 * r - 1) / 5 / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
        rw [e145] at this
        omega
      have h60 : 140 * r / q < 60 := by
        have : 7 * r / 3 / q = 0 := Nat.div_eq_of_lt h.1
        rw [e73] at this
        omega
      rw [ite_eq_left h, ite_eq_left ⟨h50, h60⟩]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  omega

/-- Numerator of the tailored Chebyshev quotient: two factorials times the prime powers in the
windows `(7r/2, 4r-1]` and `(7r/3, (14r-1)/5]`. -/
def kummerNum (r : ℕ) : ℕ :=
  (7 * r - 1).factorial * (2 * r - 1).factorial *
    (Nat.lcmUpto (4 * r - 1) / Nat.lcmUpto (7 * r / 2)) *
    (Nat.lcmUpto ((14 * r - 1) / 5) / Nat.lcmUpto (7 * r / 3))

/-- Denominator of the tailored Chebyshev quotient. -/
def kummerDen (r : ℕ) : ℕ := (5 * r).factorial * (4 * r).factorial

/-- **The tailored Kummer divisor** `(7r-1)! (2r-1)! W₁ W₂ / ((5r)! (4r)!)` in lowest terms. -/
def kummerDivisor (r : ℕ) : ℕ := kummerNum r / Nat.gcd (kummerNum r) (kummerDen r)

private theorem lcm_ratio_pos {a c : ℕ} (hac : a ≤ c) : 0 < Nat.lcmUpto c / Nat.lcmUpto a := by
  have hd := Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hac)
  by_contra! h0
  rw [Nat.le_zero.mp h0, zero_mul] at hd
  exact Nat.lcmUpto_ne_zero _ hd.symm

theorem kummerNum_pos {r : ℕ} (hr : 1 ≤ r) : 0 < kummerNum r := by
  unfold kummerNum
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (lcm_ratio_pos (by omega))) (lcm_ratio_pos (by omega))

theorem kummerDen_pos (r : ℕ) : 0 < kummerDen r :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem kummerDivisor_pos {r : ℕ} (hr : 1 ≤ r) : 0 < kummerDivisor r := by
  unfold kummerDivisor
  exact Nat.div_pos (Nat.le_of_dvd (kummerNum_pos hr) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (kummerNum_pos hr))

/-- Legendre + Kummer: the `p`-adic valuation of `kummerNum` exceeds that of `kummerDen` by at most
the double-carry exponent of either adjacent `(5:4)` row. -/
theorem kummerNum_factorization_le {r n b p : ℕ} (hr : 1 ≤ r) (hp : p.Prime)
    (hn : n ≤ 5 * r) (hb : b ≤ 4 * r) (hsum : 14 * r - 1 ≤ 2 * n + b + 1) :
    (kummerNum r).factorization p ≤ (kummerDen r).factorization p + doubleCarryExp n b p := by
  have hB : ∀ m, m ≤ 14 * r - 1 → p.log m < p.log (2 * n + b + 1) + 1 := fun m hm =>
    (Nat.log_mono_right (hm.trans hsum)).trans_lt (Nat.lt_succ_self _)
  have hW1 := lcm_ratio_pos (show 7 * r / 2 ≤ 4 * r - 1 by omega)
  have hW2 := lcm_ratio_pos (show 7 * r / 3 ≤ (14 * r - 1) / 5 by omega)
  unfold kummerNum kummerDen doubleCarryExp
  rw [Nat.factorization_mul (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)) hW1.ne') hW2.ne',
    Nat.factorization_mul (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      hW1.ne',
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_factorial hp (hB (7 * r - 1) (by omega)),
    Nat.factorization_factorial hp (hB (2 * r - 1) (by omega)),
    Nat.factorization_factorial hp (hB (5 * r) (by omega)),
    Nat.factorization_factorial hp (hB (4 * r) (by omega)),
    ← lcm_interval_card hp (show 7 * r / 2 ≤ 4 * r - 1 by omega)
      (show 4 * r - 1 ≤ 2 * n + b + 1 by omega),
    ← lcm_interval_card hp (show 7 * r / 3 ≤ (14 * r - 1) / 5 by omega)
      (show (14 * r - 1) / 5 ≤ 2 * n + b + 1 by omega),
    Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq : 0 < p ^ i := pow_pos hp.pos i
  have key := kummer_pointwise hr hq
  have hn' : n / p ^ i ≤ 5 * r / p ^ i := Nat.div_le_div_right hn
  have hb' : b / p ^ i ≤ 4 * r / p ^ i := Nat.div_le_div_right hb
  have hM' : (14 * r - 1) / p ^ i ≤ (2 * n + b + 1) / p ^ i := Nat.div_le_div_right hsum
  have hdc : (if 2 * (5 * r / p ^ i) + 4 * r / p ^ i + 2 ≤ (14 * r - 1) / p ^ i then 1 else 0) ≤
      (if 2 * (n / p ^ i) + b / p ^ i + 2 ≤ (2 * n + b + 1) / p ^ i then 1 else 0) := by
    by_cases h : 2 * (5 * r / p ^ i) + 4 * r / p ^ i + 2 ≤ (14 * r - 1) / p ^ i
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  omega

/-- The tailored divisor divides every unsigned coefficient of `padePolyQ n b` for both adjacent
`(5:4)` rows `(5r - 1, 4r)` and `(5r, 4r - 1)`. -/
theorem kummerDivisor_dvd_Q_term {r n b j : ℕ} (hr : 1 ≤ r) (hn : n ≤ 5 * r) (hb : b ≤ 4 * r)
    (hsum : 14 * r - 1 ≤ 2 * n + b + 1) (hj : j ≤ n) :
    kummerDivisor r ∣ (b + j).choose j * (2 * n - j).choose n := by
  set T := (b + j).choose j * (2 * n - j).choose n with hT
  have hTne : T ≠ 0 :=
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))).ne'
  have hNne : kummerNum r ≠ 0 := (kummerNum_pos hr).ne'
  have hDne : kummerDen r ≠ 0 := (kummerDen_pos r).ne'
  have hdvd : kummerNum r ∣ kummerDen r * T := by
    apply (Nat.factorization_prime_le_iff_dvd hNne (Nat.mul_ne_zero hDne hTne)).mp
    intro p hp
    rw [Nat.factorization_mul hDne hTne, Finsupp.add_apply]
    exact (kummerNum_factorization_le hr hp hn hb hsum).trans
      (Nat.add_le_add_left (doubleCarryExp_le_factorization_Q_term hp hj) _)
  have hg : 0 < Nat.gcd (kummerNum r) (kummerDen r) := Nat.gcd_pos_of_pos_left _ (kummerNum_pos hr)
  have hcop : Nat.Coprime (kummerNum r / Nat.gcd (kummerNum r) (kummerDen r))
      (kummerDen r / Nat.gcd (kummerNum r) (kummerDen r)) := Nat.coprime_div_gcd_div_gcd hg
  have h1 : kummerNum r / Nat.gcd (kummerNum r) (kummerDen r) ∣
      kummerDen r / Nat.gcd (kummerNum r) (kummerDen r) * T := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hdvd
  exact hcop.dvd_of_dvd_mul_left h1

private theorem log_tangent32 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 32 + 5 * Real.log 2 - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 32))
  rw [Real.log_div hx.ne' (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h
  push_cast at h
  linarith

private theorem log_lcm_ge (n : ℕ) :
    (n : ℝ) * Real.log (647 / 250) - 3 * Real.log 2 ≤ Real.log (Nat.lcmUpto n : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have h := Real.log_le_log (by positivity) (lcmUpto_ge_unit_all n)
  rw [Real.log_pow, Real.log_mul (by norm_num) hpos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num,
    Real.log_pow] at h
  push_cast at h
  linarith

private theorem log_lcm_le (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ (n : ℝ) * Real.log (143 / 50) := by
  have h := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) (lcmUpto_le_unit n)
  rwa [Real.log_pow] at h

private theorem log_lcm_ratio {a c : ℕ} (hac : a ≤ c) :
    Real.log ((Nat.lcmUpto c / Nat.lcmUpto a : ℕ) : ℝ) =
      Real.log (Nat.lcmUpto c : ℝ) - Real.log (Nat.lcmUpto a : ℝ) := by
  have ha : (Nat.lcmUpto a : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero a
  have hc : (Nat.lcmUpto c : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero c
  rw [Nat.cast_div (Nat.lcmUpto_dvd_lcmUpto hac) ha, Real.log_div hc ha]

private theorem log_factorial_pred {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m - 1).factorial : ℝ) = Real.log (m.factorial : ℝ) - Real.log (m : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk hf]
  ring

/-- **Effective growth of the tailored Kummer divisor:** `(16/3)^r ≤ 2^22 · kummerDivisor r`
(exponential rate `e^1.7515 ≈ 5.76` before rounding; T11's effective divisor has base `3.325`,
T12's `4.18` with an astronomical constant; `M^7` needs `5.2966`). -/
theorem kummerDivisor_growth {r : ℕ} (hr : 1 ≤ r) :
    (16 / 3 : ℝ) ^ r ≤ 2 ^ 22 * (kummerDivisor r : ℝ) := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := log_base_enclosures
  obtain ⟨h7l, h7u, -⟩ := log_aux_enclosures
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  have hR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hlr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hR1
  have htan := log_tangent32 hR0
  -- Stirling for the four factorials
  have s7 := (stirling_log_factorial_bounds (m := 7 * r) (by omega)).1
  have s2 := (stirling_log_factorial_bounds (m := 2 * r) (by omega)).1
  have s5 := (stirling_log_factorial_bounds (m := 5 * r) (by omega)).2
  have s4 := (stirling_log_factorial_bounds (m := 4 * r) (by omega)).2
  have p7 := log_factorial_pred (m := 7 * r) (by omega)
  have p2 := log_factorial_pred (m := 2 * r) (by omega)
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
  -- the two prime-power windows
  have w1 := log_lcm_ratio (show 7 * r / 2 ≤ 4 * r - 1 by omega)
  have w2 := log_lcm_ratio (show 7 * r / 3 ≤ (14 * r - 1) / 5 by omega)
  have u1 := log_lcm_ge (4 * r - 1)
  have u2 := log_lcm_ge ((14 * r - 1) / 5)
  have v1 := log_lcm_le (7 * r / 2)
  have v2 := log_lcm_le (7 * r / 3)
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
  have ha0 : 0 ≤ Real.log (143 / 50 : ℝ) := by linarith
  have hb0 : 0 ≤ Real.log (647 / 250 : ℝ) := by linarith
  rw [c1] at u1
  have u2' := (mul_le_mul_of_nonneg_right c2 hb0).trans (le_of_eq rfl)
  have v1' := mul_le_mul_of_nonneg_right c3 ha0
  have v2' := mul_le_mul_of_nonneg_right c4 ha0
  -- product bounds for the linear arithmetic
  have q2l := mul_le_mul_of_nonneg_left h2l.le hR0.le
  have q2u := mul_le_mul_of_nonneg_left h2u.le hR0.le
  have q3l := mul_le_mul_of_nonneg_left h3l.le hR0.le
  have q5u := mul_le_mul_of_nonneg_left h5u.le hR0.le
  have q7l := mul_le_mul_of_nonneg_left h7l hR0.le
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
      exact_mod_cast (lcm_ratio_pos (show 7 * r / 2 ≤ 4 * r - 1 by omega)).ne'
    have g2 : ((Nat.lcmUpto ((14 * r - 1) / 5) / Nat.lcmUpto (7 * r / 3) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (lcm_ratio_pos (show 7 * r / 3 ≤ (14 * r - 1) / 5 by omega)).ne'
    unfold kummerNum
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) g2,
      Real.log_mul (by positivity) g1, Real.log_mul f1 f2]
  have hlogD : Real.log (kummerDen r : ℝ) =
      Real.log ((5 * r).factorial : ℝ) + Real.log ((4 * r).factorial : ℝ) := by
    have f1 : ((5 * r).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ((4 * r).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    unfold kummerDen
    rw [Nat.cast_mul, Real.log_mul f1 f2]
  have hlog163 : Real.log (16 / 3 : ℝ) = 4 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hmain : (r : ℝ) * Real.log (16 / 3) ≤
      22 * Real.log 2 + Real.log (kummerNum r : ℝ) - Real.log (kummerDen r : ℝ) := by
    rw [hlogN, hlogD, w1, w2, p7, p2, hlog163]
    linarith only [s7, s2, s5, s4, u1, u2, u2', v1, v1', v2, v2', q2l, q2u, q3l, q5u, q7l, qal,
      qbl, htan, hlr0, h2l, h2u, h5l, h5u, h7l, h7u, hb1, hb2, hR1]
  -- exponentiate
  have e22 : Real.exp (22 * Real.log 2) = 2 ^ 22 := by
    rw [show (22 : ℝ) * Real.log 2 = ((22 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have e163 : Real.exp ((r : ℝ) * Real.log (16 / 3)) = (16 / 3 : ℝ) ^ r := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp := Real.exp_le_exp.mpr hmain
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hNpos, Real.exp_log hDpos, e22, e163] at hexp
  have hG : (kummerNum r : ℝ) ≤ (kummerDivisor r : ℝ) * (kummerDen r : ℝ) := by
    have hg : Nat.gcd (kummerNum r) (kummerDen r) ≤ kummerDen r :=
      Nat.le_of_dvd (kummerDen_pos r) (Nat.gcd_dvd_right _ _)
    have h1 : kummerNum r = kummerDivisor r * Nat.gcd (kummerNum r) (kummerDen r) :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have h2 : kummerNum r ≤ kummerDivisor r * kummerDen r := by
      calc kummerNum r = kummerDivisor r * Nat.gcd (kummerNum r) (kummerDen r) := h1
        _ ≤ kummerDivisor r * kummerDen r := Nat.mul_le_mul_left _ hg
    exact_mod_cast h2
  calc (16 / 3 : ℝ) ^ r ≤ (2 : ℝ) ^ 22 * (kummerNum r : ℝ) / (kummerDen r : ℝ) := hexp
    _ ≤ (2 : ℝ) ^ 22 * ((kummerDivisor r : ℝ) * (kummerDen r : ℝ)) / (kummerDen r : ℝ) := by
        gcongr
    _ = 2 ^ 22 * (kummerDivisor r : ℝ) := by field_simp

/-- Row separation at `(9^9)^r` vs `(8^9)^r` for **any** common divisor of the unsigned
`padePolyQ` coefficients of both adjacent `(5:4)` rows (T11 required a divisor of its
three-interval product). -/
theorem pade54_row_separation_of_Q_divisor {G : ℕ → ℕ}
    (hdiv : ∀ r n b j, 1 ≤ r → n ≤ 5 * r → b ≤ 4 * r → 14 * r - 1 ≤ 2 * n + b + 1 → j ≤ n →
      G r ∣ (b + j).choose j * (2 * n - j).choose n)
    (r a b : ℕ) (hr : 0 < r) (_ha : 0 < a) (hb : 0 < b) :
    ∃ P Q E : ℤ, (a : ℤ) * Q ≠ (b : ℤ) * P ∧
      (387420489 : ℤ) ^ r * P - 134217728 ^ r * Q = E ∧
      (G r : ℤ) * |Q| ≤ 4096 * 76000000 ^ r ∧
      (G r : ℤ) * |E| ≤ 4096 * 22800000 ^ r := by
  have scales := padeScale_54_le hr
  have hd1 : ∀ j ≤ 5 * r - 1,
      G r ∣ (4 * r + j).choose j * (2 * (5 * r - 1) - j).choose (5 * r - 1) :=
    fun j hj => hdiv r (5 * r - 1) (4 * r) j hr (by omega) le_rfl (by omega) hj
  have hd2 : ∀ j ≤ 5 * r, G r ∣ (4 * r - 1 + j).choose j * (2 * (5 * r) - j).choose (5 * r) :=
    fun j hj => hdiv r (5 * r) (4 * r - 1) j hr le_rfl (by omega) (by omega) hj
  obtain ⟨p, q, e, hp, hq, he, cq, ce⟩ := divided_54_row (G := G r) hr le_rfl (by omega)
    (by omega) le_rfl (by omega) scales.1 hd1
  obtain ⟨p', q', e', hp', hq', he', cq', ce'⟩ := divided_54_row (G := G r) hr (by omega) le_rfl
    le_rfl (by omega) (by omega) scales.2 hd2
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

/-- Transfer of common-divisor growth to a moving-shift power bound, for any divisor of the
unsigned `Q`-coefficients of the `(5:4)` rows. -/
theorem moving_shift_of_Q_divisor {G : ℕ → ℕ} {L u : ℝ} {J N : ℕ}
    (hL : 0 < L) (hu : 0 ≤ u)
    (h1 : u * 76000000 ≤ L * 387420489) (h2 : u * 22800000 ≤ L * 134217728)
    (hJ : 387420489 ≤ u ^ J)
    (growth : ∀ r, 1 ≤ r → L ^ r ≤ (2 : ℝ) ^ N * G r)
    (hdiv : ∀ r n b j, 1 ≤ r → n ≤ 5 * r → b ≤ 4 * r → 14 * r - 1 ≤ 2 * n + b + 1 → j ≤ n →
      G r ∣ (b + j).choose j * (2 * n - j).choose n)
    {t D k m d e : ℕ} (hD : 0 < D) (hd : 0 < d) (he : 0 < e)
    (ht : t = 3 ^ k * d) (hV : t + D = 2 ^ m * e) :
    t ≤ 2 ^ (27 + (40 + N) * J) * (max D (max d e)) ^ (J + 1) := by
  obtain ⟨r, a, b, ha, hb, ht', hV', hsize⟩ := factor_blocks_54 hd he ht hV
  let M := max D (max d e)
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M from hD.trans_le (le_max_left ..))
  have hDM : (D : ℝ) ≤ M := by exact_mod_cast (le_max_left D (max d e))
  have hsize' : (t : ℝ) ≤ 387420489 ^ r * (2 ^ 27 * (M : ℝ)) := by
    exact_mod_cast hsize.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (le_max_right D (max d e))))
  have shift : (t : ℝ) + D = 134217728 ^ r * b := by exact_mod_cast hV'
  have cap : u ^ r ≤ (2 : ℝ) ^ (40 + N) * M := by
    by_cases hr : r = 0
    · rw [hr, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hm
    obtain ⟨P, Q, E, hn, hE, hQ, he'⟩ :=
      pade54_row_separation_of_Q_divisor hdiv r a b (by omega) ha hb
    have hz' : (387420489 : ℤ) ^ r * a + D = 134217728 ^ r * b := by exact_mod_cast (ht' ▸ hV')
    have hid : (387420489 : ℤ) ^ r * ((b : ℤ) * P - a * Q) = E * b + D * Q := by
      linear_combination (b : ℤ) * hE - Q * hz'
    have hlow : (1 : ℤ) ≤ |(b : ℤ) * P - a * Q| := by
      have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)); omega
    have hgapZ : (G r : ℤ) * 387420489 ^ r ≤
        4096 * ((D : ℤ) * 76000000 ^ r + b * 22800000 ^ r) := by
      have h1' : (387420489 : ℤ) ^ r ≤ |E| * b + D * |Q| := by
        have h := congrArg abs hid
        rw [abs_mul, abs_of_nonneg (by positivity)] at h
        calc (387420489 : ℤ) ^ r = (387420489 : ℤ) ^ r * 1 := (mul_one _).symm
          _ ≤ (387420489 : ℤ) ^ r * |(b : ℤ) * P - a * Q| :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
          _ = _ := h
          _ ≤ |E * b| + |(D : ℤ) * Q| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg b),
                          abs_of_nonneg (Int.natCast_nonneg D)]
      calc (G r : ℤ) * 387420489 ^ r
          ≤ (G r : ℤ) * (|E| * b + D * |Q|) := by gcongr
        _ = (G r * |E|) * b + D * (G r * |Q|) := by ring
        _ ≤ (4096 * 22800000 ^ r) * b + D * (4096 * 76000000 ^ r) := by gcongr
        _ = _ := by ring
    have hgap : (G r : ℝ) * 387420489 ^ r ≤
        4096 * ((D : ℝ) * 76000000 ^ r + b * 22800000 ^ r) := by
      exact_mod_cast hgapZ
    have q1 := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h1 r
    have e1 := pow_le_pow_left₀ (mul_nonneg hu (by norm_num)) h2 r
    rw [mul_pow, mul_pow] at q1 e1
    have main : L ^ r * (387420489 ^ r * u ^ r) ≤
        L ^ r * ((2 : ℝ) ^ N * 4096 * (D * 387420489 ^ r + (t + D))) := calc
      _ ≤ ((2 : ℝ) ^ N * G r) * (387420489 ^ r * u ^ r) :=
        mul_le_mul_of_nonneg_right (growth r (by omega)) (by positivity)
      _ = (2 : ℝ) ^ N * u ^ r * ((G r : ℝ) * 387420489 ^ r) := by ring
      _ ≤ (2 : ℝ) ^ N * u ^ r * (4096 * (D * 76000000 ^ r + b * 22800000 ^ r)) := by gcongr
      _ = (2 : ℝ) ^ N * 4096 * (D * (u ^ r * 76000000 ^ r) + b * (u ^ r * 22800000 ^ r)) := by
        ring
      _ ≤ (2 : ℝ) ^ N * 4096 * (D * (L ^ r * 387420489 ^ r) + b * (L ^ r * 134217728 ^ r)) := by
        gcongr
      _ = _ := by rw [shift]; ring
    have small := le_of_mul_le_mul_left main (pow_pos hL r)
    have dcap : (D : ℝ) ≤ M * 387420489 ^ r := hDM.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
    apply le_of_mul_le_mul_left (a := (387420489 : ℝ) ^ r) _ (by positivity)
    calc _ ≤ _ := small
      _ ≤ (2 : ℝ) ^ N * 4096 *
          (M * 387420489 ^ r + (387420489 ^ r * (2 ^ 27 * M) + M * 387420489 ^ r)) := by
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

/-- **Effective moving-shift separation with exponent seven** (T11: `2^335 · M^8`):
if `t = 3^k d` and `t + D = 2^m e`, then `t ≤ 2^399 · max(D, d, e)^7`.  Fully explicit, no PNT;
the Sylvester LCM barrier of T12 is bypassed by the tailored Chebyshev quotient
`(7r-1)! (2r-1)! / ((5r)! (4r)!)` and two prime-power windows. -/
theorem moving_shift_effective_pow_seven {t D k m d e : ℕ}
    (hD : 0 < D) (hd : 0 < d) (he : 0 < e) (ht : t = 3 ^ k * d) (hV : t + D = 2 ^ m * e) :
    t ≤ 2 ^ 399 * (max D (max d e)) ^ 7 := by
  have h := moving_shift_of_Q_divisor (G := kummerDivisor) (L := 16 / 3) (u := 27) (J := 6)
    (N := 22) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hr => kummerDivisor_growth hr)
    (fun r n b j hr hn hb hsum hj => kummerDivisor_dvd_Q_term hr hn hb hsum hj) hD hd he ht hV
  simpa only [show 27 + (40 + 22) * 6 = 399 by decide, show 6 + 1 = 7 by decide] using h

/-- Effective two-circuit affine slope `2.4286`, i.e. per-circuit base `√2.4286 ≈ 1.55840`
(T11 effective: `1.56173`). -/
theorem twoCircuit_effective_sub_delta_seven {x y z : ℕ} {a b : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight z ≤ (24286 / 10000 : ℝ) * bitHeight x + 35 := by
  have cap := twoCircuit_of_max_pow (by norm_num : 0 < 7) (A := 399)
    (@moving_shift_effective_pow_seven) f g
  have ⟨lo, hi⟩ := delta_bounds'
  have hs : delta ^ 2 - (delta - 1) / 7 ≤ 24286 / 10000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  push_cast at cap
  linarith only [cap, mul_le_mul_of_nonneg_right hs (bitHeight_nonneg'' x), hi]

/-- **Effective multi-circuit odd-step ceiling with per-circuit base `√2.4286 ≈ 1.55840`.** -/
theorem multiCircuit_effective_sub_delta_seven {x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (hx : 0 < x) :
    (circuitOdds cs : ℝ) ≤ 41 * cs.length * bitHeight x *
      (Real.sqrt (24286 / 10000)) ^ cs.length := by
  have cap := affine_pair_odd_ceiling (by norm_num) (by norm_num)
    (@twoCircuit_effective_sub_delta_seven) p hx
  have h : delta * (1 + 35 / (24286 / 10000 - 1)) ≤ 41 := by
    have := delta_bounds'.2
    nlinarith only [this]
  exact cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
      (bitHeight_nonneg'' x)) (pow_nonneg (Real.sqrt_nonneg _) _))

/-- **Effective `S`-unit gap with exponent seven:** if `3^k d < 2^m e` then
`3^k d ≤ 2^399 · max(2^m e - 3^k d, d, e)^7`. -/
theorem sunit_gap_pow_seven {k m d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hlt : 3 ^ k * d < 2 ^ m * e) :
    3 ^ k * d ≤ 2 ^ 399 * (max (2 ^ m * e - 3 ^ k * d) (max d e)) ^ 7 :=
  moving_shift_effective_pow_seven (t := 3 ^ k * d) (D := 2 ^ m * e - 3 ^ k * d) (k := k) (m := m)
    (d := d) (e := e) (Nat.sub_pos_of_lt hlt) hd he rfl (Nat.add_sub_of_le hlt.le)

/-- **Effective inhomogeneous (three-logarithm) lower bound of Ridout–Padé type.**
For positive integers `d, e` whose seventh powers are small against `3^k d`, the linear form
`Λ = m log 2 + log e - k log 3 - log d > 0` satisfies
`Λ^7 ≥ 3^k d / (2^399 (2^m e)^7)`, i.e. `Λ ≫ (3^k d)^(-6/7)`: the trivial exponent `1` drops to
`6/7`.  (This is a Padé-type saving in the height `3^k`, not a Baker-type `exp(-C log k log H)`
bound.) -/
theorem inhomogeneous_three_log_bound {k m d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hlt : 3 ^ k * d < 2 ^ m * e) (hsmall : 2 ^ 399 * (max d e) ^ 7 < 3 ^ k * d) :
    (3 : ℝ) ^ k * d / (2 ^ 399 * ((2 : ℝ) ^ m * e) ^ 7) ≤
      ((m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d) ^ 7 := by
  have hgap := sunit_gap_pow_seven hd he hlt
  set D : ℕ := 2 ^ m * e - 3 ^ k * d with hD
  have hDmax : max D (max d e) = D := by
    apply max_eq_left
    by_contra hcon
    rw [max_eq_right (not_le.mp hcon).le] at hgap
    omega
  rw [hDmax] at hgap
  have htpos : (0 : ℝ) < (3 : ℝ) ^ k * d := by positivity
  have hVpos : (0 : ℝ) < (2 : ℝ) ^ m * e := by positivity
  have hVeq : (2 : ℝ) ^ m * e = (3 : ℝ) ^ k * d + D := by
    have : 3 ^ k * d + D = 2 ^ m * e := by omega
    exact_mod_cast this.symm
  have hΛ : (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d =
      Real.log ((2 : ℝ) ^ m * e / ((3 : ℝ) ^ k * d)) := by
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have he' : (e : ℝ) ≠ 0 := by positivity
    rw [Real.log_div hVpos.ne' htpos.ne', Real.log_mul (by positivity) he',
      Real.log_mul (by positivity) hd', Real.log_pow, Real.log_pow]
    ring
  have hlow : (D : ℝ) / ((2 : ℝ) ^ m * e) ≤
      Real.log ((2 : ℝ) ^ m * e / ((3 : ℝ) ^ k * d)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hVpos htpos)
    rw [inv_div] at h
    have e1 : 1 - (3 : ℝ) ^ k * d / ((2 : ℝ) ^ m * e) = (D : ℝ) / ((2 : ℝ) ^ m * e) := by
      rw [hVeq]; field_simp; ring
    rwa [e1] at h
  have hgapR : (3 : ℝ) ^ k * d ≤ 2 ^ 399 * (D : ℝ) ^ 7 := by exact_mod_cast hgap
  rw [hΛ]
  calc (3 : ℝ) ^ k * d / (2 ^ 399 * ((2 : ℝ) ^ m * e) ^ 7)
      ≤ (2 ^ 399 * (D : ℝ) ^ 7) / (2 ^ 399 * ((2 : ℝ) ^ m * e) ^ 7) :=
        div_le_div_of_nonneg_right hgapR (by positivity)
    _ = ((D : ℝ) / ((2 : ℝ) ^ m * e)) ^ 7 := by rw [div_pow]; field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 7

end KummerChebyshev

end Collatz.Theory.EffectiveLinearFormsAndPade

/-! ## Axiom audit -/

#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.serLoop_spec
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.logSeries_enclosure
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.log_two_three_enclosure
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.best_approx_of_adjacent
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.cfLoop_sound
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_window_of_cfCheck
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.lcmRun_eq
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.lcmTinyCheck_sound
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.lcmCheckpointCheck_sound
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.lcmUpto_le_unit
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.lcmUpto_ge_unit
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.lcmUpto_ge_unit_all
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.psi_le_unit
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.psi_ge_unit
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_window_sharp
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_window_large
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_window_sharp_nat
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_window_large_nat
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_eightynine_tenths
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_sub_nine_of_two_le
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_sub_nine
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine_of_two_le
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.sharp_linearFormBound_nine
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.twoLogFloor_pos
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.two_log_floor_bound
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.twoLogFloor_linearFormBound
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.log_two_three_irrationality_measure_sub_ten
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.window_closes_at_two_pow_71
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.window_fails_at_eighty_three
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.kummerNum_pos
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.kummerDen_pos
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.kummerDivisor_pos
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.kummerNum_factorization_le
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.kummerDivisor_dvd_Q_term
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.kummerDivisor_growth
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.pade54_row_separation_of_Q_divisor
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.moving_shift_of_Q_divisor
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.moving_shift_effective_pow_seven
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.twoCircuit_effective_sub_delta_seven
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.multiCircuit_effective_sub_delta_seven
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.sunit_gap_pow_seven
#print axioms Collatz.Theory.EffectiveLinearFormsAndPade.inhomogeneous_three_log_bound
