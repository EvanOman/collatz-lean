import Collatz.Statement
import Collatz.Wave1.AdversarialBarriers
import Collatz.Theory.ChebyshevAndSharpPade
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wave 11D (Post-Pivot Red-Team): Three Surgical Barrier Theorems

1. `ChamberlandBarrier` (Strike 1 vs. Wave 11B):
   - Chamberland's entire analytic extension
     `f(x) = x / 2 + (1 + 2 * x) / 4 * (1 - cos (π * x))`
     has TWO critical points in every odd-starting unit interval `(2m+1, 2m+2)` (`m : ℕ`) and
     ZERO critical points on `[2m, 2m+1]` (`f'(x) ≥ 1/2`), hence infinitely many positive
     critical points (`infinitely_many_critical_points`), plus infinitely many negative ones.
   - The entire perturbation `g_λ(x) = f(x) + λ * sin (π * x)` interpolates the exact same
     signed shortcut Collatz map on ALL integers `ℤ`, yet:
     * any fixed orbit's multiplier magnitude can be tuned to ANY `M ≥ 0`
       (`interpolation_multiplier_arbitrary`);
     * at `λ = 3 / π`, EVERY integer cycle (positive or negative) is simultaneously repelling;
     * at `λ = 3 / (2π)`, EVERY integer cycle with `K ≥ 1` is super-attracting (`0`);
     * there exists `λ_* ∈ (2/π, 5/(2π))` (`perturbed_fatou_julia_sign_reversal`) that
       COMPLETELY REVERSES the Fatou–Julia sign dichotomy, making EVERY positive cycle
       (`3^K < 2^S`) repelling and EVERY negative cycle (`2^S < 3^K`) attracting!

2. `ABCVsT8Barrier` (Strike 2 vs. Wave 11A):
   - Dividing out `gcd = x₀` from the global cycle equation `x₀ * 3^K + C = x₀ * 2^S`
     collapses the coprime ABC triple identically back to `(3^K, 2^S - 3^K, 2^S)`
     (`cycle_equation_coprime_triple_collapse`).
   - From our unconditional T8 bound (`two_log_power_bound_eighteen`), for ALL `K ≥ 1` and
     `3^K < 2^S`, `2^S - 3^K ≥ log(4/3) / (2 * K^18) * 2^S`.
   - For EVERY `ε > 0, C > 0`, there exists `K₀` such that for all `K ≥ K₀`, the ABC lower
     bound `(1/6) * (2^S / C)^(1/(1+ε))` is STRICTLY WEAKER than T8
     (`abc_triple_weaker_than_t8`), and T8 ALREADY PROVES the ABC inequality unconditionally
     whenever `2^S - 3^K` is squarefree (`t8_implies_abc_for_squarefree_collatz_triple`).

3. `BlockCRTRangeWall` (Strike 3 vs. Wave 11E):
   - Exact tight bounds `[3^k - 2^k, 2^(s-k) * (3^k - 2^k)]` for valid `(k, s)`-blocks, with
     exact width `ΔC(k, s) = (2^(s-k) - 1) * (3^k - 2^k) < 2^s * 3^k / 2^k`.
   - Exact homogenized cyclotomic lower bound `(A * B)^φ(d) < Φ_d(A, B)^2` for all `d ≥ 2` and
     `0 < B < A` (`homogCyclotomic_lower_bound_sq`).
   - For EVERY `d ≥ 3`, `2^k * ΔC(k, s) < Φ_d(2^s, 3^k)` (exponentially smaller in both `k`
     and `φ(d)`), forcing single-block perturbations of any `g`-block word (`g ≥ 3`) to
     collapse (`single_block_perturbation_collapses`), and forcing 2-block collapse whenever
     `ΔC(k, s) < 2^s + 3^k` (`two_block_forced_collapse`).
-/

namespace Collatz.Wave11.RedTeam

/-! ## Strike 1: Chamberland Critical Points & Entire-Perturbation Artifact -/

section ChamberlandBarrier

open Collatz.Wave1.AdversarialBarriers

/-- Signed shortcut Collatz map on `ℤ`, agreeing with `shortStep` on `ℕ`. -/
def signedShortStep (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem signedShortStep_natCast (n : ℕ) :
    signedShortStep (n : ℤ) = (shortStep n : ℤ) := by
  unfold signedShortStep shortStep
  by_cases h : n % 2 = 0
  · have h' : (n : ℤ) % 2 = 0 := by omega
    simp only [h, h', ↓reduceIte]
    omega
  · have h' : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [h, h', ↓reduceIte]
    omega

theorem signedShortStep_iter_natCast (k n : ℕ) :
    signedShortStep^[k] (n : ℤ) = (shortIter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, signedShortStep_natCast, ih]
    rfl

/-- Chamberland's entire analytic extension of the shortcut Collatz map. -/
noncomputable def chamberland (x : ℝ) : ℝ :=
  x / 2 + (1 + 2 * x) / 4 * (1 - Real.cos (Real.pi * x))

/-- Exact analytic derivative of `chamberland`. -/
noncomputable def chamberlandDeriv (x : ℝ) : ℝ :=
  1 / 2 + (1 - Real.cos (Real.pi * x)) / 2 +
    Real.pi * (1 + 2 * x) / 4 * Real.sin (Real.pi * x)

/-- Entire perturbation family `g_λ(x) = f(x) + λ * sin (π * x)`. -/
noncomputable def perturbedChamberland (lam x : ℝ) : ℝ :=
  chamberland x + lam * Real.sin (Real.pi * x)

/-- Exact analytic derivative of `perturbedChamberland lam`. -/
noncomputable def perturbedChamberlandDeriv (lam x : ℝ) : ℝ :=
  chamberlandDeriv x + lam * Real.pi * Real.cos (Real.pi * x)

theorem perturbedChamberland_zero (x : ℝ) :
    perturbedChamberland 0 x = chamberland x := by
  simp [perturbedChamberland]

theorem chamberland_hasDerivAt (x : ℝ) :
    HasDerivAt chamberland (chamberlandDeriv x) x := by
  unfold chamberland chamberlandDeriv
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hlin : HasDerivAt (fun y : ℝ => (1 + 2 * y) / 4) (1 / 2) x := by
    have h2 : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 x := by
      have hmul : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact hmul.const_add (1 : ℝ)
    convert h2.div_const 4 using 1
    norm_num
  have hpi : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun y : ℝ => 1 - Real.cos (Real.pi * y))
      (Real.sin (Real.pi * x) * Real.pi) x := by
    have hc : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y))
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x hpi
    convert (hasDerivAt_const x (1 : ℝ)).sub hc using 1
    ring
  have hprod := hlin.mul hcos
  convert h1.add hprod using 1
  ring

theorem perturbedChamberland_hasDerivAt (lam x : ℝ) :
    HasDerivAt (perturbedChamberland lam) (perturbedChamberlandDeriv lam x) x := by
  unfold perturbedChamberland perturbedChamberlandDeriv
  have hpi : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hsin : HasDerivAt (fun y : ℝ => lam * Real.sin (Real.pi * y))
      (lam * (Real.cos (Real.pi * x) * Real.pi)) x :=
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x hpi).const_mul lam
  convert (chamberland_hasDerivAt x).add hsin using 1
  ring

theorem chamberland_deriv_eq (x : ℝ) :
    deriv chamberland x = chamberlandDeriv x :=
  (chamberland_hasDerivAt x).deriv

theorem perturbedChamberland_deriv_eq (lam x : ℝ) :
    deriv (perturbedChamberland lam) x = perturbedChamberlandDeriv lam x :=
  (perturbedChamberland_hasDerivAt lam x).deriv

private theorem sin_pi_mul_int (n : ℤ) : Real.sin (Real.pi * (n : ℝ)) = 0 := by
  rw [mul_comm]
  exact Real.sin_int_mul_pi n

private theorem cos_pi_mul_even_int (m : ℤ) :
    Real.cos (Real.pi * ((2 * m : ℤ) : ℝ)) = 1 := by
  have h : Real.pi * ((2 * m : ℤ) : ℝ) = 0 + (m : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_zero]

private theorem cos_pi_mul_odd_int (m : ℤ) :
    Real.cos (Real.pi * ((2 * m + 1 : ℤ) : ℝ)) = -1 := by
  have h : Real.pi * ((2 * m + 1 : ℤ) : ℝ) = Real.pi + (m : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_pi]

/-- Every member of `perturbedChamberland lam` interpolates `signedShortStep` identically on `ℤ`. -/
theorem perturbedChamberland_eq_signedShortStep (lam : ℝ) (n : ℤ) :
    perturbedChamberland lam (n : ℝ) = (signedShortStep n : ℝ) := by
  unfold perturbedChamberland chamberland signedShortStep
  rw [sin_pi_mul_int n, mul_zero, add_zero]
  by_cases h : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = 2 * m := ⟨n / 2, by omega⟩
    simp only [h, ↓reduceIte]
    rw [cos_pi_mul_even_int m]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    simp only [h, ↓reduceIte]
    rw [cos_pi_mul_odd_int m]
    have hdiv : (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 := by omega
    rw [hdiv]
    push_cast
    ring

theorem chamberland_eq_signedShortStep (n : ℤ) :
    chamberland (n : ℝ) = (signedShortStep n : ℝ) := by
  simpa [perturbedChamberland_zero] using perturbedChamberland_eq_signedShortStep 0 n

/-- All iterates of `perturbedChamberland lam` agree identically with `signedShortStep^[k]` on `ℤ`. -/
theorem perturbedChamberland_iter_int (lam : ℝ) (k : ℕ) (n : ℤ) :
    (perturbedChamberland lam)^[k] (n : ℝ) = (signedShortStep^[k] n : ℝ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      perturbedChamberland_eq_signedShortStep, ih]

theorem chamberland_deriv_even_int (m : ℤ) :
    deriv chamberland ((2 * m : ℤ) : ℝ) = 1 / 2 := by
  rw [chamberland_deriv_eq]
  unfold chamberlandDeriv
  rw [cos_pi_mul_even_int m, sin_pi_mul_int (2 * m)]
  ring

theorem chamberland_deriv_odd_int (m : ℤ) :
    deriv chamberland ((2 * m + 1 : ℤ) : ℝ) = 3 / 2 := by
  rw [chamberland_deriv_eq]
  unfold chamberlandDeriv
  rw [cos_pi_mul_odd_int m, sin_pi_mul_int (2 * m + 1)]
  ring

theorem perturbedChamberland_deriv_even_int (lam : ℝ) (m : ℤ) :
    deriv (perturbedChamberland lam) ((2 * m : ℤ) : ℝ) = 1 / 2 + lam * Real.pi := by
  rw [perturbedChamberland_deriv_eq]
  unfold perturbedChamberlandDeriv
  rw [← chamberland_deriv_eq, chamberland_deriv_even_int m, cos_pi_mul_even_int m]
  ring

theorem perturbedChamberland_deriv_odd_int (lam : ℝ) (m : ℤ) :
    deriv (perturbedChamberland lam) ((2 * m + 1 : ℤ) : ℝ) = 3 / 2 - lam * Real.pi := by
  rw [perturbedChamberland_deriv_eq]
  unfold perturbedChamberlandDeriv
  rw [← chamberland_deriv_eq, chamberland_deriv_odd_int m, cos_pi_mul_odd_int m]
  ring

/-- On every nonnegative even-starting unit interval `[2m, 2m+1]`, `f'(x) ≥ 1/2 > 0`
(so there are ZERO critical points in `[2m, 2m+1]`). -/
theorem chamberland_deriv_pos_on_even_unit_interval (m : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 1)) :
    (1 : ℝ) / 2 ≤ deriv chamberland x := by
  rw [chamberland_deriv_eq]
  unfold chamberlandDeriv
  have hcos : 0 ≤ (1 - Real.cos (Real.pi * x)) / 2 := by
    linarith [Real.cos_le_one (Real.pi * x)]
  have hsin : 0 ≤ Real.sin (Real.pi * x) := by
    have hshift : Real.pi * x = Real.pi * (x - 2 * (m : ℝ)) + (m : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hshift, Real.sin_add_int_mul_two_pi]
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (by linarith [hx.1])
    · nlinarith [Real.pi_pos, hx.2]
  have h12x : 0 ≤ 1 + 2 * x := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hx.1]
  have hterm : 0 ≤ Real.pi * (1 + 2 * x) / 4 * Real.sin (Real.pi * x) :=
    mul_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le h12x) (by norm_num)) hsin
  linarith

/-- At every positive odd half-integer `2m + 3/2` (`m : ℕ`), `f'(2m + 3/2) = 1 - π(m + 1) < 0`. -/
theorem chamberland_deriv_neg_at_odd_half (m : ℕ) :
    deriv chamberland (2 * (m : ℝ) + 3 / 2) = 1 - Real.pi * ((m : ℝ) + 1) ∧
    deriv chamberland (2 * (m : ℝ) + 3 / 2) < 0 := by
  rw [chamberland_deriv_eq]
  unfold chamberlandDeriv
  have harg : Real.pi * (2 * (m : ℝ) + 3 / 2) =
      (Real.pi / 2 + Real.pi) + (m : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  have hcos : Real.cos (Real.pi * (2 * (m : ℝ) + 3 / 2)) = 0 := by
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (Real.pi * (2 * (m : ℝ) + 3 / 2)) = -1 := by
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hcos, hsin]
  have heq : 1 / 2 + (1 - 0) / 2 + Real.pi * (1 + 2 * (2 * (m : ℝ) + 3 / 2)) / 4 * -1 =
      1 - Real.pi * ((m : ℝ) + 1) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  nlinarith [Real.pi_gt_three]

private theorem chamberlandDeriv_continuous : Continuous chamberlandDeriv := by
  unfold chamberlandDeriv
  fun_prop

/-- **Strike 1A (Local Pair Theorem):** Every odd-starting unit interval `(2m+1, 2m+2)` (`m : ℕ`)
contains at least TWO distinct critical points of Chamberland's `f`: one in `(2m+1, 2m+3/2)`
and one in `(2m+3/2, 2m+2)`. -/
theorem exists_two_critical_points_in_odd_interval (m : ℕ) :
    (∃ c₁ ∈ Set.Ioo (2 * (m : ℝ) + 1) (2 * (m : ℝ) + 3 / 2), deriv chamberland c₁ = 0) ∧
    (∃ c₂ ∈ Set.Ioo (2 * (m : ℝ) + 3 / 2) (2 * (m : ℝ) + 2), deriv chamberland c₂ = 0) := by
  have hcont : Continuous (deriv chamberland) := by
    simpa only [show deriv chamberland = chamberlandDeriv from funext chamberland_deriv_eq] using
      chamberlandDeriv_continuous
  have hleft : deriv chamberland (2 * (m : ℝ) + 1) = 3 / 2 := by
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      chamberland_deriv_odd_int (m : ℤ)
  have hmid : deriv chamberland (2 * (m : ℝ) + 3 / 2) < 0 :=
    (chamberland_deriv_neg_at_odd_half m).2
  have hright : deriv chamberland (2 * (m : ℝ) + 2) = 1 / 2 := by
    have h := chamberland_deriv_even_int ((m : ℤ) + 1)
    convert h using 2
    push_cast
    ring
  constructor
  · have hmem : (0 : ℝ) ∈ Set.Icc (deriv chamberland (2 * (m : ℝ) + 3 / 2))
        (deriv chamberland (2 * (m : ℝ) + 1)) := ⟨hmid.le, by linarith⟩
    obtain ⟨c₁, hc₁_mem, hc₁_zero⟩ :=
      intermediate_value_Icc' (by linarith : 2 * (m : ℝ) + 1 ≤ 2 * (m : ℝ) + 3 / 2)
        hcont.continuousOn hmem
    refine ⟨c₁, ⟨?_, ?_⟩, hc₁_zero⟩
    · refine lt_of_le_of_ne hc₁_mem.1 ?_
      intro heq
      rw [← heq, hleft] at hc₁_zero
      norm_num at hc₁_zero
    · refine lt_of_le_of_ne hc₁_mem.2 ?_
      intro heq
      rw [heq] at hc₁_zero
      linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (deriv chamberland (2 * (m : ℝ) + 3 / 2))
        (deriv chamberland (2 * (m : ℝ) + 2)) := ⟨hmid.le, by linarith⟩
    obtain ⟨c₂, hc₂_mem, hc₂_zero⟩ :=
      intermediate_value_Icc (by linarith : 2 * (m : ℝ) + 3 / 2 ≤ 2 * (m : ℝ) + 2)
        hcont.continuousOn hmem
    refine ⟨c₂, ⟨?_, ?_⟩, hc₂_zero⟩
    · refine lt_of_le_of_ne hc₂_mem.1 ?_
      intro heq
      rw [← heq] at hc₂_zero
      linarith
    · refine lt_of_le_of_ne hc₂_mem.2 ?_
      intro heq
      rw [heq, hright] at hc₂_zero
      norm_num at hc₂_zero

/-- **Strike 1A (Barrier Theorem):** Chamberland's entire function `f` has infinitely many
positive critical points; hence Fatou's Theorem ("every attracting cycle attracts a critical
point") does NOT even bound the number of positive Collatz cycles without globally classifying
infinitely many critical orbits. -/
theorem infinitely_many_critical_points :
    Set.Infinite {c : ℝ | 0 < c ∧ deriv chamberland c = 0} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt B
  obtain ⟨⟨c₁, hc₁_mem, hc₁_zero⟩, _⟩ := exists_two_critical_points_in_odd_interval m
  refine ⟨c₁, ⟨?_, hc₁_zero⟩, ?_⟩
  · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hc₁_mem.1]
  · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hc₁_mem.1, hm]

/-- On the negative half-line, every interval `(-2m, -2m+1)` (`m ≥ 1`) also contains two
critical points of Chamberland's `f`. -/
theorem exists_two_critical_points_neg_interval (m : ℕ) (hm : 1 ≤ m) :
    (∃ c₁ ∈ Set.Ioo (-2 * (m : ℝ)) (-2 * (m : ℝ) + 1 / 2), deriv chamberland c₁ = 0) ∧
    (∃ c₂ ∈ Set.Ioo (-2 * (m : ℝ) + 1 / 2) (-2 * (m : ℝ) + 1), deriv chamberland c₂ = 0) := by
  have hcont : Continuous (deriv chamberland) := by
    simpa only [show deriv chamberland = chamberlandDeriv from funext chamberland_deriv_eq] using
      chamberlandDeriv_continuous
  have hleft : deriv chamberland (-2 * (m : ℝ)) = 1 / 2 := by
    have h := chamberland_deriv_even_int (-(m : ℤ))
    convert h using 2
    push_cast
    ring
  have hright : deriv chamberland (-2 * (m : ℝ) + 1) = 3 / 2 := by
    have h := chamberland_deriv_odd_int (-(m : ℤ))
    convert h using 2
    push_cast
    ring
  have hmid : deriv chamberland (-2 * (m : ℝ) + 1 / 2) < 0 := by
    rw [chamberland_deriv_eq]
    unfold chamberlandDeriv
    have harg : Real.pi * (-2 * (m : ℝ) + 1 / 2) =
        Real.pi / 2 + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [Int.cast_neg, Int.cast_natCast]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_gt_three]
  constructor
  · have hmem : (0 : ℝ) ∈ Set.Icc (deriv chamberland (-2 * (m : ℝ) + 1 / 2))
        (deriv chamberland (-2 * (m : ℝ))) := ⟨hmid.le, by linarith⟩
    obtain ⟨c₁, hc₁_mem, hc₁_zero⟩ :=
      intermediate_value_Icc' (by linarith : -2 * (m : ℝ) ≤ -2 * (m : ℝ) + 1 / 2)
        hcont.continuousOn hmem
    refine ⟨c₁, ⟨?_, ?_⟩, hc₁_zero⟩
    · refine lt_of_le_of_ne hc₁_mem.1 ?_
      intro heq
      rw [← heq, hleft] at hc₁_zero
      norm_num at hc₁_zero
    · refine lt_of_le_of_ne hc₁_mem.2 ?_
      intro heq
      rw [heq] at hc₁_zero
      linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (deriv chamberland (-2 * (m : ℝ) + 1 / 2))
        (deriv chamberland (-2 * (m : ℝ) + 1)) := ⟨hmid.le, by linarith⟩
    obtain ⟨c₂, hc₂_mem, hc₂_zero⟩ :=
      intermediate_value_Icc (by linarith : -2 * (m : ℝ) + 1 / 2 ≤ -2 * (m : ℝ) + 1)
        hcont.continuousOn hmem
    refine ⟨c₂, ⟨?_, ?_⟩, hc₂_zero⟩
    · refine lt_of_le_of_ne hc₂_mem.1 ?_
      intro heq
      rw [← heq] at hc₂_zero
      linarith
    · refine lt_of_le_of_ne hc₂_mem.2 ?_
      intro heq
      rw [heq, hright] at hc₂_zero
      norm_num at hc₂_zero

/-- Chain rule for `S`-fold iteration of an everywhere-differentiable real map. -/
theorem iterate_hasDerivAt_along_orbit (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (S : ℕ) (x : ℝ) :
    HasDerivAt (g^[S]) (∏ j ∈ Finset.range S, g' (g^[j] x)) x := by
  induction S with
  | zero =>
    simpa using hasDerivAt_id x
  | succ S ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    exact (hg (g^[S] x)).comp x ih

/-- Number of odd integers visited during the first `S` steps of `signedShortStep` from `x₀`. -/
def oddStepCount (x₀ : ℤ) (S : ℕ) : ℕ :=
  ((Finset.range S).filter (fun j => signedShortStep^[j] x₀ % 2 ≠ 0)).card

theorem oddStepCount_le (x₀ : ℤ) (S : ℕ) : oddStepCount x₀ S ≤ S := by
  unfold oddStepCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Exact orbit multiplier formula for the entire perturbation family `g_λ(x) = f(x) + λ sin(π x)`
along ANY integer orbit of length `S`. -/
theorem perturbed_orbit_deriv_formula (lam : ℝ) (x₀ : ℤ) (S : ℕ) :
    deriv ((perturbedChamberland lam)^[S]) (x₀ : ℝ) =
      (3 / 2 - lam * Real.pi) ^ (oddStepCount x₀ S) *
        (1 / 2 + lam * Real.pi) ^ (S - oddStepCount x₀ S) := by
  have hd := iterate_hasDerivAt_along_orbit (perturbedChamberland lam)
    (perturbedChamberlandDeriv lam) (perturbedChamberland_hasDerivAt lam) S (x₀ : ℝ)
  rw [hd.deriv]
  let P : ℕ → Prop := fun j => signedShortStep^[j] x₀ % 2 ≠ 0
  have hsplit : ∏ j ∈ Finset.range S,
      perturbedChamberlandDeriv lam ((perturbedChamberland lam)^[j] (x₀ : ℝ)) =
      (∏ j ∈ (Finset.range S).filter P,
        perturbedChamberlandDeriv lam ((perturbedChamberland lam)^[j] (x₀ : ℝ))) *
      (∏ j ∈ (Finset.range S).filter (fun j => ¬ P j),
        perturbedChamberlandDeriv lam ((perturbedChamberland lam)^[j] (x₀ : ℝ))) := by
    exact (Finset.prod_filter_mul_prod_filter_not (Finset.range S) P _).symm
  rw [hsplit]
  have hodd : ∏ j ∈ (Finset.range S).filter P,
      perturbedChamberlandDeriv lam ((perturbedChamberland lam)^[j] (x₀ : ℝ)) =
      (3 / 2 - lam * Real.pi) ^ (oddStepCount x₀ S) := by
    have hcongr : ∀ j ∈ (Finset.range S).filter P,
        perturbedChamberlandDeriv lam ((perturbedChamberland lam)^[j] (x₀ : ℝ)) =
          3 / 2 - lam * Real.pi := by
      intro j hj
      have hPj : signedShortStep^[j] x₀ % 2 ≠ 0 := (Finset.mem_filter.mp hj).2
      rw [perturbedChamberland_iter_int, ← perturbedChamberland_deriv_eq]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, signedShortStep^[j] x₀ = 2 * m + 1 :=
        ⟨(signedShortStep^[j] x₀) / 2, by omega⟩
      rw [hm]
      exact perturbedChamberland_deriv_odd_int lam m
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rfl
  have heven : ∏ j ∈ (Finset.range S).filter (fun j => ¬ P j),
      perturbedChamberlandDeriv lam ((perturbedChamberland lam)^[j] (x₀ : ℝ)) =
      (1 / 2 + lam * Real.pi) ^ (S - oddStepCount x₀ S) := by
    have hcongr : ∀ j ∈ (Finset.range S).filter (fun j => ¬ P j),
        perturbedChamberlandDeriv lam ((perturbedChamberland lam)^[j] (x₀ : ℝ)) =
          1 / 2 + lam * Real.pi := by
      intro j hj
      have hPj : signedShortStep^[j] x₀ % 2 = 0 := by
        have := (Finset.mem_filter.mp hj).2
        dsimp [P] at this
        omega
      rw [perturbedChamberland_iter_int, ← perturbedChamberland_deriv_eq]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, signedShortStep^[j] x₀ = 2 * m :=
        ⟨(signedShortStep^[j] x₀) / 2, by omega⟩
      rw [hm]
      exact perturbedChamberland_deriv_even_int lam m
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    congr 1
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range S) (p := P)
    rw [Finset.card_range] at hadd
    change ((Finset.range S).filter (fun j => ¬ P j)).card = S - ((Finset.range S).filter P).card
    omega
  rw [hodd, heven]

/-- At `λ = 0`, Chamberland's orbit multiplier is `3^K / 2^S`. -/
theorem chamberland_orbit_deriv_formula (x₀ : ℤ) (S : ℕ) :
    deriv (chamberland^[S]) (x₀ : ℝ) = (3 : ℝ) ^ (oddStepCount x₀ S) / (2 : ℝ) ^ S := by
  have hfun : perturbedChamberland 0 = chamberland := funext perturbedChamberland_zero
  have h := perturbed_orbit_deriv_formula 0 x₀ S
  rw [hfun] at h
  rw [h]
  simp only [zero_mul, sub_zero, add_zero]
  have hle : oddStepCount x₀ S ≤ S := oddStepCount_le x₀ S
  have hpow : (2 : ℝ) ^ S = (2 : ℝ) ^ (oddStepCount x₀ S) * (2 : ℝ) ^ (S - oddStepCount x₀ S) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow, div_pow, div_pow, one_pow]
  ring

/-- Concrete multiplier of the `{1, 2}` positive cycle under `g_λ`. -/
theorem trivial_cycle_multiplier (lam : ℝ) :
    (perturbedChamberland lam)^[2] (1 : ℝ) = 1 ∧
    deriv ((perturbedChamberland lam)^[2]) (1 : ℝ) =
      (3 / 2 - lam * Real.pi) * (1 / 2 + lam * Real.pi) := by
  constructor
  · have h := perturbedChamberland_iter_int lam 2 1
    have hc : signedShortStep^[2] 1 = 1 := by decide
    simpa [hc] using h
  · have h := perturbed_orbit_deriv_formula lam 1 2
    have hk : oddStepCount 1 2 = 1 := by decide
    rw [hk] at h
    simpa using h

/-- Concrete multiplier of the `{-1}` negative cycle (`3n - 1`) under `g_λ`. -/
theorem neg_one_cycle_multiplier (lam : ℝ) :
    perturbedChamberland lam (-1 : ℝ) = -1 ∧
    deriv (perturbedChamberland lam) (-1 : ℝ) = 3 / 2 - lam * Real.pi := by
  constructor
  · have h := perturbedChamberland_eq_signedShortStep lam (-1)
    have hc : signedShortStep (-1) = -1 := by decide
    simpa [hc] using h
  · have h := perturbed_orbit_deriv_formula lam (-1) 1
    have hk : oddStepCount (-1) 1 = 1 := by decide
    rw [hk] at h
    simpa using h

/-- Concrete multiplier of the `{-5, -7, -10}` negative cycle (`3n - 1`) under `g_λ`. -/
theorem neg_five_cycle_multiplier (lam : ℝ) :
    (perturbedChamberland lam)^[3] (-5 : ℝ) = -5 ∧
    deriv ((perturbedChamberland lam)^[3]) (-5 : ℝ) =
      (3 / 2 - lam * Real.pi) ^ 2 * (1 / 2 + lam * Real.pi) := by
  constructor
  · have h := perturbedChamberland_iter_int lam 3 (-5)
    have hc : signedShortStep^[3] (-5) = -5 := by decide
    simpa [hc] using h
  · have h := perturbed_orbit_deriv_formula lam (-5) 3
    have hk : oddStepCount (-5) 3 = 2 := by decide
    rw [hk] at h
    simpa using h

/-- Concrete multiplier of the `{-17, ...}` 11-step negative cycle (`3n - 1`) under `g_λ`. -/
theorem neg_seventeen_cycle_multiplier (lam : ℝ) :
    (perturbedChamberland lam)^[11] (-17 : ℝ) = -17 ∧
    deriv ((perturbedChamberland lam)^[11]) (-17 : ℝ) =
      (3 / 2 - lam * Real.pi) ^ 7 * (1 / 2 + lam * Real.pi) ^ 4 := by
  constructor
  · have h := perturbedChamberland_iter_int lam 11 (-17)
    have hc : signedShortStep^[11] (-17) = -17 := by decide
    simpa [hc] using h
  · have h := perturbed_orbit_deriv_formula lam (-17) 11
    have hk : oddStepCount (-17) 11 = 7 := by decide
    rw [hk] at h
    simpa using h

/-- **Strike 1B (Arbitrary Multiplier Theorem):** For ANY integer orbit of length `S ≥ 1` and
ANY target multiplier magnitude `M ≥ 0`, there exists `λ ∈ ℝ` such that `g_λ` interpolates
`signedShortStep` identically on `ℤ` and achieves `|(g_λ^[S])'(x₀)| = M`. -/
theorem interpolation_multiplier_arbitrary (x₀ : ℤ) (S : ℕ) (hS : 0 < S)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ lam : ℝ, |deriv ((perturbedChamberland lam)^[S]) (x₀ : ℝ)| = M := by
  set K := oddStepCount x₀ S
  have hK_le : K ≤ S := oddStepCount_le x₀ S
  let φ : ℝ → ℝ := fun t => |3 / 2 - t| ^ K * |1 / 2 + t| ^ (S - K)
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    fun_prop
  by_cases hK : K = 0
  · have hφ_lo : φ (-1 / 2) = 0 := by
      dsimp [φ]
      rw [hK, pow_zero, one_mul, Nat.sub_zero,
        show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, abs_zero, zero_pow hS.ne']
    have hφ_hi : M ≤ φ (M + 1 / 2) := by
      simp only [φ, hK, pow_zero, one_mul, Nat.sub_zero]
      have hbase : 1 ≤ M + 1 := by linarith
      have habs : |1 / 2 + (M + 1 / 2)| = M + 1 := by
        rw [show (1 / 2 : ℝ) + (M + 1 / 2) = M + 1 by ring, abs_of_nonneg (by linarith)]
      rw [habs]
      have hpow : M + 1 ≤ (M + 1) ^ S := by
        simpa using (pow_le_pow_right₀ hbase hS)
      linarith
    have hmem : M ∈ Set.Icc (φ (-1 / 2)) (φ (M + 1 / 2)) := ⟨by linarith, hφ_hi⟩
    obtain ⟨t, -, ht⟩ :=
      intermediate_value_Icc (by linarith : (-1 / 2 : ℝ) ≤ M + 1 / 2) hφ_cont.continuousOn hmem
    refine ⟨t / Real.pi, ?_⟩
    rw [perturbed_orbit_deriv_formula, abs_mul, abs_pow, abs_pow,
      div_mul_cancel₀ _ Real.pi_ne_zero]
    exact ht
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    have hφ_lo : φ (3 / 2) = 0 := by
      simp [φ, zero_pow hK_pos.ne']
    have hφ_hi : M ≤ φ (M + 5 / 2) := by
      dsimp [φ]
      have ha : |3 / 2 - (M + 5 / 2)| = M + 1 := by
        rw [show (3 / 2 : ℝ) - (M + 5 / 2) = -(M + 1) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
      have hb : |1 / 2 + (M + 5 / 2)| = M + 3 := by
        rw [show (1 / 2 : ℝ) + (M + 5 / 2) = M + 3 by ring, abs_of_nonneg (by linarith)]
      rw [ha, hb]
      have h1 : (M + 1) ^ (S - K) ≤ (M + 3) ^ (S - K) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (S - K)
      have h2 : (M + 1) ^ S ≤ (M + 1) ^ K * (M + 3) ^ (S - K) := by
        calc (M + 1) ^ S = (M + 1) ^ K * (M + 1) ^ (S - K) := by
              rw [← pow_add, Nat.add_sub_of_le hK_le]
          _ ≤ (M + 1) ^ K * (M + 3) ^ (S - K) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : M + 1 ≤ (M + 1) ^ S := by
        simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M + 1) hS
      linarith
    have hmem : M ∈ Set.Icc (φ (3 / 2)) (φ (M + 5 / 2)) := ⟨by linarith, hφ_hi⟩
    obtain ⟨t, -, ht⟩ :=
      intermediate_value_Icc (by linarith : (3 / 2 : ℝ) ≤ M + 5 / 2) hφ_cont.continuousOn hmem
    refine ⟨t / Real.pi, ?_⟩
    rw [perturbed_orbit_deriv_formula, abs_mul, abs_pow, abs_pow,
      div_mul_cancel₀ _ Real.pi_ne_zero]
    exact ht

/-- At `λ = 3 / π`, EVERY integer cycle of EVERY length `S ≥ 1` (positive or negative) is
simultaneously REPELLING with multiplier `≥ (3/2)^S > 1`. -/
theorem perturbed_all_cycles_repelling (x₀ : ℤ) (S : ℕ) (hS : 0 < S) :
    (3 / 2 : ℝ) ^ S ≤ |deriv ((perturbedChamberland (3 / Real.pi))^[S]) (x₀ : ℝ)| ∧
    1 < |deriv ((perturbedChamberland (3 / Real.pi))^[S]) (x₀ : ℝ)| := by
  rw [perturbed_orbit_deriv_formula, div_mul_cancel₀ _ Real.pi_ne_zero, abs_mul, abs_pow, abs_pow]
  have ha : |(3 / 2 : ℝ) - 3| = 3 / 2 := by norm_num
  have hb : |(1 / 2 : ℝ) + 3| = 7 / 2 := by norm_num
  rw [ha, hb]
  have hle : oddStepCount x₀ S ≤ S := oddStepCount_le x₀ S
  have h1 : (3 / 2 : ℝ) ^ S ≤ (3 / 2 : ℝ) ^ (oddStepCount x₀ S) * (7 / 2 : ℝ) ^ (S - oddStepCount x₀ S) := by
    calc (3 / 2 : ℝ) ^ S
        = (3 / 2 : ℝ) ^ (oddStepCount x₀ S) * (3 / 2 : ℝ) ^ (S - oddStepCount x₀ S) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
      _ ≤ (3 / 2 : ℝ) ^ (oddStepCount x₀ S) * (7 / 2 : ℝ) ^ (S - oddStepCount x₀ S) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  refine ⟨h1, ?_⟩
  have h2 : (1 : ℝ) < (3 / 2 : ℝ) ^ S := one_lt_pow₀ (by norm_num) hS.ne'
  linarith

/-- At `λ = 3 / (2 * π)`, EVERY integer orbit with at least one odd step is SUPER-ATTRACTING
(derivative `= 0`). -/
theorem perturbed_all_cycles_superattracting (x₀ : ℤ) (S : ℕ) (hK : 0 < oddStepCount x₀ S) :
    deriv ((perturbedChamberland (3 / (2 * Real.pi)))^[S]) (x₀ : ℝ) = 0 := by
  rw [perturbed_orbit_deriv_formula]
  have hcancel : 3 / (2 * Real.pi) * Real.pi = 3 / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hcancel, sub_self, zero_pow hK.ne', zero_mul]

/-- **Strike 1B (Complete Fatou–Julia Sign Reversal):** There exists a single real constant
`λ_* ∈ (2/π, 5/(2π))` such that the entire analytic extension `g_{λ_*}(x) = f(x) + λ_* sin(π x)`
interpolates `signedShortStep` identically on `ℤ` AND completely reverses the attracting/repelling
sign dichotomy:
- EVERY positive-sign orbit (`3^K < 2^S`) is REPELLING (`> 1`);
- EVERY negative-sign orbit (`2^S < 3^K`) is ATTRACTING (`< 1`). -/
theorem perturbed_fatou_julia_sign_reversal :
    ∃ lam : ℝ, 2 / Real.pi < lam ∧ lam < 5 / (2 * Real.pi) ∧
      (∀ (x₀ : ℤ) (S : ℕ), 3 ^ (oddStepCount x₀ S) < 2 ^ S →
        1 < |deriv ((perturbedChamberland lam)^[S]) (x₀ : ℝ)|) ∧
      (∀ (x₀ : ℤ) (S : ℕ), 2 ^ S < 3 ^ (oddStepCount x₀ S) →
        |deriv ((perturbedChamberland lam)^[S]) (x₀ : ℝ)| < 1) := by
  let ψ : ℝ → ℝ := fun t =>
    Real.log 2 * Real.log (t - 3 / 2) + (Real.log 3 - Real.log 2) * Real.log (t + 1 / 2)
  have hψ_cont : ContinuousOn ψ (Set.Icc (2 : ℝ) (5 / 2)) := by
    intro t ht
    have h1 : t - 3 / 2 ≠ 0 := by linarith [ht.1]
    have h2 : t + 1 / 2 ≠ 0 := by linarith [ht.1]
    have hc1 : ContinuousAt (fun y : ℝ => Real.log 2 * Real.log (y - 3 / 2)) t :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).log h1)
    have hc2 : ContinuousAt (fun y : ℝ => (Real.log 3 - Real.log 2) * Real.log (y + 1 / 2)) t :=
      continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log h2)
    exact (hc1.add hc2).continuousWithinAt
  have hψ_lo : ψ 2 < 0 := by
    dsimp [ψ]
    rw [show (2 : ℝ) - 3 / 2 = 2⁻¹ by norm_num, Real.log_inv,
      show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num]
    have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog3_lt : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
    have hlog3_gt : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
    -- Bound log(5/2) = log(5/4) + log(2) <= 1/4 + log(2) < 0.9432
    have hlog52 : Real.log (5 / 2 : ℝ) ≤ 1 / 4 + Real.log 2 := by
      have hsplit : Real.log (5 / 2 : ℝ) = Real.log (5 / 4 : ℝ) + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      linarith
    have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by linarith
    nlinarith
  have hψ_hi : 0 < ψ (5 / 2) := by
    dsimp [ψ]
    rw [show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num, Real.log_one, mul_zero, zero_add,
      show (5 / 2 : ℝ) + 1 / 2 = 3 by norm_num]
    have h1 : 0 < Real.log 3 - Real.log 2 := by
      linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
    have h2 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    exact mul_pos h1 h2
  have hmem : (0 : ℝ) ∈ Set.Icc (ψ 2) (ψ (5 / 2)) := ⟨hψ_lo.le, hψ_hi.le⟩
  obtain ⟨t, ht_mem, ht_zero⟩ :=
    intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 5 / 2) hψ_cont hmem
  have ht_gt : 2 < t := lt_of_le_of_ne ht_mem.1 (fun h => by rw [← h] at ht_zero; linarith)
  have ht_lt : t < 5 / 2 := lt_of_le_of_ne ht_mem.2 (fun h => by rw [h] at ht_zero; linarith)
  have ha_pos : 0 < t - 3 / 2 := by linarith
  have hb_pos : 0 < t + 1 / 2 := by linarith
  have hab_lt : t - 3 / 2 < t + 1 / 2 := by linarith
  have hlog_ab_neg : Real.log (t - 3 / 2) - Real.log (t + 1 / 2) < 0 := by
    linarith [Real.log_lt_log ha_pos hab_lt]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hbal : Real.log 3 * Real.log (t + 1 / 2) =
      Real.log 2 * (Real.log (t + 1 / 2) - Real.log (t - 3 / 2)) := by
    dsimp [ψ] at ht_zero
    linarith
  have hmult_log : ∀ (x₀ : ℤ) (S : ℕ),
      Real.log |deriv ((perturbedChamberland (t / Real.pi))^[S]) (x₀ : ℝ)| =
        ((S : ℝ) * Real.log 2 - (oddStepCount x₀ S : ℝ) * Real.log 3) *
          ((Real.log (t + 1 / 2) - Real.log (t - 3 / 2)) / Real.log 3) := by
    intro x₀ S
    set K := oddStepCount x₀ S
    have hK_le : K ≤ S := oddStepCount_le x₀ S
    rw [perturbed_orbit_deriv_formula, div_mul_cancel₀ _ Real.pi_ne_zero, abs_mul, abs_pow, abs_pow]
    have ha : |3 / 2 - t| = t - 3 / 2 := by
      rw [abs_of_neg (by linarith)]
      ring
    have hb : |1 / 2 + t| = t + 1 / 2 := by
      rw [abs_of_pos (by linarith)]
      ring
    rw [ha, hb, Real.log_mul (pow_pos ha_pos K).ne' (pow_pos hb_pos (S - K)).ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub hK_le]
    have hlog3_ne : Real.log 3 ≠ 0 := hlog3_pos.ne'
    rw [← mul_div_assoc, eq_div_iff hlog3_ne]
    nlinarith [hbal]
  have hscale_pos : 0 < (Real.log (t + 1 / 2) - Real.log (t - 3 / 2)) / Real.log 3 :=
    div_pos (by linarith) hlog3_pos
  refine ⟨t / Real.pi, ?_, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right ht_gt Real.pi_pos
  · rw [show 5 / (2 * Real.pi) = (5 / 2) / Real.pi by ring]
    exact div_lt_div_of_pos_right ht_lt Real.pi_pos
  · intro x₀ S hD
    have hpos_val : 0 < |deriv ((perturbedChamberland (t / Real.pi))^[S]) (x₀ : ℝ)| := by
      rw [perturbed_orbit_deriv_formula, div_mul_cancel₀ _ Real.pi_ne_zero, abs_mul, abs_pow, abs_pow]
      have ha : 0 < |3 / 2 - t| := abs_pos.mpr (by linarith)
      have hb : 0 < |1 / 2 + t| := abs_pos.mpr (by linarith)
      positivity
    have hgap : 0 < (S : ℝ) * Real.log 2 - (oddStepCount x₀ S : ℝ) * Real.log 3 := by
      have hr : ((3 : ℝ) ^ (oddStepCount x₀ S)) < (2 : ℝ) ^ S := by exact_mod_cast hD
      have hlog := Real.log_lt_log (by positivity) hr
      rw [Real.log_pow, Real.log_pow] at hlog
      linarith
    have hlog_pos : 0 < Real.log |deriv ((perturbedChamberland (t / Real.pi))^[S]) (x₀ : ℝ)| := by
      rw [hmult_log]
      exact mul_pos hgap hscale_pos
    exact (Real.log_pos_iff hpos_val.le).mp hlog_pos
  · intro x₀ S hD
    have hpos_val : 0 < |deriv ((perturbedChamberland (t / Real.pi))^[S]) (x₀ : ℝ)| := by
      rw [perturbed_orbit_deriv_formula, div_mul_cancel₀ _ Real.pi_ne_zero, abs_mul, abs_pow, abs_pow]
      have ha : 0 < |3 / 2 - t| := abs_pos.mpr (by linarith)
      have hb : 0 < |1 / 2 + t| := abs_pos.mpr (by linarith)
      positivity
    have hgap : (S : ℝ) * Real.log 2 - (oddStepCount x₀ S : ℝ) * Real.log 3 < 0 := by
      have hr : (2 : ℝ) ^ S < (3 : ℝ) ^ (oddStepCount x₀ S) := by exact_mod_cast hD
      have hlog := Real.log_lt_log (by positivity) hr
      rw [Real.log_pow, Real.log_pow] at hlog
      linarith
    have hlog_neg : Real.log |deriv ((perturbedChamberland (t / Real.pi))^[S]) (x₀ : ℝ)| < 0 := by
      rw [hmult_log]
      exact mul_neg_of_neg_of_pos hgap hscale_pos
    by_contra hge
    push Not at hge
    have : 0 ≤ Real.log |deriv ((perturbedChamberland (t / Real.pi))^[S]) (x₀ : ℝ)| :=
      Real.log_nonneg hge
    linarith

end ChamberlandBarrier

/-! ## Strike 2: ABC Conjecture on `(3^K, 2^S - 3^K, 2^S)` vs. Unconditional T8 -/

section ABCVsT8Barrier

open Collatz.Theory.ChebyshevAndSharpPade

/-- Squarefree radical of a natural number: product of its distinct prime factors. -/
def natRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Quantitative ABC conjecture hypothesis with parameters `(ε, C)`. -/
def ABCHypothesis (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((natRad (a * b * c) : ℝ)) ^ (1 + ε)

theorem natRad_pos (n : ℕ) : 0 < natRad n := by
  unfold natRad
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

theorem natRad_dvd (n : ℕ) : natRad n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem natRad_le (n : ℕ) (hn : n ≠ 0) : natRad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (natRad_dvd n)

theorem natRad_eq_self_of_squarefree {n : ℕ} (hn : Squarefree n) : natRad n = n :=
  Nat.prod_primeFactors_of_squarefree hn

theorem natRad_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    natRad (m * n) = natRad m * natRad n := by
  unfold natRad
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)]

theorem natRad_pow {n k : ℕ} (hk : 0 < k) : natRad (n ^ k) = natRad n := by
  unfold natRad
  rw [Nat.primeFactors_pow n hk.ne']

theorem natRad_prime {p : ℕ} (hp : p.Prime) : natRad p = p := by
  unfold natRad
  rw [hp.primeFactors, Finset.prod_singleton]

theorem collatz_triple_coprime (S K : ℕ) (hD : 3 ^ K < 2 ^ S) :
    Nat.Coprime (3 ^ K) (2 ^ S - 3 ^ K) := by
  have h23 : Nat.Coprime (3 ^ K) (2 ^ S) :=
    ((by decide : Nat.Coprime 3 2).pow_left K).pow_right S
  have heq : 3 ^ K + (2 ^ S - 3 ^ K) = 2 ^ S := Nat.add_sub_of_le hD.le
  rw [← heq] at h23
  exact (Nat.coprime_add_self_left (m := 2 ^ S - 3 ^ K) (n := 3 ^ K)).mp
    (by simpa [add_comm] using h23.symm) |>.symm

theorem natRad_collatz_triple (S K : ℕ) (hK : 0 < K) (hD : 3 ^ K < 2 ^ S) :
    natRad (3 ^ K * (2 ^ S - 3 ^ K) * 2 ^ S) = 6 * natRad (2 ^ S - 3 ^ K) := by
  have hS : 0 < S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    subst hS0
    have : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by decide)
    omega
  have hDpos : 2 ^ S - 3 ^ K ≠ 0 := by omega
  have h3pos : 3 ^ K ≠ 0 := by positivity
  have h2pos : 2 ^ S ≠ 0 := by positivity
  have hcop1 : Nat.Coprime (3 ^ K) (2 ^ S - 3 ^ K) := collatz_triple_coprime S K hD
  have hcop2 : Nat.Coprime (2 ^ S - 3 ^ K) (2 ^ S) := by
    have heq : 3 ^ K + (2 ^ S - 3 ^ K) = 2 ^ S := Nat.add_sub_of_le hD.le
    have h : Nat.Coprime (2 ^ S - 3 ^ K) (3 ^ K + (2 ^ S - 3 ^ K)) :=
      Nat.coprime_add_self_right.mpr hcop1.symm
    rwa [heq] at h
  have hcop3 : Nat.Coprime (3 ^ K * (2 ^ S - 3 ^ K)) (2 ^ S) :=
    (((by decide : Nat.Coprime 3 2).pow_left K).pow_right S).mul_left hcop2
  rw [natRad_mul_of_coprime (mul_ne_zero h3pos hDpos) h2pos hcop3,
    natRad_mul_of_coprime h3pos hDpos hcop1,
    natRad_pow hK, natRad_pow hS, natRad_prime Nat.prime_three, natRad_prime Nat.prime_two]
  ring

/-- **Coprime-Triple Collapse:** Dividing the global cycle equation `x₀ * 3^K + C = x₀ * 2^S`
by its common factor `gcd(x₀ * 3^K, C, x₀ * 2^S) = x₀` collapses it identically back to the
elementary triple `(3^K, 2^S - 3^K, 2^S)`. -/
theorem cycle_equation_coprime_triple_collapse (x₀ C K S : ℕ)
    (hx₀ : 0 < x₀) (hD : 3 ^ K < 2 ^ S) (hcyc : x₀ * 3 ^ K + C = x₀ * 2 ^ S) :
    Nat.gcd (x₀ * 3 ^ K) (Nat.gcd C (x₀ * 2 ^ S)) = x₀ ∧ C / x₀ = 2 ^ S - 3 ^ K := by
  have hC : C = x₀ * (2 ^ S - 3 ^ K) := by
    have : x₀ * 3 ^ K + x₀ * (2 ^ S - 3 ^ K) = x₀ * 2 ^ S := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hD.le]
    omega
  constructor
  · rw [hC, Nat.gcd_mul_left, Nat.gcd_mul_left]
    have h23 : Nat.Coprime (3 ^ K) (2 ^ S) :=
      ((by decide : Nat.Coprime 3 2).pow_left K).pow_right S
    have hg : Nat.gcd (3 ^ K) (Nat.gcd (2 ^ S - 3 ^ K) (2 ^ S)) = 1 := by
      rw [← Nat.gcd_assoc, (collatz_triple_coprime S K hD).gcd_eq_one, Nat.gcd_one_left]
    rw [hg, mul_one]
  · rw [hC, Nat.mul_div_cancel_left _ hx₀]

/-- Unconditional T8 lower bound on `2^S - 3^K` in terms of `3^K`. -/
theorem t8_denominator_lower_bound_ternary (S K : ℕ) (hK : 0 < K) (hD : 3 ^ K < 2 ^ S) :
    Real.log (4 / 3) / (K : ℝ) ^ 18 * (3 : ℝ) ^ K ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
  have hr : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hD
  have hratio : 1 < (2 : ℝ) ^ S / (3 : ℝ) ^ K := (one_lt_div (by positivity)).mpr hr
  have hlog : Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ K) = (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hpos_gap : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    rw [← hlog]
    exact Real.log_pos hratio
  have ht8 := two_log_power_bound_eighteen S K hK
  rw [abs_of_pos hpos_gap, ← hlog] at ht8
  have hle : Real.log (4 / 3) / (K : ℝ) ^ 18 ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K - 1 :=
    ht8.trans (Real.log_le_sub_one_of_pos (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ K)
  have hrhs : ((2 : ℝ) ^ S / (3 : ℝ) ^ K - 1) * (3 : ℝ) ^ K = ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
    rw [Nat.cast_sub hD.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    field_simp
  rwa [hrhs] at hmul

/-- Unconditional T8 lower bound on `2^S - 3^K` expressed directly as a fraction of `2^S`. -/
theorem t8_denominator_lower_bound (S K : ℕ) (hK : 0 < K) (hD : 3 ^ K < 2 ^ S) :
    Real.log (4 / 3) / (2 * (K : ℝ) ^ 18) * (2 : ℝ) ^ S ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
  by_cases hbig : (2 : ℝ) * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S
  · have hDcast : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
      rw [Nat.cast_sub hD.le]; norm_cast
    rw [hDcast]
    have hlog_le : Real.log (4 / 3) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).trans (by norm_num)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 18 := one_le_pow₀ (by exact_mod_cast hK)
    have hfrac : Real.log (4 / 3) / (2 * (K : ℝ) ^ 18) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1 : Real.log (4 / 3) / (2 * (K : ℝ) ^ 18) * (2 : ℝ) ^ S ≤ 1 / 2 * (2 : ℝ) ^ S :=
      mul_le_mul_of_nonneg_right hfrac (by positivity)
    linarith
  · push Not at hbig
    have ht := t8_denominator_lower_bound_ternary S K hK hD
    have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hcoeff : 0 ≤ Real.log (4 / 3) / (K : ℝ) ^ 18 := by positivity
    calc Real.log (4 / 3) / (2 * (K : ℝ) ^ 18) * (2 : ℝ) ^ S
        = Real.log (4 / 3) / (K : ℝ) ^ 18 * ((2 : ℝ) ^ S / 2) := by ring
      _ ≤ Real.log (4 / 3) / (K : ℝ) ^ 18 * (3 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_left (by linarith) hcoeff
      _ ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) := ht

/-- Lower bound on `natRad (2^S - 3^K)` implied by `ABCHypothesis ε C` on `(3^K, 2^S - 3^K, 2^S)`. -/
theorem abc_radical_lower_bound {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (habc : ABCHypothesis ε C) (S K : ℕ) (hK : 0 < K) (hD : 3 ^ K < 2 ^ S) :
    (1 / 6 : ℝ) * ((2 : ℝ) ^ S / C) ^ (1 / (1 + ε)) ≤ (natRad (2 ^ S - 3 ^ K) : ℝ) := by
  have h1 := habc (3 ^ K) (2 ^ S - 3 ^ K) (2 ^ S) (by positivity) (by omega)
    (Nat.add_sub_of_le hD.le) (collatz_triple_coprime S K hD)
  rw [natRad_collatz_triple S K hK hD] at h1
  push_cast at h1
  have hdiv : (2 : ℝ) ^ S / C ≤ (6 * (natRad (2 ^ S - 3 ^ K) : ℝ)) ^ (1 + ε) :=
    (div_le_iff₀ hC).mpr (by linarith)
  have hinv_pos : 0 < 1 / (1 + ε) := by positivity
  have hrad_pos : (0 : ℝ) < 6 * (natRad (2 ^ S - 3 ^ K) : ℝ) := by
    have : 0 < natRad (2 ^ S - 3 ^ K) := natRad_pos _
    positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv hinv_pos.le
  rw [← Real.rpow_mul hrad_pos.le, mul_one_div_cancel (by linarith : (1 + ε) ≠ 0),
    Real.rpow_one] at hrpow
  linarith

/-- **Strike 2 (Core Quantitative Comparison):** For EVERY `ε > 0` and `C > 0`, there exists `K₀`
such that for ALL `K ≥ K₀` and ALL `S` with `3^K < 2^S`, the ABC lower bound on `2^S - 3^K`
from `(3^K, 2^S - 3^K, 2^S)` is STRICTLY WEAKER than our unconditional T8 bound! -/
theorem abc_triple_weaker_than_t8 (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ S K : ℕ, K₀ ≤ K → 3 ^ K < 2 ^ S →
      (1 / 6 : ℝ) * ((2 : ℝ) ^ S / C) ^ (1 / (1 + ε)) <
        Real.log (4 / 3) / (2 * (K : ℝ) ^ 18) * (2 : ℝ) ^ S := by
  set δ : ℝ := ε / (1 + ε)
  have hδ_pos : 0 < δ := by positivity
  have h1e_pos : 0 < 1 + ε := by linarith
  have h1e_ne : 1 + ε ≠ 0 := h1e_pos.ne'
  set r : ℝ := (3 : ℝ) ^ δ
  have hr_gt : 1 < r := Real.one_lt_rpow (by norm_num) hδ_pos
  have htend : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 18 / r ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 18 hr_gt
  set target : ℝ := 3 * Real.log (4 / 3) * C ^ (1 / (1 + ε))
  have htarget_pos : 0 < target := by
    have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hCr : 0 < C ^ (1 / (1 + ε)) := Real.rpow_pos_of_pos hC _
    positivity
  have hev := (htend.eventually (gt_mem_nhds htarget_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  intro S K hK hD
  have hKN : N ≤ K := (le_max_left N 1).trans hK
  have hK1 : 1 ≤ K := (le_max_right N 1).trans hK
  have hsmall : (K : ℝ) ^ 18 / r ^ K < target := hN K hKN
  have hrK_pos : 0 < r ^ K := pow_pos (by linarith) K
  have hK18_pos : 0 < (K : ℝ) ^ 18 := pow_pos (by exact_mod_cast hK1) 18
  have hmul : (K : ℝ) ^ 18 < target * r ^ K := (div_lt_iff₀ hrK_pos).mp hsmall
  have hrK_lt : r ^ K < ((2 : ℝ) ^ S) ^ δ := by
    have h3K : r ^ K = ((3 : ℝ) ^ K) ^ δ := by
      dsimp [r]
      rw [← Real.rpow_natCast ((3 : ℝ) ^ δ) K, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [h3K]
    exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hD) hδ_pos
  have hstep1 : (K : ℝ) ^ 18 < target * ((2 : ℝ) ^ S) ^ δ :=
    hmul.trans (mul_lt_mul_of_pos_left hrK_lt htarget_pos)
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hpow_split : ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ δ = (2 : ℝ) ^ S := by
    rw [← Real.rpow_add h2S_pos]
    have hsum : 1 / (1 + ε) + δ = 1 := by
      dsimp [δ]
      field_simp [h1e_ne]
    rw [hsum, Real.rpow_one]
  have hdiv_rpow : ((2 : ℝ) ^ S / C) ^ (1 / (1 + ε)) =
      ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) / C ^ (1 / (1 + ε)) :=
    Real.div_rpow h2S_pos.le hC.le _
  rw [hdiv_rpow]
  have hCr_pos : 0 < C ^ (1 / (1 + ε)) := Real.rpow_pos_of_pos hC _
  have h2S_part_pos : 0 < ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) := Real.rpow_pos_of_pos h2S_pos _
  -- Multiply both sides of the desired inequality by `6 * C^(1/(1+ε)) * (2 * K^18)`
  have hkey : ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * (K : ℝ) ^ 18 <
      ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * (target * ((2 : ℝ) ^ S) ^ δ) :=
    mul_lt_mul_of_pos_left hstep1 h2S_part_pos
  have hrhs_simp : ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * (target * ((2 : ℝ) ^ S) ^ δ) =
      3 * Real.log (4 / 3) * C ^ (1 / (1 + ε)) * (2 : ℝ) ^ S := by
    calc ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * (target * ((2 : ℝ) ^ S) ^ δ)
        = target * (((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ δ) := by ring
      _ = 3 * Real.log (4 / 3) * C ^ (1 / (1 + ε)) * (2 : ℝ) ^ S := by
          rw [hpow_split]
  rw [hrhs_simp] at hkey
  rw [show (1 / 6 : ℝ) * (((2 : ℝ) ^ S) ^ (1 / (1 + ε)) / C ^ (1 / (1 + ε))) =
      ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) / (6 * C ^ (1 / (1 + ε))) by ring,
    show Real.log (4 / 3) / (2 * (K : ℝ) ^ 18) * (2 : ℝ) ^ S =
      (Real.log (4 / 3) * (2 : ℝ) ^ S) / (2 * (K : ℝ) ^ 18) by ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Strike 2 (Squarefree Sufficiency Gap):** For EVERY `ε > 0` and `C > 0`, there exists `K₀`
such that for ALL `K ≥ K₀` and ALL `S` with `3^K < 2^S` and `2^S - 3^K` squarefree, the ABC
inequality `2^S ≤ C * rad(3^K * (2^S - 3^K) * 2^S)^(1+ε)` ALREADY HOLDS UNCONDITIONALLY via T8!
Hence assuming ABC on `(3^K, 2^S - 3^K, 2^S)` gives ZERO new obstruction on squarefree `D`. -/
theorem t8_implies_abc_for_squarefree_collatz_triple (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ S K : ℕ, K₀ ≤ K → 3 ^ K < 2 ^ S → Squarefree (2 ^ S - 3 ^ K) →
      ((2 ^ S : ℕ) : ℝ) ≤ C * ((natRad (3 ^ K * (2 ^ S - 3 ^ K) * 2 ^ S) : ℝ)) ^ (1 + ε) := by
  obtain ⟨K₀, hK₀1, hcomp⟩ := abc_triple_weaker_than_t8 ε C hε hC
  refine ⟨K₀, hK₀1, ?_⟩
  intro S K hK hD hsq
  have hKpos : 0 < K := by omega
  have hlt := hcomp S K hK hD
  have ht8 := t8_denominator_lower_bound S K hKpos hD
  have hrad_eq : natRad (2 ^ S - 3 ^ K) = 2 ^ S - 3 ^ K := natRad_eq_self_of_squarefree hsq
  have hle : ((2 : ℝ) ^ S / C) ^ (1 / (1 + ε)) ≤ 6 * (natRad (2 ^ S - 3 ^ K) : ℝ) := by
    rw [hrad_eq]
    linarith
  have h1e_pos : 0 < 1 + ε := by linarith
  have h1e_ne : 1 + ε ≠ 0 := h1e_pos.ne'
  have hrpow := Real.rpow_le_rpow (by positivity) hle h1e_pos.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1e_ne, Real.rpow_one] at hrpow
  rw [natRad_collatz_triple S K hKpos hD]
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hrpow hC.le
  rwa [mul_div_cancel₀ _ hC.ne'] at hmul

/-- What ABC on `(3^K, 2^S - 3^K, 2^S)` DOES bound: only the square/powerful excess
`D / rad(D) < 6 * C^(1/(1+ε)) * (2^S)^(ε/(1+ε))`. -/
theorem abc_powerful_excess_bound {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (habc : ABCHypothesis ε C) (S K : ℕ) (hK : 0 < K) (hD : 3 ^ K < 2 ^ S) :
    (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (natRad (2 ^ S - 3 ^ K) : ℝ)) <
      6 * C ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ (ε / (1 + ε)) := by
  have hrad_lb := abc_radical_lower_bound hε hC habc S K hK hD
  have hrad_pos : (0 : ℝ) < (natRad (2 ^ S - 3 ^ K) : ℝ) := by
    exact_mod_cast natRad_pos (2 ^ S - 3 ^ K)
  have hD_lt : ((2 ^ S - 3 ^ K : ℕ) : ℝ) < (2 : ℝ) ^ S := by
    rw [Nat.cast_sub hD.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    have : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    linarith
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h1e_ne : 1 + ε ≠ 0 := by linarith
  have hdiv_rpow : ((2 : ℝ) ^ S / C) ^ (1 / (1 + ε)) =
      ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) / C ^ (1 / (1 + ε)) :=
    Real.div_rpow h2S_pos.le hC.le _
  have hCr_pos : 0 < C ^ (1 / (1 + ε)) := Real.rpow_pos_of_pos hC _
  have h2S_part_pos : 0 < ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) := Real.rpow_pos_of_pos h2S_pos _
  have hpow_split : ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ (ε / (1 + ε)) = (2 : ℝ) ^ S := by
    rw [← Real.rpow_add h2S_pos]
    have hsum : 1 / (1 + ε) + ε / (1 + ε) = 1 := by field_simp [h1e_ne]
    rw [hsum, Real.rpow_one]
  rw [div_lt_iff₀ hrad_pos]
  calc ((2 ^ S - 3 ^ K : ℕ) : ℝ)
      < (2 : ℝ) ^ S := hD_lt
    _ = 6 * C ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ (ε / (1 + ε)) *
          ((1 / 6 : ℝ) * (((2 : ℝ) ^ S) ^ (1 / (1 + ε)) / C ^ (1 / (1 + ε)))) := by
        have hre : 6 * C ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ (ε / (1 + ε)) *
            ((1 / 6 : ℝ) * (((2 : ℝ) ^ S) ^ (1 / (1 + ε)) / C ^ (1 / (1 + ε)))) =
            ((2 : ℝ) ^ S) ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ (ε / (1 + ε)) := by
          field_simp [hCr_pos.ne']
        rw [hre, hpow_split]
    _ = 6 * C ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ (ε / (1 + ε)) *
          ((1 / 6 : ℝ) * ((2 : ℝ) ^ S / C) ^ (1 / (1 + ε))) := by rw [← hdiv_rpow]
    _ ≤ 6 * C ^ (1 / (1 + ε)) * ((2 : ℝ) ^ S) ^ (ε / (1 + ε)) *
          (natRad (2 ^ S - 3 ^ K) : ℝ) :=
        mul_le_mul_of_nonneg_left hrad_lb (by positivity)

end ABCVsT8Barrier

/-! ## Strike 3: Cunningham Block-CRT Range Wall -/

section BlockCRTRangeWall

/-- A valid `(k, s)`-block of odd positions `0 ≤ b_0 < b_1 < ... < b_{k-1} < s`. -/
def ValidBlock (k s : ℕ) (b : Fin k → ℕ) : Prop :=
  StrictMono b ∧ ∀ j : Fin k, b j < s

/-- Collatz block numerator `C(b) = ∑_{j=0}^{k-1} 3^{k-1-j} 2^{b_j}`. -/
def blockNum (k : ℕ) (b : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ (b j)

/-- Exact minimum value of a valid `(k, s)`-block numerator: `3^k - 2^k`. -/
def blockMin (k : ℕ) : ℕ := 3 ^ k - 2 ^ k

/-- Exact maximum value of a valid `(k, s)`-block numerator: `2^(s-k) * (3^k - 2^k)`. -/
def blockMax (k s : ℕ) : ℕ := 2 ^ (s - k) * (3 ^ k - 2 ^ k)

/-- Exact archimedean range width `C_max(k, s) - C_min(k)`. -/
def blockRangeWidth (k s : ℕ) : ℕ := (2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k)

private theorem geom_sum_three_two (k : ℕ) :
    ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ j.val = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ i : Fin k, 3 ^ (k + 1 - 1 - i.castSucc.val) * 2 ^ i.castSucc.val =
        3 * ∑ i : Fin k, 3 ^ (k - 1 - i.val) * 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val < k := i.isLt
      have hexp : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ]
      ring
    rw [hfirst, ih]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have hle' : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) (k + 1)
    zify [hle, hle']
    ring

theorem blockMin_eq_sum (k : ℕ) :
    blockMin k = ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ j.val :=
  (geom_sum_three_two k).symm

theorem blockRangeWidth_eq_sub (k s : ℕ) :
    blockRangeWidth k s = blockMax k s - blockMin k := by
  unfold blockRangeWidth blockMax blockMin
  rw [Nat.sub_mul, one_mul]

private theorem strictMono_fin_ge_val {k : ℕ} {b : Fin k → ℕ} (hb : StrictMono b) (j : Fin k) :
    j.val ≤ b j := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : b ⟨m, Nat.lt_of_succ_lt hm⟩ < b ⟨m + 1, hm⟩ :=
      hb (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
    have hprev : m ≤ b ⟨m, Nat.lt_of_succ_lt hm⟩ := ih (Nat.lt_of_succ_lt hm)
    change m + 1 ≤ b ⟨m + 1, hm⟩
    omega

private theorem strictMono_fin_le_sub {k s : ℕ} {b : Fin k → ℕ}
    (hb : StrictMono b) (hlt : ∀ j : Fin k, b j < s) (j : Fin k) :
    b j ≤ s - k + j.val := by
  obtain ⟨m, hm⟩ := j
  have hrev : ∀ (d : ℕ) (hd : m + d < k), b ⟨m, hm⟩ + d ≤ b ⟨m + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 : b ⟨m + d, by omega⟩ < b ⟨m + (d + 1), hd⟩ :=
        hb (show (⟨m + d, by omega⟩ : Fin k) < ⟨m + (d + 1), hd⟩ by
          change m + d < m + (d + 1); omega)
      omega
  have hlast := hrev (k - 1 - m) (by omega)
  have htop := hlt ⟨m + (k - 1 - m), by omega⟩
  have hk_le_s : k ≤ s := by
    have h0 := strictMono_fin_ge_val hb ⟨k - 1, by omega⟩
    have h1 := hlt ⟨k - 1, by omega⟩
    simp only at h0
    omega
  change b ⟨m, hm⟩ ≤ s - k + m
  omega

/-- Exact tight archimedean bounds for every valid `(k, s)`-block numerator. -/
theorem blockNum_bounds {k s : ℕ} {b : Fin k → ℕ} (hb : ValidBlock k s b) :
    blockMin k ≤ blockNum k b ∧ blockNum k b ≤ blockMax k s := by
  constructor
  · rw [blockMin_eq_sum]
    unfold blockNum
    apply Finset.sum_le_sum
    intro j _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (strictMono_fin_ge_val hb.1 j))
  · unfold blockMax blockNum
    rw [← geom_sum_three_two k, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hle := strictMono_fin_le_sub hb.1 hb.2 j
    calc 3 ^ (k - 1 - j.val) * 2 ^ b j
        ≤ 3 ^ (k - 1 - j.val) * 2 ^ (s - k + j.val) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
      _ = 2 ^ (s - k) * (3 ^ (k - 1 - j.val) * 2 ^ j.val) := by
          rw [pow_add]; ring

theorem blockNum_min_attained {k s : ℕ} (hks : k ≤ s) :
    ∃ b : Fin k → ℕ, ValidBlock k s b ∧ blockNum k b = blockMin k := by
  refine ⟨fun j => j.val, ⟨fun i j hij => hij, fun j => lt_of_lt_of_le j.isLt hks⟩, ?_⟩
  rw [blockMin_eq_sum]
  rfl

theorem blockNum_max_attained {k s : ℕ} (hks : k ≤ s) :
    ∃ b : Fin k → ℕ, ValidBlock k s b ∧ blockNum k b = blockMax k s := by
  refine ⟨fun j => s - k + j.val,
    ⟨fun i j hij => by dsimp; omega, fun j => by dsimp; have := j.isLt; omega⟩, ?_⟩
  unfold blockNum blockMax
  rw [← geom_sum_three_two k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- Any two valid `(k, s)`-blocks differ by at most `blockRangeWidth k s`. -/
theorem blockNum_diff_le {k s : ℕ} {b₁ b₂ : Fin k → ℕ}
    (h₁ : ValidBlock k s b₁) (h₂ : ValidBlock k s b₂) :
    |(blockNum k b₁ : ℤ) - (blockNum k b₂ : ℤ)| ≤ (blockRangeWidth k s : ℤ) := by
  have hb₁ := blockNum_bounds h₁
  have hb₂ := blockNum_bounds h₂
  have hsub : blockMin k ≤ blockMax k s := hb₁.1.trans hb₁.2
  rw [blockRangeWidth_eq_sub, Nat.cast_sub hsub, abs_le]
  constructor <;> omega

/-- Exact upper bound on the single-block range width: `2^k * ΔC(k, s) < 2^s * 3^k`. -/
theorem blockRangeWidth_lt_ab_div_pow (k s : ℕ) (hks : k ≤ s) :
    2 ^ k * blockRangeWidth k s < 2 ^ s * 3 ^ k := by
  unfold blockRangeWidth
  have h1 : 2 ^ (s - k) - 1 < 2 ^ (s - k) := by
    have : 1 ≤ 2 ^ (s - k) := Nat.one_le_pow _ 2 (by decide)
    omega
  have h2 : 3 ^ k - 2 ^ k < 3 ^ k := by
    have : 0 < 2 ^ k := by positivity
    have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    omega
  have hprod : (2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k) < 2 ^ (s - k) * 3 ^ k :=
    Nat.mul_lt_mul_of_lt_of_le h1 h2.le (by positivity)
  have hmul : 2 ^ k * ((2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k)) < 2 ^ k * (2 ^ (s - k) * 3 ^ k) :=
    Nat.mul_lt_mul_of_pos_left hprod (by positivity)
  have hpow : 2 ^ k * (2 ^ (s - k) * 3 ^ k) = 2 ^ s * 3 ^ k := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hks]
  rwa [hpow] at hmul

/-- Non-periodic `g`-block twisted sum `∑_{r=0}^{g-1} B^{g-1-r} A^r C_r`. -/
def gBlockSum (g : ℕ) (A B : ℤ) (C : Fin g → ℤ) : ℤ :=
  ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val * C r

/-- Modulo `A - B`, the `g`-block sum reduces to `A^(g-1) * ∑_r C_r`. -/
theorem gBlockSum_mod_sub (g : ℕ) (hg : 1 ≤ g) (A B : ℤ) (C : Fin g → ℤ) :
    (A - B) ∣ (gBlockSum g A B C - A ^ (g - 1) * ∑ r : Fin g, C r) := by
  unfold gBlockSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro r _
  have hpow : A ^ (g - 1) = A ^ (g - 1 - r.val) * A ^ r.val := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  have hfactor : B ^ (g - 1 - r.val) * A ^ r.val * C r -
      A ^ (g - 1 - r.val) * A ^ r.val * C r =
      -(A ^ (g - 1 - r.val) - B ^ (g - 1 - r.val)) * (A ^ r.val * C r) := by ring
  rw [hfactor]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (sub_dvd_pow_sub_pow A B _)) _

/-- Constant-block evaluation identity: `(A - B) * gBlockSum g A B (fun _ => c) = c * (A^g - B^g)`. -/
theorem gBlockSum_const (g : ℕ) (A B c : ℤ) :
    (A - B) * gBlockSum g A B (fun _ => c) = c * (A ^ g - B ^ g) := by
  unfold gBlockSum
  rw [← Finset.sum_mul]
  have hgeom : (A - B) * ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val = A ^ g - B ^ g := by
    induction g with
    | zero => simp
    | succ g ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      have hfirst : ∑ i : Fin g, B ^ (g + 1 - 1 - i.castSucc.val) * A ^ i.castSucc.val =
          B * ∑ i : Fin g, B ^ (g - 1 - i.val) * A ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val < g := i.isLt
        have hexp : g + 1 - 1 - i.val = (g - 1 - i.val) + 1 := by omega
        simp only [Fin.val_castSucc, hexp, pow_succ]
        ring
      rw [hfirst, ← mul_assoc, mul_comm (A - B) B, mul_assoc, ih]
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      ring
  calc (A - B) * ((∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val) * c)
      = c * ((A - B) * ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val) := by ring
    _ = c * (A ^ g - B ^ g) := by rw [hgeom]

/-- Homogenized `d`-th cyclotomic polynomial `Φ_d(A, B) = ∑_{i=0}^{φ(d)} c_i A^i B^{φ(d)-i}`. -/
noncomputable def homogCyclotomic (d : ℕ) (A B : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (Nat.totient d + 1),
    (Polynomial.cyclotomic d ℤ).coeff i * A ^ i * B ^ (Nat.totient d - i)

theorem homogCyclotomic_one (A B : ℤ) : homogCyclotomic 1 A B = A - B := by
  unfold homogCyclotomic
  rw [Nat.totient_one, Polynomial.cyclotomic_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
  norm_num
  ring

theorem homogCyclotomic_two (A B : ℤ) : homogCyclotomic 2 A B = A + B := by
  unfold homogCyclotomic
  rw [Nat.totient_two, Polynomial.cyclotomic_two]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
  norm_num
  ring

private theorem homogCyclotomic_cast_complex (d : ℕ) (A B : ℤ) (hB : (B : ℂ) ≠ 0) :
    (homogCyclotomic d A B : ℂ) =
      (B : ℂ) ^ Nat.totient d * (Polynomial.cyclotomic d ℂ).eval ((A : ℂ) / (B : ℂ)) := by
  have hdeg : (Polynomial.cyclotomic d ℂ).natDegree = Nat.totient d :=
    Polynomial.natDegree_cyclotomic d ℂ
  rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hdeg (Nat.lt_succ_self _)),
    Finset.mul_sum]
  unfold homogCyclotomic
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ Nat.totient d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoeff : (Polynomial.cyclotomic d ℂ).coeff i = ((Polynomial.cyclotomic d ℤ).coeff i : ℂ) := by
    have hmap := Polynomial.map_cyclotomic_int d ℂ
    rw [← hmap, Polynomial.coeff_map]
    rfl
  rw [hcoeff, div_pow]
  have hpow : (B : ℂ) ^ Nat.totient d = (B : ℂ) ^ (Nat.totient d - i) * (B : ℂ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [hpow]
  field_simp [hB]

/-- Exact Cunningham/cyclotomic factorization `∏_{d ∣ g} Φ_d(A, B) = A^g - B^g` in `ℤ`. -/
theorem prod_homogCyclotomic_eq_pow_sub (g : ℕ) (hg : 0 < g) (A B : ℤ) (hB : B ≠ 0) :
    ∏ d ∈ g.divisors, homogCyclotomic d A B = A ^ g - B ^ g := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  have hcongr : ∀ d ∈ g.divisors,
      (homogCyclotomic d A B : ℂ) =
        (B : ℂ) ^ Nat.totient d * (Polynomial.cyclotomic d ℂ).eval ((A : ℂ) / (B : ℂ)) :=
    fun d _ => homogCyclotomic_cast_complex d A B hB'
  rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Nat.sum_totient g]
  have hprod : ∏ d ∈ g.divisors, (Polynomial.cyclotomic d ℂ).eval ((A : ℂ) / (B : ℂ)) =
      ((A : ℂ) / (B : ℂ)) ^ g - 1 := by
    rw [← Polynomial.eval_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hg ℂ]
    simp
  rw [hprod, div_pow]
  field_simp [hB']

theorem homogCyclotomic_dvd_geom_sum {g d : ℕ} (hg : 0 < g) (hd : d ∈ g.divisors) (hd1 : d ≠ 1)
    (A B : ℤ) (hB : 0 < B) (hAB : B < A) :
    homogCyclotomic d A B ∣ ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val := by
  have hprod := prod_homogCyclotomic_eq_pow_sub g hg A B hB.ne'
  have h1mem : 1 ∈ g.divisors := Nat.one_mem_divisors.mpr hg.ne'
  rw [← Finset.mul_prod_erase _ _ h1mem, homogCyclotomic_one] at hprod
  have hgeom := gBlockSum_const g A B 1
  simp only [gBlockSum, mul_one, one_mul] at hgeom
  have hEq : (A - B) * ∏ e ∈ g.divisors.erase 1, homogCyclotomic e A B =
      (A - B) * ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val := by
    rw [hprod, hgeom]
  have hcancel : ∏ e ∈ g.divisors.erase 1, homogCyclotomic e A B =
      ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val :=
    mul_left_cancel₀ (by omega : A - B ≠ 0) hEq
  rw [← hcancel]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hd1, hd⟩)

/-- **Strike 3 (Exact Cyclotomic Lower Bound):** For EVERY `d ≥ 2` and ALL integers `0 < B < A`,
`(A * B)^φ(d) < Φ_d(A, B)^2`!
Proof via the exact identity `|x - μ|² - x|1 - μ|² = (x - 1)² > 0` for every primitive `d`-th
root of unity `μ ∈ ℂ`, avoiding any dependence on `Re μ`. -/
theorem homogCyclotomic_lower_bound_sq {d : ℕ} (hd : 2 ≤ d) {A B : ℤ}
    (hB : 0 < B) (hAB : B < A) :
    (A * B) ^ Nat.totient d < (homogCyclotomic d A B) ^ 2 := by
  have hd_pos : 0 < d := by omega
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hA_pos : (0 : ℝ) < A := by exact_mod_cast (hB.trans hAB)
  have hAB_real : (B : ℝ) < (A : ℝ) := by exact_mod_cast hAB
  set x : ℝ := (A : ℝ) / (B : ℝ)
  have hx_gt : 1 < x := (one_lt_div hB_pos).mpr hAB_real
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt
  have hB_ne : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hsplit : Polynomial.cyclotomic d ℂ =
      ∏ μ ∈ primitiveRoots d ℂ, (Polynomial.X - Polynomial.C μ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
      (Complex.isPrimitiveRoot_exp d hd_pos.ne')
  have hcard : (primitiveRoots d ℂ).card = Nat.totient d :=
    (Complex.isPrimitiveRoot_exp d hd_pos.ne').card_primitiveRoots
  have hne_empty : (primitiveRoots d ℂ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hphi : 0 < Nat.totient d := Nat.totient_pos.mpr hd_pos
    rw [hemp, Finset.card_empty] at hcard
    omega
  -- Pointwise norm-squared comparison on each primitive root μ: x * ‖1 - μ‖^2 < ‖x - μ‖^2
  have hpt : ∀ μ ∈ primitiveRoots d ℂ,
      x * ‖(1 : ℂ) - μ‖ ^ 2 < ‖(x : ℂ) - μ‖ ^ 2 := by
    intro μ hμ
    have hprim : IsPrimitiveRoot μ d := (mem_primitiveRoots hd_pos).mp hμ
    have hnorm1 : ‖μ‖ = 1 := hprim.norm'_eq_one hd_pos.ne'
    have hsq1 : ‖(x : ℂ) - μ‖ ^ 2 = x ^ 2 - 2 * x * μ.re + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((x : ℂ) - μ).re = x - μ.re := by simp
      have him : ((x : ℂ) - μ).im = -μ.im := by simp
      have hmu_sq : μ.re * μ.re + μ.im * μ.im = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hnorm1
        rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
        exact this
      rw [hre, him]
      nlinarith
    have hsq2 : ‖(1 : ℂ) - μ‖ ^ 2 = 2 - 2 * μ.re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 : ℂ) - μ).re = 1 - μ.re := by simp
      have him : ((1 : ℂ) - μ).im = -μ.im := by simp
      have hmu_sq : μ.re * μ.re + μ.im * μ.im = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hnorm1
        rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
        exact this
      rw [hre, him]
      nlinarith
    rw [hsq1, hsq2]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx_gt)]
  -- Product over all primitive d-th roots
  have hpos_lhs : ∀ μ ∈ primitiveRoots d ℂ, 0 < x * ‖(1 : ℂ) - μ‖ ^ 2 := by
    intro μ hμ
    have hprim : IsPrimitiveRoot μ d := (mem_primitiveRoots hd_pos).mp hμ
    have hne1 : μ ≠ 1 := by
      intro h1
      rw [h1] at hprim
      have := hprim.eq_orderOf
      rw [orderOf_one] at this
      omega
    have hsub_ne : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr hne1.symm
    have hnorm_pos : 0 < ‖(1 : ℂ) - μ‖ := norm_pos_iff.mpr hsub_ne
    positivity
  have hprod_lt :
      ∏ μ ∈ primitiveRoots d ℂ, (x * ‖(1 : ℂ) - μ‖ ^ 2) <
        ∏ μ ∈ primitiveRoots d ℂ, ‖(x : ℂ) - μ‖ ^ 2 := by
    have hgen : ∀ (s : Finset ℂ), s.Nonempty →
        (∀ μ ∈ s, 0 < x * ‖(1 : ℂ) - μ‖ ^ 2) →
        (∀ μ ∈ s, x * ‖(1 : ℂ) - μ‖ ^ 2 < ‖(x : ℂ) - μ‖ ^ 2) →
        ∏ μ ∈ s, (x * ‖(1 : ℂ) - μ‖ ^ 2) < ∏ μ ∈ s, ‖(x : ℂ) - μ‖ ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs (by simp)
      | insert a s ha ih =>
        intro _ hfp hlt
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hfa : 0 < x * ‖(1 : ℂ) - a‖ ^ 2 := hfp a (Finset.mem_insert_self a s)
        have hga : x * ‖(1 : ℂ) - a‖ ^ 2 < ‖(x : ℂ) - a‖ ^ 2 := hlt a (Finset.mem_insert_self a s)
        by_cases hse : s.Nonempty
        · have hfs : 0 < ∏ μ ∈ s, (x * ‖(1 : ℂ) - μ‖ ^ 2) :=
            Finset.prod_pos fun μ hμ => hfp μ (Finset.mem_insert_of_mem hμ)
          have hgs := ih hse (fun μ hμ => hfp μ (Finset.mem_insert_of_mem hμ))
            (fun μ hμ => hlt μ (Finset.mem_insert_of_mem hμ))
          exact mul_lt_mul'' hga hgs hfa.le hfs.le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
          simpa using hga
    exact hgen (primitiveRoots d ℂ) hne_empty hpos_lhs hpt
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard] at hprod_lt
  have heval_x : ∏ μ ∈ primitiveRoots d ℂ, ‖(x : ℂ) - μ‖ ^ 2 =
      ‖(Polynomial.cyclotomic d ℂ).eval (x : ℂ)‖ ^ 2 := by
    rw [hsplit, Polynomial.eval_prod, norm_prod, Finset.prod_pow]
    simp
  have heval_1 : ∏ μ ∈ primitiveRoots d ℂ, ‖(1 : ℂ) - μ‖ ^ 2 =
      ‖(Polynomial.cyclotomic d ℂ).eval 1‖ ^ 2 := by
    rw [hsplit, Polynomial.eval_prod, norm_prod, Finset.prod_pow]
    simp
  rw [heval_x, heval_1] at hprod_lt
  -- Φ_d(1) is a nonzero integer, so ‖Φ_d(1)‖ ≥ 1
  have hone_ne : (Polynomial.cyclotomic d ℤ).eval 1 ≠ 0 := by
    intro hzero
    have hzeroC : (Polynomial.cyclotomic d ℂ).eval 1 = 0 := by
      have hmap := Polynomial.map_cyclotomic_int d ℂ
      rw [← hmap, ← Polynomial.eval₂_eq_eval_map]
      simpa [Polynomial.eval₂_at_one, Polynomial.eval_one] using
        congrArg (Int.cast (R := ℂ)) hzero
    rw [hsplit, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hzeroC
    obtain ⟨μ, hμ, hμ1⟩ := hzeroC
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hμ1
    have hprim : IsPrimitiveRoot μ d := (mem_primitiveRoots hd_pos).mp hμ
    rw [← hμ1] at hprim
    have := hprim.eq_orderOf
    rw [orderOf_one] at this
    omega
  have hone_ge : (1 : ℝ) ≤ ‖(Polynomial.cyclotomic d ℂ).eval 1‖ ^ 2 := by
    have hcast : (Polynomial.cyclotomic d ℂ).eval 1 =
        (((Polynomial.cyclotomic d ℤ).eval 1 : ℤ) : ℂ) := by
      have hmap := Polynomial.map_cyclotomic_int d ℂ
      rw [← hmap, ← Polynomial.eval₂_eq_eval_map]
      simp [Polynomial.eval₂_at_one]
    rw [hcast, Complex.norm_intCast]
    have habs : (1 : ℤ) ≤ |(Polynomial.cyclotomic d ℤ).eval 1| := Int.one_le_abs hone_ne
    have habsR : (1 : ℝ) ≤ |(((Polynomial.cyclotomic d ℤ).eval 1 : ℤ) : ℝ)| := by
      exact_mod_cast habs
    nlinarith
  have hx_lt : x ^ Nat.totient d < ‖(Polynomial.cyclotomic d ℂ).eval (x : ℂ)‖ ^ 2 := by
    calc x ^ Nat.totient d = x ^ Nat.totient d * 1 := (mul_one _).symm
      _ ≤ x ^ Nat.totient d * ‖(Polynomial.cyclotomic d ℂ).eval 1‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hone_ge (by positivity)
      _ < ‖(Polynomial.cyclotomic d ℂ).eval (x : ℂ)‖ ^ 2 := hprod_lt
  -- Multiply by B^(2 * φ(d)) to obtain ((A * B)^φ(d) : ℝ) < (homogCyclotomic d A B : ℝ)^2
  have hcast_eq : (homogCyclotomic d A B : ℂ) =
      (B : ℂ) ^ Nat.totient d * (Polynomial.cyclotomic d ℂ).eval (x : ℂ) := by
    have hxC : (x : ℂ) = (A : ℂ) / (B : ℂ) := by
      dsimp [x]
      push_cast
      rfl
    rw [hxC]
    exact homogCyclotomic_cast_complex d A B hB_ne
  have hnorm_homog : ((homogCyclotomic d A B : ℝ) ^ 2) =
      ((B : ℝ) ^ Nat.totient d) ^ 2 * ‖(Polynomial.cyclotomic d ℂ).eval (x : ℂ)‖ ^ 2 := by
    have h1 : ‖(homogCyclotomic d A B : ℂ)‖ =
        ‖(B : ℂ) ^ Nat.totient d‖ * ‖(Polynomial.cyclotomic d ℂ).eval (x : ℂ)‖ := by
      rw [hcast_eq, norm_mul]
    have h2 : ‖(homogCyclotomic d A B : ℂ)‖ ^ 2 = (homogCyclotomic d A B : ℝ) ^ 2 := by
      rw [Complex.norm_intCast, sq_abs]
    have h3 : ‖(B : ℂ) ^ Nat.totient d‖ = (B : ℝ) ^ Nat.totient d := by
      rw [norm_pow, Complex.norm_intCast, abs_of_pos hB_pos]
    rw [← h2, h1, h3, mul_pow]
  have hreal_lt : (((A * B) ^ Nat.totient d : ℤ) : ℝ) < ((homogCyclotomic d A B) ^ 2 : ℤ) := by
    push_cast
    rw [hnorm_homog]
    have hlhs : ((A : ℝ) * (B : ℝ)) ^ Nat.totient d =
        ((B : ℝ) ^ Nat.totient d) ^ 2 * x ^ Nat.totient d := by
      dsimp [x]
      rw [div_pow, mul_pow]
      field_simp [hB_pos.ne']
    rw [hlhs]
    exact mul_lt_mul_of_pos_left hx_lt (by positivity)
  exact_mod_cast hreal_lt

theorem homogCyclotomic_pos (d : ℕ) {A B : ℤ} (hB : 0 < B) (hAB : B < A) :
    0 < homogCyclotomic d A B := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hAB_real : (B : ℝ) < (A : ℝ) := by exact_mod_cast hAB
  have hx_gt : (1 : ℝ) < (A : ℝ) / (B : ℝ) := (one_lt_div hB_pos).mpr hAB_real
  have hpos_eval : 0 < (Polynomial.cyclotomic d ℝ).eval ((A : ℝ) / (B : ℝ)) :=
    Polynomial.cyclotomic_pos' d hx_gt
  have hcast : (homogCyclotomic d A B : ℝ) =
      (B : ℝ) ^ Nat.totient d * (Polynomial.cyclotomic d ℝ).eval ((A : ℝ) / (B : ℝ)) := by
    have hdeg : (Polynomial.cyclotomic d ℝ).natDegree = Nat.totient d :=
      Polynomial.natDegree_cyclotomic d ℝ
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hdeg (Nat.lt_succ_self _)),
      Finset.mul_sum]
    unfold homogCyclotomic
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ Nat.totient d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : (Polynomial.cyclotomic d ℝ).coeff i = ((Polynomial.cyclotomic d ℤ).coeff i : ℝ) := by
      have hmap := Polynomial.map_cyclotomic_int d ℝ
      rw [← hmap, Polynomial.coeff_map]
      rfl
    rw [hcoeff, div_pow]
    have hpow : (B : ℝ) ^ Nat.totient d = (B : ℝ) ^ (Nat.totient d - i) * (B : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [hpow]
    field_simp [hB_pos.ne']
  have hposR : (0 : ℝ) < (homogCyclotomic d A B : ℝ) := by
    rw [hcast]
    exact mul_pos (by positivity) hpos_eval
  exact_mod_cast hposR

private theorem two_le_totient_of_three_le {d : ℕ} (hd : 3 ≤ d) : 2 ≤ Nat.totient d := by
  have heven := Nat.totient_even (show 2 < d by omega)
  have hpos : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  rcases heven with ⟨m, hm⟩
  omega

/-- **Strike 3 (Block-CRT Range Wall — Full φ(d) Scaling):** For EVERY `k ≥ 1`, `3^k < 2^s`, and
EVERY cyclotomic index `d ≥ 3`,
`(2^k * ΔC(k, s))² * (2^s * 3^k)^(φ(d) - 2) < Φ_d(2^s, 3^k)²`. -/
theorem block_range_lt_cyclotomic {k s d : ℕ} (hD : 3 ^ k < 2 ^ s) (hd : 3 ≤ d) :
    ((2 ^ k * blockRangeWidth k s : ℤ) ^ 2) * ((2 ^ s * 3 ^ k : ℤ) ^ (Nat.totient d - 2)) <
      (homogCyclotomic d (2 ^ s) (3 ^ k)) ^ 2 := by
  have hks : k ≤ s := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ s < 2 ^ k := Nat.pow_lt_pow_right (by decide) hlt
    have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    omega
  have hphi2 : 2 ≤ Nat.totient d := two_le_totient_of_three_le hd
  have hwidth : (2 ^ k * blockRangeWidth k s : ℤ) < (2 ^ s * 3 ^ k : ℤ) := by
    exact_mod_cast blockRangeWidth_lt_ab_div_pow k s hks
  have hsq : ((2 ^ k * blockRangeWidth k s : ℤ) ^ 2) < (2 ^ s * 3 ^ k : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ 2 ^ k * blockRangeWidth k s := by positivity
    nlinarith
  have hcyc := homogCyclotomic_lower_bound_sq (d := d) (by omega)
    (A := (2 ^ s : ℤ)) (B := (3 ^ k : ℤ)) (by positivity) (by exact_mod_cast hD)
  have hpow : (2 ^ s * 3 ^ k : ℤ) ^ 2 * (2 ^ s * 3 ^ k : ℤ) ^ (Nat.totient d - 2) =
      (2 ^ s * 3 ^ k : ℤ) ^ Nat.totient d := by
    rw [← pow_add, Nat.add_sub_of_le hphi2]
  have hpos : (0 : ℤ) < (2 ^ s * 3 ^ k : ℤ) ^ (Nat.totient d - 2) := by positivity
  calc ((2 ^ k * blockRangeWidth k s : ℤ) ^ 2) * ((2 ^ s * 3 ^ k : ℤ) ^ (Nat.totient d - 2))
      < (2 ^ s * 3 ^ k : ℤ) ^ 2 * ((2 ^ s * 3 ^ k : ℤ) ^ (Nat.totient d - 2)) :=
        mul_lt_mul_of_pos_right hsq hpos
    _ = (2 ^ s * 3 ^ k : ℤ) ^ Nat.totient d := hpow
    _ < (homogCyclotomic d (2 ^ s) (3 ^ k)) ^ 2 := hcyc

/-- Linear corollary: `2^k * ΔC(k, s) < Φ_d(2^s, 3^k)` for ALL `k ≥ 1, 3^k < 2^s, d ≥ 3`. -/
theorem block_range_strictly_lt_cyclotomic {k s d : ℕ}
    (hD : 3 ^ k < 2 ^ s) (hd : 3 ≤ d) :
    (2 ^ k : ℤ) * (blockRangeWidth k s : ℤ) < homogCyclotomic d (2 ^ s) (3 ^ k) := by
  have hsq := block_range_lt_cyclotomic hD hd
  have h1 : (1 : ℤ) ≤ (2 ^ s * 3 ^ k : ℤ) ^ (Nat.totient d - 2) := by
    have h2 : (1 : ℤ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    exact one_le_pow₀ (by nlinarith)
  have hsq2 : ((2 ^ k * blockRangeWidth k s : ℤ) ^ 2) < (homogCyclotomic d (2 ^ s) (3 ^ k)) ^ 2 := by
    have hnn : (0 : ℤ) ≤ (2 ^ k * blockRangeWidth k s : ℤ) ^ 2 := sq_nonneg _
    nlinarith
  have hpos : 0 < homogCyclotomic d (2 ^ s) (3 ^ k) :=
    homogCyclotomic_pos d (by positivity) (by exact_mod_cast hD)
  nlinarith

private theorem isCoprime_homogCyclotomic_bases {g d : ℕ} (hg : 0 < g) (hd : d ∈ g.divisors)
    {A B : ℤ} (hB : B ≠ 0) (hcop : IsCoprime A B) :
    IsCoprime (homogCyclotomic d A B) A ∧ IsCoprime (homogCyclotomic d A B) B := by
  have hdvd : homogCyclotomic d A B ∣ A ^ g - B ^ g := by
    rw [← prod_homogCyclotomic_eq_pow_sub g hg A B hB]
    exact Finset.dvd_prod_of_mem _ hd
  have hcopA : IsCoprime (A ^ g - B ^ g) A := by
    have h1 : IsCoprime (-B ^ g) A := (hcop.symm.pow_left).neg_left
    have h2 : A ^ g - B ^ g = (-B ^ g) + A ^ (g - 1) * A := by
      have : A ^ g = A ^ (g - 1) * A := by
        conv_lhs => rw [← Nat.sub_add_cancel hg, pow_succ]
      linarith
    rw [h2]
    exact h1.add_mul_right_left (A ^ (g - 1))
  have hcopB : IsCoprime (A ^ g - B ^ g) B := by
    have h1 : IsCoprime (A ^ g) B := hcop.pow_left
    have h2 : A ^ g - B ^ g = A ^ g + (-B ^ (g - 1)) * B := by
      have : B ^ g = B ^ (g - 1) * B := by
        conv_lhs => rw [← Nat.sub_add_cancel hg, pow_succ]
      linarith
    rw [h2]
    exact h1.add_mul_right_left (-B ^ (g - 1))
  have of_dvd_left : ∀ {x y z : ℤ}, x ∣ y → IsCoprime y z → IsCoprime x z := by
    intro x y z ⟨q, hq⟩ ⟨a, b, hab⟩
    exact ⟨a * q, b, by rw [hq] at hab; linarith⟩
  exact ⟨of_dvd_left hdvd hcopA, of_dvd_left hdvd hcopB⟩

/-- **Strike 3 (Forced Single-Block Period Collapse):** For EVERY `g ≥ 3` and
EVERY `3^k < 2^s`, modifying ANY single block of a periodic `g`-block word can NEVER satisfy
`Φ_g(2^s, 3^k) ∣ C(a)` (hence can NEVER close a cycle modulo `2^(gs) - 3^(gk)`) unless the
perturbed block equals the baseline (`period collapse`). -/
theorem single_block_perturbation_collapses {g k s : ℕ} (hg : 3 ≤ g)
    (hD : 3 ^ k < 2 ^ s) (r₀ : Fin g) (b_base b_pert : Fin k → ℕ)
    (h_base : ValidBlock k s b_base) (h_pert : ValidBlock k s b_pert)
    (hdiv : homogCyclotomic g (2 ^ s) (3 ^ k) ∣
      gBlockSum g (2 ^ s) (3 ^ k)
        (fun r => if r = r₀ then (blockNum k b_pert : ℤ) else (blockNum k b_base : ℤ))) :
    blockNum k b_pert = blockNum k b_base := by
  set A : ℤ := 2 ^ s
  set B : ℤ := 3 ^ k
  set C₀ : ℤ := (blockNum k b_base : ℤ)
  set C₁ : ℤ := (blockNum k b_pert : ℤ)
  have hsum_split :
      gBlockSum g A B (fun r => if r = r₀ then C₁ else C₀) =
        C₀ * (∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val) +
          B ^ (g - 1 - r₀.val) * A ^ r₀.val * (C₁ - C₀) := by
    unfold gBlockSum
    rw [Finset.mul_sum]
    have hsplit : ∀ r : Fin g,
        B ^ (g - 1 - r.val) * A ^ r.val * (if r = r₀ then C₁ else C₀) =
          C₀ * (B ^ (g - 1 - r.val) * A ^ r.val) +
            if r = r₀ then B ^ (g - 1 - r.val) * A ^ r.val * (C₁ - C₀) else 0 := by
      intro r
      split_ifs <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum_split] at hdiv
  have hBA : B < A := by
    dsimp [A, B]
    exact_mod_cast hD
  have hdvd_base : homogCyclotomic g A B ∣ C₀ * ∑ r : Fin g, B ^ (g - 1 - r.val) * A ^ r.val :=
    dvd_mul_of_dvd_right
      (homogCyclotomic_dvd_geom_sum (by omega) (Nat.mem_divisors_self g (by omega)) (by omega)
        A B (by positivity) hBA)
      C₀
  have hdvd_pert : homogCyclotomic g A B ∣ B ^ (g - 1 - r₀.val) * A ^ r₀.val * (C₁ - C₀) :=
    (dvd_add_right hdvd_base).mp hdiv
  have hcopAB : IsCoprime A B := by
    have hnat : Nat.Coprime (2 ^ s) (3 ^ k) :=
      ((by decide : Nat.Coprime 2 3).pow_left s).pow_right k
    dsimp [A, B]
    exact_mod_cast hnat.isCoprime
  have ⟨hcopA, hcopB⟩ :=
    isCoprime_homogCyclotomic_bases (by omega) (Nat.mem_divisors_self g (by omega))
      (by positivity : B ≠ 0) hcopAB
  have hcop_wt : IsCoprime (homogCyclotomic g A B) (B ^ (g - 1 - r₀.val) * A ^ r₀.val) :=
    (hcopB.pow_right).mul_right (hcopA.pow_right)
  have hdvd_diff : homogCyclotomic g A B ∣ (C₁ - C₀) :=
    hcop_wt.dvd_of_dvd_mul_left hdvd_pert
  have hdiff_le : |C₁ - C₀| ≤ (blockRangeWidth k s : ℤ) := blockNum_diff_le h_pert h_base
  have hrange_lt : (blockRangeWidth k s : ℤ) < homogCyclotomic g A B := by
    have hlt := block_range_strictly_lt_cyclotomic hD hg
    have h2k : (1 : ℤ) ≤ (2 ^ k : ℤ) := one_le_pow₀ (by norm_num)
    have hnn : (0 : ℤ) ≤ blockRangeWidth k s := Nat.cast_nonneg _
    nlinarith
  have hzero : C₁ - C₀ = 0 := by
    by_contra hne
    have hpos_phi : 0 < homogCyclotomic g A B :=
      homogCyclotomic_pos g (by positivity) hBA
    rcases hdvd_diff with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hne hq
    have hq_ge : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
    have habs_eq : |C₁ - C₀| = homogCyclotomic g A B * |q| := by
      rw [hq, abs_mul, abs_of_pos hpos_phi]
    nlinarith
  have heq : (blockNum k b_pert : ℤ) = (blockNum k b_base : ℤ) := sub_eq_zero.mp hzero
  exact_mod_cast heq

/-- For `g = 2`, whenever `ΔC(k, s) < 2^s + 3^k`, ANY 2-block solution modulo `Φ_2(2^s, 3^k)`
is forced to satisfy `C_0 = C_1` (period collapse). -/
theorem two_block_forced_collapse {k s : ℕ}
    (hwidth : blockRangeWidth k s < 2 ^ s + 3 ^ k) (b₀ b₁ : Fin k → ℕ)
    (h₀ : ValidBlock k s b₀) (h₁ : ValidBlock k s b₁)
    (hdiv : ((2 ^ s + 3 ^ k : ℤ)) ∣
      gBlockSum 2 (2 ^ s) (3 ^ k) ![ (blockNum k b₀ : ℤ), (blockNum k b₁ : ℤ) ]) :
    blockNum k b₀ = blockNum k b₁ := by
  set A : ℤ := 2 ^ s
  set B : ℤ := 3 ^ k
  set C₀ : ℤ := (blockNum k b₀ : ℤ)
  set C₁ : ℤ := (blockNum k b₁ : ℤ)
  have hexp : gBlockSum 2 A B ![C₀, C₁] = (A + B) * C₀ + A * (C₁ - C₀) := by
    unfold gBlockSum
    simp [Fin.sum_univ_two]
    ring
  rw [hexp] at hdiv
  have hdvd_A : (A + B) ∣ A * (C₁ - C₀) :=
    (dvd_add_right (dvd_mul_right (A + B) C₀)).mp hdiv
  have hcopAB : IsCoprime A B := by
    have hnat : Nat.Coprime (2 ^ s) (3 ^ k) :=
      ((by decide : Nat.Coprime 2 3).pow_left s).pow_right k
    dsimp [A, B]
    exact_mod_cast hnat.isCoprime
  have hcop : IsCoprime (A + B) A := by
    have h1 : IsCoprime B A := hcopAB.symm
    have h2 : A + B = B + 1 * A := by ring
    rw [h2]
    exact h1.add_mul_right_left 1
  have hdvd_diff : (A + B) ∣ (C₁ - C₀) := hcop.dvd_of_dvd_mul_left hdvd_A
  have hdiff_le : |C₁ - C₀| ≤ (blockRangeWidth k s : ℤ) := blockNum_diff_le h₁ h₀
  have hlt : (blockRangeWidth k s : ℤ) < A + B := by
    dsimp [A, B]
    exact_mod_cast hwidth
  have hzero : C₁ - C₀ = 0 := by
    by_contra hne
    have hpos_ab : 0 < A + B := by positivity
    rcases hdvd_diff with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hne hq
    have hq_ge : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
    have habs_eq : |C₁ - C₀| = (A + B) * |q| := by
      rw [hq, abs_mul, abs_of_pos hpos_ab]
    nlinarith
  have heq : (blockNum k b₀ : ℤ) = (blockNum k b₁ : ℤ) := (sub_eq_zero.mp hzero).symm
  exact_mod_cast heq

/-- Concrete small positive base pairs `(k, s)` where 2-block CRT is provably trapped in period
collapse. -/
theorem small_pairs_two_block_collapse :
    blockRangeWidth 1 2 < 2 ^ 2 + 3 ^ 1 ∧
    blockRangeWidth 1 3 < 2 ^ 3 + 3 ^ 1 ∧
    blockRangeWidth 2 4 < 2 ^ 4 + 3 ^ 2 ∧
    blockRangeWidth 3 5 < 2 ^ 5 + 3 ^ 3 := by
  decide

end BlockCRTRangeWall

end Collatz.Wave11.RedTeam

/-! ## Axiom Audit (All Public Theorems & Lemmas) -/

#print axioms Collatz.Wave11.RedTeam.signedShortStep_natCast
#print axioms Collatz.Wave11.RedTeam.signedShortStep_iter_natCast
#print axioms Collatz.Wave11.RedTeam.perturbedChamberland_zero
#print axioms Collatz.Wave11.RedTeam.chamberland_hasDerivAt
#print axioms Collatz.Wave11.RedTeam.perturbedChamberland_hasDerivAt
#print axioms Collatz.Wave11.RedTeam.chamberland_deriv_eq
#print axioms Collatz.Wave11.RedTeam.perturbedChamberland_deriv_eq
#print axioms Collatz.Wave11.RedTeam.perturbedChamberland_eq_signedShortStep
#print axioms Collatz.Wave11.RedTeam.chamberland_eq_signedShortStep
#print axioms Collatz.Wave11.RedTeam.perturbedChamberland_iter_int
#print axioms Collatz.Wave11.RedTeam.chamberland_deriv_even_int
#print axioms Collatz.Wave11.RedTeam.chamberland_deriv_odd_int
#print axioms Collatz.Wave11.RedTeam.perturbedChamberland_deriv_even_int
#print axioms Collatz.Wave11.RedTeam.perturbedChamberland_deriv_odd_int
#print axioms Collatz.Wave11.RedTeam.chamberland_deriv_pos_on_even_unit_interval
#print axioms Collatz.Wave11.RedTeam.chamberland_deriv_neg_at_odd_half
#print axioms Collatz.Wave11.RedTeam.exists_two_critical_points_in_odd_interval
#print axioms Collatz.Wave11.RedTeam.infinitely_many_critical_points
#print axioms Collatz.Wave11.RedTeam.exists_two_critical_points_neg_interval
#print axioms Collatz.Wave11.RedTeam.iterate_hasDerivAt_along_orbit
#print axioms Collatz.Wave11.RedTeam.oddStepCount_le
#print axioms Collatz.Wave11.RedTeam.perturbed_orbit_deriv_formula
#print axioms Collatz.Wave11.RedTeam.chamberland_orbit_deriv_formula
#print axioms Collatz.Wave11.RedTeam.trivial_cycle_multiplier
#print axioms Collatz.Wave11.RedTeam.neg_one_cycle_multiplier
#print axioms Collatz.Wave11.RedTeam.neg_five_cycle_multiplier
#print axioms Collatz.Wave11.RedTeam.neg_seventeen_cycle_multiplier
#print axioms Collatz.Wave11.RedTeam.interpolation_multiplier_arbitrary
#print axioms Collatz.Wave11.RedTeam.perturbed_all_cycles_repelling
#print axioms Collatz.Wave11.RedTeam.perturbed_all_cycles_superattracting
#print axioms Collatz.Wave11.RedTeam.perturbed_fatou_julia_sign_reversal

#print axioms Collatz.Wave11.RedTeam.natRad_pos
#print axioms Collatz.Wave11.RedTeam.natRad_dvd
#print axioms Collatz.Wave11.RedTeam.natRad_le
#print axioms Collatz.Wave11.RedTeam.natRad_eq_self_of_squarefree
#print axioms Collatz.Wave11.RedTeam.natRad_mul_of_coprime
#print axioms Collatz.Wave11.RedTeam.natRad_pow
#print axioms Collatz.Wave11.RedTeam.natRad_prime
#print axioms Collatz.Wave11.RedTeam.collatz_triple_coprime
#print axioms Collatz.Wave11.RedTeam.natRad_collatz_triple
#print axioms Collatz.Wave11.RedTeam.cycle_equation_coprime_triple_collapse
#print axioms Collatz.Wave11.RedTeam.t8_denominator_lower_bound_ternary
#print axioms Collatz.Wave11.RedTeam.t8_denominator_lower_bound
#print axioms Collatz.Wave11.RedTeam.abc_radical_lower_bound
#print axioms Collatz.Wave11.RedTeam.abc_triple_weaker_than_t8
#print axioms Collatz.Wave11.RedTeam.t8_implies_abc_for_squarefree_collatz_triple
#print axioms Collatz.Wave11.RedTeam.abc_powerful_excess_bound

#print axioms Collatz.Wave11.RedTeam.blockMin_eq_sum
#print axioms Collatz.Wave11.RedTeam.blockRangeWidth_eq_sub
#print axioms Collatz.Wave11.RedTeam.blockNum_bounds
#print axioms Collatz.Wave11.RedTeam.blockNum_min_attained
#print axioms Collatz.Wave11.RedTeam.blockNum_max_attained
#print axioms Collatz.Wave11.RedTeam.blockNum_diff_le
#print axioms Collatz.Wave11.RedTeam.blockRangeWidth_lt_ab_div_pow
#print axioms Collatz.Wave11.RedTeam.gBlockSum_mod_sub
#print axioms Collatz.Wave11.RedTeam.gBlockSum_const
#print axioms Collatz.Wave11.RedTeam.homogCyclotomic_one
#print axioms Collatz.Wave11.RedTeam.homogCyclotomic_two
#print axioms Collatz.Wave11.RedTeam.prod_homogCyclotomic_eq_pow_sub
#print axioms Collatz.Wave11.RedTeam.homogCyclotomic_dvd_geom_sum
#print axioms Collatz.Wave11.RedTeam.homogCyclotomic_lower_bound_sq
#print axioms Collatz.Wave11.RedTeam.homogCyclotomic_pos
#print axioms Collatz.Wave11.RedTeam.block_range_lt_cyclotomic
#print axioms Collatz.Wave11.RedTeam.block_range_strictly_lt_cyclotomic
#print axioms Collatz.Wave11.RedTeam.single_block_perturbation_collapses
#print axioms Collatz.Wave11.RedTeam.two_block_forced_collapse
#print axioms Collatz.Wave11.RedTeam.small_pairs_two_block_collapse
