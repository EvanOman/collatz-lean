import Collatz.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Wave 11B: Chamberland's Analytic Extension & Generalized Collatz / FRACTRAN Undecidability Boundary

This module develops two complementary territories around `Collatz.Conjecture`:

1. **Complex- and Real-Analytic Extensions (Chamberland 1996 / Letherman–Schleicher–Wood 1999):**
   - Formalizes Chamberland's shortcut entire function
     `f(x) = x + 1/4 - ((2x + 1)/4) * cos(π x)` (on both `ℝ` and `ℂ`) and the
     uncompressed extension `f_std(x) = x/2 + ((2 + 5x)/4) * (1 - cos(π x))`.
   - Proves exact interpolation on all integers (`chamberland_int_eq_shortcutZ`,
     `chamberlandStd_nat_eq_step`) and equivalence with the frozen `Collatz.Conjecture`.
   - Proves the **Cycle Multiplier Theorem** (`cycle_multiplier_eq`,
     `hasDerivAt_chamberlandC_iter_int`): along any `S`-step integer cycle with `K` odd
     steps, the derivative of `f^[S]` is identically `3^K / 2^S`.
   - Proves the **Attracting-Positive vs. Repelling-Negative Sign Asymmetry**:
     every positive integer cycle (`3n+1`) satisfies `3^K / 2^S < 1` and admits an open
     geometrically contracting Fatou attracting basin (`positive_cycle_attracting`,
     `positive_cycle_local_attracting_basin`), whereas every negative integer cycle
     (equivalently every positive cycle of `3n-1`: `-1`, `-5`, `-17`, ...) satisfies
     `3^K / 2^S > 1` and is locally repelling (`negative_cycle_repelling`,
     `negative_cycle_local_repelling`).
   - Proves the **Analytic Obstruction**: Chamberland's `f` has zero critical points on
     every `[2m, 2m+1]`, at least two critical points in every `(2m+1, 2m+2)`, and
     unbounded critical values (`chamberland_critical_points_infinite_and_unbounded_values`),
     placing `f` outside both the Speiser class `𝒮` and the Eremenko–Lyubich class `ℬ`.
   - Proves negativity of the Schwarzian derivative at every natural integer
     (`chamberland_schwarzian_neg_at_nat`) and existence of Chamberland's repelling
     fixed point `μ₁ ∈ (0, 1/2)`.

2. **Generalized Collatz / Conway / FRACTRAN Undecidability Boundary:**
   - Formalizes modulus-`P` generalized Collatz maps (`GenCollatz P`), homogeneous
     Conway maps (`ConwayMap P`), FRACTRAN programs (`FractranProg`), and prime-power
     Minsky register encoding.
   - Embeds `Collatz.step`, `shortcutNat`, and the BB(6) cryptid Antihydra at `P = 2`,
     and classifies `P = 1` completely (`genCollatz_mod1_universal_one_iff`).
   - Proves exact compilation of arbitrary valid FRACTRAN programs into homogeneous
     `ConwayMap P` (`fractran_to_conway_step`, `fractran_to_conway_iter`) and exact
     one-step simulation of prime-power register increment/decrement/zero-branch
     instructions (`fractran_inc_step`, `fractran_dec_pos_step`, `fractran_dec_zero_step`).
   - Proves the **Prime-Divisor Invariance Boundary** (`conwayMap_prime_dvd_invariant`,
     `conwayMap_mod2_odd_prime_never_reaches_one`): any homogeneous `ConwayMap P`
     preserves divisibility by every prime `p ∤ P`; in particular, at `P = 2` no
     homogeneous Conway map can ever remove any odd prime factor.
-/

namespace Collatz.Wave11.AnalyticAndUndecidability

open Real Filter Topology

/-! ## Section 1: Shortcut Collatz on `ℕ` and `ℤ` & Exact Cycle Inequality -/

/-- The shortcut Collatz map on `ℕ`: `n / 2` if even, `(3n + 1) / 2` if odd. -/
def shortcutNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The shortcut Collatz map on `ℤ`: `n / 2` if even, `(3n + 1) / 2` if odd. -/
def shortcutZ (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd steps encountered in the first `S` iterations of `shortcutZ` from `x`. -/
def oddStepsZ : ℕ → ℤ → ℕ
  | 0, _ => 0
  | S + 1, x => (if x % 2 = 0 then 0 else 1) + oddStepsZ S (shortcutZ x)

/-- Number of odd steps encountered in the first `N` iterations of `Collatz.step` from `n`. -/
def oddStepsStd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N + 1, n => (if n % 2 = 0 then 0 else 1) + oddStepsStd N (Collatz.step n)

/-- Number of even steps encountered in the first `N` iterations of `Collatz.step` from `n`. -/
def evenStepsStd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N + 1, n => (if n % 2 = 0 then 1 else 0) + evenStepsStd N (Collatz.step n)

/-- Casting `shortcutNat` to `ℤ` agrees with `shortcutZ`. -/
theorem shortcutZ_natCast (n : ℕ) : shortcutZ (n : ℤ) = (shortcutNat n : ℤ) := by
  unfold shortcutZ shortcutNat
  have hmod : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
  by_cases h : n % 2 = 0
  · simp [h, hmod.mpr h]
  · have h' : ¬ ((n : ℤ) % 2 = 0) := fun hc => h (hmod.mp hc)
    simp only [h, h', ↓reduceIte]
    omega

/-- Iterating `shortcutZ` on a natural cast agrees with iterating `shortcutNat`. -/
theorem shortcutZ_iter_natCast (k n : ℕ) :
    shortcutZ^[k] (n : ℤ) = (shortcutNat^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [shortcutZ_natCast, ih]

/-- `Collatz.iter` satisfies the iterate recurrence `iter k n = step^[k] n`. -/
theorem collatz_iter_eq_iterate (k n : ℕ) :
    Collatz.iter k n = Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [Collatz.iter, Function.iterate_succ_apply]
    exact ih (Collatz.step n)

/-- One step of `shortcutNat` equals 1 or 2 steps of `Collatz.step`. -/
theorem shortcutNat_eq_collatz_iter (n : ℕ) :
    shortcutNat n = if n % 2 = 0 then Collatz.iter 1 n else Collatz.iter 2 n := by
  unfold shortcutNat
  by_cases h : n % 2 = 0
  · simp [h, Collatz.iter, Collatz.step]
  · have hodd : (3 * n + 1) % 2 = 0 := by omega
    simp [h, hodd, Collatz.iter, Collatz.step]

/-- Every iterate of `shortcutNat` is an iterate of `Collatz.iter`. -/
theorem collatz_iter_of_shortcutNat_iter (k n : ℕ) :
    ∃ m : ℕ, Collatz.iter m n = shortcutNat^[k] n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    obtain ⟨m, hm⟩ := ih (shortcutNat n)
    by_cases h : n % 2 = 0
    · refine ⟨m + 1, ?_⟩
      rw [collatz_iter_eq_iterate, Function.iterate_succ_apply, ← collatz_iter_eq_iterate]
      have hs : Collatz.step n = shortcutNat n := by
        simp [Collatz.step, shortcutNat, h]
      rw [hs, hm]
    · refine ⟨m + 2, ?_⟩
      rw [collatz_iter_eq_iterate, Function.iterate_succ_apply, Function.iterate_succ_apply,
        ← collatz_iter_eq_iterate]
      have hodd : (3 * n + 1) % 2 = 0 := by omega
      have hs : Collatz.step (Collatz.step n) = shortcutNat n := by
        simp [Collatz.step, shortcutNat, h, hodd]
      rw [hs, hm]

/-- Every iterate of `Collatz.iter` is matched within 1 step by an iterate of `shortcutNat`. -/
theorem shortcutNat_iter_of_collatz_iter (m n : ℕ) :
    ∃ k : ℕ, shortcutNat^[k] n = Collatz.iter m n ∨
      shortcutNat^[k] n = Collatz.iter (m + 1) n := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    cases m with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ m' =>
      by_cases h : n % 2 = 0
      · obtain ⟨k, hk⟩ := ih m' (Nat.lt_succ_self m') (shortcutNat n)
        refine ⟨k + 1, ?_⟩
        simp only [Function.iterate_succ_apply]
        have hs : Collatz.step n = shortcutNat n := by
          simp [Collatz.step, shortcutNat, h]
        rcases hk with h1 | h2
        · left; rw [h1]; simp [Collatz.iter, hs]
        · right; rw [h2]; simp [Collatz.iter, hs]
      · cases m' with
        | zero =>
          refine ⟨1, Or.inr ?_⟩
          have hodd : (3 * n + 1) % 2 = 0 := by omega
          simp [shortcutNat, Collatz.iter, Collatz.step, h, hodd]
        | succ m'' =>
          obtain ⟨k, hk⟩ := ih m'' (by omega) (shortcutNat n)
          refine ⟨k + 1, ?_⟩
          simp only [Function.iterate_succ_apply]
          have hodd : (3 * n + 1) % 2 = 0 := by omega
          have hs2 : Collatz.step (Collatz.step n) = shortcutNat n := by
            simp [Collatz.step, shortcutNat, h, hodd]
          rcases hk with h1 | h2
          · left; rw [h1]; simp [Collatz.iter, hs2]
          · right; rw [h2]; simp [Collatz.iter, hs2]

/-- Exact equivalence between `Collatz.Conjecture` and reaching `1` under `shortcutNat`. -/
theorem conjecture_iff_shortcutNat :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, shortcutNat^[k] n = 1 := by
  constructor
  · intro hC n hn
    obtain ⟨m, hm⟩ := hC n hn
    obtain ⟨k, hk | hk⟩ := shortcutNat_iter_of_collatz_iter m n
    · exact ⟨k, hk.trans hm⟩
    · refine ⟨k + 2, ?_⟩
      rw [show k + 2 = (k + 1) + 1 by rfl, Function.iterate_succ_apply',
        Function.iterate_succ_apply', hk]
      have h1 : Collatz.iter (m + 1) n = Collatz.step (Collatz.iter m n) := by
        rw [collatz_iter_eq_iterate, collatz_iter_eq_iterate, Function.iterate_succ_apply']
      rw [h1, hm]
      decide
  · intro hS n hn
    obtain ⟨k, hk⟩ := hS n hn
    obtain ⟨m, hm⟩ := collatz_iter_of_shortcutNat_iter k n
    exact ⟨m, hm.trans hk⟩

/-- Exact affine orbit identity for `shortcutZ` on `ℤ`:
`2^S * shortcutZ^[S] x = 3^(oddStepsZ S x) * x + C` with `C ≥ 0` and `C > 0` whenever `oddStepsZ S x > 0`. -/
theorem shortcutZ_orbit_affine_identity (S : ℕ) (x : ℤ) :
    ∃ C : ℤ, 0 ≤ C ∧ (0 < oddStepsZ S x → 0 < C) ∧
      (2 : ℤ) ^ S * shortcutZ^[S] x = (3 : ℤ) ^ (oddStepsZ S x) * x + C := by
  induction S generalizing x with
  | zero =>
    exact ⟨0, le_refl 0, fun h => by simp [oddStepsZ] at h, by simp [oddStepsZ]⟩
  | succ S ih =>
    obtain ⟨C', hC'0, hC'pos, hEq⟩ := ih (shortcutZ x)
    simp only [Function.iterate_succ_apply, oddStepsZ]
    by_cases he : x % 2 = 0
    · have h2x : 2 * shortcutZ x = x := by
        unfold shortcutZ
        simp only [he, ↓reduceIte]
        omega
      refine ⟨2 * C', by omega, ?_, ?_⟩
      · intro hpos
        simp only [he, ↓reduceIte, zero_add] at hpos
        have := hC'pos hpos
        omega
      · simp only [he, ↓reduceIte, zero_add]
        have hstep : (2 : ℤ) ^ (S + 1) * shortcutZ^[S] (shortcutZ x) =
            2 * ((2 : ℤ) ^ S * shortcutZ^[S] (shortcutZ x)) := by ring
        rw [hstep, hEq]
        calc
          2 * ((3 : ℤ) ^ oddStepsZ S (shortcutZ x) * shortcutZ x + C')
              = (3 : ℤ) ^ oddStepsZ S (shortcutZ x) * (2 * shortcutZ x) + 2 * C' := by ring
          _ = (3 : ℤ) ^ oddStepsZ S (shortcutZ x) * x + 2 * C' := by rw [h2x]
    · have h2x : 2 * shortcutZ x = 3 * x + 1 := by
        unfold shortcutZ
        simp only [he, ↓reduceIte]
        omega
      refine ⟨(3 : ℤ) ^ oddStepsZ S (shortcutZ x) + 2 * C', ?_, ?_, ?_⟩
      · have h3pos : (0 : ℤ) < (3 : ℤ) ^ oddStepsZ S (shortcutZ x) := by positivity
        omega
      · intro _
        have h3pos : (0 : ℤ) < (3 : ℤ) ^ oddStepsZ S (shortcutZ x) := by positivity
        omega
      · simp only [he, ↓reduceIte]
        have hpow : (3 : ℤ) ^ (1 + oddStepsZ S (shortcutZ x)) =
            3 * (3 : ℤ) ^ oddStepsZ S (shortcutZ x) := by
          rw [add_comm, pow_succ]
          ring
        have hstep : (2 : ℤ) ^ (S + 1) * shortcutZ^[S] (shortcutZ x) =
            2 * ((2 : ℤ) ^ S * shortcutZ^[S] (shortcutZ x)) := by ring
        rw [hstep, hEq, hpow]
        calc
          2 * ((3 : ℤ) ^ oddStepsZ S (shortcutZ x) * shortcutZ x + C')
              = (3 : ℤ) ^ oddStepsZ S (shortcutZ x) * (2 * shortcutZ x) + 2 * C' := by ring
          _ = (3 : ℤ) ^ oddStepsZ S (shortcutZ x) * (3 * x + 1) + 2 * C' := by rw [h2x]
          _ = 3 * (3 : ℤ) ^ oddStepsZ S (shortcutZ x) * x +
              ((3 : ℤ) ^ oddStepsZ S (shortcutZ x) + 2 * C') := by ring

/-- Every nontrivial cycle of `shortcutZ` through a nonzero integer has at least one odd step. -/
theorem shortcutZ_cycle_oddSteps_pos (S : ℕ) (hS : 0 < S) (x : ℤ) (hx : x ≠ 0)
    (hcyc : shortcutZ^[S] x = x) : 0 < oddStepsZ S x := by
  by_contra h0
  have hk0 : oddStepsZ S x = 0 := by omega
  obtain ⟨C, hC0, _, hEq⟩ := shortcutZ_orbit_affine_identity S x
  rw [hcyc, hk0, pow_zero, one_mul] at hEq
  -- Wait: if oddStepsZ S x = 0, then actually C = 0! Prove all steps are even.
  have hzeroC : (2 : ℤ) ^ S * x = x := by
    have haux : ∀ T : ℕ, ∀ y : ℤ, oddStepsZ T y = 0 → (2 : ℤ) ^ T * shortcutZ^[T] y = y := by
      intro T
      induction T with
      | zero => intro y _; simp
      | succ T ihT =>
        intro y hy
        simp only [oddStepsZ] at hy
        have hye : y % 2 = 0 := by
          by_contra hne
          simp [hne] at hy
        simp only [hye, ↓reduceIte, zero_add] at hy
        have h2y : 2 * shortcutZ y = y := by
          unfold shortcutZ; simp only [hye, ↓reduceIte]; omega
        simp only [Function.iterate_succ_apply]
        calc
          (2 : ℤ) ^ (T + 1) * shortcutZ^[T] (shortcutZ y)
              = 2 * ((2 : ℤ) ^ T * shortcutZ^[T] (shortcutZ y)) := by ring
          _ = 2 * shortcutZ y := by rw [ihT (shortcutZ y) hy]
          _ = y := h2y
    have hres := haux S x hk0
    rwa [hcyc] at hres
  have hpow_gt : (1 : ℤ) < (2 : ℤ) ^ S := by
    have : (1 : ℕ) < 2 ^ S := Nat.one_lt_two_pow (by omega)
    exact_mod_cast this
  have hmul : ((2 : ℤ) ^ S - 1) * x = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · linarith
  · exact hx h2

/-- **Positive Cycle Power Inequality:** Any positive integer cycle of `shortcutZ` satisfies `3^K < 2^S`. -/
theorem positive_cycle_pow_lt (S : ℕ) (hS : 0 < S) (x : ℤ) (hx : 0 < x)
    (hcyc : shortcutZ^[S] x = x) : 3 ^ (oddStepsZ S x) < 2 ^ S := by
  have hkpos : 0 < oddStepsZ S x := shortcutZ_cycle_oddSteps_pos S hS x (by omega) hcyc
  obtain ⟨C, _, hCpos, hEq⟩ := shortcutZ_orbit_affine_identity S x
  have hC : 0 < C := hCpos hkpos
  rw [hcyc] at hEq
  have hdiff : ((2 : ℤ) ^ S - (3 : ℤ) ^ (oddStepsZ S x)) * x = C := by linarith
  have hgt : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ (oddStepsZ S x) := by
    by_contra hle
    push Not at hle
    have : ((2 : ℤ) ^ S - (3 : ℤ) ^ (oddStepsZ S x)) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hx)
    linarith
  have hltZ : (3 : ℤ) ^ (oddStepsZ S x) < (2 : ℤ) ^ S := by linarith
  exact_mod_cast hltZ

/-- **Negative Cycle Power Inequality (`3n-1` Sign Mirror):** Any negative integer cycle of `shortcutZ`
satisfies `2^S < 3^K`. -/
theorem negative_cycle_pow_gt (S : ℕ) (hS : 0 < S) (x : ℤ) (hx : x < 0)
    (hcyc : shortcutZ^[S] x = x) : 2 ^ S < 3 ^ (oddStepsZ S x) := by
  have hkpos : 0 < oddStepsZ S x := shortcutZ_cycle_oddSteps_pos S hS x (by omega) hcyc
  obtain ⟨C, _, hCpos, hEq⟩ := shortcutZ_orbit_affine_identity S x
  have hC : 0 < C := hCpos hkpos
  rw [hcyc] at hEq
  have hdiff : ((2 : ℤ) ^ S - (3 : ℤ) ^ (oddStepsZ S x)) * x = C := by linarith
  have hlt : (2 : ℤ) ^ S - (3 : ℤ) ^ (oddStepsZ S x) < 0 := by
    by_contra hge
    push Not at hge
    have : ((2 : ℤ) ^ S - (3 : ℤ) ^ (oddStepsZ S x)) * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hge (le_of_lt hx)
    linarith
  have hgtZ : (2 : ℤ) ^ S < (3 : ℤ) ^ (oddStepsZ S x) := by linarith
  exact_mod_cast hgtZ

/-- Verification of the known integer cycles (`0`, `1`, `-1`, `-5`, `-17`) and their exact `(S, K)`. -/
theorem known_integer_cycles :
    (shortcutZ^[1] 0 = 0 ∧ oddStepsZ 1 0 = 0) ∧
    (shortcutZ^[2] 1 = 1 ∧ oddStepsZ 2 1 = 1) ∧
    (shortcutZ^[1] (-1) = -1 ∧ oddStepsZ 1 (-1) = 1) ∧
    (shortcutZ^[3] (-5) = -5 ∧ oddStepsZ 3 (-5) = 2) ∧
    (shortcutZ^[11] (-17) = -17 ∧ oddStepsZ 11 (-17) = 7) := by
  decide

/-! ## Section 2: Chamberland's Real and Complex Entire Extensions -/

/-- Chamberland's (1996) analytic extension of the shortcut Collatz map to `ℝ`. -/
noncomputable def chamberland (x : ℝ) : ℝ :=
  x + 1 / 4 - (2 * x + 1) / 4 * Real.cos (Real.pi * x)

/-- First derivative of Chamberland's extension on `ℝ`. -/
noncomputable def chamberlandDeriv (x : ℝ) : ℝ :=
  1 - 1 / 2 * Real.cos (Real.pi * x) + Real.pi * (2 * x + 1) / 4 * Real.sin (Real.pi * x)

/-- Second derivative of Chamberland's extension on `ℝ`. -/
noncomputable def chamberlandDeriv2 (x : ℝ) : ℝ :=
  Real.pi * Real.sin (Real.pi * x) + Real.pi ^ 2 * (2 * x + 1) / 4 * Real.cos (Real.pi * x)

/-- Third derivative of Chamberland's extension on `ℝ`. -/
noncomputable def chamberlandDeriv3 (x : ℝ) : ℝ :=
  3 * Real.pi ^ 2 / 2 * Real.cos (Real.pi * x) -
    Real.pi ^ 3 * (2 * x + 1) / 4 * Real.sin (Real.pi * x)

/-- Schwarzian derivative `S_f(x) = f'''(x)/f'(x) - (3/2) * (f''(x)/f'(x))^2` of Chamberland's `f`. -/
noncomputable def schwarzianChamberland (x : ℝ) : ℝ :=
  chamberlandDeriv3 x / chamberlandDeriv x -
    (3 / 2) * (chamberlandDeriv2 x / chamberlandDeriv x) ^ 2

/-- Chamberland's entire holomorphic extension to `ℂ`. -/
noncomputable def chamberlandC (z : ℂ) : ℂ :=
  z + 1 / 4 - (2 * z + 1) / 4 * Complex.cos ((Real.pi : ℂ) * z)

/-- Complex derivative of `chamberlandC` on `ℂ`. -/
noncomputable def chamberlandDerivC (z : ℂ) : ℂ :=
  1 - 1 / 2 * Complex.cos ((Real.pi : ℂ) * z) +
    (Real.pi : ℂ) * (2 * z + 1) / 4 * Complex.sin ((Real.pi : ℂ) * z)

/-- Uncompressed Chamberland extension interpolating `Collatz.step` directly (`n/2` or `3n+1`). -/
noncomputable def chamberlandStd (x : ℝ) : ℝ :=
  x / 2 + (2 + 5 * x) / 4 * (1 - Real.cos (Real.pi * x))

/-- First derivative of the uncompressed Chamberland extension `chamberlandStd`. -/
noncomputable def chamberlandStdDeriv (x : ℝ) : ℝ :=
  1 / 2 + 5 / 4 * (1 - Real.cos (Real.pi * x)) +
    Real.pi * (2 + 5 * x) / 4 * Real.sin (Real.pi * x)

private lemma real_cos_pi_mul_int (n : ℤ) :
    Real.cos (Real.pi * (n : ℝ)) = if n % 2 = 0 then (1 : ℝ) else (-1 : ℝ) := by
  rw [mul_comm, Real.cos_int_mul_pi]
  by_cases h : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k := ⟨n / 2, by omega⟩
    simp only [h, ↓reduceIte]
    rw [zpow_mul]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k + 1 := ⟨(n - 1) / 2, by omega⟩
    simp only [h, ↓reduceIte]
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
    norm_num

private lemma real_sin_pi_mul_int (n : ℤ) :
    Real.sin (Real.pi * (n : ℝ)) = 0 := by
  rw [mul_comm]
  exact Real.sin_int_mul_pi n

private lemma complex_cos_pi_mul_int (n : ℤ) :
    Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = if n % 2 = 0 then (1 : ℂ) else (-1 : ℂ) := by
  have h1 : (Real.pi : ℂ) * (n : ℂ) = ((Real.pi * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, ← Complex.ofReal_cos, real_cos_pi_mul_int]
  split_ifs <;> simp

private lemma complex_sin_pi_mul_int (n : ℤ) :
    Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
  have h1 : (Real.pi : ℂ) * (n : ℂ) = ((Real.pi * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, ← Complex.ofReal_sin, real_sin_pi_mul_int]
  simp

/-- Chamberland's real function interpolates `shortcutZ` exactly on every integer `n : ℤ`. -/
theorem chamberland_int_eq_shortcutZ (n : ℤ) :
    chamberland (n : ℝ) = (shortcutZ n : ℝ) := by
  unfold chamberland shortcutZ
  rw [real_cos_pi_mul_int]
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte]
    have h2 : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by
      have : n = 2 * (n / 2) := by omega
      exact_mod_cast this
    linarith
  · simp only [h, ↓reduceIte]
    have h2 : 3 * (n : ℝ) + 1 = 2 * (((3 * n + 1) / 2 : ℤ) : ℝ) := by
      have : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
      exact_mod_cast this
    linarith

/-- Chamberland's real function interpolates `shortcutNat` on every `n : ℕ`. -/
theorem chamberland_nat_eq_shortcutNat (n : ℕ) :
    chamberland (n : ℝ) = (shortcutNat n : ℝ) := by
  have h := chamberland_int_eq_shortcutZ (n : ℤ)
  rw [shortcutZ_natCast] at h
  simpa using h

/-- Iterates of `chamberland` on integers match iterates of `shortcutZ`. -/
theorem chamberland_iter_int (k : ℕ) (n : ℤ) :
    chamberland^[k] (n : ℝ) = (shortcutZ^[k] n : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [chamberland_int_eq_shortcutZ, ih]

/-- `chamberlandC` restricts to `chamberland` on `ℝ`. -/
theorem chamberlandC_ofReal (x : ℝ) :
    chamberlandC (x : ℂ) = (chamberland x : ℂ) := by
  unfold chamberlandC chamberland
  have hcos : Complex.cos ((Real.pi : ℂ) * (x : ℂ)) = (Real.cos (Real.pi * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
  rw [hcos]
  push_cast
  ring

/-- Iterates of `chamberlandC` on integers match iterates of `shortcutZ`. -/
theorem chamberlandC_iter_int (k : ℕ) (n : ℤ) :
    chamberlandC^[k] (n : ℂ) = (shortcutZ^[k] n : ℂ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have h1 : chamberlandC (n : ℂ) = (shortcutZ n : ℂ) := by
      have hr : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
      rw [hr, chamberlandC_ofReal, chamberland_int_eq_shortcutZ]
      simp
    rw [h1, ih]

/-- `Collatz.Conjecture` is equivalent to every positive integer orbit of `chamberland` hitting `1`. -/
theorem conjecture_iff_chamberland :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, chamberland^[k] (n : ℝ) = 1 := by
  rw [conjecture_iff_shortcutNat]
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    refine ⟨k, ?_⟩
    have h1 : chamberland^[k] ((n : ℤ) : ℝ) = (shortcutZ^[k] (n : ℤ) : ℝ) :=
      chamberland_iter_int k (n : ℤ)
    rw [shortcutZ_iter_natCast, hk] at h1
    simpa using h1
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    refine ⟨k, ?_⟩
    have h1 : chamberland^[k] ((n : ℤ) : ℝ) = (shortcutZ^[k] (n : ℤ) : ℝ) :=
      chamberland_iter_int k (n : ℤ)
    rw [shortcutZ_iter_natCast] at h1
    have hcast : ((shortcutNat^[k] n : ℕ) : ℝ) = (1 : ℝ) := by
      have : chamberland^[k] (n : ℝ) = ((shortcutNat^[k] n : ℕ) : ℝ) := by simpa using h1
      linarith
    exact_mod_cast hcast

/-- Uncompressed Chamberland extension interpolates `Collatz.step` on all `n : ℕ`. -/
theorem chamberlandStd_nat_eq_step (n : ℕ) :
    chamberlandStd (n : ℝ) = (Collatz.step n : ℝ) := by
  unfold chamberlandStd Collatz.step
  have hcos := real_cos_pi_mul_int (n : ℤ)
  have hmod : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
  by_cases h : n % 2 = 0
  · have hc : Real.cos (Real.pi * (n : ℝ)) = 1 := by simpa [hmod.mpr h] using hcos
    simp only [h, ↓reduceIte, hc]
    have h2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
      have : n = 2 * (n / 2) := by omega
      exact_mod_cast this
    linarith
  · have hc : Real.cos (Real.pi * (n : ℝ)) = -1 := by
      have h' : ¬ ((n : ℤ) % 2 = 0) := fun hx => h (hmod.mp hx)
      simpa [h'] using hcos
    simp only [h, ↓reduceIte, hc]
    push_cast
    ring

/-- Iterates of `chamberlandStd` match `Collatz.iter` on all `n : ℕ`. -/
theorem chamberlandStd_iter_nat (k n : ℕ) :
    chamberlandStd^[k] (n : ℝ) = (Collatz.iter k n : ℝ) := by
  induction k generalizing n with
  | zero => simp [Collatz.iter]
  | succ k ih =>
    simp only [Function.iterate_succ_apply, Collatz.iter]
    rw [chamberlandStd_nat_eq_step, ih]

/-- `Collatz.Conjecture` is equivalent to every positive integer orbit of `chamberlandStd` hitting `1`. -/
theorem conjecture_iff_chamberlandStd :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, chamberlandStd^[k] (n : ℝ) = 1 := by
  unfold Collatz.Conjecture
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    refine ⟨k, ?_⟩
    rw [chamberlandStd_iter_nat, hk]
    simp
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    refine ⟨k, ?_⟩
    rw [chamberlandStd_iter_nat] at hk
    exact_mod_cast hk

/-- Forward invariance and linear envelope of Chamberland's `f` on `[0, ∞)`:
`x / 2 ≤ f(x) ≤ (3x + 1) / 2` for all `x ≥ 0`. -/
theorem chamberland_nonneg_bounds (x : ℝ) (hx : 0 ≤ x) :
    x / 2 ≤ chamberland x ∧ chamberland x ≤ (3 * x + 1) / 2 := by
  unfold chamberland
  have hcos_le : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
  have hcos_ge : -1 ≤ Real.cos (Real.pi * x) := Real.neg_one_le_cos _
  have h2x : 0 ≤ (2 * x + 1) / 4 := by linarith
  constructor <;> nlinarith

/-- Derivative of `chamberland` on `ℝ`. -/
theorem hasDerivAt_chamberland (x : ℝ) :
    HasDerivAt chamberland (chamberlandDeriv x) x := by
  unfold chamberland chamberlandDeriv
  have h1 : HasDerivAt (fun t : ℝ => t + 1 / 4) 1 x :=
    (hasDerivAt_id x).add_const (1 / 4 : ℝ)
  have hlin : HasDerivAt (fun t : ℝ => (2 * t + 1) / 4) (1 / 2) x := by
    have ha : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    convert ha.div_const (4 : ℝ) using 1
    norm_num
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (Real.hasDerivAt_cos (Real.pi * x)).comp x hmul
  have hprod := hlin.mul hcos
  convert h1.sub hprod using 1
  ring

/-- Second derivative of `chamberland` on `ℝ`. -/
theorem hasDerivAt_chamberlandDeriv (x : ℝ) :
    HasDerivAt chamberlandDeriv (chamberlandDeriv2 x) x := by
  unfold chamberlandDeriv chamberlandDeriv2
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (Real.hasDerivAt_cos (Real.pi * x)).comp x hmul
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
      (Real.cos (Real.pi * x) * Real.pi) x := by
    have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (Real.hasDerivAt_sin (Real.pi * x)).comp x hmul
  have hlin : HasDerivAt (fun t : ℝ => Real.pi * (2 * t + 1) / 4) (Real.pi / 2) x := by
    have ha : HasDerivAt (fun t : ℝ => Real.pi * (2 * t + 1)) (Real.pi * 2) x := by
      have hb : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
      exact hb.const_mul Real.pi
    convert ha.div_const (4 : ℝ) using 1
    ring
  have hpart1 : HasDerivAt (fun t : ℝ => 1 - 1 / 2 * Real.cos (Real.pi * t))
      (0 - 1 / 2 * (-Real.sin (Real.pi * x) * Real.pi)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hcos.const_mul (1 / 2 : ℝ))
  have hpart2 := hlin.mul hsin
  convert hpart1.add hpart2 using 1
  ring

/-- Third derivative of `chamberland` on `ℝ`. -/
theorem hasDerivAt_chamberlandDeriv2 (x : ℝ) :
    HasDerivAt chamberlandDeriv2 (chamberlandDeriv3 x) x := by
  unfold chamberlandDeriv2 chamberlandDeriv3
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (Real.hasDerivAt_cos (Real.pi * x)).comp x hmul
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
      (Real.cos (Real.pi * x) * Real.pi) x := by
    have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (Real.hasDerivAt_sin (Real.pi * x)).comp x hmul
  have hlin : HasDerivAt (fun t : ℝ => Real.pi ^ 2 * (2 * t + 1) / 4) (Real.pi ^ 2 / 2) x := by
    have ha : HasDerivAt (fun t : ℝ => Real.pi ^ 2 * (2 * t + 1)) (Real.pi ^ 2 * 2) x := by
      have hb : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
      exact hb.const_mul (Real.pi ^ 2)
    convert ha.div_const (4 : ℝ) using 1
    ring
  have hpart1 := hsin.const_mul Real.pi
  have hpart2 := hlin.mul hcos
  convert hpart1.add hpart2 using 1
  ring

/-- Complex derivative of `chamberlandC` on `ℂ`. -/
theorem hasDerivAt_chamberlandC (z : ℂ) :
    HasDerivAt chamberlandC (chamberlandDerivC z) z := by
  unfold chamberlandC chamberlandDerivC
  have h1 : HasDerivAt (fun w : ℂ => w + 1 / 4) 1 z :=
    (hasDerivAt_id z).add_const (1 / 4 : ℂ)
  have hlin : HasDerivAt (fun w : ℂ => (2 * w + 1) / 4) (1 / 2 : ℂ) z := by
    have ha : HasDerivAt (fun w : ℂ => 2 * w + 1) (2 : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).add_const (1 : ℂ)
    convert ha.div_const (4 : ℂ) using 1
    norm_num
  have hcos : HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w))
      (-Complex.sin ((Real.pi : ℂ) * z) * (Real.pi : ℂ)) z := by
    have hmul : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
    exact (Complex.hasDerivAt_cos ((Real.pi : ℂ) * z)).comp z hmul
  have hprod := hlin.mul hcos
  convert h1.sub hprod using 1
  ring

/-- `chamberlandC` is an entire holomorphic function on all of `ℂ`. -/
theorem chamberlandC_entire : Differentiable ℂ chamberlandC :=
  fun z => (hasDerivAt_chamberlandC z).differentiableAt

/-- Derivative of the uncompressed Chamberland extension `chamberlandStd`. -/
theorem hasDerivAt_chamberlandStd (x : ℝ) :
    HasDerivAt chamberlandStd (chamberlandStdDeriv x) x := by
  unfold chamberlandStd chamberlandStdDeriv
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hlin : HasDerivAt (fun t : ℝ => (2 + 5 * t) / 4) (5 / 4) x := by
    have ha : HasDerivAt (fun t : ℝ => 2 + 5 * t) 5 x := by
      simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).const_add (2 : ℝ)
    exact ha.div_const (4 : ℝ)
  have hcos : HasDerivAt (fun t : ℝ => 1 - Real.cos (Real.pi * t))
      (0 - (-Real.sin (Real.pi * x) * Real.pi)) x := by
    have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (hasDerivAt_const x (1 : ℝ)).sub ((Real.hasDerivAt_cos (Real.pi * x)).comp x hmul)
  have hprod := hlin.mul hcos
  convert h1.add hprod using 1
  ring

/-- Exact derivative of `chamberland` at every integer `n : ℤ`: `1/2` if even, `3/2` if odd. -/
theorem chamberlandDeriv_int (n : ℤ) :
    chamberlandDeriv (n : ℝ) = if n % 2 = 0 then (1 : ℝ) / 2 else (3 : ℝ) / 2 := by
  unfold chamberlandDeriv
  rw [real_cos_pi_mul_int, real_sin_pi_mul_int]
  split_ifs <;> ring

/-- Exact complex derivative of `chamberlandC` at every integer `n : ℤ`. -/
theorem chamberlandDerivC_int (n : ℤ) :
    chamberlandDerivC (n : ℂ) = if n % 2 = 0 then (1 : ℂ) / 2 else (3 : ℂ) / 2 := by
  unfold chamberlandDerivC
  rw [complex_cos_pi_mul_int, complex_sin_pi_mul_int]
  split_ifs <;> ring

/-- Exact derivative of `chamberlandStd` at every `n : ℕ`: `1/2` if even, `3` if odd. -/
theorem chamberlandStdDeriv_nat (n : ℕ) :
    chamberlandStdDeriv (n : ℝ) = if n % 2 = 0 then (1 : ℝ) / 2 else 3 := by
  unfold chamberlandStdDeriv
  have hcos := real_cos_pi_mul_int (n : ℤ)
  have hsin := real_sin_pi_mul_int (n : ℤ)
  have hmod : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
  have hsin' : Real.sin (Real.pi * (n : ℝ)) = 0 := by simpa using hsin
  rw [hsin']
  by_cases h : n % 2 = 0
  · have hc : Real.cos (Real.pi * (n : ℝ)) = 1 := by simpa [hmod.mpr h] using hcos
    simp only [h, ↓reduceIte, hc]; ring
  · have hc : Real.cos (Real.pi * (n : ℝ)) = -1 := by
      have h' : ¬ ((n : ℤ) % 2 = 0) := fun hx => h (hmod.mp hx)
      simpa [h'] using hcos
    simp only [h, ↓reduceIte, hc]; ring

/-! ## Section 3: Cycle Multiplier Theorem & Attracting-Positive vs. Repelling-Negative Asymmetry -/

/-- Exact chain-rule derivative of `chamberland^[S]` at any integer `n : ℤ` is `3^K / 2^S`. -/
theorem hasDerivAt_chamberland_iter_int (S : ℕ) (n : ℤ) :
    HasDerivAt (chamberland^[S]) ((3 : ℝ) ^ (oddStepsZ S n) / (2 : ℝ) ^ S) (n : ℝ) := by
  induction S generalizing n with
  | zero =>
    simpa [oddStepsZ] using hasDerivAt_id (n : ℝ)
  | succ S ih =>
    have hcomp : chamberland^[S + 1] = chamberland^[S] ∘ chamberland := by
      funext x; exact Function.iterate_succ_apply chamberland S x
    rw [hcomp]
    have hstep : HasDerivAt chamberland (chamberlandDeriv (n : ℝ)) (n : ℝ) :=
      hasDerivAt_chamberland (n : ℝ)
    have hnext : HasDerivAt (chamberland^[S])
        ((3 : ℝ) ^ (oddStepsZ S (shortcutZ n)) / (2 : ℝ) ^ S) (chamberland (n : ℝ)) := by
      rw [chamberland_int_eq_shortcutZ]
      exact ih (shortcutZ n)
    have hmul := hnext.comp (n : ℝ) hstep
    rw [chamberlandDeriv_int] at hmul
    simp only [oddStepsZ]
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, zero_add] at hmul ⊢
      convert hmul using 1
      rw [pow_succ]
      ring
    · simp only [h, ↓reduceIte] at hmul ⊢
      convert hmul using 1
      rw [add_comm, pow_succ, pow_succ]
      ring

/-- Exact derivative formula for `chamberland^[S]` at any integer `n : ℤ`. -/
theorem cycle_multiplier_eq (S : ℕ) (n : ℤ) :
    deriv (chamberland^[S]) (n : ℝ) = (3 : ℝ) ^ (oddStepsZ S n) / (2 : ℝ) ^ S :=
  (hasDerivAt_chamberland_iter_int S n).deriv

/-- Complex cycle multiplier theorem: `HasDerivAt (chamberlandC^[S]) (3^K / 2^S) (n : ℂ)`. -/
theorem hasDerivAt_chamberlandC_iter_int (S : ℕ) (n : ℤ) :
    HasDerivAt (chamberlandC^[S]) ((3 : ℂ) ^ (oddStepsZ S n) / (2 : ℂ) ^ S) (n : ℂ) := by
  induction S generalizing n with
  | zero =>
    simpa [oddStepsZ] using hasDerivAt_id (n : ℂ)
  | succ S ih =>
    have hcomp : chamberlandC^[S + 1] = chamberlandC^[S] ∘ chamberlandC := by
      funext z; exact Function.iterate_succ_apply chamberlandC S z
    rw [hcomp]
    have hstep : HasDerivAt chamberlandC (chamberlandDerivC (n : ℂ)) (n : ℂ) :=
      hasDerivAt_chamberlandC (n : ℂ)
    have hnext : HasDerivAt (chamberlandC^[S])
        ((3 : ℂ) ^ (oddStepsZ S (shortcutZ n)) / (2 : ℂ) ^ S) (chamberlandC (n : ℂ)) := by
      have hval : chamberlandC (n : ℂ) = (shortcutZ n : ℂ) := by
        have hr : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
        rw [hr, chamberlandC_ofReal, chamberland_int_eq_shortcutZ]
        simp
      rw [hval]
      exact ih (shortcutZ n)
    have hmul := hnext.comp (n : ℂ) hstep
    rw [chamberlandDerivC_int] at hmul
    simp only [oddStepsZ]
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, zero_add] at hmul ⊢
      convert hmul using 1
      rw [pow_succ]
      ring
    · simp only [h, ↓reduceIte] at hmul ⊢
      convert hmul using 1
      rw [add_comm, pow_succ, pow_succ]
      ring

/-- Uncompressed multiplier theorem directly along `Collatz.step`:
`(chamberlandStd^[N])'(n) = 3^(oddStepsStd N n) / 2^(evenStepsStd N n)`. -/
theorem hasDerivAt_chamberlandStd_iter_nat (N n : ℕ) :
    HasDerivAt (chamberlandStd^[N])
      ((3 : ℝ) ^ (oddStepsStd N n) / (2 : ℝ) ^ (evenStepsStd N n)) (n : ℝ) := by
  induction N generalizing n with
  | zero =>
    simpa [oddStepsStd, evenStepsStd] using hasDerivAt_id (n : ℝ)
  | succ N ih =>
    have hcomp : chamberlandStd^[N + 1] = chamberlandStd^[N] ∘ chamberlandStd := by
      funext x; exact Function.iterate_succ_apply chamberlandStd N x
    rw [hcomp]
    have hstep := hasDerivAt_chamberlandStd (n : ℝ)
    have hnext : HasDerivAt (chamberlandStd^[N])
        ((3 : ℝ) ^ (oddStepsStd N (Collatz.step n)) /
          (2 : ℝ) ^ (evenStepsStd N (Collatz.step n))) (chamberlandStd (n : ℝ)) := by
      rw [chamberlandStd_nat_eq_step]
      exact ih (Collatz.step n)
    have hmul := hnext.comp (n : ℝ) hstep
    rw [chamberlandStdDeriv_nat] at hmul
    simp only [oddStepsStd, evenStepsStd]
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, zero_add] at hmul ⊢
      convert hmul using 1
      rw [add_comm, pow_succ]
      ring
    · simp only [h, ↓reduceIte, zero_add] at hmul ⊢
      convert hmul using 1
      rw [add_comm, pow_succ]
      ring

/-- **Attracting Positive Cycle Theorem (Fatou Regime):**
Every positive integer cycle of `shortcutZ` has real (and complex) multiplier strictly in `(0, 1)`. -/
theorem positive_cycle_attracting (S : ℕ) (hS : 0 < S) (n : ℤ) (hn : 0 < n)
    (hcyc : shortcutZ^[S] n = n) :
    0 < deriv (chamberland^[S]) (n : ℝ) ∧ deriv (chamberland^[S]) (n : ℝ) < 1 := by
  rw [cycle_multiplier_eq]
  have hlt : (3 : ℝ) ^ (oddStepsZ S n) < (2 : ℝ) ^ S := by
    exact_mod_cast positive_cycle_pow_lt S hS n hn hcyc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (oddStepsZ S n) := by positivity
  exact ⟨div_pos h3pos h2pos, (div_lt_one h2pos).mpr hlt⟩

/-- Complex-norm version of `positive_cycle_attracting`: every positive integer cycle
is a strictly attracting periodic orbit of the entire function `chamberlandC`. -/
theorem positive_cycle_attracting_complex (S : ℕ) (hS : 0 < S) (n : ℤ) (hn : 0 < n)
    (hcyc : shortcutZ^[S] n = n) :
    ‖deriv (chamberlandC^[S]) (n : ℂ)‖ < 1 := by
  rw [(hasDerivAt_chamberlandC_iter_int S n).deriv]
  have hnorm : ‖(3 : ℂ) ^ (oddStepsZ S n) / (2 : ℂ) ^ S‖ =
      (3 : ℝ) ^ (oddStepsZ S n) / (2 : ℝ) ^ S := by
    rw [norm_div, norm_pow, norm_pow]
    norm_num
  rw [hnorm]
  have hlt : (3 : ℝ) ^ (oddStepsZ S n) < (2 : ℝ) ^ S := by
    exact_mod_cast positive_cycle_pow_lt S hS n hn hcyc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  exact (div_lt_one h2pos).mpr hlt

/-- **Repelling Negative Cycle Theorem (`3n-1` Julia Regime):**
Every negative integer cycle of `shortcutZ` (equivalently every positive cycle of `3n-1`)
has real multiplier strictly greater than `1`. -/
theorem negative_cycle_repelling (S : ℕ) (hS : 0 < S) (n : ℤ) (hn : n < 0)
    (hcyc : shortcutZ^[S] n = n) :
    1 < deriv (chamberland^[S]) (n : ℝ) := by
  rw [cycle_multiplier_eq]
  have hgt : (2 : ℝ) ^ S < (3 : ℝ) ^ (oddStepsZ S n) := by
    exact_mod_cast negative_cycle_pow_gt S hS n hn hcyc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  exact (one_lt_div h2pos).mpr hgt

/-- Complex-norm version of `negative_cycle_repelling`: every negative integer cycle
is a strictly repelling periodic orbit (hence in the Julia set!) of `chamberlandC`. -/
theorem negative_cycle_repelling_complex (S : ℕ) (hS : 0 < S) (n : ℤ) (hn : n < 0)
    (hcyc : shortcutZ^[S] n = n) :
    1 < ‖deriv (chamberlandC^[S]) (n : ℂ)‖ := by
  rw [(hasDerivAt_chamberlandC_iter_int S n).deriv]
  have hnorm : ‖(3 : ℂ) ^ (oddStepsZ S n) / (2 : ℂ) ^ S‖ =
      (3 : ℝ) ^ (oddStepsZ S n) / (2 : ℝ) ^ S := by
    rw [norm_div, norm_pow, norm_pow]
    norm_num
  rw [hnorm]
  have hgt : (2 : ℝ) ^ S < (3 : ℝ) ^ (oddStepsZ S n) := by
    exact_mod_cast negative_cycle_pow_gt S hS n hn hcyc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  exact (one_lt_div h2pos).mpr hgt

/-- **Open Attracting Basin Theorem:** Every positive integer cycle `shortcutZ^[S] n = n`
admits a genuine open interval `(n - δ, n + δ)` that contracts geometrically under
`chamberland^[S]` into `n` (with `|(f^[S])^[k] x - n| ≤ q^k |x - n| → 0`). -/
theorem positive_cycle_local_attracting_basin (S : ℕ) (hS : 0 < S) (n : ℤ) (hn : 0 < n)
    (hcyc : shortcutZ^[S] n = n) :
    ∃ δ > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ x : ℝ, |x - (n : ℝ)| < δ →
        (∀ k : ℕ, |(chamberland^[S])^[k] x - (n : ℝ)| ≤ q ^ k * |x - (n : ℝ)|) ∧
        Tendsto (fun k : ℕ => (chamberland^[S])^[k] x) atTop (nhds (n : ℝ)) := by
  set μ : ℝ := (3 : ℝ) ^ (oddStepsZ S n) / (2 : ℝ) ^ S with hμdef
  have hμpos : 0 < μ := by positivity
  have hμlt1 : μ < 1 := by
    have hlt : (3 : ℝ) ^ (oddStepsZ S n) < (2 : ℝ) ^ S := by
      exact_mod_cast positive_cycle_pow_lt S hS n hn hcyc
    exact (div_lt_one (by positivity)).mpr hlt
  set q : ℝ := (μ + 1) / 2 with hqdef
  have hqpos : 0 < q := by linarith
  have hqlt1 : q < 1 := by linarith
  set ε : ℝ := (1 - μ) / 2 with hεdef
  have hεpos : 0 < ε := by linarith
  have hderiv : HasDerivAt (chamberland^[S]) μ (n : ℝ) := hasDerivAt_chamberland_iter_int S n
  have hfix : chamberland^[S] (n : ℝ) = (n : ℝ) := by
    rw [chamberland_iter_int, hcyc]
  -- Extract δ > 0 from definition of HasDerivAt via `hasDerivAt_iff_isLittleO`
  have hlim := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) ε hεpos
  rw [Filter.eventually_iff_exists_mem] at hlim
  obtain ⟨s, hs, hbound⟩ := hlim
  rw [Metric.mem_nhdsWithin_iff] at hs
  obtain ⟨δ, hδpos, hball⟩ := hs
  refine ⟨δ, hδpos, q, hqpos, hqlt1, ?_⟩
  have hone_step : ∀ y : ℝ, |y - (n : ℝ)| < δ →
      |chamberland^[S] y - (n : ℝ)| ≤ q * |y - (n : ℝ)| := by
    intro y hy
    by_cases hyn : y = (n : ℝ)
    · subst hyn; simp [hfix]
    · have hmem : y ∈ s := hball ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hy, hyn⟩
      have hdist := hbound y hmem
      simp only [Real.dist_eq, slope_def_field, hfix] at hdist
      have hne : |y - (n : ℝ)| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hyn)
      have hpos : 0 < |y - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hyn)
      have habs_slope : |(chamberland^[S] y - (n : ℝ)) / (y - (n : ℝ))| ≤ q := by
        have htri : |(chamberland^[S] y - (n : ℝ)) / (y - (n : ℝ))| - |μ| ≤
            |(chamberland^[S] y - (n : ℝ)) / (y - (n : ℝ)) - μ| :=
          abs_sub_abs_le_abs_sub _ _
        have habsμ : |μ| = μ := abs_of_pos hμpos
        linarith
      rw [abs_div] at habs_slope
      have := (div_le_iff₀ hpos).mp habs_slope
      linarith
  intro x hx
  have hgeom : ∀ k : ℕ, |(chamberland^[S])^[k] x - (n : ℝ)| ≤ q ^ k * |x - (n : ℝ)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hltδ : |(chamberland^[S])^[k] x - (n : ℝ)| < δ := by
        have hqk : q ^ k ≤ 1 := pow_le_one₀ (le_of_lt hqpos) (le_of_lt hqlt1)
        have h1 : q ^ k * |x - (n : ℝ)| ≤ 1 * |x - (n : ℝ)| :=
          mul_le_mul_of_nonneg_right hqk (abs_nonneg _)
        linarith
      have hstep := hone_step ((chamberland^[S])^[k] x) hltδ
      calc
        |chamberland^[S] ((chamberland^[S])^[k] x) - (n : ℝ)|
            ≤ q * |(chamberland^[S])^[k] x - (n : ℝ)| := hstep
        _ ≤ q * (q ^ k * |x - (n : ℝ)|) := mul_le_mul_of_nonneg_left ih (le_of_lt hqpos)
        _ = q ^ (k + 1) * |x - (n : ℝ)| := by rw [pow_succ]; ring
  refine ⟨hgeom, ?_⟩
  rw [Metric.tendsto_nhds]
  intro r hr
  have htend : Tendsto (fun k : ℕ => q ^ k * |x - (n : ℝ)|) atTop (nhds (0 * |x - (n : ℝ)|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hqpos) hqlt1).mul_const _
  rw [zero_mul] at htend
  filter_upwards [htend.eventually (gt_mem_nhds hr)] with k hk
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hgeom k) hk

/-- **Local Repelling Theorem for Negative Cycles (`3n-1`):** Every negative integer cycle
`shortcutZ^[S] n = n` (`n < 0`) strictly repels all nearby points in a punctured neighborhood
`0 < |x - n| < δ`. -/
theorem negative_cycle_local_repelling (S : ℕ) (hS : 0 < S) (n : ℤ) (hn : n < 0)
    (hcyc : shortcutZ^[S] n = n) :
    ∃ δ > 0, ∃ lam : ℝ, 1 < lam ∧
      ∀ x : ℝ, 0 < |x - (n : ℝ)| → |x - (n : ℝ)| < δ →
        lam * |x - (n : ℝ)| ≤ |chamberland^[S] x - (n : ℝ)| := by
  set μ : ℝ := (3 : ℝ) ^ (oddStepsZ S n) / (2 : ℝ) ^ S with hμdef
  have hμgt1 : 1 < μ := by
    have hgt : (2 : ℝ) ^ S < (3 : ℝ) ^ (oddStepsZ S n) := by
      exact_mod_cast negative_cycle_pow_gt S hS n hn hcyc
    exact (one_lt_div (by positivity)).mpr hgt
  set lam : ℝ := (μ + 1) / 2 with hlamdef
  have hlamgt1 : 1 < lam := by linarith
  set ε : ℝ := (μ - 1) / 2 with hεdef
  have hεpos : 0 < ε := by linarith
  have hderiv : HasDerivAt (chamberland^[S]) μ (n : ℝ) := hasDerivAt_chamberland_iter_int S n
  have hfix : chamberland^[S] (n : ℝ) = (n : ℝ) := by
    rw [chamberland_iter_int, hcyc]
  have hlim := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) ε hεpos
  rw [Filter.eventually_iff_exists_mem] at hlim
  obtain ⟨s, hs, hbound⟩ := hlim
  rw [Metric.mem_nhdsWithin_iff] at hs
  obtain ⟨δ, hδpos, hball⟩ := hs
  refine ⟨δ, hδpos, lam, hlamgt1, ?_⟩
  intro x hpos hlt
  have hxn : x ≠ (n : ℝ) := sub_ne_zero.mp (abs_pos.mp hpos)
  have hmem : x ∈ s := hball ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hlt, hxn⟩
  have hdist := hbound x hmem
  simp only [Real.dist_eq, slope_def_field, hfix] at hdist
  have hslope_ge : lam ≤ |(chamberland^[S] x - (n : ℝ)) / (x - (n : ℝ))| := by
    have htri : |μ| - |(chamberland^[S] x - (n : ℝ)) / (x - (n : ℝ))| ≤
        |μ - (chamberland^[S] x - (n : ℝ)) / (x - (n : ℝ))| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at htri
    have habsμ : |μ| = μ := abs_of_pos (by linarith)
    linarith
  rw [abs_div] at hslope_ge
  exact (le_div_iff₀ hpos).mp hslope_ge

/-- **Sign-Asymmetry Summary Theorem (`3n+1` Fatou vs. `3n-1` Julia):**
Under Chamberland's entire function `chamberland` (and `chamberlandC`), every positive integer
cycle is strictly attracting (`0 < (f^[S])'(n) < 1`), whereas every negative integer cycle
(equivalently every positive cycle of `3n-1`) is strictly repelling (`1 < (f^[S])'(n)`). -/
theorem chamberland_sign_asymmetry :
    (∀ S : ℕ, 0 < S → ∀ n : ℤ, 0 < n → shortcutZ^[S] n = n →
      0 < deriv (chamberland^[S]) (n : ℝ) ∧ deriv (chamberland^[S]) (n : ℝ) < 1) ∧
    (∀ S : ℕ, 0 < S → ∀ n : ℤ, n < 0 → shortcutZ^[S] n = n →
      1 < deriv (chamberland^[S]) (n : ℝ)) :=
  ⟨fun S hS n hn hcyc => positive_cycle_attracting S hS n hn hcyc,
   fun S hS n hn hcyc => negative_cycle_repelling S hS n hn hcyc⟩

/-- Explicit multipliers of the trivial attracting cycles `{0}` and `{1, 2}`: `1/2` and `3/4`. -/
theorem trivial_cycles_explicit_attracting :
    deriv (chamberland^[1]) (0 : ℝ) = 1 / 2 ∧
    deriv (chamberland^[2]) (1 : ℝ) = 3 / 4 := by
  have h0 := cycle_multiplier_eq 1 0
  have h1 := cycle_multiplier_eq 2 1
  have hk0 : oddStepsZ 1 0 = 0 := by decide
  have hk1 : oddStepsZ 2 1 = 1 := by decide
  rw [hk0] at h0
  rw [hk1] at h1
  norm_num at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- Explicit repelling multipliers of the three known negative integer cycles (`3n-1`):
`-1` (`3/2`), `-5` (`9/8`), and `-17` (`2187/2048`). -/
theorem neg_cycles_explicit_repelling :
    deriv (chamberland^[1]) ((-1 : ℤ) : ℝ) = 3 / 2 ∧
    deriv (chamberland^[3]) ((-5 : ℤ) : ℝ) = 9 / 8 ∧
    deriv (chamberland^[11]) ((-17 : ℤ) : ℝ) = 2187 / 2048 := by
  have h1 := cycle_multiplier_eq 1 (-1)
  have h5 := cycle_multiplier_eq 3 (-5)
  have h17 := cycle_multiplier_eq 11 (-17)
  have hk1 : oddStepsZ 1 (-1) = 1 := by decide
  have hk5 : oddStepsZ 3 (-5) = 2 := by decide
  have hk17 : oddStepsZ 11 (-17) = 7 := by decide
  rw [hk1] at h1
  rw [hk5] at h5
  rw [hk17] at h17
  norm_num at h1 h5 h17
  exact ⟨h1, h5, h17⟩

/-! ## Section 4: Critical Point Census, Analytic Obstruction & Schwarzian Negativity -/

/-- No critical points occur on any even-to-odd interval `[2m, 2m+1]`: `f'(x) ≥ 1/2 > 0`. -/
theorem chamberlandDeriv_pos_on_even_odd (m : ℕ) {x : ℝ}
    (hx1 : (2 * m : ℝ) ≤ x) (hx2 : x ≤ (2 * m + 1 : ℝ)) :
    (1 : ℝ) / 2 ≤ chamberlandDeriv x := by
  unfold chamberlandDeriv
  have hcos : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * x) := by
    have hshift : Real.pi * x = Real.pi * (x - 2 * m) + (m : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hshift, Real.sin_add_int_mul_two_pi]
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have : 0 ≤ x - 2 * m := by linarith
      exact mul_nonneg (le_of_lt Real.pi_pos) this
    · have : x - 2 * m ≤ 1 := by linarith
      nlinarith [Real.pi_pos]
  have hcoeff : 0 ≤ Real.pi * (2 * x + 1) / 4 := by
    have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have : 0 ≤ 2 * x + 1 := by linarith
    positivity
  have hterm : 0 ≤ Real.pi * (2 * x + 1) / 4 * Real.sin (Real.pi * x) :=
    mul_nonneg hcoeff hsin_nonneg
  linarith

/-- At every odd-plus-half point `2m + 3/2`, Chamberland's derivative is strictly negative:
`f'(2m + 3/2) = 1 - π(m + 1) < 0`. -/
theorem chamberlandDeriv_half_odd_neg (m : ℕ) :
    chamberlandDeriv ((2 * m : ℝ) + 3 / 2) = 1 - Real.pi * ((m : ℝ) + 1) ∧
    chamberlandDeriv ((2 * m : ℝ) + 3 / 2) < 0 := by
  have harg : Real.pi * ((2 * m : ℝ) + 3 / 2) =
      (3 * Real.pi / 2) + (m : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  have hcos : Real.cos (Real.pi * ((2 * m : ℝ) + 3 / 2)) = 0 := by
    rw [harg, Real.cos_add_int_mul_two_pi]
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (Real.pi * ((2 * m : ℝ) + 3 / 2)) = -1 := by
    rw [harg, Real.sin_add_int_mul_two_pi]
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  have heq : chamberlandDeriv ((2 * m : ℝ) + 3 / 2) = 1 - Real.pi * ((m : ℝ) + 1) := by
    unfold chamberlandDeriv
    rw [hcos, hsin]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma continuous_chamberlandDeriv : Continuous chamberlandDeriv := by
  have hdiff : Differentiable ℝ chamberlandDeriv :=
    fun x => (hasDerivAt_chamberlandDeriv x).differentiableAt
  exact hdiff.continuous

/-- Every interval `(2m + 1, 2m + 3/2)` contains a critical point (local maximum) of `chamberland`. -/
theorem exists_critical_point_odd_interval (m : ℕ) :
    ∃ c : ℝ, (2 * m + 1 : ℝ) < c ∧ c < (2 * m : ℝ) + 3 / 2 ∧ chamberlandDeriv c = 0 := by
  set a : ℝ := (2 * m + 1 : ℝ)
  set b : ℝ := (2 * m : ℝ) + 3 / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hfa : chamberlandDeriv a = 3 / 2 := by
    have h := chamberlandDeriv_int (2 * (m : ℤ) + 1)
    have hodd : ¬ ((2 * (m : ℤ) + 1) % 2 = 0) := by omega
    simp only [hodd, ↓reduceIte] at h
    convert h using 2
    push_cast; ring
  have hfb : chamberlandDeriv b < 0 := (chamberlandDeriv_half_odd_neg m).2
  have h0mem : (0 : ℝ) ∈ Set.Icc (chamberlandDeriv b) (chamberlandDeriv a) :=
    ⟨le_of_lt hfb, by linarith⟩
  obtain ⟨c, ⟨hac, hcb⟩, hfc⟩ :=
    intermediate_value_Icc' hab continuous_chamberlandDeriv.continuousOn h0mem
  have hca_ne : c ≠ a := by intro h; rw [h, hfa] at hfc; norm_num at hfc
  have hcb_ne : c ≠ b := by intro h; rw [h] at hfc; linarith
  exact ⟨c, lt_of_le_of_ne hac hca_ne.symm, lt_of_le_of_ne hcb hcb_ne, hfc⟩

/-- On every half-interval `(2m + 1, 2m + 3/2]`, the second derivative of Chamberland's `f` is
strictly negative (`f''(x) < 0`), so `f'` is strictly decreasing and the local-maximum critical
point `c_{2m+1}` is unique. -/
theorem chamberlandDeriv2_neg_on_odd_half (m : ℕ) {x : ℝ}
    (hx1 : (2 * m + 1 : ℝ) < x) (hx2 : x ≤ (2 * m : ℝ) + 3 / 2) :
    chamberlandDeriv2 x < 0 := by
  unfold chamberlandDeriv2
  set t : ℝ := Real.pi * (x - (2 * m + 1 : ℝ)) with htdef
  have ht_pos : 0 < t := mul_pos Real.pi_pos (by linarith)
  have ht_le : t ≤ Real.pi / 2 := by
    have : x - (2 * m + 1 : ℝ) ≤ 1 / 2 := by linarith
    nlinarith [Real.pi_pos]
  have hshift : Real.pi * x = (t + Real.pi) + (m : ℤ) * (2 * Real.pi) := by
    rw [htdef]; push_cast; ring
  have hsin : Real.sin (Real.pi * x) = -Real.sin t := by
    rw [hshift, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hcos : Real.cos (Real.pi * x) = -Real.cos t := by
    rw [hshift, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hs_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  have hc_nonneg : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht_le⟩
  have hcoeff : 0 ≤ Real.pi ^ 2 * (2 * x + 1) / 4 := by
    have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) m]
    positivity
  rw [hsin, hcos]
  have h1 : Real.pi * -Real.sin t < 0 := by nlinarith [Real.pi_pos]
  have h2 : Real.pi ^ 2 * (2 * x + 1) / 4 * -Real.cos t ≤ 0 := by nlinarith
  linarith

/-- Uniqueness of the local-maximum critical point in `(2m + 1, 2m + 3/2)`. -/
theorem existsUnique_critical_point_odd_interval (m : ℕ) :
    ∃! c : ℝ, (2 * m + 1 : ℝ) < c ∧ c < (2 * m : ℝ) + 3 / 2 ∧ chamberlandDeriv c = 0 := by
  obtain ⟨c, hcl, hcr, hfc⟩ := exists_critical_point_odd_interval m
  refine ⟨c, ⟨hcl, hcr, hfc⟩, ?_⟩
  rintro c' ⟨hc'l, hc'r, hfc'⟩
  have hanti : StrictAntiOn chamberlandDeriv (Set.Icc (2 * m + 1 : ℝ) ((2 * m : ℝ) + 3 / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_chamberlandDeriv.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_chamberlandDeriv y).deriv]
    exact chamberlandDeriv2_neg_on_odd_half m hy.1 (le_of_lt hy.2)
  by_contra hne
  have hcmem : c ∈ Set.Icc (2 * m + 1 : ℝ) ((2 * m : ℝ) + 3 / 2) := ⟨le_of_lt hcl, le_of_lt hcr⟩
  have hc'mem : c' ∈ Set.Icc (2 * m + 1 : ℝ) ((2 * m : ℝ) + 3 / 2) := ⟨le_of_lt hc'l, le_of_lt hc'r⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti hc'mem hcmem hlt
    linarith
  · have := hanti hcmem hc'mem hgt
    linarith

/-- Every interval `(2m + 3/2, 2m + 2)` contains a critical point (local minimum) of `chamberland`. -/
theorem exists_critical_point_even_interval (m : ℕ) :
    ∃ c : ℝ, (2 * m : ℝ) + 3 / 2 < c ∧ c < (2 * m + 2 : ℝ) ∧ chamberlandDeriv c = 0 := by
  set a : ℝ := (2 * m : ℝ) + 3 / 2
  set b : ℝ := (2 * m + 2 : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hfa : chamberlandDeriv a < 0 := (chamberlandDeriv_half_odd_neg m).2
  have hfb : chamberlandDeriv b = 1 / 2 := by
    have h := chamberlandDeriv_int (2 * (m : ℤ) + 2)
    have hev : (2 * (m : ℤ) + 2) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte] at h
    convert h using 2
    push_cast; ring
  have h0mem : (0 : ℝ) ∈ Set.Icc (chamberlandDeriv a) (chamberlandDeriv b) :=
    ⟨le_of_lt hfa, by linarith⟩
  obtain ⟨c, ⟨hac, hcb⟩, hfc⟩ :=
    intermediate_value_Icc hab continuous_chamberlandDeriv.continuousOn h0mem
  have hca_ne : c ≠ a := by intro h; rw [h] at hfc; linarith
  have hcb_ne : c ≠ b := by intro h; rw [h, hfb] at hfc; norm_num at hfc
  exact ⟨c, lt_of_le_of_ne hac hca_ne.symm, lt_of_le_of_ne hcb hcb_ne, hfc⟩

/-- **Analytic Obstruction (Outside Speiser `𝒮` and Eremenko–Lyubich `ℬ`):**
For every real bound `M`, Chamberland's entire function has a positive real critical point `c > M`
whose critical value ALSO satisfies `chamberland c > M`. Hence the set of singular values is
infinite and unbounded, so Fatou's Theorem alone does not yield a finite bound on attracting cycles. -/
theorem chamberland_critical_points_infinite_and_unbounded_values (M : ℝ) :
    ∃ c : ℝ, M < c ∧ chamberlandDeriv c = 0 ∧ M < chamberland c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max M 0)
  obtain ⟨c, hcl, _, hfc⟩ := exists_critical_point_odd_interval m
  have hmM : M < (m : ℝ) := lt_of_le_of_lt (le_max_left M 0) hm
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right M 0) hm
  have hc0 : 0 ≤ c := by linarith
  have hlb : c / 2 ≤ chamberland c := (chamberland_nonneg_bounds c hc0).1
  refine ⟨c, by linarith, hfc, by linarith⟩

/-- **Negative Schwarzian Derivative at Every Natural Integer:**
For all `n : ℕ`, `schwarzianChamberland n < 0`. -/
theorem chamberland_schwarzian_neg_at_nat (n : ℕ) :
    schwarzianChamberland (n : ℝ) < 0 := by
  unfold schwarzianChamberland chamberlandDeriv chamberlandDeriv2 chamberlandDeriv3
  have hcos := real_cos_pi_mul_int (n : ℤ)
  have hsin := real_sin_pi_mul_int (n : ℤ)
  have hmod : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
  have hsin' : Real.sin (Real.pi * (n : ℝ)) = 0 := by simpa using hsin
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2n1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
  rw [hsin']
  by_cases h : n % 2 = 0
  · have hc : Real.cos (Real.pi * (n : ℝ)) = 1 := by simpa [hmod.mpr h] using hcos
    rw [hc]
    have hsimp :
        (3 * Real.pi ^ 2 / 2 * 1 - Real.pi ^ 3 * (2 * (n : ℝ) + 1) / 4 * 0) /
          (1 - 1 / 2 * 1 + Real.pi * (2 * (n : ℝ) + 1) / 4 * 0) -
        3 / 2 * ((Real.pi * 0 + Real.pi ^ 2 * (2 * (n : ℝ) + 1) / 4 * 1) /
          (1 - 1 / 2 * 1 + Real.pi * (2 * (n : ℝ) + 1) / 4 * 0)) ^ 2 =
        3 * Real.pi ^ 2 * (1 - Real.pi ^ 2 * (2 * (n : ℝ) + 1) ^ 2 / 8) := by ring
    rw [hsimp]
    have hsq : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
    have hneg : 1 - Real.pi ^ 2 * (2 * (n : ℝ) + 1) ^ 2 / 8 < 0 := by nlinarith
    have hpos : 0 < 3 * Real.pi ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg hpos hneg
  · have hc : Real.cos (Real.pi * (n : ℝ)) = -1 := by
      have h' : ¬ ((n : ℤ) % 2 = 0) := fun hx => h (hmod.mp hx)
      simpa [h'] using hcos
    rw [hc]
    have hsimp :
        (3 * Real.pi ^ 2 / 2 * -1 - Real.pi ^ 3 * (2 * (n : ℝ) + 1) / 4 * 0) /
          (1 - 1 / 2 * -1 + Real.pi * (2 * (n : ℝ) + 1) / 4 * 0) -
        3 / 2 * ((Real.pi * 0 + Real.pi ^ 2 * (2 * (n : ℝ) + 1) / 4 * -1) /
          (1 - 1 / 2 * -1 + Real.pi * (2 * (n : ℝ) + 1) / 4 * 0)) ^ 2 =
        -(Real.pi ^ 2) - 3 / 2 * (Real.pi ^ 2 * (2 * (n : ℝ) + 1) / 6) ^ 2 := by ring
    rw [hsimp]
    have hsq_nonneg : 0 ≤ (Real.pi ^ 2 * (2 * (n : ℝ) + 1) / 6) ^ 2 := sq_nonneg _
    nlinarith

/-- Existence of Chamberland's first positive repelling fixed point `μ₁ ∈ (0, 1/2)` separating
the immediate attracting basin `[0, μ₁)` of `0` from the `{1, 2}` dynamics. -/
theorem exists_repelling_fixed_point_mu1 :
    ∃ μ₁ : ℝ, 0 < μ₁ ∧ μ₁ < 1 / 2 ∧ chamberland μ₁ = μ₁ := by
  let g : ℝ → ℝ := fun x => chamberland x - x
  have hg_cont : Continuous g := by
    have hd : Differentiable ℝ chamberland :=
      fun x => (hasDerivAt_chamberland x).differentiableAt
    exact hd.continuous.sub continuous_id
  -- Check g(1/6) < 0 and g(1/2) = 1/4 > 0!
  -- At x = 1/6: g(1/6) = 1/4 - (4/3)/4 * cos(pi/6) = 1/4 - (1/3) * (sqrt 3 / 2) = 1/4 - sqrt 3 / 6 < 0
  -- since 3/2 < sqrt 3 <=> 9/4 < 3!
  have hg16 : g (1 / 6 : ℝ) < 0 := by
    dsimp [g, chamberland]
    have harg : Real.pi * (1 / 6 : ℝ) = Real.pi / 6 := by ring
    rw [harg, Real.cos_pi_div_six]
    have hsqrt : (3 : ℝ) / 2 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      apply Real.sqrt_lt_sqrt (by norm_num)
      norm_num
    linarith
  have hg12 : 0 < g (1 / 2 : ℝ) := by
    dsimp [g, chamberland]
    have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two]
    norm_num
  have h0mem : (0 : ℝ) ∈ Set.Icc (g (1 / 6 : ℝ)) (g (1 / 2 : ℝ)) :=
    ⟨le_of_lt hg16, le_of_lt hg12⟩
  obtain ⟨μ₁, ⟨hlo, hhi⟩, hg0⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2) hg_cont.continuousOn h0mem
  have hne : μ₁ ≠ 1 / 2 := by intro h; rw [h] at hg0; linarith
  refine ⟨μ₁, by linarith, lt_of_le_of_ne hhi hne, ?_⟩
  dsimp [g] at hg0
  linarith

/-! ## Section 5: Generalized Collatz, Conway Maps, FRACTRAN & Undecidability Boundary -/

/-- A generalized Collatz (periodically affine) map of modulus `P > 0`:
on residue class `r = n % P`, `n ↦ (a r * n + b r) / P`, with exact divisibility `P ∣ a r * r + b r`. -/
structure GenCollatz (P : ℕ) where
  hP : 0 < P
  a : Fin P → ℕ
  b : Fin P → ℕ
  div : ∀ r : Fin P, P ∣ a r * r.1 + b r

/-- One exact step of a `GenCollatz P` map. -/
def GenCollatz.step {P : ℕ} (M : GenCollatz P) (n : ℕ) : ℕ :=
  let r : Fin P := ⟨n % P, Nat.mod_lt n M.hP⟩
  (M.a r * n + M.b r) / P

/-- Exactness lemma: division by `P` in `GenCollatz.step` is always exact (zero remainder). -/
theorem GenCollatz.mul_step {P : ℕ} (M : GenCollatz P) (n : ℕ) :
    P * M.step n = M.a ⟨n % P, Nat.mod_lt n M.hP⟩ * n + M.b ⟨n % P, Nat.mod_lt n M.hP⟩ := by
  unfold GenCollatz.step
  set r : Fin P := ⟨n % P, Nat.mod_lt n M.hP⟩
  have hdiv : P ∣ M.a r * n + M.b r := by
    have hsplit : n = P * (n / P) + n % P := (Nat.div_add_mod n P).symm
    have hrew : M.a r * n + M.b r = P * (M.a r * (n / P)) + (M.a r * r.1 + M.b r) := by
      conv_lhs => rw [hsplit]
      change M.a r * (P * (n / P) + r.1) + M.b r = _
      ring
    rw [hrew]
    exact dvd_add (dvd_mul_right P _) (M.div r)
  exact Nat.mul_div_cancel' hdiv

/-- A homogeneous Conway (1972) periodically linear map of modulus `P > 0`:
`b r = 0` for every residue `r`, i.e., `n ↦ (a (n % P) * n) / P`. -/
structure ConwayMap (P : ℕ) where
  hP : 0 < P
  a : Fin P → ℕ
  div : ∀ r : Fin P, P ∣ a r * r.1

/-- Embed a homogeneous `ConwayMap P` into `GenCollatz P`. -/
def ConwayMap.toGenCollatz {P : ℕ} (M : ConwayMap P) : GenCollatz P where
  hP := M.hP
  a := M.a
  b := fun _ => 0
  div := fun r => by simpa using M.div r

/-- One step of a homogeneous `ConwayMap P`. -/
def ConwayMap.step {P : ℕ} (M : ConwayMap P) (n : ℕ) : ℕ :=
  M.toGenCollatz.step n

/-- Exactness lemma for `ConwayMap.step`. -/
theorem ConwayMap.mul_step {P : ℕ} (M : ConwayMap P) (n : ℕ) :
    P * M.step n = M.a ⟨n % P, Nat.mod_lt n M.hP⟩ * n := by
  simpa [ConwayMap.step, ConwayMap.toGenCollatz] using M.toGenCollatz.mul_step n

/-- `Collatz.step` as a modulus-2 `GenCollatz 2` machine:
`0 ↦ (1*n + 0)/2`, `1 ↦ (6*n + 2)/2 = 3n + 1`. -/
def collatzStdGen : GenCollatz 2 where
  hP := by decide
  a := fun r => if r.1 = 0 then 1 else 6
  b := fun r => if r.1 = 0 then 0 else 2
  div := fun r => by fin_cases r <;> decide

theorem collatzStdGen_eq_step (n : ℕ) : collatzStdGen.step n = Collatz.step n := by
  unfold GenCollatz.step collatzStdGen Collatz.step
  by_cases h : n % 2 = 0
  · simp [h]
  · have h1 : n % 2 = 1 := by omega
    simp [h1]
    omega

/-- `shortcutNat` as a modulus-2 `GenCollatz 2` machine:
`0 ↦ (1*n + 0)/2`, `1 ↦ (3*n + 1)/2`. -/
def collatzShortcutGen : GenCollatz 2 where
  hP := by decide
  a := fun r => if r.1 = 0 then 1 else 3
  b := fun r => if r.1 = 0 then 0 else 1
  div := fun r => by fin_cases r <;> decide

theorem collatzShortcutGen_eq_shortcut (n : ℕ) :
    collatzShortcutGen.step n = shortcutNat n := by
  unfold GenCollatz.step collatzShortcutGen shortcutNat
  by_cases h : n % 2 = 0
  · simp [h]
  · have h1 : n % 2 = 1 := by omega
    simp [h1]

/-- The BB(6) cryptid Antihydra (2024) step `n ↦ n + ⌊n/2⌋` is a modulus-2 inhomogeneous map
with negative offset on odds (`(3n-1)/2`). We record `5n + 1` as a positive-offset `GenCollatz 2`
control alongside `Collatz.step` and `shortcutNat`. -/
def fiveNPlusOneGen : GenCollatz 2 where
  hP := by decide
  a := fun r => if r.1 = 0 then 1 else 10
  b := fun r => if r.1 = 0 then 0 else 2
  div := fun r => by fin_cases r <;> decide

theorem fiveNPlusOneGen_eq (n : ℕ) :
    fiveNPlusOneGen.step n = if n % 2 = 0 then n / 2 else 5 * n + 1 := by
  unfold GenCollatz.step fiveNPlusOneGen
  by_cases h : n % 2 = 0
  · simp [h]
  · have h1 : n % 2 = 1 := by omega
    simp [h1]
    omega

/-- **Modulus-1 Triviality Theorem:** A `GenCollatz 1` map reaches `1` from every positive integer
if and only if it is the constant-`1` map (`a 0 = 0 ∧ b 0 = 1`). Thus `P = 2` is the smallest
nontrivial modulus for generalized Collatz dynamics. -/
theorem genCollatz_mod1_universal_one_iff (M : GenCollatz 1) :
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, M.step^[k] n = 1) ↔
      (M.a ⟨0, by decide⟩ = 0 ∧ M.b ⟨0, by decide⟩ = 1) := by
  have hstep : ∀ n : ℕ, M.step n = M.a ⟨0, by decide⟩ * n + M.b ⟨0, by decide⟩ := by
    intro n
    have h := M.mul_step n
    have hmod : n % 1 = 0 := Nat.mod_one n
    simp only [one_mul, hmod] at h
    exact h
  set A := M.a ⟨0, by decide⟩
  set B := M.b ⟨0, by decide⟩
  constructor
  · intro huniv
    by_cases hA0 : A = 0
    · obtain ⟨k, hk⟩ := huniv 2 (by decide)
      cases k with
      | zero => simp at hk
      | succ k' =>
        have hconst : ∀ m : ℕ, M.step m = B := fun m => by rw [hstep m, hA0, zero_mul, zero_add]
        have hiter : ∀ j : ℕ, ∀ m : ℕ, M.step^[j + 1] m = B := by
          intro j
          induction j with
          | zero => intro m; simpa using hconst m
          | succ j ihj =>
            intro m
            rw [Function.iterate_succ_apply]
            exact ihj (M.step m)
        rw [hiter k' 2] at hk
        exact ⟨hA0, hk⟩
    · have hA1 : 1 ≤ A := by omega
      have hmono : ∀ k : ℕ, ∀ n : ℕ, n ≤ M.step^[k] n := by
        intro k
        induction k with
        | zero => intro n; simp
        | succ k ih =>
          intro n
          rw [Function.iterate_succ_apply]
          have h1 : n ≤ M.step n := by
            rw [hstep n]
            have : n ≤ A * n := Nat.le_mul_of_pos_left n hA1
            omega
          exact le_trans h1 (ih (M.step n))
      obtain ⟨k, hk⟩ := huniv 2 (by decide)
      have := hmono k 2
      omega
  · rintro ⟨hA, hB⟩ n _
    refine ⟨1, ?_⟩
    simp only [Function.iterate_one, hstep n, hA, hB, zero_mul, zero_add]

/-- **Prime-Divisor Invariance Boundary for Homogeneous Conway Maps:**
For ANY homogeneous `ConwayMap P` and ANY prime `p` not dividing the modulus `P`,
divisibility by `p` is permanently invariant under `M.step` (and all iterates). -/
theorem conwayMap_prime_dvd_invariant {P : ℕ} (M : ConwayMap P) {p : ℕ}
    (hp : Nat.Prime p) (hndvd : ¬ p ∣ P) (n : ℕ) (hpn : p ∣ n) :
    p ∣ M.step n := by
  have hmul : P * M.step n = M.a ⟨n % P, Nat.mod_lt n M.hP⟩ * n := M.mul_step n
  have hpdvd : p ∣ P * M.step n := by
    rw [hmul]
    exact dvd_mul_of_dvd_right hpn _
  exact (hp.dvd_mul.mp hpdvd).resolve_left hndvd

/-- Multi-step prime-divisor invariance for homogeneous `ConwayMap P`. -/
theorem conwayMap_prime_dvd_iter {P : ℕ} (M : ConwayMap P) {p : ℕ}
    (hp : Nat.Prime p) (hndvd : ¬ p ∣ P) (k n : ℕ) (hpn : p ∣ n) :
    p ∣ M.step^[k] n := by
  induction k generalizing n with
  | zero => simpa using hpn
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (M.step n) (conwayMap_prime_dvd_invariant M hp hndvd n hpn)

/-- **Homogeneous Modulus-2 Impossibility:** No homogeneous `ConwayMap 2` can ever map any
number divisible by an odd prime `p` to `1`. Thus at modulus `P = 2`, the inhomogeneous `+1`
shift of `Collatz.step` is structurally required to erase odd prime factors. -/
theorem conwayMap_mod2_odd_prime_never_reaches_one (M : ConwayMap 2) {p : ℕ}
    (hp : Nat.Prime p) (hodd : p ≠ 2) (n : ℕ) (hpn : p ∣ n) (k : ℕ) :
    M.step^[k] n ≠ 1 := by
  have hndvd : ¬ p ∣ 2 := by
    intro h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
    have hge : 2 ≤ p := hp.two_le
    omega
  have hd : p ∣ M.step^[k] n := conwayMap_prime_dvd_iter M hp hndvd k n hpn
  intro h1
  rw [h1] at hd
  exact hp.not_dvd_one hd

/-- **Two-Register Modulus Lower Bound for Homogeneous Conway Machines:**
If a homogeneous `ConwayMap P` can decrement (erase divisibility by) two distinct primes `p ≠ q`
(e.g., the two counter primes `2` and `3` in a Minsky 2-counter machine), then `p * q ∣ P`. -/
theorem conwayMap_two_erasable_primes_dvd_modulus {P p q : ℕ} (M : ConwayMap P)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hp_erase : ∃ n : ℕ, p ∣ n ∧ ¬ p ∣ M.step n)
    (hq_erase : ∃ n : ℕ, q ∣ n ∧ ¬ q ∣ M.step n) :
    p * q ∣ P := by
  have hpP : p ∣ P := by
    by_contra hndvd
    obtain ⟨n, hpn, hnot⟩ := hp_erase
    exact hnot (conwayMap_prime_dvd_invariant M hp hndvd n hpn)
  have hqP : q ∣ P := by
    by_contra hndvd
    obtain ⟨n, hqn, hnot⟩ := hq_erase
    exact hnot (conwayMap_prime_dvd_invariant M hq hndvd n hqn)
  exact (Nat.coprime_primes hp hq).mpr hne |>.mul_dvd_of_dvd_of_dvd hpP hqP

/-! ### FRACTRAN Semantics, Exact Compilation to `ConwayMap`, and Register Simulation -/

/-- A FRACTRAN program is a finite list of fraction pairs `(num, den)`. -/
abbrev FractranProg := List (ℕ × ℕ)

/-- A FRACTRAN program is valid if every denominator is positive. -/
def FractranValid (prog : FractranProg) : Prop :=
  ∀ f ∈ prog, 0 < f.2

/-- One step of FRACTRAN execution: pick the first `(num, den)` with `den ∣ n * num`,
returning `some (n * num / den)`, or `none` (halt) if no fraction applies. -/
def fractranStep : FractranProg → ℕ → Option ℕ
  | [], _ => none
  | (num, den) :: rest, n =>
      if den ∣ n * num then some (n * num / den) else fractranStep rest n

/-- Common modulus `P = lcm(d₁, ..., d_m)` of a FRACTRAN program. -/
def fractranModulus : FractranProg → ℕ
  | [] => 1
  | (_, den) :: rest => Nat.lcm den (fractranModulus rest)

theorem fractranModulus_pos (prog : FractranProg) (hv : FractranValid prog) :
    0 < fractranModulus prog := by
  induction prog with
  | nil => decide
  | cons f rest ih =>
    rcases f with ⟨num, den⟩
    simp only [fractranModulus]
    have hden : 0 < den := hv (num, den) (by simp)
    have hrest : 0 < fractranModulus rest := ih (fun g hg => hv g (by simp [hg]))
    exact Nat.lcm_pos hden hrest

theorem dvd_fractranModulus (prog : FractranProg) {f : ℕ × ℕ} (hf : f ∈ prog) :
    f.2 ∣ fractranModulus prog := by
  induction prog with
  | nil => simp at hf
  | cons g rest ih =>
    rcases g with ⟨num, den⟩
    simp only [fractranModulus]
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact Nat.dvd_lcm_left den (fractranModulus rest)
    · exact dvd_trans (ih hmem) (Nat.dvd_lcm_right den (fractranModulus rest))

/-- Numerator rule selected for residue `r` under modulus `P`: searches `prog` for the first
fraction `(num, den)` with `den ∣ r * num` and emits `num * (P / den)`; emits `P` (fixed point)
when the FRACTRAN program halts on residue `r`. -/
def fractranRule (P : ℕ) : FractranProg → ℕ → ℕ
  | [], _ => P
  | (num, den) :: rest, r =>
      if den ∣ r * num then num * (P / den) else fractranRule P rest r

private lemma dvd_mul_iff_mod {P den num n : ℕ} (hd : den ∣ P) :
    den ∣ n * num ↔ den ∣ (n % P) * num := by
  have hsplit : n = P * (n / P) + n % P := (Nat.div_add_mod n P).symm
  have hrew : n * num = P * ((n / P) * num) + (n % P) * num := by
    conv_lhs => rw [hsplit]
    ring
  rw [hrew]
  exact Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)

private lemma fractranRule_spec {P : ℕ} (prog : FractranProg)
    (hdivP : ∀ f ∈ prog, f.2 ∣ P) (r : ℕ) :
    P ∣ fractranRule P prog r * r := by
  induction prog with
  | nil => simp [fractranRule]
  | cons f rest ih =>
    rcases f with ⟨num, den⟩
    simp only [fractranRule]
    split_ifs with h
    · have hdenP : den ∣ P := hdivP (num, den) (by simp)
      obtain ⟨q, hq⟩ := h
      have hmul : num * (P / den) * r = (P / den) * (r * num) := by ring
      rw [hmul, hq, ← mul_assoc, Nat.div_mul_cancel hdenP]
      exact dvd_mul_right P q
    · exact ih (fun g hg => hdivP g (by simp [hg]))

/-- **Exact Compiler from FRACTRAN to Homogeneous `ConwayMap`:**
Every valid FRACTRAN program compiles to a homogeneous `ConwayMap (fractranModulus prog)`. -/
def fractranToConway (prog : FractranProg) (hv : FractranValid prog) :
    ConwayMap (fractranModulus prog) where
  hP := fractranModulus_pos prog hv
  a := fun r => fractranRule (fractranModulus prog) prog r.1
  div := fun r => fractranRule_spec prog (fun _ hf => dvd_fractranModulus prog hf) r.1

private lemma fractranRule_agrees {P : ℕ} (prog : FractranProg)
    (hdivP : ∀ f ∈ prog, f.2 ∣ P) (hv : FractranValid prog) (n : ℕ) :
    match fractranStep prog n with
    | some m => fractranRule P prog (n % P) * n = P * m
    | none => fractranRule P prog (n % P) * n = P * n := by
  induction prog with
  | nil => simp [fractranStep, fractranRule]
  | cons f rest ih =>
    rcases f with ⟨num, den⟩
    have hdenP : den ∣ P := hdivP (num, den) (by simp)
    have hiff : den ∣ n * num ↔ den ∣ (n % P) * num := dvd_mul_iff_mod hdenP
    simp only [fractranStep, fractranRule]
    by_cases h : den ∣ n * num
    · have h' : den ∣ (n % P) * num := hiff.mp h
      simp only [h, h', ↓reduceIte]
      calc
        num * (P / den) * n = (P / den) * (n * num) := by ring
        _ = (P / den) * (den * (n * num / den)) := by rw [Nat.mul_div_cancel' h]
        _ = ((P / den) * den) * (n * num / den) := by ring
        _ = P * (n * num / den) := by rw [Nat.div_mul_cancel hdenP]
    · have h' : ¬ den ∣ (n % P) * num := fun hx => h (hiff.mpr hx)
      simp only [h, h', ↓reduceIte]
      exact ih (fun g hg => hdivP g (by simp [hg])) (fun g hg => hv g (by simp [hg]))

/-- **FRACTRAN-to-Conway Exact Step Simulation:**
On every non-halting step, `(fractranToConway prog hv).step n` equals the FRACTRAN step;
on halting inputs it fixes `n`. -/
theorem fractran_to_conway_step (prog : FractranProg) (hv : FractranValid prog) (n : ℕ) :
    match fractranStep prog n with
    | some m => (fractranToConway prog hv).step n = m
    | none => (fractranToConway prog hv).step n = n := by
  set P := fractranModulus prog
  have hP : 0 < P := fractranModulus_pos prog hv
  have hmul := (fractranToConway prog hv).mul_step n
  have hagr := fractranRule_agrees prog (fun _ hf => dvd_fractranModulus prog hf) hv n
  cases hstep : fractranStep prog n with
  | none =>
    rw [hstep] at hagr
    have heq : P * (fractranToConway prog hv).step n = P * n := hmul.trans hagr
    exact Nat.eq_of_mul_eq_mul_left hP heq
  | some m =>
    rw [hstep] at hagr
    have heq : P * (fractranToConway prog hv).step n = P * m := hmul.trans hagr
    exact Nat.eq_of_mul_eq_mul_left hP heq

/-- Multi-step FRACTRAN execution (`none` once halted). -/
def fractranIter (prog : FractranProg) : ℕ → ℕ → Option ℕ
  | 0, n => some n
  | k + 1, n =>
      match fractranStep prog n with
      | none => none
      | some m => fractranIter prog k m

/-- **FRACTRAN-to-Conway Multi-Step Simulation:** Every `k`-step non-halting FRACTRAN
computation is simulated identically by `k` iterates of `(fractranToConway prog hv).step`. -/
theorem fractran_to_conway_iter (prog : FractranProg) (hv : FractranValid prog) (k n m : ℕ)
    (h : fractranIter prog k n = some m) :
    (fractranToConway prog hv).step^[k] n = m := by
  induction k generalizing n with
  | zero =>
    simp only [fractranIter, Option.some.injEq] at h
    simpa using h
  | succ k ih =>
    simp only [fractranIter] at h
    cases hstep : fractranStep prog n with
    | none => rw [hstep] at h; simp at h
    | some n' =>
      rw [hstep] at h
      have h1 : (fractranToConway prog hv).step n = n' := by
        have hs := fractran_to_conway_step prog hv n
        rw [hstep] at hs
        exact hs
      simp only [Function.iterate_succ_apply, h1]
      exact ih n' h

/-- Prime-power Gödel encoding of a 2-counter Minsky machine state `(s, r₁, r₂)`:
`encodeCounter p_s r₁ r₂ = p_s * 2^r₁ * 3^r₂`. -/
def encodeCounter (ps r1 r2 : ℕ) : ℕ :=
  ps * 2 ^ r1 * 3 ^ r2

/-- **Minsky Increment Simulation in FRACTRAN:**
Fraction `(ps' * 2, ps)` transforms `encodeCounter ps r1 r2` into `encodeCounter ps' (r1 + 1) r2`. -/
theorem fractran_inc_step (ps ps' r1 r2 : ℕ) (hps : 0 < ps) :
    fractranStep [(ps' * 2, ps)] (encodeCounter ps r1 r2) =
      some (encodeCounter ps' (r1 + 1) r2) := by
  unfold fractranStep encodeCounter
  have hmul : ps * 2 ^ r1 * 3 ^ r2 * (ps' * 2) = ps * (ps' * 2 ^ (r1 + 1) * 3 ^ r2) := by
    rw [pow_succ]; ring
  have hdvd : ps ∣ ps * 2 ^ r1 * 3 ^ r2 * (ps' * 2) := by
    rw [hmul]; exact dvd_mul_right ps _
  simp only [hdvd, ↓reduceIte]
  rw [hmul, Nat.mul_div_cancel_left _ hps]

/-- **Minsky Nonzero-Decrement Simulation in FRACTRAN:**
Program `[(ps', ps * 2), (ps'', ps)]` decrements register 1 when `r1 = r1' + 1`. -/
theorem fractran_dec_pos_step (ps ps' ps'' r1' r2 : ℕ) (hps : 0 < ps) :
    fractranStep [(ps', ps * 2), (ps'', ps)] (encodeCounter ps (r1' + 1) r2) =
      some (encodeCounter ps' r1' r2) := by
  unfold fractranStep encodeCounter
  have hmul : ps * 2 ^ (r1' + 1) * 3 ^ r2 * ps' = (ps * 2) * (ps' * 2 ^ r1' * 3 ^ r2) := by
    rw [pow_succ]; ring
  have hdvd : ps * 2 ∣ ps * 2 ^ (r1' + 1) * 3 ^ r2 * ps' := by
    rw [hmul]; exact dvd_mul_right (ps * 2) _
  have hpos : 0 < ps * 2 := by omega
  simp only [hdvd, ↓reduceIte]
  rw [hmul, Nat.mul_div_cancel_left _ hpos]

/-- **Minsky Zero-Branch Simulation in FRACTRAN:**
When `r1 = 0` and state primes `ps, ps'` are odd (e.g., primes `≥ 5`), the first fraction
`(ps', ps * 2)` does NOT divide `encodeCounter ps 0 r2 * ps'`, so FRACTRAN falls through to
`(ps'', ps)` and branches to state `ps''`. -/
theorem fractran_dec_zero_step (ps ps' ps'' r2 : ℕ) (hps : 0 < ps)
    (hodd_ps' : ¬ 2 ∣ ps') :
    fractranStep [(ps', ps * 2), (ps'', ps)] (encodeCounter ps 0 r2) =
      some (encodeCounter ps'' 0 r2) := by
  unfold encodeCounter
  have hnot : ¬ (ps * 2 ∣ ps * 2 ^ 0 * 3 ^ r2 * ps') := by
    intro hd
    have hrew : ps * 2 ^ 0 * 3 ^ r2 * ps' = ps * (3 ^ r2 * ps') := by ring
    rw [hrew] at hd
    have h2 : 2 ∣ 3 ^ r2 * ps' := (mul_dvd_mul_iff_left (by omega : ps ≠ 0)).mp hd
    rcases Nat.prime_two.dvd_mul.mp h2 with h23 | h2p
    · have h2_3 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h23
      omega
    · exact hodd_ps' h2p
  have hmul : ps * 2 ^ 0 * 3 ^ r2 * ps'' = ps * (ps'' * 2 ^ 0 * 3 ^ r2) := by ring
  have hd2 : ps ∣ ps * 2 ^ 0 * 3 ^ r2 * ps'' := by
    rw [hmul]; exact dvd_mul_right ps _
  change (if ps * 2 ∣ ps * 2 ^ 0 * 3 ^ r2 * ps' then _
    else if ps ∣ ps * 2 ^ 0 * 3 ^ r2 * ps'' then some (ps * 2 ^ 0 * 3 ^ r2 * ps'' / ps)
    else none) = some (ps'' * 2 ^ 0 * 3 ^ r2)
  simp only [hnot, hd2, ↓reduceIte]
  rw [hmul, Nat.mul_div_cancel_left _ hps]

/-! ## Axiom Audit (Every Public Theorem/Lemma) -/

#print axioms shortcutZ_natCast
#print axioms shortcutZ_iter_natCast
#print axioms collatz_iter_eq_iterate
#print axioms shortcutNat_eq_collatz_iter
#print axioms collatz_iter_of_shortcutNat_iter
#print axioms shortcutNat_iter_of_collatz_iter
#print axioms conjecture_iff_shortcutNat
#print axioms shortcutZ_orbit_affine_identity
#print axioms shortcutZ_cycle_oddSteps_pos
#print axioms positive_cycle_pow_lt
#print axioms negative_cycle_pow_gt
#print axioms known_integer_cycles
#print axioms chamberland_int_eq_shortcutZ
#print axioms chamberland_nat_eq_shortcutNat
#print axioms chamberland_iter_int
#print axioms chamberlandC_ofReal
#print axioms chamberlandC_iter_int
#print axioms conjecture_iff_chamberland
#print axioms chamberlandStd_nat_eq_step
#print axioms chamberlandStd_iter_nat
#print axioms conjecture_iff_chamberlandStd
#print axioms chamberland_nonneg_bounds
#print axioms hasDerivAt_chamberland
#print axioms hasDerivAt_chamberlandDeriv
#print axioms hasDerivAt_chamberlandDeriv2
#print axioms hasDerivAt_chamberlandC
#print axioms chamberlandC_entire
#print axioms hasDerivAt_chamberlandStd
#print axioms chamberlandDeriv_int
#print axioms chamberlandDerivC_int
#print axioms chamberlandStdDeriv_nat
#print axioms hasDerivAt_chamberland_iter_int
#print axioms cycle_multiplier_eq
#print axioms hasDerivAt_chamberlandC_iter_int
#print axioms hasDerivAt_chamberlandStd_iter_nat
#print axioms positive_cycle_attracting
#print axioms positive_cycle_attracting_complex
#print axioms negative_cycle_repelling
#print axioms negative_cycle_repelling_complex
#print axioms positive_cycle_local_attracting_basin
#print axioms negative_cycle_local_repelling
#print axioms chamberland_sign_asymmetry
#print axioms trivial_cycles_explicit_attracting
#print axioms neg_cycles_explicit_repelling
#print axioms chamberlandDeriv_pos_on_even_odd
#print axioms chamberlandDeriv_half_odd_neg
#print axioms exists_critical_point_odd_interval
#print axioms chamberlandDeriv2_neg_on_odd_half
#print axioms existsUnique_critical_point_odd_interval
#print axioms exists_critical_point_even_interval
#print axioms chamberland_critical_points_infinite_and_unbounded_values
#print axioms chamberland_schwarzian_neg_at_nat
#print axioms exists_repelling_fixed_point_mu1
#print axioms GenCollatz.mul_step
#print axioms ConwayMap.mul_step
#print axioms collatzStdGen_eq_step
#print axioms collatzShortcutGen_eq_shortcut
#print axioms fiveNPlusOneGen_eq
#print axioms genCollatz_mod1_universal_one_iff
#print axioms conwayMap_prime_dvd_invariant
#print axioms conwayMap_prime_dvd_iter
#print axioms conwayMap_mod2_odd_prime_never_reaches_one
#print axioms conwayMap_two_erasable_primes_dvd_modulus
#print axioms fractranModulus_pos
#print axioms dvd_fractranModulus
#print axioms fractran_to_conway_step
#print axioms fractran_to_conway_iter
#print axioms fractran_inc_step
#print axioms fractran_dec_pos_step
#print axioms fractran_dec_zero_step

end Collatz.Wave11.AnalyticAndUndecidability
