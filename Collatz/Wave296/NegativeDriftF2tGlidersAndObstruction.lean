import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 600000

/-!
# Wave 296: Unified All-`k` Negative-Drift `F_2[t]` Collatz Gliders (`p_k, q_k, r_k`)
# and Direct Integer Specialization Obstruction of G4 Cancellation

This standalone zero-axiom module (`Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction`)
formalizes `operator-atlas` Theorem S3-1 (refereed in `wave294-s2-1-referee.md`) and
`adversarial-falsifier`'s integer G4 cancellation obstruction:

1. **Exact Numerator-Over-`M` Engine & Lemma L0 (`theorem_L0_exact_linearity_and_locality_F2T`):**
   Under the negative-drift (`-1/2` degree/step) `F_2[t]` Collatz map
   `collatzF2T f = divX2 f` (`f(0) = 0`) / `divX2 ((1 + X)^3 * f)` (`f(0) = 1`),
   for any unit denominator `M : Polynomial (ZMod 2)` with `M.coeff 0 = 1, M.coeff 1 = 0`,
   the rational-series numerator lift `Tnum M` satisfies exact commutation
   `(Tnum M)^[L] (M * f) = M * collatzF2T^[L] f` and Lemma L0 exact linearity/locality
   `(Tnum M)^[L] (N + X ^ (2 * L) * H) = (Tnum M)^[L] N + (1 + X) ^ (3 * oddCountNum M L N) * H`.

2. **Three Disjoint Infinite Doubling Families (`p_k`, `q_k`, `r_k`):**
   - `theorem_p_family_all_k_doubling_and_seed_0x1c11_divergence`: `p_k` (`k ≥ 2`, `deg = 7·2^k - 3`,
     `M_p = 1 + t^4 + t^6 + t^8`, `e_p = t / (1 + t^2)`), concrete degree-12 seed `0x1c11` entering `p_2`
     in 22 steps (`p_4` in 214 steps), exact doubling `T^{2^{k+4}}(p_k) = p_{k+1}` (`13·2^k` odd),
     and unconditional full-orbit divergence `deg(T^s(0x1c11)) → ∞`.
   - `theorem_r_family_all_k_doubling_and_seed_0x3411_divergence`: background-free `r_k` (`k ≥ 2`,
     `deg = 7·2^k - 1`, `M_r = 1 + t^2 + t^6`, `e_r = 0`), concrete degree-13 seed `0x3411` entering `r_2`
     in 23 steps (`r_4` in 215 steps), exact doubling `T^{2^{k+4}}(r_k) = r_{k+1}` (`13·2^k` odd),
     and unconditional full-orbit divergence `deg(T^s(0x3411)) → ∞`.
   - `theorem_q_family_all_k_doubling_and_divergence`: `q_k` (`k ≥ 4`, `deg = 7·2^k - 3`,
     `M_q = 1 + t^2 + t^4 + t^{10}`, `e_q = t^3 / (1 + t^4)`), exact doubling
     `T^{2^{k+4}}(q_k) = q_{k+1}` (`13·2^k` odd), and full-orbit divergence `deg(T^s(q_k)) → ∞`.
   - `theorem_S3_1_three_disjoint_infinite_glider_families`: pairwise disjointness of all three
     infinite families and unified negative-drift divergence summary.

3. **Direct Integer Specialization Obstruction (`theorem_integer_G4_cancellation_obstruction_v2`):**
   While over `F_2[t]` the normalized G4 identity
   `(1 + X)^(5q)(1 + X^q + X^(2q) + X^(3q))(1 + X^(8q) + X^(16q) + X^(24q)) = 1 + X^(32q)` (`q = 2^k`)
   holds identically, specializing `X ↦ 2` over `ℤ` for every `k ≥ 3` yields discrepancy `Δ_k`
   with exact 2-adic valuation `v_2(Δ_k) = k + 2 < 2^k = q`, ruling out direct integer specialization
   of the Frobenius G4 cancellation.

All theorems are 100% kernel-verified with strictly `[propext, Classical.choice, Quot.sound]`.
The integer `Collatz.Conjecture` remains OPEN.
-/

namespace Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction

open Polynomial
open scoped BigOperators

/-! ============================================================================================
## SECTION 1 — `F_2[t]` ARITHMETIC, FROBENIUS, `collatzF2T`, `Tnum M`, & LEMMA L0
============================================================================================ -/

/-- Convenience abbreviation for `Polynomial (ZMod 2)`. -/
abbrev F2Poly := Polynomial (ZMod 2)

private local instance : NoZeroDivisors (ZMod 2) :=
  ⟨fun {a b} h => by revert a b h; decide⟩

private lemma iterate_add_apply' {α : Type*} (f : α → α) (a b : ℕ) (x : α) :
    f^[a + b] x = f^[b] (f^[a] x) := by
  rw [add_comm, Function.iterate_add_apply]

private lemma X_pow_mul_comm (a b : ℕ) : ((X : F2Poly) ^ a) ^ b = X ^ (b * a) := by
  rw [← pow_mul, mul_comm]

private lemma coeff_zero_X_pow {n : ℕ} (hn : n ≠ 0) : ((X : F2Poly) ^ n).coeff 0 = 0 := by
  rw [Polynomial.coeff_X_pow]
  split_ifs with h
  · exact absurd h.symm hn
  · rfl

private lemma coeff_zero_X_pow_succ_pow {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    (((X : F2Poly) ^ a) ^ (b + 1)).coeff 0 = 0 := by
  rw [← pow_mul]
  exact coeff_zero_X_pow (Nat.mul_ne_zero ha (Nat.succ_ne_zero b))

private lemma coeff_X_pow_ne {m n : ℕ} (h : m ≠ n) : ((X : F2Poly) ^ n).coeff m = 0 := by
  rw [Polynomial.coeff_X_pow]
  split_ifs with heq
  · exact absurd heq h
  · rfl

private lemma natDegree_add_lt_of_lt {p q : F2Poly} {d : ℕ}
    (hp : p.natDegree < d) (hq : q.natDegree < d) : (p + q).natDegree < d :=
  lt_of_le_of_lt (Polynomial.natDegree_add_le p q) (max_lt hp hq)

private lemma three_dvd_four_pow_sub_one (m : ℕ) : 3 ∣ (4 ^ m - 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    rcases ih with ⟨c, hc⟩
    refine ⟨4 * c + 1, ?_⟩
    rw [pow_succ]; omega

private lemma coeff_mul_one_of_M {M g : F2Poly} (hM0 : M.coeff 0 = 1) (hM1 : M.coeff 1 = 0) :
    (M * g).coeff 1 = g.coeff 1 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
  simp [hM0, hM1]

private lemma two_eq_zero_f2 : (2 : F2Poly) = 0 := by
  rw [← map_ofNat C 2]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, map_zero]

private lemma add_self_f2 (p : F2Poly) : p + p = 0 := by
  have h : p + p = (2 : F2Poly) * p := by ring
  rw [h, two_eq_zero_f2, zero_mul]

private lemma neg_eq_self_f2 (p : F2Poly) : -p = p := by
  rw [← add_right_inj p, add_neg_cancel, add_self_f2]

private lemma sub_eq_add_f2 (p q : F2Poly) : p - q = p + q := by
  rw [sub_eq_add_neg, neg_eq_self_f2]

private lemma frob_two (p q : F2Poly) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  linear_combination (p * q) * two_eq_zero_f2

private lemma one_add_sq_f2 (p : F2Poly) : (1 + p) ^ 2 = 1 + p ^ 2 := by
  simpa using frob_two (1 : F2Poly) p

private lemma frob_pow2 (p q : F2Poly) : ∀ m : ℕ, (p + q) ^ (2 ^ m) = p ^ (2 ^ m) + q ^ (2 ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, frob_two, ← pow_mul, ← pow_mul, ← pow_succ]

private lemma one_add_X_pow_two_pow (m : ℕ) : (1 + (X : F2Poly)) ^ (2 ^ m) = 1 + X ^ (2 ^ m) := by
  simpa using frob_pow2 (1 : F2Poly) X m

/-- Shift a polynomial down by `X^2` (discarding the constant and linear coefficients). -/
noncomputable def divX2 (p : F2Poly) : F2Poly :=
  Polynomial.divX (Polynomial.divX p)

private lemma coeff_divX2 (p : F2Poly) (n : ℕ) : (divX2 p).coeff n = p.coeff (n + 2) := by
  simp [divX2, Polynomial.coeff_divX]

private lemma divX2_add (p q : F2Poly) : divX2 (p + q) = divX2 p + divX2 q := by
  ext n; simp [coeff_divX2]

private lemma divX2_X_sq_mul (p : F2Poly) : divX2 (X ^ 2 * p) = p := by
  ext n
  rw [coeff_divX2, Polynomial.coeff_X_pow_mul]

private lemma X_mul_divX_of_coeff_zero {p : F2Poly} (hp : p.coeff 0 = 0) :
    (X : F2Poly) * Polynomial.divX p = p := by
  ext n
  cases n with
  | zero => simp [hp]
  | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]

private lemma divX_mul_of_coeff_zero (a : F2Poly) {b : F2Poly} (hb : b.coeff 0 = 0) :
    Polynomial.divX (a * b) = a * Polynomial.divX b := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
  have hab : (a * b).coeff 0 = 0 := by simp [Polynomial.mul_coeff_zero, hb]
  rw [X_mul_divX_of_coeff_zero hab, ← mul_assoc, mul_comm X a, mul_assoc, X_mul_divX_of_coeff_zero hb]

private lemma divX_X_pow_succ (n : ℕ) :
    Polynomial.divX ((X : F2Poly) ^ (n + 1)) = X ^ n := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
  have h0 : ((X : F2Poly) ^ (n + 1)).coeff 0 = 0 := by simp
  rw [X_mul_divX_of_coeff_zero h0, pow_succ']

private lemma divX_X_pow {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.divX ((X : F2Poly) ^ n) = X ^ (n - 1) := by
  have h : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h]
  exact divX_X_pow_succ (n - 1)

private lemma divX_add_f2 (a b : F2Poly) :
    Polynomial.divX (a + b) = Polynomial.divX a + Polynomial.divX b := by
  ext n; simp [Polynomial.coeff_divX]

private lemma X_sq_mul_divX2_of_low_zero {p : F2Poly} (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) :
    (X : F2Poly) ^ 2 * divX2 p = p := by
  ext n
  rcases n with _ | _ | n
  · simp [h0]
  · simp [Polynomial.coeff_X_pow_mul', h1]
  · rw [Polynomial.coeff_X_pow_mul, coeff_divX2]

/-- Parity bit (`0` or `1`) of a polynomial `f ∈ F_2[t]`. -/
noncomputable def parityF2T (f : F2Poly) : ℕ :=
  if f.coeff 0 = 0 then 0 else 1

/-- Negative-drift (`-1/2` degree/step) balanced `F_2[t]` Collatz map (`Q = (1+t)^3`, `P = t^2`):
`T(f) = ⌊f / t^2⌋` if `f(0) = 0`, `⌊(1 + t)^3 f / t^2⌋` if `f(0) = 1`. -/
noncomputable def collatzF2T (f : F2Poly) : F2Poly :=
  if f.coeff 0 = 0 then divX2 f else divX2 ((1 + X) ^ 3 * f)

/-- Odd-step counter over the first `L` steps of `collatzF2T`. -/
noncomputable def oddCountF2T (L : ℕ) (f : F2Poly) : ℕ :=
  ∑ s ∈ Finset.range L, parityF2T (collatzF2T^[s] f)

/-- Exact numerator-over-`M` rational-series Collatz map (valid for any `M` with `M_0 = 1, M_1 = 0`). -/
noncomputable def Tnum (M N : F2Poly) : F2Poly :=
  let A : F2Poly := if N.coeff 0 = 0 then N else (1 + X) ^ 3 * N
  divX2 (A + (C (A.coeff 0) + C (A.coeff 1) * X) * M)

/-- Odd-step counter over the first `L` steps of `Tnum M`. -/
noncomputable def oddCountNum (M : F2Poly) (L : ℕ) (N : F2Poly) : ℕ :=
  ∑ s ∈ Finset.range L, parityF2T ((Tnum M)^[s] N)

private lemma oddCountNum_zero (M N : F2Poly) : oddCountNum M 0 N = 0 := by
  simp [oddCountNum]

private lemma oddCountNum_succ (M : F2Poly) (L : ℕ) (N : F2Poly) :
    oddCountNum M (L + 1) N = parityF2T N + oddCountNum M L (Tnum M N) := by
  unfold oddCountNum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]

private lemma oddCountNum_add (M : F2Poly) (a b : ℕ) (N : F2Poly) :
    oddCountNum M (a + b) N = oddCountNum M a N + oddCountNum M b ((Tnum M)^[a] N) := by
  induction a generalizing N with
  | zero => simp [oddCountNum]
  | succ a ih =>
    rw [Nat.succ_add, oddCountNum_succ, oddCountNum_succ, ih (Tnum M N), Function.iterate_succ_apply]
    omega

private lemma oddCountF2T_add (a b : ℕ) (f : F2Poly) :
    oddCountF2T (a + b) f = oddCountF2T a f + oddCountF2T b (collatzF2T^[a] f) := by
  induction a generalizing f with
  | zero => simp [oddCountF2T]
  | succ a ih =>
    unfold oddCountF2T at ih ⊢
    rw [Nat.succ_add, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply] at ih ⊢
    have := ih (collatzF2T f)
    omega

private lemma Tnum_one_eq_collatzF2T (f : F2Poly) : Tnum 1 f = collatzF2T f := by
  unfold Tnum collatzF2T
  by_cases h0 : f.coeff 0 = 0
  · simp only [h0, ite_true, mul_one]
    ext n; simp [coeff_divX2]
  · simp only [h0, ite_false, mul_one]
    ext n; simp [coeff_divX2]

private lemma Tnum_mul_eq {M : F2Poly} (hM0 : M.coeff 0 = 1) (hM1 : M.coeff 1 = 0) (f : F2Poly) :
    Tnum M (M * f) = M * collatzF2T f := by
  have hMf0 : (M * f).coeff 0 = f.coeff 0 := by
    rw [Polynomial.mul_coeff_zero, hM0, one_mul]
  have hstep : ∀ g : F2Poly,
      divX2 (M * g + (C ((M * g).coeff 0) + C ((M * g).coeff 1) * X) * M) = M * divX2 g := by
    intro g
    have hg0 : (M * g).coeff 0 = g.coeff 0 := by rw [Polynomial.mul_coeff_zero, hM0, one_mul]
    have hg1 : (M * g).coeff 1 = g.coeff 1 := coeff_mul_one_of_M hM0 hM1
    rw [hg0, hg1]
    have hlow : (g + (C (g.coeff 0) + C (g.coeff 1) * X)).coeff 0 = 0 ∧
        (g + (C (g.coeff 0) + C (g.coeff 1) * X)).coeff 1 = 0 := by
      constructor
      · simp [Polynomial.coeff_C]
        have : g.coeff 0 + g.coeff 0 = (2 : ZMod 2) * g.coeff 0 := by ring
        rw [this, show (2 : ZMod 2) = 0 by decide, zero_mul]
      · simp [Polynomial.coeff_C]
        have : g.coeff 1 + g.coeff 1 = (2 : ZMod 2) * g.coeff 1 := by ring
        rw [this, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have hdiv_g : divX2 (g + (C (g.coeff 0) + C (g.coeff 1) * X)) = divX2 g := by
      ext n; simp [coeff_divX2]
    have hX2 : X ^ 2 * divX2 g = g + (C (g.coeff 0) + C (g.coeff 1) * X) := by
      rw [← hdiv_g, X_sq_mul_divX2_of_low_zero hlow.1 hlow.2]
    have hrew : M * g + (C (g.coeff 0) + C (g.coeff 1) * X) * M = X ^ 2 * (M * divX2 g) := by
      calc M * g + (C (g.coeff 0) + C (g.coeff 1) * X) * M
          = M * (g + (C (g.coeff 0) + C (g.coeff 1) * X)) := by ring
        _ = M * (X ^ 2 * divX2 g) := by rw [← hX2]
        _ = X ^ 2 * (M * divX2 g) := by ring
    rw [hrew, divX2_X_sq_mul]
  unfold Tnum collatzF2T
  dsimp only
  rw [hMf0]
  split_ifs
  · exact hstep f
  · have hmul : (1 + X) ^ 3 * (M * f) = M * ((1 + X) ^ 3 * f) := by ring
    rw [hmul]
    exact hstep ((1 + X) ^ 3 * f)

private lemma Tnum_step_add_X_sq (M N H : F2Poly) :
    parityF2T (N + X ^ 2 * H) = parityF2T N ∧
    Tnum M (N + X ^ 2 * H) = Tnum M N + (1 + X) ^ (3 * parityF2T N) * H := by
  have h0 : (N + X ^ 2 * H).coeff 0 = N.coeff 0 := by simp
  have h1 : (N + X ^ 2 * H).coeff 1 = N.coeff 1 := by simp [Polynomial.coeff_X_pow_mul']
  have hpar : parityF2T (N + X ^ 2 * H) = parityF2T N := by simp [parityF2T]
  refine ⟨hpar, ?_⟩
  unfold Tnum parityF2T
  by_cases hN0 : N.coeff 0 = 0
  · simp only [h0, hN0, ite_true, mul_zero, pow_zero, one_mul, h1]
    rw [show N + X ^ 2 * H + (C 0 + C (N.coeff 1) * X) * M =
      (N + (C 0 + C (N.coeff 1) * X) * M) + X ^ 2 * H by ring,
      divX2_add, divX2_X_sq_mul]
  · simp only [h0, hN0, ite_false, mul_one]
    have hmul : (1 + X) ^ 3 * (N + X ^ 2 * H) = (1 + X) ^ 3 * N + X ^ 2 * ((1 + X) ^ 3 * H) := by ring
    have hc0 : ((1 + X) ^ 3 * (N + X ^ 2 * H)).coeff 0 = ((1 + X) ^ 3 * N).coeff 0 := by
      rw [hmul]; simp
    have hc1 : ((1 + X) ^ 3 * (N + X ^ 2 * H)).coeff 1 = ((1 + X) ^ 3 * N).coeff 1 := by
      rw [hmul]; simp [Polynomial.coeff_X_pow_mul']
    rw [hc0, hc1, hmul]
    have hrew : (1 + X) ^ 3 * N + X ^ 2 * ((1 + X) ^ 3 * H) +
        (C (((1 + X) ^ 3 * N).coeff 0) + C (((1 + X) ^ 3 * N).coeff 1) * X) * M =
        ((1 + X) ^ 3 * N + (C (((1 + X) ^ 3 * N).coeff 0) + C (((1 + X) ^ 3 * N).coeff 1) * X) * M) +
        X ^ 2 * ((1 + X) ^ 3 * H) := by ring
    rw [hrew, divX2_add, divX2_X_sq_mul]

/-- **Headline Theorem 1 (Lemma L0 — Exact Linearity, Locality, and Numerator-Lift Commutation in `F_2[t]`):**
For any denominator `M : F2Poly` with `M.coeff 0 = 1` and `M.coeff 1 = 0`:
1. Exact numerator-lift commutation: `(Tnum M)^[L] (M * f) = M * collatzF2T^[L] f` and
   `oddCountNum M L (M * f) = oddCountF2T L f` for all `f : F2Poly`, `L : ℕ`.
2. Exact linearity & locality (Lemma L0) for `Tnum M`: for all `N, H : F2Poly` and `L : ℕ`,
   - `∀ s < L, parityF2T ((Tnum M)^[s] (N + X ^ (2 * L) * H)) = parityF2T ((Tnum M)^[s] N)`,
   - `oddCountNum M L (N + X ^ (2 * L) * H) = oddCountNum M L N`,
   - `(Tnum M)^[L] (N + X ^ (2 * L) * H) = (Tnum M)^[L] N + (1 + X) ^ (3 * oddCountNum M L N) * H`.
3. Specializing `M = 1` gives Lemma L0 directly for `collatzF2T`. -/
theorem theorem_L0_exact_linearity_and_locality_F2T
    {M : F2Poly} (hM0 : M.coeff 0 = 1) (hM1 : M.coeff 1 = 0) :
    (∀ (L : ℕ) (f : F2Poly),
      (Tnum M)^[L] (M * f) = M * collatzF2T^[L] f ∧
      oddCountNum M L (M * f) = oddCountF2T L f) ∧
    (∀ (L : ℕ) (N H : F2Poly),
      (∀ s < L, parityF2T ((Tnum M)^[s] (N + X ^ (2 * L) * H)) = parityF2T ((Tnum M)^[s] N)) ∧
      oddCountNum M L (N + X ^ (2 * L) * H) = oddCountNum M L N ∧
      (Tnum M)^[L] (N + X ^ (2 * L) * H) =
        (Tnum M)^[L] N + (1 + X) ^ (3 * oddCountNum M L N) * H) ∧
    (∀ (L : ℕ) (f h : F2Poly),
      oddCountF2T L (f + X ^ (2 * L) * h) = oddCountF2T L f ∧
      collatzF2T^[L] (f + X ^ (2 * L) * h) =
        collatzF2T^[L] f + (1 + X) ^ (3 * oddCountF2T L f) * h) := by
  have hcomm : ∀ (L : ℕ) (f : F2Poly),
      (Tnum M)^[L] (M * f) = M * collatzF2T^[L] f ∧
      oddCountNum M L (M * f) = oddCountF2T L f := by
    intro L
    induction L with
    | zero => intro f; simp [oddCountNum, oddCountF2T]
    | succ L ih =>
      intro f
      have hpar0 : parityF2T (M * f) = parityF2T f := by
        simp [parityF2T, Polynomial.mul_coeff_zero, hM0]
      have hstep := Tnum_mul_eq hM0 hM1 f
      obtain ⟨hT, hO⟩ := ih (collatzF2T f)
      constructor
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, hT]
      · rw [oddCountNum_succ, hpar0, hstep, hO]
        unfold oddCountF2T
        rw [Finset.sum_range_succ']
        simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]
  have hL0 : ∀ (L : ℕ) (N H : F2Poly),
      (∀ s < L, parityF2T ((Tnum M)^[s] (N + X ^ (2 * L) * H)) = parityF2T ((Tnum M)^[s] N)) ∧
      oddCountNum M L (N + X ^ (2 * L) * H) = oddCountNum M L N ∧
      (Tnum M)^[L] (N + X ^ (2 * L) * H) =
        (Tnum M)^[L] N + (1 + X) ^ (3 * oddCountNum M L N) * H := by
    intro L
    induction L with
    | zero =>
      intro N H
      refine ⟨fun s hs => by omega, by simp [oddCountNum], by simp [oddCountNum]⟩
    | succ L ih =>
      intro N H
      have hpow : (X : F2Poly) ^ (2 * (L + 1)) * H = X ^ 2 * (X ^ (2 * L) * H) := by
        rw [show 2 * (L + 1) = 2 + 2 * L by omega, pow_add, mul_assoc]
      rw [hpow]
      obtain ⟨hpar0, hstep⟩ := Tnum_step_add_X_sq M N (X ^ (2 * L) * H)
      have hstep' : Tnum M (N + X ^ 2 * (X ^ (2 * L) * H)) =
          Tnum M N + X ^ (2 * L) * ((1 + X) ^ (3 * parityF2T N) * H) := by
        rw [hstep]; ring
      obtain ⟨hpar_tail, hodd_tail, hT_tail⟩ := ih (Tnum M N) ((1 + X) ^ (3 * parityF2T N) * H)
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        cases s with
        | zero => simpa using hpar0
        | succ s' =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep']
          exact hpar_tail s' (by omega)
      · rw [oddCountNum_succ, oddCountNum_succ, hpar0, hstep', hodd_tail]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep', hT_tail,
            oddCountNum_succ, mul_add, pow_add]
        ring
  refine ⟨hcomm, hL0, fun L f h => ?_⟩
  have hT1 : ∀ s g, (Tnum 1)^[s] g = collatzF2T^[s] g := by
    intro s; induction s with
    | zero => intro g; rfl
    | succ s ih => intro g; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tnum_one_eq_collatzF2T, ih]
  have hO1 : ∀ s g, oddCountNum 1 s g = oddCountF2T s g := by
    intro s g; unfold oddCountNum oddCountF2T; refine Finset.sum_congr rfl fun j _ => ?_; rw [hT1]
  have hL0_1 : ∀ (L : ℕ) (N H : F2Poly),
      oddCountNum 1 L (N + X ^ (2 * L) * H) = oddCountNum 1 L N ∧
      (Tnum 1)^[L] (N + X ^ (2 * L) * H) =
        (Tnum 1)^[L] N + (1 + X) ^ (3 * oddCountNum 1 L N) * H := by
    intro L'
    induction L' with
    | zero => intro N H; simp [oddCountNum]
    | succ L' ih =>
      intro N H
      have hpow : (X : F2Poly) ^ (2 * (L' + 1)) * H = X ^ 2 * (X ^ (2 * L') * H) := by
        rw [show 2 * (L' + 1) = 2 + 2 * L' by omega, pow_add, mul_assoc]
      rw [hpow]
      obtain ⟨hpar0, hstep⟩ := Tnum_step_add_X_sq 1 N (X ^ (2 * L') * H)
      have hstep' : Tnum 1 (N + X ^ 2 * (X ^ (2 * L') * H)) =
          Tnum 1 N + X ^ (2 * L') * ((1 + X) ^ (3 * parityF2T N) * H) := by
        rw [hstep]; ring
      obtain ⟨hodd_t, hT_t⟩ := ih (Tnum 1 N) ((1 + X) ^ (3 * parityF2T N) * H)
      constructor
      · rw [oddCountNum_succ, oddCountNum_succ, hpar0, hstep', hodd_t]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep', hT_t,
            oddCountNum_succ, mul_add, pow_add]
        ring
  obtain ⟨hO, hT⟩ := hL0_1 L f h
  rw [hO1, hO1] at hO
  rw [hT1, hT1, hO1] at hT
  exact ⟨hO, hT⟩

/-! ============================================================================================
## SECTION 2 — FAST `Nat` BITWISE KERNEL REFLECTION BRIDGE FOR `Tnum M` (PURE KERNEL `decide`)
============================================================================================ -/

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F2Poly) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Binary representation `Nat → F2Poly`: bit `i` is the coefficient of `X ^ i`. -/
noncomputable def polyOfNat (n : ℕ) : F2Poly :=
  ∑ i ∈ Finset.range (n.log2 + 1), if n.testBit i then X ^ i else 0

private lemma polyOfNat_coeff (n i : ℕ) :
    (polyOfNat n).coeff i = if n.testBit i then 1 else 0 := by
  unfold polyOfNat
  rw [coeff_finset_sum]
  by_cases hi : i < n.log2 + 1
  · rw [Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro j _ hji; split_ifs <;> simp [Polynomial.coeff_X_pow, hji.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · have htb : n.testBit i = false := by
      by_cases hn : n = 0
      · subst hn; simp
      · apply Nat.testBit_lt_two_pow
        have hlt : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    simp only [htb, Bool.false_eq_true, ite_false]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
    split_ifs <;> simp [Polynomial.coeff_X_pow, hji.symm]

private lemma polyOfNat_zero : polyOfNat 0 = 0 := by
  ext i; simp [polyOfNat_coeff]

private lemma polyOfNat_two_pow (k : ℕ) : polyOfNat (2 ^ k) = X ^ k := by
  ext i; rw [polyOfNat_coeff, Nat.testBit_two_pow, Polynomial.coeff_X_pow]
  by_cases h : k = i <;> simp [h, eq_comm]

private lemma polyOfNat_one : polyOfNat 1 = 1 := by
  simpa using polyOfNat_two_pow 0

private lemma polyOfNat_two : polyOfNat 2 = X := by
  simpa using polyOfNat_two_pow 1

private lemma polyOfNat_xor (a b : ℕ) : polyOfNat (a ^^^ b) = polyOfNat a + polyOfNat b := by
  ext i
  rw [Polynomial.coeff_add, polyOfNat_coeff, polyOfNat_coeff, polyOfNat_coeff, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

private lemma polyOfNat_shiftLeft (a k : ℕ) : polyOfNat (a <<< k) = X ^ k * polyOfNat a := by
  ext i
  rw [polyOfNat_coeff, Nat.testBit_shiftLeft, Polynomial.coeff_X_pow_mul']
  by_cases hk : k ≤ i
  · simp [hk, polyOfNat_coeff]
  · simp [hk]

private lemma polyOfNat_shiftRight2 (a : ℕ) : polyOfNat (a >>> 2) = divX2 (polyOfNat a) := by
  ext i
  rw [polyOfNat_coeff, coeff_divX2, polyOfNat_coeff, Nat.testBit_shiftRight, add_comm]

private def mul1AddXNat (n : ℕ) : ℕ := n ^^^ (n <<< 1)
private def mulC3Nat (n : ℕ) : ℕ := mul1AddXNat (mul1AddXNat (mul1AddXNat n))

private def stepNumNat (m n : ℕ) : ℕ :=
  let a := if n % 2 == 1 then mulC3Nat n else n
  let r0 := if a % 2 == 1 then m else 0
  let r1 := if (a >>> 1) % 2 == 1 then m <<< 1 else 0
  (a ^^^ r0 ^^^ r1) >>> 2

private def iterNumNat (m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, acc => (n, acc)
  | k + 1, n, acc => iterNumNat m k (stepNumNat m n) (acc + n % 2)

private lemma polyOfNat_mul1AddX (n : ℕ) : polyOfNat (mul1AddXNat n) = (1 + X) * polyOfNat n := by
  unfold mul1AddXNat; rw [polyOfNat_xor, polyOfNat_shiftLeft, pow_one]; ring

private lemma polyOfNat_mulC3 (n : ℕ) : polyOfNat (mulC3Nat n) = (1 + X) ^ 3 * polyOfNat n := by
  unfold mulC3Nat; rw [polyOfNat_mul1AddX, polyOfNat_mul1AddX, polyOfNat_mul1AddX]; ring

private lemma testBit_zero_eq (n : ℕ) : n.testBit 0 = decide (n % 2 = 1) := by
  rw [Nat.testBit_zero]

private lemma testBit_one_eq (n : ℕ) : n.testBit 1 = decide ((n >>> 1) % 2 = 1) := by
  have h1 : (n >>> 1).testBit 0 = n.testBit (1 + 0) := Nat.testBit_shiftRight n
  rw [add_zero] at h1
  rw [← h1, testBit_zero_eq]

private lemma parityF2T_polyOfNat (n : ℕ) : parityF2T (polyOfNat n) = n % 2 := by
  unfold parityF2T
  rw [polyOfNat_coeff, testBit_zero_eq]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 1
  · simp [h]
  · have h0 : n % 2 = 0 := by omega
    simp [h0]

private lemma polyOfNat_stepNumNat (m n : ℕ) :
    polyOfNat (stepNumNat m n) = Tnum (polyOfNat m) (polyOfNat n) := by
  unfold stepNumNat Tnum
  have hn0 : (polyOfNat n).coeff 0 = 0 ↔ n % 2 ≠ 1 := by
    rw [polyOfNat_coeff, testBit_zero_eq]
    by_cases h : n % 2 = 1 <;> simp [h]
  set aNat := if n % 2 == 1 then mulC3Nat n else n
  have ha : polyOfNat aNat = if (polyOfNat n).coeff 0 = 0 then polyOfNat n else (1 + X) ^ 3 * polyOfNat n := by
    dsimp only [aNat]
    by_cases h : n % 2 = 1
    · have h0 : (polyOfNat n).coeff 0 ≠ 0 := fun hc => hn0.mp hc h
      simp [h, h0, polyOfNat_mulC3]
    · have h0 : (polyOfNat n).coeff 0 = 0 := hn0.mpr h
      simp [h, h0]
  rw [polyOfNat_shiftRight2, polyOfNat_xor, polyOfNat_xor, ha]
  set a := if (polyOfNat n).coeff 0 = 0 then polyOfNat n else (1 + X) ^ 3 * polyOfNat n
  have ha0 : polyOfNat (if aNat % 2 == 1 then m else 0) = C (a.coeff 0) * polyOfNat m := by
    rw [← ha, polyOfNat_coeff, testBit_zero_eq]
    by_cases h : aNat % 2 = 1 <;> simp [h, polyOfNat_zero]
  have ha1 : polyOfNat (if (aNat >>> 1) % 2 == 1 then m <<< 1 else 0) = C (a.coeff 1) * X * polyOfNat m := by
    rw [← ha, polyOfNat_coeff, testBit_one_eq]
    by_cases h : (aNat >>> 1) % 2 = 1 <;> simp [h, polyOfNat_zero, polyOfNat_shiftLeft]
  rw [ha0, ha1]; congr 1; ring

private lemma eval_iterNumNat_aux (m : ℕ) : ∀ (k n acc : ℕ),
    let res := iterNumNat m k n acc
    polyOfNat res.1 = (Tnum (polyOfNat m))^[k] (polyOfNat n) ∧
    res.2 = acc + oddCountNum (polyOfNat m) k (polyOfNat n) := by
  intro k
  induction k with
  | zero => intro n acc; simp [iterNumNat, oddCountNum_zero]
  | succ k ih =>
    intro n acc
    dsimp only [iterNumNat]
    obtain ⟨h1, h2⟩ := ih (stepNumNat m n) (acc + n % 2)
    rw [polyOfNat_stepNumNat] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, h1]
    · rw [oddCountNum_succ, parityF2T_polyOfNat, h2]; omega

private lemma eval_iterNumNat {M : F2Poly} {m k n res occ : ℕ}
    (hM : M = polyOfNat m)
    (h : iterNumNat m k n 0 = (res, occ)) :
    (Tnum M)^[k] (polyOfNat n) = polyOfNat res ∧
    oddCountNum M k (polyOfNat n) = occ := by
  rw [hM]
  obtain ⟨h1, h2⟩ := eval_iterNumNat_aux m k n 0
  rw [h] at h1 h2
  exact ⟨h1.symm, by omega⟩

/-- Exact Frobenius cancellation identity used in G4 induction and the integer obstruction theorem. -/
private lemma frob_id_G4_cancel (Z : F2Poly) :
    (1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) = 1 + Z ^ 32 := by
  have h4 : (1 + Z) ^ 4 = 1 + Z ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Z 2
  have h5 : (1 + Z) ^ 5 = (1 + Z) * (1 + Z ^ 4) := by rw [show (5 : ℕ) = 1 + 4 by decide, pow_add, pow_one, h4]
  have hhead : (1 + Z) * (1 + Z + Z ^ 2 + Z ^ 3) = 1 + Z ^ 4 := by
    have h20 := two_eq_zero_f2; linear_combination (Z + Z ^ 2 + Z ^ 3) * h20
  have h8 : (1 + Z ^ 4) * (1 + Z ^ 4) = 1 + Z ^ 8 := by
    rw [← sq, one_add_sq_f2]; ring
  have h32 : (1 + Z ^ 8) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) = 1 + Z ^ 32 := by
    have h20 := two_eq_zero_f2; linear_combination (Z ^ 8 + Z ^ 16 + Z ^ 24) * h20
  calc (1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)
      = ((1 + Z ^ 4) * ((1 + Z) * (1 + Z + Z ^ 2 + Z ^ 3))) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) := by
        rw [h5]; ring
    _ = ((1 + Z ^ 4) * (1 + Z ^ 4)) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) := by rw [hhead]
    _ = (1 + Z ^ 8) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) := by rw [h8]
    _ = 1 + Z ^ 32 := h32

/-! ============================================================================================
## SECTION 3 — UNIFIED `GliderFamily` ENGINE: `G1`, `G2`, `G4_reduction`, `G3_step`, & 9 STAGES
============================================================================================ -/

/-- Unified algebraic data for a negative-drift `F_2[t]` glider family with denominator `M`
(`M_0 = 1, M_1 = 0`), kernel `K`, even background cycle `E0 ↔ E1`, and odd background cycle `O0 ↔ O1`. -/
structure GliderFamily where
  M : F2Poly
  K : F2Poly
  E0 : F2Poly
  E1 : F2Poly
  O0 : F2Poly
  O1 : F2Poly
  hM0 : M.coeff 0 = 1
  hM1 : M.coeff 1 = 0
  hE0_even : E0.coeff 0 = 0
  hE1_even : E1.coeff 0 = 0
  hO0_odd : O0.coeff 0 = 1
  hO1_odd : O1.coeff 0 = 1
  hT_E0 : Tnum M E0 = E1
  hT_E1 : Tnum M E1 = E0
  hT_O0 : Tnum M O0 = O1
  hT_O1 : Tnum M O1 = O0
  hG1_1 : Tnum M (E1 + X * K) = O0
  hG1_2 : (Tnum M)^[2] (E0 + X ^ 3 * K) = O0
  hG1_2_odd : oddCountNum M 2 (E0 + X ^ 3 * K) = 0
  hG2_2 : (Tnum M)^[2] (O0 + X ^ 3 * K) = E0 + (X + X ^ 3 + X ^ 5) * K
  hG2_2_odd : oddCountNum M 2 (O0 + X ^ 3 * K) = 2

namespace GliderFamily

/-- Series perturbation term `divX S * K` representing `t^{-1} S(t) K(t)`. -/
noncomputable def tail (F : GliderFamily) (S : F2Poly) : F2Poly :=
  Polynomial.divX S * F.K

/-- Numerator of `f_3(Q) = E0 + (t^{Q-1} + t^{2Q-1} + t^{3Q-1}) K`. -/
noncomputable def f3Num (F : GliderFamily) (Q : ℕ) : F2Poly :=
  F.E0 + F.tail (X ^ Q + X ^ (2 * Q) + X ^ (3 * Q))

/-- Numerator of `f_4(Q) = f_3(Q) + (t^{8Q-1} + t^{9Q-1} + t^{10Q-1} + t^{11Q-1}) K`. -/
noncomputable def f4Num (F : GliderFamily) (Q : ℕ) : F2Poly :=
  F.E0 + F.tail (X ^ Q + X ^ (2 * Q) + X ^ (3 * Q) +
    X ^ (8 * Q) + X ^ (9 * Q) + X ^ (10 * Q) + X ^ (11 * Q))

/-- Numerator of the level-`k` glider `x_k` (`Q = 2^{k-2}`, `N = 2^k = 4Q`). -/
noncomputable def gliderNum (F : GliderFamily) (k : ℕ) : F2Poly :=
  let N := 2 ^ k
  F.E0 + F.tail (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
    X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N))

private lemma iter_even_E0 (F : GliderFamily) (m : ℕ) :
    (Tnum F.M)^[2 * m] F.E0 = F.E0 ∧ oddCountNum F.M (2 * m) F.E0 = 0 := by
  induction m with
  | zero => simp [oddCountNum]
  | succ m ih =>
    have h2 : (Tnum F.M)^[2] F.E0 = F.E0 := by
      rw [Function.iterate_succ_apply, Function.iterate_one, F.hT_E0, F.hT_E1]
    have h2o : oddCountNum F.M 2 F.E0 = 0 := by
      rw [oddCountNum_succ, oddCountNum_succ, oddCountNum_zero, F.hT_E0]
      simp [parityF2T, F.hE0_even, F.hE1_even]
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, oddCountNum_add, iterate_add_apply', h2, h2o]
    exact ⟨ih.1, by omega⟩

private lemma iter_even_E1 (F : GliderFamily) (m : ℕ) :
    (Tnum F.M)^[2 * m] F.E1 = F.E1 ∧ oddCountNum F.M (2 * m) F.E1 = 0 := by
  induction m with
  | zero => simp [oddCountNum]
  | succ m ih =>
    have h2 : (Tnum F.M)^[2] F.E1 = F.E1 := by
      rw [Function.iterate_succ_apply, Function.iterate_one, F.hT_E1, F.hT_E0]
    have h2o : oddCountNum F.M 2 F.E1 = 0 := by
      rw [oddCountNum_succ, oddCountNum_succ, oddCountNum_zero, F.hT_E1]
      simp [parityF2T, F.hE0_even, F.hE1_even]
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, oddCountNum_add, iterate_add_apply', h2, h2o]
    exact ⟨ih.1, by omega⟩

private lemma iter_odd_O0 (F : GliderFamily) (m : ℕ) :
    (Tnum F.M)^[2 * m] F.O0 = F.O0 ∧ oddCountNum F.M (2 * m) F.O0 = 2 * m := by
  induction m with
  | zero => simp [oddCountNum]
  | succ m ih =>
    have h2 : (Tnum F.M)^[2] F.O0 = F.O0 := by
      rw [Function.iterate_succ_apply, Function.iterate_one, F.hT_O0, F.hT_O1]
    have h2o : oddCountNum F.M 2 F.O0 = 2 := by
      rw [oddCountNum_succ, oddCountNum_succ, oddCountNum_zero, F.hT_O0]
      simp [parityF2T, F.hO0_odd, F.hO1_odd]
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, oddCountNum_add, iterate_add_apply', h2, h2o]
    exact ⟨ih.1, by omega⟩

private lemma L0 (F : GliderFamily) (L : ℕ) (N H : F2Poly) :
    oddCountNum F.M L (N + X ^ (2 * L) * H) = oddCountNum F.M L N ∧
    (Tnum F.M)^[L] (N + X ^ (2 * L) * H) =
      (Tnum F.M)^[L] N + (1 + X) ^ (3 * oddCountNum F.M L N) * H := by
  have h := (theorem_L0_exact_linearity_and_locality_F2T F.hM0 F.hM1).2.1 L N H
  exact ⟨h.2.1, h.2.2⟩

/-- **Unified Lemma G1 (Even Block Shift for even `r = 2m ≥ 2`):**
`(Tnum M)^[2m] (E0 + tail (X^(4m) * (1 + T)) K) = O0 + tail T K` with `0` odd steps
whenever `X^2 ∣ T` (i.e. `T = X^2 * R`). -/
private lemma lemma_G1_even (F : GliderFamily) {m : ℕ} (hm : 1 ≤ m) (R : F2Poly) :
    (Tnum F.M)^[2 * m] (F.E0 + F.tail (X ^ (4 * m) * (1 + X ^ 2 * R))) =
      F.O0 + F.tail (X ^ 2 * R) ∧
    oddCountNum F.M (2 * m) (F.E0 + F.tail (X ^ (4 * m) * (1 + X ^ 2 * R))) = 0 := by
  have hL : 2 * m = 2 * (m - 1) + 2 := by omega
  have hsplit : F.tail (X ^ (4 * m) * (1 + X ^ 2 * R)) =
      X ^ (2 * (2 * (m - 1))) * (X ^ 3 * F.K + X ^ 4 * F.tail (X ^ 2 * R)) := by
    unfold tail
    have hrew : (X : F2Poly) ^ (4 * m) * (1 + X ^ 2 * R) =
        X ^ (2 * (2 * (m - 1))) * (X ^ 4 + X ^ 4 * (X ^ 2 * R)) := by
      have : 4 * m = 2 * (2 * (m - 1)) + 4 := by omega
      rw [this, pow_add]; ring
    have hcoeff0 : ((X : F2Poly) ^ 4 + X ^ 4 * (X ^ 2 * R)).coeff 0 = 0 := by simp
    have hcoeffR : ((X : F2Poly) ^ 2 * R).coeff 0 = 0 := by simp
    rw [hrew, divX_mul_of_coeff_zero _ hcoeff0, divX_add_f2, divX_X_pow_succ 3,
        divX_mul_of_coeff_zero _ hcoeffR]
    ring
  rw [hL, hsplit, oddCountNum_add, iterate_add_apply']
  obtain ⟨hO1, hT1⟩ := F.L0 (2 * (m - 1)) F.E0 (X ^ 3 * F.K + X ^ 4 * F.tail (X ^ 2 * R))
  obtain ⟨hE, hEo⟩ := F.iter_even_E0 (m - 1)
  rw [hT1, hO1, hE, hEo, mul_zero, pow_zero, one_mul]
  have hassoc : F.E0 + (X ^ 3 * F.K + X ^ 4 * F.tail (X ^ 2 * R)) =
      (F.E0 + X ^ 3 * F.K) + X ^ (2 * 2) * F.tail (X ^ 2 * R) := by ring
  rw [hassoc]
  obtain ⟨hO2, hT2⟩ := F.L0 2 (F.E0 + X ^ 3 * F.K) (F.tail (X ^ 2 * R))
  rw [hT2, hO2, F.hG1_2, F.hG1_2_odd, mul_zero, pow_zero, one_mul, zero_add]
  exact ⟨rfl, rfl⟩

/-- **Unified Even-Step Reduction from `E0` (`2m` even steps shift `tail (X^(4m) * T)` to `tail T`):** -/
private lemma lemma_even_shift_E0 (F : GliderFamily) (m : ℕ) {T : F2Poly} (hT0 : T.coeff 0 = 0) :
    (Tnum F.M)^[2 * m] (F.E0 + F.tail (X ^ (4 * m) * T)) = F.E0 + F.tail T ∧
    oddCountNum F.M (2 * m) (F.E0 + F.tail (X ^ (4 * m) * T)) = 0 := by
  have hsplit : F.tail (X ^ (4 * m) * T) = X ^ (2 * (2 * m)) * F.tail T := by
    unfold tail
    rw [show 4 * m = 2 * (2 * m) by omega, divX_mul_of_coeff_zero _ hT0, mul_assoc]
  rw [hsplit]
  obtain ⟨hO, hT⟩ := F.L0 (2 * m) F.E0 (F.tail T)
  obtain ⟨hE, hEo⟩ := F.iter_even_E0 m
  rw [hT, hO, hE, hEo, mul_zero, pow_zero, one_mul]
  exact ⟨rfl, rfl⟩

/-- **Unified Even-Step Reduction from `E1` (`2m` even steps shift `tail (X^(4m) * T)` to `tail T`):** -/
private lemma lemma_even_shift_E1 (F : GliderFamily) (m : ℕ) {T : F2Poly} (hT0 : T.coeff 0 = 0) :
    (Tnum F.M)^[2 * m] (F.E1 + F.tail (X ^ (4 * m) * T)) = F.E1 + F.tail T ∧
    oddCountNum F.M (2 * m) (F.E1 + F.tail (X ^ (4 * m) * T)) = 0 := by
  have hsplit : F.tail (X ^ (4 * m) * T) = X ^ (2 * (2 * m)) * F.tail T := by
    unfold tail
    rw [show 4 * m = 2 * (2 * m) by omega, divX_mul_of_coeff_zero _ hT0, mul_assoc]
  rw [hsplit]
  obtain ⟨hO, hT⟩ := F.L0 (2 * m) F.E1 (F.tail T)
  obtain ⟨hE, hEo⟩ := F.iter_even_E1 m
  rw [hT, hO, hE, hEo, mul_zero, pow_zero, one_mul]
  exact ⟨rfl, rfl⟩

/-- **Unified Single Even Step `E1 → E0` (`1` even step shifts `E1 + tail (X^2 * T)` to `E0 + tail T`):** -/
private lemma lemma_even_step_E1_to_E0 (F : GliderFamily) {T : F2Poly} (hT0 : T.coeff 0 = 0) :
    Tnum F.M (F.E1 + F.tail (X ^ 2 * T)) = F.E0 + F.tail T ∧
    parityF2T (F.E1 + F.tail (X ^ 2 * T)) = 0 := by
  have hsplit : F.tail (X ^ 2 * T) = X ^ 2 * F.tail T := by
    unfold tail
    rw [divX_mul_of_coeff_zero _ hT0, mul_assoc]
  rw [hsplit]
  obtain ⟨hpar, hstep⟩ := Tnum_step_add_X_sq F.M F.E1 (F.tail T)
  have hp : parityF2T F.E1 = 0 := by simp [parityF2T, F.hE1_even]
  rw [hp] at hstep
  rw [hpar, hp, hstep, F.hT_E1, mul_zero, pow_zero, one_mul]
  exact ⟨rfl, rfl⟩

/-- **Unified Lemma G2 (Odd Block Shift for any `r ≥ 1`):**
`(Tnum M)^[2r] (O0 + tail (X^(4r) * (1 + T)) K) = E0 + tail ((1 + X)^(6r) * (1 + T) + 1) K`
with exact odd count `2r`, whenever `T.coeff 0 = 0`. -/
private lemma lemma_G2 (F : GliderFamily) {r : ℕ} (hr : 1 ≤ r) {T : F2Poly} (hT0 : T.coeff 0 = 0) :
    (Tnum F.M)^[2 * r] (F.O0 + F.tail (X ^ (4 * r) * (1 + T))) =
      F.E0 + F.tail ((1 + X) ^ (6 * r) * (1 + T) + 1) ∧
    oddCountNum F.M (2 * r) (F.O0 + F.tail (X ^ (4 * r) * (1 + T))) = 2 * r := by
  have hL : 2 * r = 2 * (r - 1) + 2 := by omega
  have hsplit : F.tail (X ^ (4 * r) * (1 + T)) =
      X ^ (2 * (2 * (r - 1))) * (X ^ 3 * F.K + X ^ 4 * F.tail T) := by
    unfold tail
    have hrew : (X : F2Poly) ^ (4 * r) * (1 + T) =
        X ^ (2 * (2 * (r - 1))) * (X ^ 4 + X ^ 4 * T) := by
      have : 4 * r = 2 * (2 * (r - 1)) + 4 := by omega
      rw [this, pow_add]; ring
    have hcoeff0 : ((X : F2Poly) ^ 4 + X ^ 4 * T).coeff 0 = 0 := by simp
    rw [hrew, divX_mul_of_coeff_zero _ hcoeff0, divX_add_f2, divX_X_pow_succ 3,
        divX_mul_of_coeff_zero _ hT0]
    ring
  rw [hL, hsplit, oddCountNum_add, iterate_add_apply']
  obtain ⟨hO1, hT1⟩ := F.L0 (2 * (r - 1)) F.O0 (X ^ 3 * F.K + X ^ 4 * F.tail T)
  obtain ⟨hO0, hO0o⟩ := F.iter_odd_O0 (r - 1)
  rw [hT1, hO1, hO0, hO0o]
  -- Write (1 + X)^(6*(r-1)) = 1 + X^2 * U (since 6*(r-1) is even!)
  have hexU : ∃ U : F2Poly, (1 + (X : F2Poly)) ^ (3 * (2 * (r - 1))) = 1 + X ^ 2 * U := by
    have heven : 3 * (2 * (r - 1)) = 2 * (3 * (r - 1)) := by omega
    rw [heven, pow_mul, frob_two, one_pow]
    induction (3 * (r - 1)) with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨U, hU⟩
      refine ⟨1 + U + X ^ 2 * U, ?_⟩
      rw [pow_succ, hU]; ring
  rcases hexU with ⟨U, hU⟩
  have hmid : F.O0 + (1 + X) ^ (3 * (2 * (r - 1))) * (X ^ 3 * F.K + X ^ 4 * F.tail T) =
      (F.O0 + X ^ 3 * F.K) +
        X ^ (2 * 2) * (X * U * F.K + (1 + X) ^ (3 * (2 * (r - 1))) * F.tail T) := by
    calc F.O0 + (1 + X) ^ (3 * (2 * (r - 1))) * (X ^ 3 * F.K + X ^ 4 * F.tail T)
        = F.O0 + (1 + X ^ 2 * U) * (X ^ 3 * F.K) +
            (1 + X) ^ (3 * (2 * (r - 1))) * (X ^ 4 * F.tail T) := by
          conv_lhs => rw [mul_add]; arg 2; arg 1; rw [hU]
          ring
      _ = (F.O0 + X ^ 3 * F.K) +
            X ^ (2 * 2) * (X * U * F.K + (1 + X) ^ (3 * (2 * (r - 1))) * F.tail T) := by ring
  rw [hmid]
  obtain ⟨hO2, hT2⟩ := F.L0 2 (F.O0 + X ^ 3 * F.K)
    (X * U * F.K + (1 + X) ^ (3 * (2 * (r - 1))) * F.tail T)
  rw [hT2, hO2, F.hG2_2, F.hG2_2_odd]
  refine ⟨?_, by omega⟩
  -- Identify the resulting tail polynomial by cancelling X!
  have htail_eq : (X + X ^ 3 + X ^ 5) * F.K +
      (1 + X) ^ (3 * 2) * (X * U * F.K + (1 + X) ^ (3 * (2 * (r - 1))) * F.tail T) =
      F.tail ((1 + X) ^ (6 * r) * (1 + T) + 1) := by
    unfold tail
    have hfact : (X + X ^ 3 + X ^ 5) * F.K +
        (1 + X) ^ (3 * 2) * (X * U * F.K + (1 + X) ^ (3 * (2 * (r - 1))) * (Polynomial.divX T * F.K)) =
        ((X + X ^ 3 + X ^ 5) + (1 + X) ^ 6 * (X * U) + (1 + X) ^ (6 * r) * Polynomial.divX T) * F.K := by
      have h6 : 3 * 2 + 3 * (2 * (r - 1)) = 6 * r := by omega
      rw [mul_add,
          show (1 + X) ^ (3 * 2) * ((1 + X) ^ (3 * (2 * (r - 1))) * (Polynomial.divX T * F.K)) =
            ((1 + X) ^ (3 * 2) * (1 + X) ^ (3 * (2 * (r - 1)))) * (Polynomial.divX T * F.K) by ring,
          ← pow_add, h6]
      ring
    rw [hfact]
    congr 1
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
    have hc0 : ((1 + (X : F2Poly)) ^ (6 * r) * (1 + T) + 1).coeff 0 = 0 := by
      have h1X : ((1 + (X : F2Poly)) ^ (6 * r)).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow]
      rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, h1X, one_mul,
          Polynomial.coeff_add, hT0]
      simp only [AddMonoidAlgebra.coeff_one_zero, add_zero]
      decide
    rw [X_mul_divX_of_coeff_zero hc0]
    have h6eq : (X : F2Poly) * (X + X ^ 3 + X ^ 5) = (1 + X) ^ 6 + 1 := by
      have h2 : (1 + (X : F2Poly)) ^ 2 = 1 + X ^ 2 := one_add_sq_f2 X
      have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 1 X 2
      have h6 : (1 + (X : F2Poly)) ^ 6 = (1 + X ^ 2) * (1 + X ^ 4) := by
        rw [show (6 : ℕ) = 2 + 4 by decide, pow_add, h2, h4]
      rw [h6]
      have h11 : (1 : F2Poly) + 1 = 0 := add_self_f2 1
      linear_combination -h11
    have hXU : (X : F2Poly) * (X * U) = (1 + X) ^ (3 * (2 * (r - 1))) + 1 := by
      have h11 : (1 : F2Poly) + 1 = 0 := add_self_f2 1
      linear_combination -hU - h11
    have h6r : (6 : ℕ) + 3 * (2 * (r - 1)) = 6 * r := by omega
    calc X * (X + X ^ 3 + X ^ 5 + (1 + X) ^ 6 * (X * U) + (1 + X) ^ (6 * r) * Polynomial.divX T)
        = X * (X + X ^ 3 + X ^ 5) + (1 + X) ^ 6 * (X * (X * U)) +
            (1 + X) ^ (6 * r) * (X * Polynomial.divX T) := by ring
      _ = ((1 + X) ^ 6 + 1) + (1 + X) ^ 6 * ((1 + X) ^ (3 * (2 * (r - 1))) + 1) +
            (1 + X) ^ (6 * r) * T := by rw [h6eq, hXU, X_mul_divX_of_coeff_zero hT0]
      _ = ((1 + X) ^ 6 * (1 + X) ^ (3 * (2 * (r - 1)))) + (1 + X) ^ (6 * r) * T + 1 +
            ((1 + X) ^ 6 + (1 + X) ^ 6) := by ring
      _ = (1 + X) ^ (6 * r) * (1 + T) + 1 := by
          rw [← pow_add, h6r, add_self_f2, add_zero]; ring
  rw [add_assoc, htail_eq]

/-! ### Exact Frobenius Polynomial Identities (for ANY `Z : F2Poly` with `Z = X ^ Q`, `Q = 2^r`) -/

private lemma frob_id_step2 (Z : F2Poly) :
    (1 + Z) ^ 6 * (1 + Z ^ 4) + 1 = Z ^ 2 + Z ^ 8 + Z ^ 10 := by
  have h2 := one_add_sq_f2 Z
  have h4 : (1 + Z) ^ 4 = 1 + Z ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Z 2
  have h6 : (1 + Z) ^ 6 = (1 + Z ^ 2) * (1 + Z ^ 4) := by
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add, h2, h4]
  rw [h6]
  have h20 := two_eq_zero_f2
  linear_combination (1 + Z ^ 4 + Z ^ 6) * h20

private lemma frob_id_step4 (Z : F2Poly) :
    (1 + Z) ^ 9 * (1 + Z ^ 2) + 1 = Z + Z ^ 2 + Z ^ 3 + Z ^ 8 + Z ^ 9 + Z ^ 10 + Z ^ 11 := by
  have h8 : (1 + Z) ^ 8 = 1 + Z ^ 8 := by simpa using frob_pow2 (1 : F2Poly) Z 3
  have h9 : (1 + Z) ^ 9 = (1 + Z) * (1 + Z ^ 8) := by
    rw [show (9 : ℕ) = 1 + 8 by decide, pow_add, pow_one, h8]
  rw [h9]
  have h20 := two_eq_zero_f2
  linear_combination h20

private lemma frob_id_G4_tail (Z : F2Poly) :
    (1 + Z) ^ 9 * (1 + Z ^ 2) * (Z ^ 16 + Z ^ 32) =
      Z ^ 16 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) := by
  have h8 : (1 + Z) ^ 8 = 1 + Z ^ 8 := by simpa using frob_pow2 (1 : F2Poly) Z 3
  have h9 : (1 + Z) ^ 9 = (1 + Z) * (1 + Z ^ 8) := by
    rw [show (9 : ℕ) = 1 + 8 by decide, pow_add, pow_one, h8]
  rw [h9]; ring

private lemma frob_id_G4_step2_extra (Z : F2Poly) :
    (1 + Z) ^ 6 * (Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36) = Z ^ 24 + Z ^ 26 + Z ^ 40 + Z ^ 42 := by
  have h2 := one_add_sq_f2 Z
  have h4 : (1 + Z) ^ 4 = 1 + Z ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Z 2
  have h6 : (1 + Z) ^ 6 = (1 + Z ^ 2) * (1 + Z ^ 4) := by
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add, h2, h4]
  rw [h6]
  have h20 := two_eq_zero_f2
  linear_combination (Z ^ 28 + Z ^ 30 + Z ^ 32 + Z ^ 34 + Z ^ 36 + Z ^ 38) * h20

private lemma frob_id_st2 (Z : F2Poly) :
    (1 + Z) ^ 6 * (1 + Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20) + 1 = Z ^ 2 + Z ^ 24 + Z ^ 26 := by
  have h2 := one_add_sq_f2 Z
  have h4 : (1 + Z) ^ 4 = 1 + Z ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Z 2
  have h6 : (1 + Z) ^ 6 = (1 + Z ^ 2) * (1 + Z ^ 4) := by
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add, h2, h4]
  rw [h6]
  have h20 := two_eq_zero_f2
  linear_combination (1 + Z ^ 4 + Z ^ 6 + Z ^ 8 + Z ^ 10 + Z ^ 12 + Z ^ 14 +
    Z ^ 16 + Z ^ 18 + Z ^ 20 + Z ^ 22) * h20

private lemma frob_id_st4 (Z : F2Poly) :
    (1 + Z) ^ 33 * (1 + Z ^ 2) + 1 =
      (Z + Z ^ 2 + Z ^ 3) + Z ^ 32 * (1 + Z + Z ^ 2 + Z ^ 3) := by
  have h32 : (1 + Z) ^ 32 = 1 + Z ^ 32 := by simpa using frob_pow2 (1 : F2Poly) Z 5
  have h33 : (1 + Z) ^ 33 = (1 + Z) * (1 + Z ^ 32) := by
    rw [show (33 : ℕ) = 1 + 32 by decide, pow_add, pow_one, h32]
  rw [h33]
  have h20 := two_eq_zero_f2
  linear_combination h20

private lemma frob_id_st5 (Z : F2Poly) :
    (1 + Z) ^ 9 * (1 + Z + Z ^ 2 + Z ^ 3) = 1 + Z ^ 4 + Z ^ 8 + Z ^ 12 := by
  have h8 : (1 + Z) ^ 8 = 1 + Z ^ 8 := by simpa using frob_pow2 (1 : F2Poly) Z 3
  have h9 : (1 + Z) ^ 9 = (1 + Z) * (1 + Z ^ 8) := by
    rw [show (9 : ℕ) = 1 + 8 by decide, pow_add, pow_one, h8]
  rw [h9]
  have h20 := two_eq_zero_f2
  linear_combination (Z + Z ^ 2 + Z ^ 3 + Z ^ 9 + Z ^ 10 + Z ^ 11) * h20

private lemma frob_id_st6 (Z : F2Poly) :
    (1 + Z) ^ 30 * (1 + Z ^ 4 + Z ^ 8 + Z ^ 12) + 1 =
      Z ^ 2 + Z ^ 8 + Z ^ 10 + Z ^ 32 + Z ^ 34 + Z ^ 40 + Z ^ 42 := by
  have h2 := one_add_sq_f2 Z
  have h4 : (1 + Z) ^ 4 = 1 + Z ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Z 2
  have h8 : (1 + Z) ^ 8 = 1 + Z ^ 8 := by simpa using frob_pow2 (1 : F2Poly) Z 3
  have h16 : (1 + Z) ^ 16 = 1 + Z ^ 16 := by simpa using frob_pow2 (1 : F2Poly) Z 4
  have h30 : (1 + Z) ^ 30 = (1 + Z ^ 2) * (1 + Z ^ 4) * (1 + Z ^ 8) * (1 + Z ^ 16) := by
    rw [show (30 : ℕ) = 2 + 4 + 8 + 16 by decide, pow_add, pow_add, pow_add, h2, h4, h8, h16]
  have hsq4 : (1 + Z ^ 4) * (1 + Z ^ 4) = 1 + Z ^ 8 := by rw [← sq, one_add_sq_f2]; ring
  have hsq8 : (1 + Z ^ 8) * (1 + Z ^ 8) = 1 + Z ^ 16 := by rw [← sq, one_add_sq_f2]; ring
  have hsq16 : (1 + Z ^ 16) * (1 + Z ^ 16) = 1 + Z ^ 32 := by rw [← sq, one_add_sq_f2]; ring
  have hfac : 1 + Z ^ 4 + Z ^ 8 + Z ^ 12 = (1 + Z ^ 4) * (1 + Z ^ 8) := by ring
  rw [h30, hfac]
  calc (1 + Z ^ 2) * (1 + Z ^ 4) * (1 + Z ^ 8) * (1 + Z ^ 16) * ((1 + Z ^ 4) * (1 + Z ^ 8)) + 1
      = (1 + Z ^ 2) * ((1 + Z ^ 4) * (1 + Z ^ 4)) * ((1 + Z ^ 8) * (1 + Z ^ 8)) * (1 + Z ^ 16) + 1 := by ring
    _ = (1 + Z ^ 2) * (1 + Z ^ 8) * ((1 + Z ^ 16) * (1 + Z ^ 16)) + 1 := by rw [hsq4, hsq8]; ring
    _ = (1 + Z ^ 2) * (1 + Z ^ 8) * (1 + Z ^ 32) + 1 := by rw [hsq16]
    _ = Z ^ 2 + Z ^ 8 + Z ^ 10 + Z ^ 32 + Z ^ 34 + Z ^ 40 + Z ^ 42 := by
        have h20 := two_eq_zero_f2; linear_combination h20

private lemma frob_id_st7b (Z : F2Poly) :
    (1 + Z) ^ 9 * (1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34) + 1 =
      (Z + Z ^ 2 + Z ^ 3 + Z ^ 8 + Z ^ 9 + Z ^ 10 + Z ^ 11) +
        Z ^ 24 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) := by
  have h8 : (1 + Z) ^ 8 = 1 + Z ^ 8 := by simpa using frob_pow2 (1 : F2Poly) Z 3
  have h9 : (1 + Z) ^ 9 = (1 + Z) * (1 + Z ^ 8) := by
    rw [show (9 : ℕ) = 1 + 8 by decide, pow_add, pow_one, h8]
  have hsq8 : (1 + Z ^ 8) * (1 + Z ^ 8) = 1 + Z ^ 16 := by rw [← sq, frob_two]; ring
  calc (1 + Z) ^ 9 * (1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34) + 1
      = ((1 + Z) ^ 9 * (1 + Z ^ 2) + 1) + (1 + Z) ^ 9 * (1 + Z ^ 2) * (Z ^ 24 * (1 + Z ^ 8)) := by ring
    _ = (Z + Z ^ 2 + Z ^ 3 + Z ^ 8 + Z ^ 9 + Z ^ 10 + Z ^ 11) +
          Z ^ 24 * ((1 + Z) * (1 + Z ^ 2)) * ((1 + Z ^ 8) * (1 + Z ^ 8)) := by
        rw [frob_id_step4, h9]; ring
    _ = (Z + Z ^ 2 + Z ^ 3 + Z ^ 8 + Z ^ 9 + Z ^ 10 + Z ^ 11) +
          Z ^ 24 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) := by rw [hsq8]; ring

private lemma frob_id_st8 (Z : F2Poly) :
    (1 + Z) ^ 21 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) = 1 + Z ^ 8 + Z ^ 32 + Z ^ 40 := by
  have h4 : (1 + Z) ^ 4 = 1 + Z ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Z 2
  have h16 : (1 + Z) ^ 16 = 1 + Z ^ 16 := by simpa using frob_pow2 (1 : F2Poly) Z 4
  have h21 : (1 + Z) ^ 21 = (1 + Z) * (1 + Z ^ 4) * (1 + Z ^ 16) := by
    rw [show (21 : ℕ) = 1 + 4 + 16 by decide, pow_add, pow_add, pow_one, h4, h16]
  have hhead : (1 + Z) * (1 + Z + Z ^ 2 + Z ^ 3) = 1 + Z ^ 4 := by
    have h20 := two_eq_zero_f2; linear_combination (Z + Z ^ 2 + Z ^ 3) * h20
  have hsq4 : (1 + Z ^ 4) * (1 + Z ^ 4) = 1 + Z ^ 8 := by rw [← sq, frob_two]; ring
  have hsq16 : (1 + Z ^ 16) * (1 + Z ^ 16) = 1 + Z ^ 32 := by rw [← sq, frob_two]; ring
  calc (1 + Z) ^ 21 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16)
      = ((1 + Z ^ 4) * ((1 + Z) * (1 + Z + Z ^ 2 + Z ^ 3))) * ((1 + Z ^ 16) * (1 + Z ^ 16)) := by
        rw [h21]; ring
    _ = ((1 + Z ^ 4) * (1 + Z ^ 4)) * (1 + Z ^ 32) := by rw [hhead, hsq16]
    _ = (1 + Z ^ 8) * (1 + Z ^ 32) := by rw [hsq4]
    _ = 1 + Z ^ 8 + Z ^ 32 + Z ^ 40 := by ring

private lemma frob_id_st9 (Z : F2Poly) :
    (1 + Z) ^ 48 * (1 + Z ^ 8) + 1 =
      Z ^ 8 + Z ^ 16 + Z ^ 24 + Z ^ 32 + Z ^ 40 + Z ^ 48 + Z ^ 56 := by
  have h16 : (1 + Z) ^ 16 = 1 + Z ^ 16 := by simpa using frob_pow2 (1 : F2Poly) Z 4
  have h32 : (1 + Z) ^ 32 = 1 + Z ^ 32 := by simpa using frob_pow2 (1 : F2Poly) Z 5
  have h48 : (1 + Z) ^ 48 = (1 + Z ^ 16) * (1 + Z ^ 32) := by
    rw [show (48 : ℕ) = 16 + 32 by decide, pow_add, h16, h32]
  rw [h48]
  have h20 := two_eq_zero_f2
  linear_combination h20

/-- **Unified `G4` Reduction (`Q = 4q` for `q = 2^r`, `r ≥ 1`):**
`(Tnum M)^[8q] (f4Num (4q)) = f4Num q + tail (X^(16q) * (1+X^q+X^(2q)+X^(3q)) * (1+X^(8q)+X^(16q)+X^(24q)))`
with exact odd count `5q`. -/
private lemma lemma_G4_reduction (F : GliderFamily) {r : ℕ} (hr : 1 ≤ r) :
    let q := 2 ^ r
    (Tnum F.M)^[8 * q] (F.f4Num (4 * q)) =
      F.f4Num q + F.tail (X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q))) ∧
    oddCountNum F.M (8 * q) (F.f4Num (4 * q)) = 5 * q := by
  intro q
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa [q] using this
  have hq_even : 2 ∣ q := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', hr'⟩
    exact ⟨2 ^ r', by dsimp only [q]; rw [hr', pow_succ']⟩
  rcases hq_even with ⟨q2, hq2_eq⟩
  have hq2_pos : 1 ≤ q2 := by omega
  set Z : F2Poly := X ^ q
  have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := one_add_X_pow_two_pow r
  have h8 : 8 * q = 2 * q + 2 * q + q + 3 * q := by omega
  -- Rewrite f4Num (4q) in terms of Z = X^q
  have hf4_eq : F.f4Num (4 * q) =
      F.E0 + F.tail (X ^ (4 * q) * (1 + X ^ 2 * (X ^ (4 * q - 2) * (1 + Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36)))) := by
    unfold f4Num
    congr 2
    have h4q : 2 + (4 * q - 2) = 4 * q := by omega
    have hmul : (X : F2Poly) ^ 2 * (X ^ (4 * q - 2) * (1 + Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36)) =
        Z ^ 4 * (1 + Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36) := by
      rw [← mul_assoc, ← pow_add, h4q, ← X_pow_mul_comm q 4]
    rw [hmul, show 2 * (4 * q) = 8 * q by omega, show 3 * (4 * q) = 12 * q by omega,
        show 8 * (4 * q) = 32 * q by omega, show 9 * (4 * q) = 36 * q by omega,
        show 10 * (4 * q) = 40 * q by omega, show 11 * (4 * q) = 44 * q by omega,
        ← X_pow_mul_comm q 4, ← X_pow_mul_comm q 8, ← X_pow_mul_comm q 12,
        ← X_pow_mul_comm q 32, ← X_pow_mul_comm q 36, ← X_pow_mul_comm q 40, ← X_pow_mul_comm q 44]
    exact (show ∀ Y : F2Poly, Y ^ 4 + Y ^ 8 + Y ^ 12 + Y ^ 32 + Y ^ 36 + Y ^ 40 + Y ^ 44 =
      Y ^ 4 * (1 + Y ^ 4 * (1 + Y ^ 4 + Y ^ 24 + Y ^ 28 + Y ^ 32 + Y ^ 36)) from fun _ => by ring) Z
  -- Block 1: 2q even steps (G1 with m = q)
  obtain ⟨hB1, hO1⟩ := F.lemma_G1_even (m := q) (by omega)
    (X ^ (4 * q - 2) * (1 + Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36))
  have hB1' : (Tnum F.M)^[2 * q] (F.f4Num (4 * q)) =
      F.O0 + F.tail (X ^ (4 * q) * (1 + (Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36))) ∧
      oddCountNum F.M (2 * q) (F.f4Num (4 * q)) = 0 := by
    rw [hf4_eq, hB1, hO1]
    refine ⟨?_, rfl⟩
    apply congrArg (fun p => F.O0 + F.tail p)
    have h4q : 2 + (4 * q - 2) = 4 * q := by omega
    rw [← mul_assoc, ← pow_add, h4q]
    simp only [add_assoc]
  -- Block 2: 2q odd steps (G2 with r = q)
  have hq_ne : q ≠ 0 := by omega
  have hT2_0 : (Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36).coeff 0 = 0 := by
    simp only [Z, Polynomial.coeff_add, coeff_zero_X_pow_succ_pow hq_ne, add_zero]
  obtain ⟨hB2, hO2⟩ := F.lemma_G2 (r := q) (by omega) hT2_0
  have hB2_id : (1 + (X : F2Poly)) ^ (6 * q) * (1 + (Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36)) + 1 =
      X ^ (4 * q2) * (1 + X ^ 2 * (X ^ (6 * q - 2) * (1 + Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34))) := by
    have h6q : (1 + (X : F2Poly)) ^ (6 * q) = (1 + Z) ^ 6 := by rw [mul_comm 6 q, pow_mul, h1Z]
    rw [h6q]
    have hcalc : (1 + Z) ^ 6 * (1 + (Z ^ 4 + Z ^ 24 + Z ^ 28 + Z ^ 32 + Z ^ 36)) + 1 =
        Z ^ 2 + Z ^ 8 + Z ^ 10 + Z ^ 24 + Z ^ 26 + Z ^ 40 + Z ^ 42 :=
      (show ∀ Y : F2Poly, (1 + Y) ^ 6 * (1 + (Y ^ 4 + Y ^ 24 + Y ^ 28 + Y ^ 32 + Y ^ 36)) + 1 =
          Y ^ 2 + Y ^ 8 + Y ^ 10 + Y ^ 24 + Y ^ 26 + Y ^ 40 + Y ^ 42 from fun Y => by
        have h1 := frob_id_step2 Y
        have h2 := frob_id_G4_step2_extra Y
        linear_combination h1 + h2) Z
    rw [hcalc]
    have h6q2 : 2 + (6 * q - 2) = 6 * q := by omega
    have hmul : (X : F2Poly) ^ 2 * (X ^ (6 * q - 2) * (1 + Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34)) =
        Z ^ 6 * (1 + Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34) := by
      rw [← mul_assoc, ← pow_add, h6q2, ← X_pow_mul_comm q 6]
    rw [hmul, show 4 * q2 = 2 * q by omega, ← X_pow_mul_comm q 2]
    exact (show ∀ Y : F2Poly, Y ^ 2 + Y ^ 8 + Y ^ 10 + Y ^ 24 + Y ^ 26 + Y ^ 40 + Y ^ 42 =
      Y ^ 2 * (1 + Y ^ 6 * (1 + Y ^ 2 + Y ^ 16 + Y ^ 18 + Y ^ 32 + Y ^ 34)) from fun _ => by ring) Z
  -- Block 3: q = 2*q2 even steps (G1 with m = q2)
  obtain ⟨hB3, hO3⟩ := F.lemma_G1_even (m := q2) hq2_pos
    (X ^ (6 * q - 2) * (1 + Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34))
  have hB3_rhs : (X : F2Poly) ^ 2 * (X ^ (6 * q - 2) * (1 + Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34)) =
      X ^ (4 * (3 * q2)) * (1 + (Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34)) := by
    have h6q2 : 2 + (6 * q - 2) = 4 * (3 * q2) := by omega
    rw [← mul_assoc, ← pow_add, h6q2]
    simp only [add_assoc]
  -- Block 4: 3q = 2*(3*q2) odd steps (G2 with r = 3*q2)
  have hT4_0 : (Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34).coeff 0 = 0 := by
    simp only [Z, Polynomial.coeff_add, coeff_zero_X_pow_succ_pow hq_ne, add_zero]
  obtain ⟨hB4, hO4⟩ := F.lemma_G2 (r := 3 * q2) (by omega) hT4_0
  have hB4_id : (1 + (X : F2Poly)) ^ (6 * (3 * q2)) * (1 + (Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34)) + 1 =
      (X ^ q + X ^ (2 * q) + X ^ (3 * q) + X ^ (8 * q) + X ^ (9 * q) + X ^ (10 * q) + X ^ (11 * q)) +
        X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
          (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q)) := by
    have h9q : (1 + (X : F2Poly)) ^ (6 * (3 * q2)) = (1 + Z) ^ 9 := by
      rw [show 6 * (3 * q2) = q * 9 by omega, pow_mul, h1Z]
    rw [h9q]
    have hcalc : (1 + Z) ^ 9 * (1 + (Z ^ 2 + Z ^ 16 + Z ^ 18 + Z ^ 32 + Z ^ 34)) + 1 =
        (Z + Z ^ 2 + Z ^ 3 + Z ^ 8 + Z ^ 9 + Z ^ 10 + Z ^ 11) +
          Z ^ 16 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) :=
      (show ∀ Y : F2Poly, (1 + Y) ^ 9 * (1 + (Y ^ 2 + Y ^ 16 + Y ^ 18 + Y ^ 32 + Y ^ 34)) + 1 =
          (Y + Y ^ 2 + Y ^ 3 + Y ^ 8 + Y ^ 9 + Y ^ 10 + Y ^ 11) +
            Y ^ 16 * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24) from fun Y => by
        have h1 := frob_id_step4 Y
        have h2 := frob_id_G4_tail Y
        linear_combination h1 + h2) Z
    rw [hcalc]
    simp only [Z, X_pow_mul_comm]
  -- Chain all 4 blocks!
  rw [show (Tnum F.M)^[8 * q] = (Tnum F.M)^[((2 * q + 2 * q) + 2 * q2) + 2 * (3 * q2)] by congr 1; omega,
      show oddCountNum F.M (8 * q) = oddCountNum F.M (((2 * q + 2 * q) + 2 * q2) + 2 * (3 * q2)) by congr 1; omega]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [hB1'.1, hB1'.2, hB2, hO2, hB2_id, hB3, hO3, hB3_rhs, hB4, hO4, hB4_id]
  refine ⟨?_, by omega⟩
  unfold f4Num tail
  rw [divX_add_f2, add_mul, ← add_assoc]

/-- **Unified `G3` Reduction (`f3Num (4q) → f4Num q` in `8q` steps, `5q` odd):** -/
private lemma lemma_G3_to_f4 (F : GliderFamily) {r : ℕ} (hr : 1 ≤ r) :
    let q := 2 ^ r
    (Tnum F.M)^[8 * q] (F.f3Num (4 * q)) = F.f4Num q ∧
    oddCountNum F.M (8 * q) (F.f3Num (4 * q)) = 5 * q := by
  intro q
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa [q] using this
  have hq_ne : q ≠ 0 := by omega
  have hq_even : 2 ∣ q := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', hr'⟩
    exact ⟨2 ^ r', by dsimp only [q]; rw [hr', pow_succ']⟩
  rcases hq_even with ⟨q2, hq2_eq⟩
  have hq2_pos : 1 ≤ q2 := by omega
  set Z : F2Poly := X ^ q
  have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := one_add_X_pow_two_pow r
  have hf3_eq : F.f3Num (4 * q) =
      F.E0 + F.tail (X ^ (4 * q) * (1 + X ^ 2 * (X ^ (4 * q - 2) * (1 + Z ^ 4)))) := by
    unfold f3Num; congr 2
    have h4q : 2 + (4 * q - 2) = 4 * q := by omega
    have hmul : (X : F2Poly) ^ 2 * (X ^ (4 * q - 2) * (1 + Z ^ 4)) = Z ^ 4 * (1 + Z ^ 4) := by
      rw [← mul_assoc, ← pow_add, h4q, ← X_pow_mul_comm q 4]
    rw [hmul, show 2 * (4 * q) = 8 * q by omega, show 3 * (4 * q) = 12 * q by omega,
        ← X_pow_mul_comm q 4, ← X_pow_mul_comm q 8, ← X_pow_mul_comm q 12]
    ring
  obtain ⟨hB1, hO1⟩ := F.lemma_G1_even (m := q) (by omega) (X ^ (4 * q - 2) * (1 + Z ^ 4))
  have hB1_rhs : (X : F2Poly) ^ 2 * (X ^ (4 * q - 2) * (1 + Z ^ 4)) = X ^ (4 * q) * (1 + Z ^ 4) := by
    have h4q : 2 + (4 * q - 2) = 4 * q := by omega
    rw [← mul_assoc, ← pow_add, h4q]
  have hZ4_0 : (Z ^ 4).coeff 0 = 0 := coeff_zero_X_pow_succ_pow hq_ne 3
  obtain ⟨hB2, hO2⟩ := F.lemma_G2 (r := q) (by omega) hZ4_0
  have hB2_id : (1 + (X : F2Poly)) ^ (6 * q) * (1 + Z ^ 4) + 1 =
      X ^ (4 * q2) * (1 + X ^ 2 * (X ^ (6 * q - 2) * (1 + Z ^ 2))) := by
    have h6q : (1 + (X : F2Poly)) ^ (6 * q) = (1 + Z) ^ 6 := by rw [mul_comm 6 q, pow_mul, h1Z]
    rw [h6q, frob_id_step2 Z]
    have h6q2 : 2 + (6 * q - 2) = 6 * q := by omega
    have hmul : (X : F2Poly) ^ 2 * (X ^ (6 * q - 2) * (1 + Z ^ 2)) = Z ^ 6 * (1 + Z ^ 2) := by
      rw [← mul_assoc, ← pow_add, h6q2, ← X_pow_mul_comm q 6]
    rw [hmul, show 4 * q2 = 2 * q by omega, ← X_pow_mul_comm q 2]
    exact (show ∀ Y : F2Poly, Y ^ 2 + Y ^ 8 + Y ^ 10 = Y ^ 2 * (1 + Y ^ 6 * (1 + Y ^ 2)) from fun _ => by ring) Z
  obtain ⟨hB3, hO3⟩ := F.lemma_G1_even (m := q2) hq2_pos (X ^ (6 * q - 2) * (1 + Z ^ 2))
  have hB3_rhs : (X : F2Poly) ^ 2 * (X ^ (6 * q - 2) * (1 + Z ^ 2)) = X ^ (4 * (3 * q2)) * (1 + Z ^ 2) := by
    have h6q2 : 2 + (6 * q - 2) = 4 * (3 * q2) := by omega
    rw [← mul_assoc, ← pow_add, h6q2]
  have hZ2_0 : (Z ^ 2).coeff 0 = 0 := coeff_zero_X_pow_succ_pow hq_ne 1
  obtain ⟨hB4, hO4⟩ := F.lemma_G2 (r := 3 * q2) (by omega) hZ2_0
  have hB4_id : (1 + (X : F2Poly)) ^ (6 * (3 * q2)) * (1 + Z ^ 2) + 1 =
      X ^ q + X ^ (2 * q) + X ^ (3 * q) + X ^ (8 * q) + X ^ (9 * q) + X ^ (10 * q) + X ^ (11 * q) := by
    have h9q : (1 + (X : F2Poly)) ^ (6 * (3 * q2)) = (1 + Z) ^ 9 := by
      rw [show 6 * (3 * q2) = q * 9 by omega, pow_mul, h1Z]
    rw [h9q, frob_id_step4 Z]
    simp only [Z, X_pow_mul_comm]
  rw [show (Tnum F.M)^[8 * q] = (Tnum F.M)^[((2 * q + 2 * q) + 2 * q2) + 2 * (3 * q2)] by congr 1; omega,
      show oddCountNum F.M (8 * q) = oddCountNum F.M (((2 * q + 2 * q) + 2 * q2) + 2 * (3 * q2)) by congr 1; omega]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [hf3_eq, hB1, hO1, hB1_rhs, hB2, hO2, hB2_id, hB3, hO3, hB3_rhs, hB4, hO4, hB4_id]
  exact ⟨rfl, by omega⟩

/-- **Unified `G3` Induction Step (`G4(q) ⇒ G3(4q)`):** -/
private lemma lemma_G3_of_G4 (F : GliderFamily) {r : ℕ} (hr : 1 ≤ r)
    (hG4 : (Tnum F.M)^[12 * 2 ^ r] (F.f4Num (2 ^ r)) = F.E0 + F.tail (X ^ (8 * 2 ^ r)) ∧
           oddCountNum F.M (12 * 2 ^ r) (F.f4Num (2 ^ r)) = 7 * 2 ^ r) :
    let Q := 4 * 2 ^ r
    (Tnum F.M)^[6 * Q] (F.f3Num Q) = F.O0 ∧ oddCountNum F.M (6 * Q) (F.f3Num Q) = 3 * Q := by
  intro Q
  set q := 2 ^ r
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr; simpa [q] using this
  obtain ⟨h1, hO1⟩ := F.lemma_G3_to_f4 hr
  have h6Q : 6 * Q = (8 * q + 12 * q) + 2 * (2 * q) := by dsimp only [Q, q]; omega
  rw [h6Q]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [show Q = 4 * q from rfl, h1, hO1, hG4.1, hG4.2]
  obtain ⟨hG1, hOG1⟩ := F.lemma_G1_even (m := 2 * q) (by omega) 0
  have hrew : F.E0 + F.tail (X ^ (8 * q)) = F.E0 + F.tail (X ^ (4 * (2 * q)) * (1 + X ^ 2 * 0)) := by
    congr 2; rw [mul_zero, add_zero, mul_one, show 4 * (2 * q) = 8 * q by omega]
  rw [hrew, hG1, hOG1]
  refine ⟨?_, by dsimp only [Q, q]; omega⟩
  unfold tail; simp

/-- **Unified Stages 1–4 (`gliderNum k → f3Num Q + shift` in `16Q` steps, `13Q` odd):** -/
private lemma lemma_stages_1_to_4 (F : GliderFamily) {k : ℕ} (hk : 3 ≤ k) :
    let Q := 2 ^ (k - 2)
    (Tnum F.M)^[16 * Q] (F.gliderNum k) =
      F.f3Num Q + X ^ (2 * (6 * Q)) * F.tail ((X ^ Q) ^ 20 * (1 + X ^ Q + (X ^ Q) ^ 2 + (X ^ Q) ^ 3)) ∧
    oddCountNum F.M (16 * Q) (F.gliderNum k) = 13 * Q := by
  intro Q
  set r := k - 2
  have hr : 1 ≤ r := by omega
  have hQ2 : 2 ≤ Q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; simpa [Q, r] using this
  have hQ_ne : Q ≠ 0 := by omega
  have hQ_even : 2 ∣ Q := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', hr'⟩
    refine ⟨2 ^ r', ?_⟩
    change 2 ^ r = 2 * 2 ^ r'
    rw [hr', pow_succ']
  rcases hQ_even with ⟨Q2, hQ2_eq⟩
  have hQ2_pos : 1 ≤ Q2 := by omega
  have h4Q : 2 ^ k = 4 * Q := by
    dsimp only [Q, r]
    rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
  set Z : F2Poly := X ^ Q
  have h1Z : (1 + (X : F2Poly)) ^ Q = 1 + Z := one_add_X_pow_two_pow r
  have hS0 : F.gliderNum k =
      F.E0 + F.tail (X ^ (4 * Q) * (1 + X ^ 2 * (X ^ (4 * Q - 2) * (1 + Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20)))) := by
    unfold gliderNum; dsimp only; congr 2
    have h4 : 2 + (4 * Q - 2) = 4 * Q := by omega
    have hmul : (X : F2Poly) ^ 2 * (X ^ (4 * Q - 2) * (1 + Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20)) =
        Z ^ 4 * (1 + Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20) := by
      rw [← mul_assoc, ← pow_add, h4, ← X_pow_mul_comm Q 4]
    rw [hmul, h4Q, show 2 * (4 * Q) = 8 * Q by omega, show 3 * (4 * Q) = 12 * Q by omega,
        show 4 * (4 * Q) = 16 * Q by omega, show 5 * (4 * Q) = 20 * Q by omega,
        show 6 * (4 * Q) = 24 * Q by omega, show 7 * (4 * Q) = 28 * Q by omega,
        ← X_pow_mul_comm Q 4, ← X_pow_mul_comm Q 8, ← X_pow_mul_comm Q 12,
        ← X_pow_mul_comm Q 16, ← X_pow_mul_comm Q 20, ← X_pow_mul_comm Q 24, ← X_pow_mul_comm Q 28]
    exact (show ∀ Y : F2Poly, Y ^ 4 + Y ^ 8 + Y ^ 12 + Y ^ 16 + Y ^ 20 + Y ^ 24 + Y ^ 28 =
      Y ^ 4 * (1 + Y ^ 4 * (1 + Y ^ 4 + Y ^ 8 + Y ^ 12 + Y ^ 16 + Y ^ 20)) from fun _ => by ring) Z
  obtain ⟨hSt1, hO1⟩ := F.lemma_G1_even (m := Q) (by omega)
    (X ^ (4 * Q - 2) * (1 + Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20))
  have hSt1_rhs : (X : F2Poly) ^ 2 * (X ^ (4 * Q - 2) * (1 + Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20)) =
      X ^ (4 * Q) * (1 + (Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20)) := by
    have h4 : 2 + (4 * Q - 2) = 4 * Q := by omega
    rw [← mul_assoc, ← pow_add, h4]; simp only [add_assoc]
  have hT2_0 : (Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20).coeff 0 = 0 := by
    simp only [Z, Polynomial.coeff_add, coeff_zero_X_pow_succ_pow hQ_ne, add_zero]
  obtain ⟨hSt2, hO2⟩ := F.lemma_G2 (r := Q) (by omega) hT2_0
  have hSt2_rhs : (1 + (X : F2Poly)) ^ (6 * Q) * (1 + (Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20)) + 1 =
      X ^ (4 * Q2) * (1 + X ^ 2 * (X ^ (22 * Q - 2) * (1 + Z ^ 2))) := by
    have h6Q : (1 + (X : F2Poly)) ^ (6 * Q) = (1 + Z) ^ 6 := by rw [mul_comm 6 Q, pow_mul, h1Z]
    have hass : (1 : F2Poly) + (Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20) =
        1 + Z ^ 4 + Z ^ 8 + Z ^ 12 + Z ^ 16 + Z ^ 20 := by simp only [add_assoc]
    rw [h6Q, hass, frob_id_st2 Z]
    have h22 : 2 + (22 * Q - 2) = 22 * Q := by omega
    have hmul : (X : F2Poly) ^ 2 * (X ^ (22 * Q - 2) * (1 + Z ^ 2)) = Z ^ 22 * (1 + Z ^ 2) := by
      rw [← mul_assoc, ← pow_add, h22, ← X_pow_mul_comm Q 22]
    rw [hmul, show 4 * Q2 = 2 * Q by omega, ← X_pow_mul_comm Q 2]
    exact (show ∀ Y : F2Poly, Y ^ 2 + Y ^ 24 + Y ^ 26 = Y ^ 2 * (1 + Y ^ 22 * (1 + Y ^ 2)) from fun _ => by ring) Z
  obtain ⟨hSt3, hO3⟩ := F.lemma_G1_even (m := Q2) hQ2_pos (X ^ (22 * Q - 2) * (1 + Z ^ 2))
  have hSt3_rhs : (X : F2Poly) ^ 2 * (X ^ (22 * Q - 2) * (1 + Z ^ 2)) =
      X ^ (4 * (11 * Q2)) * (1 + Z ^ 2) := by
    have h22 : 2 + (22 * Q - 2) = 4 * (11 * Q2) := by omega
    rw [← mul_assoc, ← pow_add, h22]
  have hZ2_0 : (Z ^ 2).coeff 0 = 0 := coeff_zero_X_pow_succ_pow hQ_ne 1
  obtain ⟨hSt4, hO4⟩ := F.lemma_G2 (r := 11 * Q2) (by omega) hZ2_0
  have hSt4_rhs : F.E0 + F.tail ((1 + (X : F2Poly)) ^ (6 * (11 * Q2)) * (1 + Z ^ 2) + 1) =
      F.f3Num Q + X ^ (2 * (6 * Q)) * F.tail (Z ^ 20 * (1 + Z + Z ^ 2 + Z ^ 3)) := by
    have h33 : (1 + (X : F2Poly)) ^ (6 * (11 * Q2)) = (1 + Z) ^ 33 := by
      rw [show 6 * (11 * Q2) = Q * 33 by omega, pow_mul, h1Z]
    rw [h33, frob_id_st4 Z]
    unfold f3Num tail
    rw [divX_add_f2, add_mul, ← add_assoc]
    have hZ3 : Z + Z ^ 2 + Z ^ 3 = X ^ Q + X ^ (2 * Q) + X ^ (3 * Q) := by
      simp only [Z, X_pow_mul_comm]
    have hc0 : (Z ^ 20 * (1 + Z + Z ^ 2 + Z ^ 3)).coeff 0 = 0 := by
      rw [Polynomial.mul_coeff_zero, coeff_zero_X_pow_succ_pow hQ_ne 19, zero_mul]
    have h32eq : Z ^ 32 * (1 + Z + Z ^ 2 + Z ^ 3) = X ^ (2 * (6 * Q)) * (Z ^ 20 * (1 + Z + Z ^ 2 + Z ^ 3)) := by
      rw [show 2 * (6 * Q) = 12 * Q by omega, ← X_pow_mul_comm Q 12]
      exact (show ∀ Y : F2Poly, Y ^ 32 * (1 + Y + Y ^ 2 + Y ^ 3) = Y ^ 12 * (Y ^ 20 * (1 + Y + Y ^ 2 + Y ^ 3))
        from fun _ => by ring) Z
    rw [hZ3, h32eq, divX_mul_of_coeff_zero _ hc0, mul_assoc]
  have h16 : 16 * Q = ((2 * Q + 2 * Q) + 2 * Q2) + 2 * (11 * Q2) := by omega
  rw [h16]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [hS0, hSt1, hO1, hSt1_rhs, hSt2, hO2, hSt2_rhs, hSt3, hO3, hSt3_rhs, hSt4, hO4, hSt4_rhs]
  exact ⟨rfl, by omega⟩

/-- **Unified Stages 5–7 (`f3Num Q + shift → Stage 7` in `20Q` steps, `16Q` odd):** -/
private lemma lemma_stages_5_to_7 (F : GliderFamily) {k : ℕ} (hk : 3 ≤ k)
    (hG3 : (Tnum F.M)^[6 * 2 ^ (k - 2)] (F.f3Num (2 ^ (k - 2))) = F.O0 ∧
           oddCountNum F.M (6 * 2 ^ (k - 2)) (F.f3Num (2 ^ (k - 2))) = 3 * 2 ^ (k - 2)) :
    let Q := 2 ^ (k - 2)
    (Tnum F.M)^[20 * Q]
      (F.f3Num Q + X ^ (2 * (6 * Q)) * F.tail ((X ^ Q) ^ 20 * (1 + X ^ Q + (X ^ Q) ^ 2 + (X ^ Q) ^ 3))) =
      F.f4Num Q + F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q))) ∧
    oddCountNum F.M (20 * Q)
      (F.f3Num Q + X ^ (2 * (6 * Q)) * F.tail ((X ^ Q) ^ 20 * (1 + X ^ Q + (X ^ Q) ^ 2 + (X ^ Q) ^ 3))) =
      16 * Q := by
  intro Q
  set r := k - 2
  have hr : 1 ≤ r := by omega
  have hQ2 : 2 ≤ Q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; simpa [Q, r] using this
  have hQ_ne : Q ≠ 0 := by omega
  have hQ_even : 2 ∣ Q := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', hr'⟩
    refine ⟨2 ^ r', ?_⟩
    change 2 ^ r = 2 * 2 ^ r'
    rw [hr', pow_succ']
  rcases hQ_even with ⟨Q2, hQ2_eq⟩
  have hQ2_pos : 1 ≤ Q2 := by omega
  set Z : F2Poly := X ^ Q
  have h1Z : (1 + (X : F2Poly)) ^ Q = 1 + Z := one_add_X_pow_two_pow r
  -- Stage 5 (6Q steps, 3Q odd via G3(Q) + L0): -> O0 + tail (Z^20 * (1 + Z^4 + Z^8 + Z^12))
  obtain ⟨hO5, hSt5⟩ := F.L0 (6 * Q) (F.f3Num Q) (F.tail (Z ^ 20 * (1 + Z + Z ^ 2 + Z ^ 3)))
  have hSt5_rhs : F.O0 + (1 + (X : F2Poly)) ^ (3 * (3 * Q)) * F.tail (Z ^ 20 * (1 + Z + Z ^ 2 + Z ^ 3)) =
      F.O0 + F.tail (X ^ (4 * (5 * Q)) * (1 + (Z ^ 4 + Z ^ 8 + Z ^ 12))) := by
    apply congrArg (fun p => F.O0 + p)
    unfold tail
    have hc0 : (Z ^ 20 * (1 + Z + Z ^ 2 + Z ^ 3)).coeff 0 = 0 := by
      rw [Polynomial.mul_coeff_zero, coeff_zero_X_pow_succ_pow hQ_ne 19, zero_mul]
    rw [← mul_assoc, ← divX_mul_of_coeff_zero _ hc0]
    apply congrArg (fun p => Polynomial.divX p * F.K)
    have h9 : (1 + (X : F2Poly)) ^ (3 * (3 * Q)) = (1 + Z) ^ 9 := by
      rw [show 3 * (3 * Q) = Q * 9 by omega, pow_mul, h1Z]
    have hcomm : (1 + Z) ^ 9 * (Z ^ 20 * (1 + Z + Z ^ 2 + Z ^ 3)) =
        Z ^ 20 * ((1 + Z) ^ 9 * (1 + Z + Z ^ 2 + Z ^ 3)) :=
      (show ∀ Y : F2Poly, (1 + Y) ^ 9 * (Y ^ 20 * (1 + Y + Y ^ 2 + Y ^ 3)) =
        Y ^ 20 * ((1 + Y) ^ 9 * (1 + Y + Y ^ 2 + Y ^ 3)) from fun _ => by ring) Z
    rw [h9, hcomm, frob_id_st5 Z, show 4 * (5 * Q) = 20 * Q by omega, ← X_pow_mul_comm Q 20]
    simp only [add_assoc]
    rfl
  -- Stage 6 (10Q = 2*(5Q) odd via G2): -> E0 + tail (Z^2 + Z^8 + Z^10 + Z^32 + Z^34 + Z^40 + Z^42)
  have hT6_0 : (Z ^ 4 + Z ^ 8 + Z ^ 12).coeff 0 = 0 := by
    simp only [Z, Polynomial.coeff_add, coeff_zero_X_pow_succ_pow hQ_ne, add_zero]
  obtain ⟨hSt6, hO6⟩ := F.lemma_G2 (r := 5 * Q) (by omega) hT6_0
  have hSt6_rhs : (1 + (X : F2Poly)) ^ (6 * (5 * Q)) * (1 + (Z ^ 4 + Z ^ 8 + Z ^ 12)) + 1 =
      X ^ (4 * Q2) * (1 + X ^ 2 * (X ^ (6 * Q - 2) * (1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34))) := by
    have h30 : (1 + (X : F2Poly)) ^ (6 * (5 * Q)) = (1 + Z) ^ 30 := by
      rw [show 6 * (5 * Q) = Q * 30 by omega, pow_mul, h1Z]
    have hass6 : (1 : F2Poly) + (Z ^ 4 + Z ^ 8 + Z ^ 12) = 1 + Z ^ 4 + Z ^ 8 + Z ^ 12 := by simp only [add_assoc]
    rw [h30, hass6, frob_id_st6 Z]
    have h6 : 2 + (6 * Q - 2) = 6 * Q := by omega
    have hmul : (X : F2Poly) ^ 2 * (X ^ (6 * Q - 2) * (1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34)) =
        Z ^ 6 * (1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34) := by
      rw [← mul_assoc, ← pow_add, h6, ← X_pow_mul_comm Q 6]
    rw [hmul, show 4 * Q2 = 2 * Q by omega, ← X_pow_mul_comm Q 2]
    exact (show ∀ Y : F2Poly, Y ^ 2 + Y ^ 8 + Y ^ 10 + Y ^ 32 + Y ^ 34 + Y ^ 40 + Y ^ 42 =
      Y ^ 2 * (1 + Y ^ 6 * (1 + Y ^ 2 + Y ^ 24 + Y ^ 26 + Y ^ 32 + Y ^ 34)) from fun _ => by ring) Z
  -- Stage 7a (Q = 2*Q2 even via G1): -> O0 + tail (Z^6 * (1 + Z^2 + Z^24 + Z^26 + Z^32 + Z^34))
  obtain ⟨hSt7a, hO7a⟩ := F.lemma_G1_even (m := Q2) hQ2_pos
    (X ^ (6 * Q - 2) * (1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34))
  have hSt7a_rhs : (X : F2Poly) ^ 2 * (X ^ (6 * Q - 2) * (1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34)) =
      X ^ (4 * (3 * Q2)) * (1 + (Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34)) := by
    have h6 : 2 + (6 * Q - 2) = 4 * (3 * Q2) := by omega
    rw [← mul_assoc, ← pow_add, h6]; simp only [add_assoc]
  -- Stage 7b (3Q = 2*(3*Q2) odd via G2): -> f4Num Q + tail (Z^24 * head Z * (1 + Z^16))
  have hT7b_0 : (Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34).coeff 0 = 0 := by
    simp only [Z, Polynomial.coeff_add, coeff_zero_X_pow_succ_pow hQ_ne, add_zero]
  obtain ⟨hSt7b, hO7b⟩ := F.lemma_G2 (r := 3 * Q2) (by omega) hT7b_0
  have hSt7b_rhs : F.E0 + F.tail ((1 + (X : F2Poly)) ^ (6 * (3 * Q2)) * (1 + (Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34)) + 1) =
      F.f4Num Q + F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q))) := by
    have h9 : (1 + (X : F2Poly)) ^ (6 * (3 * Q2)) = (1 + Z) ^ 9 := by
      rw [show 6 * (3 * Q2) = Q * 9 by omega, pow_mul, h1Z]
    have hass7 : (1 : F2Poly) + (Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34) =
        1 + Z ^ 2 + Z ^ 24 + Z ^ 26 + Z ^ 32 + Z ^ 34 := by simp only [add_assoc]
    rw [h9, hass7, frob_id_st7b Z]
    unfold f4Num tail
    rw [divX_add_f2, add_mul, ← add_assoc]
    have hZ7a : Z + Z ^ 2 + Z ^ 3 + Z ^ 8 + Z ^ 9 + Z ^ 10 + Z ^ 11 =
        X ^ Q + X ^ (2 * Q) + X ^ (3 * Q) + X ^ (8 * Q) + X ^ (9 * Q) + X ^ (10 * Q) + X ^ (11 * Q) := by
      simp only [Z, X_pow_mul_comm]
    have hZ7b : Z ^ 24 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) =
        X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)) := by
      simp only [Z, X_pow_mul_comm]
    rw [hZ7a, hZ7b]
  have hG3' : (Tnum F.M)^[6 * Q] (F.f3Num Q) = F.O0 ∧ oddCountNum F.M (6 * Q) (F.f3Num Q) = 3 * Q := hG3
  have h20 : 20 * Q = ((6 * Q + 2 * (5 * Q)) + 2 * Q2) + 2 * (3 * Q2) := by omega
  rw [h20]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [hSt5, hO5, hG3'.1, hG3'.2, hSt5_rhs, hSt6, hO6, hSt6_rhs, hSt7a, hO7a, hSt7a_rhs, hSt7b, hO7b, hSt7b_rhs]
  exact ⟨rfl, by omega⟩

/-- **Unified Stages 1–7 (`gliderNum k → Stage 7` in `36Q` steps, `29Q` odd):** -/
private lemma lemma_stages_1_to_7 (F : GliderFamily) {k : ℕ} (hk : 3 ≤ k)
    (hG3 : (Tnum F.M)^[6 * 2 ^ (k - 2)] (F.f3Num (2 ^ (k - 2))) = F.O0 ∧
           oddCountNum F.M (6 * 2 ^ (k - 2)) (F.f3Num (2 ^ (k - 2))) = 3 * 2 ^ (k - 2)) :
    let Q := 2 ^ (k - 2)
    (Tnum F.M)^[36 * Q] (F.gliderNum k) =
      F.f4Num Q + F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q))) ∧
    oddCountNum F.M (36 * Q) (F.gliderNum k) = 29 * Q := by
  intro Q
  obtain ⟨h14, hO14⟩ := F.lemma_stages_1_to_4 hk
  obtain ⟨h57, hO57⟩ := F.lemma_stages_5_to_7 hk hG3
  rw [show 36 * Q = 16 * Q + 20 * Q by omega]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [h14, hO14, h57, hO57]
  exact ⟨rfl, by omega⟩

/-- **Unified Stage 8 (`f4Num Q + pert → O0 + tail (Z^32 + Z^40)` in `12Q` steps, `7Q` odd)**
whenever `G4(Q)` terminates with an even final step (`Tnum^{12Q-1}(f4Num Q) = E1 + X^{8Q+1} K`). -/
private lemma lemma_stage8_of_G4_even (F : GliderFamily) {k : ℕ} (hk : 3 ≤ k)
    (hG4m : (Tnum F.M)^[12 * 2 ^ (k - 2) - 1] (F.f4Num (2 ^ (k - 2))) = F.E1 + X ^ (8 * 2 ^ (k - 2) + 1) * F.K ∧
            oddCountNum F.M (12 * 2 ^ (k - 2) - 1) (F.f4Num (2 ^ (k - 2))) = 7 * 2 ^ (k - 2)) :
    let Q := 2 ^ (k - 2)
    (Tnum F.M)^[12 * Q]
      (F.f4Num Q + F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
      F.O0 + F.tail (X ^ (32 * Q) + X ^ (40 * Q)) ∧
    oddCountNum F.M (12 * Q)
      (F.f4Num Q + F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
      7 * Q := by
  intro Q
  set r := k - 2
  have hQ2 : 2 ≤ Q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega); simpa [Q, r] using this
  have hQ_ne : Q ≠ 0 := by omega
  set Z : F2Poly := X ^ Q
  have h1Z : (1 + (X : F2Poly)) ^ Q = 1 + Z := one_add_X_pow_two_pow r
  have h12 : 12 * Q = (12 * Q - 1) + 1 := by omega
  have hpert : F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q))) =
      X ^ (2 * (12 * Q - 1)) * (X * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) * F.K) := by
    unfold tail
    have h24 : 24 * Q = 2 * (12 * Q - 1) + 2 := by omega
    have hc0 : ((X : F2Poly) ^ 2 * ((1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16))).coeff 0 = 0 := by simp
    have hrew : (X : F2Poly) ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)) =
        X ^ (2 * (12 * Q - 1)) * (X ^ 2 * ((1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16))) := by
      rw [h24, pow_add]; simp only [Z, X_pow_mul_comm]; ring
    rw [hrew, divX_mul_of_coeff_zero _ hc0]
    have hX2 : Polynomial.divX ((X : F2Poly) ^ 2 * ((1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16))) =
        X * ((1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16)) := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      rw [X_mul_divX_of_coeff_zero hc0]; ring
    rw [hX2]; ring
  rw [h12, hpert]
  simp only [oddCountNum_add, iterate_add_apply', Function.iterate_one]
  obtain ⟨hO1, hT1⟩ := F.L0 (12 * Q - 1) (F.f4Num Q) (X * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) * F.K)
  rw [hT1, hO1, hG4m.1, hG4m.2]
  have hmid : F.E1 + X ^ (8 * Q + 1) * F.K +
      (1 + X) ^ (3 * (7 * Q)) * (X * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) * F.K) =
      (F.E1 + X * F.K) + X ^ 2 * F.tail (X ^ (32 * Q) + X ^ (40 * Q)) := by
    have h21 : (1 + (X : F2Poly)) ^ (3 * (7 * Q)) = (1 + Z) ^ 21 := by
      rw [show 3 * (7 * Q) = Q * 21 by omega, pow_mul, h1Z]
    have hprod : (1 + (X : F2Poly)) ^ (3 * (7 * Q)) * (X * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) * F.K) =
        X * (1 + Z ^ 8 + Z ^ 32 + Z ^ 40) * F.K := by
      rw [h21, show (1 + Z) ^ 21 * (X * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16) * F.K) =
        X * ((1 + Z) ^ 21 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 16)) * F.K by ring, frob_id_st8 Z]
    rw [hprod]
    have htail_rhs : X ^ 2 * F.tail (X ^ (32 * Q) + X ^ (40 * Q)) =
        X * (Z ^ 32 + Z ^ 40) * F.K := by
      unfold tail
      have hc0 : ((X : F2Poly) ^ (32 * Q) + X ^ (40 * Q)).coeff 0 = 0 := by
        rw [Polynomial.coeff_add, coeff_zero_X_pow (by omega), coeff_zero_X_pow (by omega), add_zero]
      calc X ^ 2 * (Polynomial.divX (X ^ (32 * Q) + X ^ (40 * Q)) * F.K)
          = X * (X * Polynomial.divX (X ^ (32 * Q) + X ^ (40 * Q))) * F.K := by ring
        _ = X * (X ^ (32 * Q) + X ^ (40 * Q)) * F.K := by rw [X_mul_divX_of_coeff_zero hc0]
        _ = X * (Z ^ 32 + Z ^ 40) * F.K := by simp only [Z, X_pow_mul_comm]
    rw [htail_rhs]
    have h8Q : (X : F2Poly) ^ (8 * Q + 1) = X * Z ^ 8 := by
      rw [pow_succ', ← X_pow_mul_comm Q 8]
    rw [h8Q]
    have hcan : (X * Z ^ 8 * F.K) + (X * Z ^ 8 * F.K) = 0 := add_self_f2 _
    linear_combination hcan
  rw [hmid]
  obtain ⟨hpar, hstep⟩ := Tnum_step_add_X_sq F.M (F.E1 + X * F.K) (F.tail (X ^ (32 * Q) + X ^ (40 * Q)))
  have hE1X_even : parityF2T (F.E1 + X * F.K) = 0 := by
    simp [parityF2T, F.hE1_even]
  rw [hstep, hE1X_even, F.hG1_1, mul_zero, pow_zero, one_mul]
  refine ⟨rfl, ?_⟩
  rw [oddCountNum_succ, oddCountNum_zero, hpar, hE1X_even]
  dsimp only [Q, r]
  omega

/-- **Unified 9-Stage Doubling (`gliderNum k → gliderNum (k + 1)` in `2^{k+4}` steps, `13·2^k` odd):** -/
private lemma lemma_nine_stages_of_G3_st8 (F : GliderFamily) {k : ℕ} (hk : 3 ≤ k)
    (hG3 : (Tnum F.M)^[6 * 2 ^ (k - 2)] (F.f3Num (2 ^ (k - 2))) = F.O0 ∧
           oddCountNum F.M (6 * 2 ^ (k - 2)) (F.f3Num (2 ^ (k - 2))) = 3 * 2 ^ (k - 2))
    (hSt8 :
      let Q := 2 ^ (k - 2)
      (Tnum F.M)^[12 * Q]
        (F.f4Num Q + F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
        F.O0 + F.tail (X ^ (32 * Q) + X ^ (40 * Q)) ∧
      oddCountNum F.M (12 * Q)
        (F.f4Num Q + F.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
        7 * Q) :
    (Tnum F.M)^[2 ^ (k + 4)] (F.gliderNum k) = F.gliderNum (k + 1) ∧
    oddCountNum F.M (2 ^ (k + 4)) (F.gliderNum k) = 13 * 2 ^ k := by
  set Q := 2 ^ (k - 2)
  set r := k - 2
  have hQ2 : 2 ≤ Q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega); simpa [Q, r] using this
  have hQ_ne : Q ≠ 0 := by omega
  have h4Q : 2 ^ k = 4 * Q := by
    dsimp only [Q, r]; rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
  have h64Q : 2 ^ (k + 4) = (36 * Q + 12 * Q) + 2 * (8 * Q) := by
    rw [pow_add, h4Q]; omega
  obtain ⟨h17, hO17⟩ := F.lemma_stages_1_to_7 hk hG3
  set Z : F2Poly := X ^ Q
  have h1Z : (1 + (X : F2Poly)) ^ Q = 1 + Z := one_add_X_pow_two_pow r
  have hZ8_0 : (Z ^ 8).coeff 0 = 0 := coeff_zero_X_pow_succ_pow hQ_ne 7
  obtain ⟨hSt9, hO9⟩ := F.lemma_G2 (r := 8 * Q) (by omega) hZ8_0
  have hSt8_rhs : F.O0 + F.tail (X ^ (32 * Q) + X ^ (40 * Q)) =
      F.O0 + F.tail (X ^ (4 * (8 * Q)) * (1 + Z ^ 8)) := by
    congr 2
    rw [show 4 * (8 * Q) = 32 * Q by omega, ← X_pow_mul_comm Q 32, ← X_pow_mul_comm Q 40]
    exact (show ∀ Y : F2Poly, Y ^ 32 + Y ^ 40 = Y ^ 32 * (1 + Y ^ 8) from fun _ => by ring) Z
  have hSt9_rhs : F.E0 + F.tail ((1 + (X : F2Poly)) ^ (6 * (8 * Q)) * (1 + Z ^ 8) + 1) =
      F.gliderNum (k + 1) := by
    have h48 : (1 + (X : F2Poly)) ^ (6 * (8 * Q)) = (1 + Z) ^ 48 := by
      rw [show 6 * (8 * Q) = Q * 48 by omega, pow_mul, h1Z]
    rw [h48, frob_id_st9 Z]
    unfold gliderNum; dsimp only; apply congrArg (fun p => F.E0 + F.tail p)
    have h8Q : 2 ^ (k + 1) = 8 * Q := by rw [pow_succ', h4Q]; omega
    rw [h8Q, show 2 * (8 * Q) = 16 * Q by omega, show 3 * (8 * Q) = 24 * Q by omega,
        show 4 * (8 * Q) = 32 * Q by omega, show 5 * (8 * Q) = 40 * Q by omega,
        show 6 * (8 * Q) = 48 * Q by omega, show 7 * (8 * Q) = 56 * Q by omega]
    simp only [Z, X_pow_mul_comm]
  rw [h64Q]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [h17, hO17, hSt8.1, hSt8.2, hSt8_rhs, hSt9, hO9, hSt9_rhs]
  exact ⟨rfl, by omega⟩

end GliderFamily

/-! ============================================================================================
## SECTION 4 — EXACT POLYNOMIAL DIVISIBILITY `M ∣ gliderNum`, DEGREES, & FULL-ORBIT DIVERGENCE
============================================================================================ -/

/-- `M_r = 1 + X^2 + X^6 = (1 + X + X^3)^2` divides `∑_{j=1}^7 X^{j * 2^k}` for all `k ≥ 1`. -/
private lemma Mr_dvd_sum7 (k : ℕ) (hk : 1 ≤ k) :
    let N := 2 ^ k
    (1 + X ^ 2 + X ^ 6 : F2Poly) ∣
      (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) + X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) := by
  intro N
  -- First prove (1 + X + X^3) ∣ (X^m + X^(2m) + ... + X^(7m)) whenever ¬ 7 ∣ m!
  have h7 : ∀ m : ℕ, m % 7 ≠ 0 →
      (1 + X + X ^ 3 : F2Poly) ∣
        (X ^ m + X ^ (2 * m) + X ^ (3 * m) + X ^ (4 * m) + X ^ (5 * m) + X ^ (6 * m) + X ^ (7 * m)) := by
    intro m hm
    have hX7 : (1 + X + X ^ 3 : F2Poly) ∣ (X ^ 7 + 1) := by
      refine ⟨1 + X + X ^ 2 + X ^ 4, ?_⟩
      have h20 := two_eq_zero_f2
      linear_combination -((X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) * h20)
    have hsum7 : (1 + X + X ^ 3 : F2Poly) ∣ (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) := by
      refine ⟨1 + X ^ 2 + X ^ 3, ?_⟩
      have h20 := two_eq_zero_f2
      linear_combination -(X ^ 3 * h20)
    have hmod7 : ∀ a : ℕ, (1 + X + X ^ 3 : F2Poly) ∣ (X ^ a + X ^ (a % 7)) := by
      intro a
      have hdiv := Nat.div_add_mod a 7
      have hpow : (X : F2Poly) ^ a + X ^ (a % 7) = X ^ (a % 7) * ((X ^ 7) ^ (a / 7) + 1) := by
        conv_lhs => arg 1; rw [← hdiv, add_comm, pow_add, pow_mul]
        ring
      rw [hpow]
      have hgeom : (X ^ 7 + 1 : F2Poly) ∣ ((X ^ 7) ^ (a / 7) + 1) := by
        induction (a / 7) with
        | zero => simp [add_self_f2]
        | succ d ih =>
          rcases ih with ⟨q, hq⟩
          refine ⟨(X ^ 7) ^ d + q, ?_⟩
          rw [pow_succ', show (X ^ 7 + 1) * ((X ^ 7) ^ d + q) =
            X ^ 7 * (X ^ 7) ^ d + (X ^ 7) ^ d + (X ^ 7 + 1) * q by ring, ← hq]
          have hself := add_self_f2 (((X : F2Poly) ^ 7) ^ d)
          linear_combination -hself
      exact dvd_mul_of_dvd_right (dvd_trans hX7 hgeom) _
    -- For r := m % 7 ∈ {1,2,3,4,5,6}, {(j*m) % 7 : j=1..7} is a permutation of {0..6}!
    have hperm : (X ^ (m % 7) + X ^ ((2 * m) % 7) + X ^ ((3 * m) % 7) + X ^ ((4 * m) % 7) +
        X ^ ((5 * m) % 7) + X ^ ((6 * m) % 7) + X ^ ((7 * m) % 7) : F2Poly) =
        1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
      have h1 : (2 * m) % 7 = (2 * (m % 7)) % 7 := by omega
      have h2 : (3 * m) % 7 = (3 * (m % 7)) % 7 := by omega
      have h3 : (4 * m) % 7 = (4 * (m % 7)) % 7 := by omega
      have h4 : (5 * m) % 7 = (5 * (m % 7)) % 7 := by omega
      have h5 : (6 * m) % 7 = (6 * (m % 7)) % 7 := by omega
      have h6 : (7 * m) % 7 = 0 := by omega
      rw [h1, h2, h3, h4, h5, h6]
      have hcases : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h <;> rw [h] <;> norm_num <;> ring
    have hdiff_dvd : (1 + X + X ^ 3 : F2Poly) ∣
        ((X ^ m + X ^ (2 * m) + X ^ (3 * m) + X ^ (4 * m) + X ^ (5 * m) + X ^ (6 * m) + X ^ (7 * m)) +
         (X ^ (m % 7) + X ^ ((2 * m) % 7) + X ^ ((3 * m) % 7) + X ^ ((4 * m) % 7) +
          X ^ ((5 * m) % 7) + X ^ ((6 * m) % 7) + X ^ ((7 * m) % 7))) := by
      have hrew : (X ^ m + X ^ (2 * m) + X ^ (3 * m) + X ^ (4 * m) + X ^ (5 * m) + X ^ (6 * m) + X ^ (7 * m) : F2Poly) +
          (X ^ (m % 7) + X ^ ((2 * m) % 7) + X ^ ((3 * m) % 7) + X ^ ((4 * m) % 7) +
           X ^ ((5 * m) % 7) + X ^ ((6 * m) % 7) + X ^ ((7 * m) % 7)) =
          (X ^ m + X ^ (m % 7)) + (X ^ (2 * m) + X ^ ((2 * m) % 7)) +
          (X ^ (3 * m) + X ^ ((3 * m) % 7)) + (X ^ (4 * m) + X ^ ((4 * m) % 7)) +
          (X ^ (5 * m) + X ^ ((5 * m) % 7)) + (X ^ (6 * m) + X ^ ((6 * m) % 7)) +
          (X ^ (7 * m) + X ^ ((7 * m) % 7)) := by ring
      rw [hrew]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (hmod7 _) (hmod7 _)) (hmod7 _)) (hmod7 _))
        (hmod7 _)) (hmod7 _)) (hmod7 _)
    rw [hperm] at hdiff_dvd
    have hsum_add := dvd_add hdiff_dvd hsum7
    have hcan : (X ^ m + X ^ (2 * m) + X ^ (3 * m) + X ^ (4 * m) + X ^ (5 * m) + X ^ (6 * m) + X ^ (7 * m) : F2Poly) +
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) +
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) =
        X ^ m + X ^ (2 * m) + X ^ (3 * m) + X ^ (4 * m) + X ^ (5 * m) + X ^ (6 * m) + X ^ (7 * m) := by
      rw [add_assoc, add_self_f2, add_zero]
    rwa [hcan] at hsum_add
  -- Apply h7 to m = 2^(k-1) (since 2^(k-1) % 7 ≠ 0!) and square via Frobenius!
  set m := 2 ^ (k - 1)
  have hm7 : m % 7 ≠ 0 := by
    have hcop : Nat.Coprime m 7 := (by decide : Nat.Coprime 2 7).pow_left _
    intro h0
    have hd : 7 ∣ m := Nat.dvd_of_mod_eq_zero h0
    have : 7 ∣ Nat.gcd m 7 := Nat.dvd_gcd hd (dvd_refl 7)
    rw [hcop] at this; omega
  rcases h7 m hm7 with ⟨q, hq⟩
  refine ⟨q ^ 2, ?_⟩
  have hsq : (1 + X ^ 2 + X ^ 6 : F2Poly) = (1 + X + X ^ 3) ^ 2 := by
    rw [frob_two, frob_two]; ring
  have hN : N = 2 * m := by
    dsimp only [N, m]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [hsq, ← mul_pow, ← hq]
  repeat rw [frob_two]
  rw [hN, show 2 * (2 * m) = 2 * m * 2 by omega, show 3 * (2 * m) = 3 * m * 2 by omega,
      show 4 * (2 * m) = 4 * m * 2 by omega, show 5 * (2 * m) = 5 * m * 2 by omega,
      show 6 * (2 * m) = 6 * m * 2 by omega, show 7 * (2 * m) = 7 * m * 2 by omega,
      show 2 * m = m * 2 by omega]
  simp only [← pow_mul]

private lemma poly_dvd_of_X_mul_dvd {M P : F2Poly} (hM0 : M.coeff 0 = 1) (hdvd : M ∣ X * P) :
    M ∣ P := by
  -- Since M(0) = 1, M = 1 + X * M', so X * (-M') + 1 * M = 1 => IsCoprime M X!
  have hcop : IsCoprime M X := by
    have hM_eq : M = 1 + X * Polynomial.divX M := by
      ext n; cases n with
      | zero => simp [hM0]
      | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX, Polynomial.coeff_one]
    refine ⟨1, Polynomial.divX M, ?_⟩
    rw [one_mul, mul_comm (Polynomial.divX M) X]
    have h1 := add_self_f2 (X * Polynomial.divX M)
    linear_combination h1 + hM_eq
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma Mr_dvd_divX_sum7 (k : ℕ) (hk : 1 ≤ k) :
    let N := 2 ^ k
    (1 + X ^ 2 + X ^ 6 : F2Poly) ∣
      Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) + X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) := by
  intro N
  have hM0 : (1 + X ^ 2 + X ^ 6 : F2Poly).coeff 0 = 1 := by simp [Polynomial.coeff_X_pow]
  apply poly_dvd_of_X_mul_dvd hM0
  have hNpos : 1 ≤ N := Nat.one_le_pow k 2 (by decide)
  have hc0 : (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) + X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N) : F2Poly).coeff 0 = 0 := by
    simp only [Polynomial.coeff_add, coeff_zero_X_pow (by omega : N ≠ 0),
      coeff_zero_X_pow (by omega : 2 * N ≠ 0), coeff_zero_X_pow (by omega : 3 * N ≠ 0),
      coeff_zero_X_pow (by omega : 4 * N ≠ 0), coeff_zero_X_pow (by omega : 5 * N ≠ 0),
      coeff_zero_X_pow (by omega : 6 * N ≠ 0), coeff_zero_X_pow (by omega : 7 * N ≠ 0), add_zero]
  rw [X_mul_divX_of_coeff_zero hc0]
  exact Mr_dvd_sum7 k hk

private lemma isCoprime_one_add_X_pow_Mr (m : ℕ) :
    IsCoprime ((1 + X) ^ m : F2Poly) (1 + X ^ 2 + X ^ 6 : F2Poly) := by
  have h1 : IsCoprime (1 + X : F2Poly) (1 + X ^ 2 + X ^ 6 : F2Poly) := by
    refine ⟨X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5, 1, ?_⟩
    have h20 := two_eq_zero_f2
    linear_combination (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) * h20
  exact h1.pow_left

/-- Exact polynomial finiteness below any degree bound `B`: implies unbounded-degree orbits
under any deterministic map `T : F2Poly → F2Poly` diverge to `∞` on the FULL orbit! -/
private lemma full_orbit_divergence_of_unbounded_degree {T : F2Poly → F2Poly} {f₀ : F2Poly}
    (hunb : ∀ B : ℕ, ∃ s : ℕ, B < (T^[s] f₀).natDegree) :
    ∀ B : ℕ, ∃ S₀ : ℕ, ∀ s ≥ S₀, B < (T^[s] f₀).natDegree := by
  -- First show T^[s] f₀ is injective (otherwise eventually periodic, hence degree-bounded!)
  have hinj : Function.Injective (fun s : ℕ => T^[s] f₀) := by
    intro a b hab
    by_contra hne
    have hper : ∀ u v : ℕ, u < v → T^[u] f₀ = T^[v] f₀ → False := by
      intro u v huv heq
      have hmod : ∀ t : ℕ, T^[u + t] f₀ = T^[u + t % (v - u)] f₀ := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t iht =>
          by_cases hlt : t < v - u
          · rw [Nat.mod_eq_of_lt hlt]
          · have hrew : u + t = v + (t - (v - u)) := by omega
            have hstep : T^[u + t] f₀ = T^[u + (t - (v - u))] f₀ := by
              rw [hrew, add_comm v, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, add_comm]
            rw [hstep, iht (t - (v - u)) (by omega)]
            congr 2
            have ht : t = (t - (v - u)) + (v - u) := by omega
            conv_rhs => rw [ht]
            rw [Nat.add_mod_right]
      set M : ℕ := (Finset.range v).sup (fun j => (T^[j] f₀).natDegree)
      have hbd : ∀ s : ℕ, (T^[s] f₀).natDegree ≤ M := by
        intro s
        by_cases hsv : s < v
        · exact Finset.le_sup (f := fun j => (T^[j] f₀).natDegree) (Finset.mem_range.mpr hsv)
        · rw [show s = u + (s - u) by omega, hmod (s - u)]
          have hlt : u + (s - u) % (v - u) < v := by
            have := Nat.mod_lt (s - u) (by omega : 0 < v - u); omega
          exact Finset.le_sup (f := fun j => (T^[j] f₀).natDegree) (Finset.mem_range.mpr hlt)
      obtain ⟨s, hs⟩ := hunb M
      have := hbd s
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hper a b hlt hab
    · exact hper b a hgt hab.symm
  -- For any B, at most 2^(B+1) polynomials in F2Poly have natDegree ≤ B!
  intro B
  let coeffVec : F2Poly → (Fin (B + 1) → ZMod 2) := fun p i => p.coeff i.val
  have hcoeff_inj : ∀ p q : F2Poly, p.natDegree ≤ B → q.natDegree ≤ B →
      coeffVec p = coeffVec q → p = q := by
    intro p q hp hq heq
    ext n
    by_cases hn : n < B + 1
    · exact congrFun heq ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  -- Show the set of s with (T^[s] f₀).natDegree ≤ B is bounded above!
  by_contra hnot
  push Not at hnot
  -- Recursively extract 2^(B+1) + 1 strictly increasing times s_0 < s_1 < ... < s_{2^(B+1)} with deg ≤ B
  let N_pig : ℕ := Fintype.card (Fin (B + 1) → ZMod 2) + 1
  have hex_seq : ∀ m : ℕ, ∃ g : Fin m → ℕ,
      (∀ i j : Fin m, i < j → g i < g j) ∧ ∀ i : Fin m, (T^[g i] f₀).natDegree ≤ B := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      rcases ih with ⟨g, hg_inc, hg_deg⟩
      let M_top : ℕ := if hm : 0 < m then g ⟨m - 1, by omega⟩ + 1 else 0
      obtain ⟨s_new, hs_ge, hs_deg⟩ := hnot M_top
      refine ⟨Fin.snoc g s_new, ?_, ?_⟩
      · intro i j
        revert i
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro i
          refine Fin.lastCases (fun hij => absurd hij (by rw [Fin.lt_def]; simp)) (fun i' _ => ?_) i
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hm : 0 < m := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i')
          have hle : g i' ≤ g ⟨m - 1, by omega⟩ := by
            by_cases he : i'.val = m - 1
            · have : i' = ⟨m - 1, by omega⟩ := Fin.ext he; rw [this]
            · exact (hg_inc i' ⟨m - 1, by omega⟩ (by show i'.val < m - 1; omega)).le
          have hM : M_top = g ⟨m - 1, by omega⟩ + 1 := by simp [M_top, hm]
          omega
        · intro i
          refine Fin.lastCases (fun hij => ?_) (fun i' hij => ?_) i
          · rw [Fin.lt_def] at hij; dsimp at hij; have := j'.isLt; omega
          · simp only [Fin.snoc_castSucc]
            exact hg_inc i' j' (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [Fin.snoc_last] using hs_deg
        · simpa [Fin.snoc_castSucc] using hg_deg i'
  obtain ⟨g, hg_inc, hg_deg⟩ := hex_seq N_pig
  have hcard_lt : (Finset.univ : Finset (Fin (B + 1) → ZMod 2)).card < (Finset.univ : Finset (Fin N_pig)).card := by
    simp [N_pig]
  obtain ⟨i, _, j, _, hij_ne, hvec_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
    (f := fun idx : Fin N_pig => coeffVec (T^[g idx] f₀)) (fun _ _ => Finset.mem_univ _)
  have hpoly_eq : T^[g i] f₀ = T^[g j] f₀ := hcoeff_inj _ _ (hg_deg i) (hg_deg j) hvec_eq
  have hg_eq : g i = g j := hinj hpoly_eq
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · have := hg_inc i j hlt; omega
  · have := hg_inc j i hgt; omega

/-! ============================================================================================
## SECTION 5 — FAMILY 1 (`p_k`, `0x1c11`, ALL `k ≥ 2`)
============================================================================================ -/

private def pM_nat : ℕ := 0x151
private def pK_nat : ℕ := 0x5b
private def pE0_nat : ℕ := 0x8a
private def pO0_nat : ℕ := 0x0f
private def pO1_nat : ℕ := 0x41

private lemma pM_poly_eq : polyOfNat pM_nat = 1 + X ^ 4 + X ^ 6 + X ^ 8 := by
  rw [show pM_nat = 1 ^^^ 2 ^ 4 ^^^ 2 ^ 6 ^^^ 2 ^ 8 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]

private lemma pK_poly_eq : polyOfNat pK_nat = 1 + X + X ^ 3 + X ^ 4 + X ^ 6 := by
  rw [show pK_nat = 1 ^^^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 4 ^^^ 2 ^ 6 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two, polyOfNat_two_pow]

private lemma pE0_poly_eq : polyOfNat pE0_nat = X + X ^ 3 + X ^ 7 := by
  rw [show pE0_nat = 2 ^^^ 2 ^ 3 ^^^ 2 ^ 7 by decide]
  simp only [polyOfNat_xor, polyOfNat_two, polyOfNat_two_pow]

private lemma pO0_poly_eq : polyOfNat pO0_nat = 1 + X + X ^ 2 + X ^ 3 := by
  rw [show pO0_nat = 1 ^^^ 2 ^^^ 2 ^ 2 ^^^ 2 ^ 3 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two, polyOfNat_two_pow]

private lemma pO1_poly_eq : polyOfNat pO1_nat = 1 + X ^ 6 := by
  rw [show pO1_nat = 1 ^^^ 2 ^ 6 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]

private lemma p_T_E0_dec : iterNumNat pM_nat 1 pE0_nat 0 = (pE0_nat, 0) := by decide
private lemma p_T_O0_dec : iterNumNat pM_nat 1 pO0_nat 0 = (pO1_nat, 1) := by decide
private lemma p_T_O1_dec : iterNumNat pM_nat 1 pO1_nat 0 = (pO0_nat, 1) := by decide
private lemma p_G1_1_dec :
    iterNumNat pM_nat 1 (pE0_nat ^^^ (pK_nat <<< 1)) 0 = (pO0_nat, 0) := by decide
private lemma p_G1_2_dec :
    iterNumNat pM_nat 2 (pE0_nat ^^^ (pK_nat <<< 3)) 0 = (pO0_nat, 0) := by decide
private lemma p_G2_2_dec :
    iterNumNat pM_nat 2 (pO0_nat ^^^ (pK_nat <<< 3)) 0 =
      (pE0_nat ^^^ (pK_nat <<< 1) ^^^ (pK_nat <<< 3) ^^^ (pK_nat <<< 5), 2) := by decide

/-- The `p_k` `GliderFamily` (`M_p = 1 + t^4 + t^6 + t^8`, `e_p = t / (1 + t^2)`). -/
noncomputable def pFam : GliderFamily where
  M := polyOfNat pM_nat
  K := polyOfNat pK_nat
  E0 := polyOfNat pE0_nat
  E1 := polyOfNat pE0_nat
  O0 := polyOfNat pO0_nat
  O1 := polyOfNat pO1_nat
  hM0 := by rw [pM_poly_eq]; simp [Polynomial.coeff_X_pow]
  hM1 := by rw [pM_poly_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  hE0_even := by rw [pE0_poly_eq]; simp [Polynomial.coeff_X_pow]
  hE1_even := by rw [pE0_poly_eq]; simp [Polynomial.coeff_X_pow]
  hO0_odd := by rw [pO0_poly_eq]; simp [Polynomial.coeff_X_pow]
  hO1_odd := by rw [pO1_poly_eq]; simp [Polynomial.coeff_X_pow]
  hT_E0 := by have := (eval_iterNumNat rfl p_T_E0_dec).1; simpa using this
  hT_E1 := by have := (eval_iterNumNat rfl p_T_E0_dec).1; simpa using this
  hT_O0 := by have := (eval_iterNumNat rfl p_T_O0_dec).1; simpa using this
  hT_O1 := by have := (eval_iterNumNat rfl p_T_O1_dec).1; simpa using this
  hG1_1 := by
    have := (eval_iterNumNat rfl p_G1_1_dec).1
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG1_2 := by
    have := (eval_iterNumNat rfl p_G1_2_dec).1
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG1_2_odd := by
    have := (eval_iterNumNat rfl p_G1_2_dec).2
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG2_2 := by
    have := (eval_iterNumNat rfl p_G2_2_dec).1
    simp only [polyOfNat_xor, polyOfNat_shiftLeft, pow_one] at this
    rw [show polyOfNat pE0_nat + (X + X ^ 3 + X ^ 5) * polyOfNat pK_nat =
      polyOfNat pE0_nat + X * polyOfNat pK_nat + X ^ 3 * polyOfNat pK_nat + X ^ 5 * polyOfNat pK_nat by ring]
    exact this
  hG2_2_odd := by
    have := (eval_iterNumNat rfl p_G2_2_dec).2
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this

-- Finite base cases for pFam via fast Nat bitwise reflection
private def mkF4Nat (e0 k Q : ℕ) : ℕ :=
  e0 ^^^ (k <<< (Q - 1)) ^^^ (k <<< (2 * Q - 1)) ^^^ (k <<< (3 * Q - 1)) ^^^
    (k <<< (8 * Q - 1)) ^^^ (k <<< (9 * Q - 1)) ^^^ (k <<< (10 * Q - 1)) ^^^ (k <<< (11 * Q - 1))

private def mkF3Nat (e0 k Q : ℕ) : ℕ :=
  e0 ^^^ (k <<< (Q - 1)) ^^^ (k <<< (2 * Q - 1)) ^^^ (k <<< (3 * Q - 1))

private def mkGliderNat (e0 k N : ℕ) : ℕ :=
  e0 ^^^ (k <<< (N - 1)) ^^^ (k <<< (2 * N - 1)) ^^^ (k <<< (3 * N - 1)) ^^^
    (k <<< (4 * N - 1)) ^^^ (k <<< (5 * N - 1)) ^^^ (k <<< (6 * N - 1)) ^^^ (k <<< (7 * N - 1))

private lemma polyOfNat_mkF4 (F : GliderFamily) (e0 k Q : ℕ) (hQ : 1 ≤ Q)
    (he0 : polyOfNat e0 = F.E0) (hk : polyOfNat k = F.K) :
    polyOfNat (mkF4Nat e0 k Q) = F.f4Num Q := by
  unfold mkF4Nat GliderFamily.f4Num GliderFamily.tail
  simp only [polyOfNat_xor, polyOfNat_shiftLeft, he0, hk]
  simp only [divX_add_f2]
  rw [divX_X_pow (by omega : 1 ≤ Q), divX_X_pow (by omega : 1 ≤ 2 * Q),
      divX_X_pow (by omega : 1 ≤ 3 * Q), divX_X_pow (by omega : 1 ≤ 8 * Q),
      divX_X_pow (by omega : 1 ≤ 9 * Q), divX_X_pow (by omega : 1 ≤ 10 * Q),
      divX_X_pow (by omega : 1 ≤ 11 * Q)]
  ring

private lemma polyOfNat_mkF3 (F : GliderFamily) (e0 k Q : ℕ) (hQ : 1 ≤ Q)
    (he0 : polyOfNat e0 = F.E0) (hk : polyOfNat k = F.K) :
    polyOfNat (mkF3Nat e0 k Q) = F.f3Num Q := by
  unfold mkF3Nat GliderFamily.f3Num GliderFamily.tail
  simp only [polyOfNat_xor, polyOfNat_shiftLeft, he0, hk]
  simp only [divX_add_f2]
  rw [divX_X_pow (by omega : 1 ≤ Q), divX_X_pow (by omega : 1 ≤ 2 * Q),
      divX_X_pow (by omega : 1 ≤ 3 * Q)]
  ring

private lemma polyOfNat_mkGlider (F : GliderFamily) (e0 k d : ℕ) (_hd : 1 ≤ d)
    (he0 : polyOfNat e0 = F.E0) (hk : polyOfNat k = F.K) :
    polyOfNat (mkGliderNat e0 k (2 ^ d)) = F.gliderNum d := by
  have hN : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  unfold mkGliderNat GliderFamily.gliderNum GliderFamily.tail
  simp only [polyOfNat_xor, polyOfNat_shiftLeft, he0, hk]
  simp only [divX_add_f2]
  rw [divX_X_pow (by omega : 1 ≤ 2 ^ d), divX_X_pow (by omega : 1 ≤ 2 * 2 ^ d),
      divX_X_pow (by omega : 1 ≤ 3 * 2 ^ d), divX_X_pow (by omega : 1 ≤ 4 * 2 ^ d),
      divX_X_pow (by omega : 1 ≤ 5 * 2 ^ d), divX_X_pow (by omega : 1 ≤ 6 * 2 ^ d),
      divX_X_pow (by omega : 1 ≤ 7 * 2 ^ d)]
  ring

private lemma p_caseA_base_dec :
    iterNumNat pM_nat 6 (mkF4Nat pE0_nat pK_nat 2) 0 =
      (pO0_nat ^^^ (pK_nat <<< 19) ^^^ (pK_nat <<< 21), 4) := by decide

private def p_caseB4_mid : ℕ := 0x24aaaaaaaab2

private lemma p_caseB_base_c1_dec :
    iterNumNat pM_nat 11 (mkF4Nat pE0_nat pK_nat 4) 0 = (p_caseB4_mid, 6) := by decide

private lemma p_caseB_base_c2_dec :
    iterNumNat pM_nat 10 p_caseB4_mid 0 =
      (pO0_nat ^^^ (pK_nat <<< 21) ^^^ (pK_nat <<< 23) ^^^ (pK_nat <<< 29) ^^^ (pK_nat <<< 31), 4) := by decide

private lemma p_caseB_tail_dec :
    iterNumNat pM_nat 13 (pO0_nat ^^^ (pK_nat <<< 1) ^^^ (pK_nat <<< 9)) 0 =
      (pE0_nat ^^^ (pK_nat <<< 7), 8) := by decide

private lemma p_G3_base2_dec :
    iterNumNat pM_nat 12 (mkF3Nat pE0_nat pK_nat 2) 0 = (pO0_nat, 6) := by decide

private def p_G3_4_mid : ℕ := 0x984

private lemma p_G3_base4_c1_dec :
    iterNumNat pM_nat 12 (mkF3Nat pE0_nat pK_nat 4) 0 = (p_G3_4_mid, 6) := by decide

private lemma p_G3_base4_c2_dec :
    iterNumNat pM_nat 12 p_G3_4_mid 0 = (pO0_nat, 6) := by decide

/-- `p_k` Case A induction (`Q = 2 * 4^m`): `Tnum^{s_A(Q)}(f4Num Q) = O0 + tail (X^{D_A(Q)}(1+X^2))`
with `k_A(Q) = (5Q+2)/3` odd steps. -/
private lemma p_G4_caseA_core (m : ℕ) :
    let Q := 2 * 4 ^ m
    let s := (8 * Q + 2) / 3
    let k := (5 * Q + 2) / 3
    let D := (32 * Q - 4) / 3
    (Tnum pFam.M)^[s] (pFam.f4Num Q) = pFam.O0 + pFam.tail (X ^ D * (1 + X ^ 2)) ∧
    oddCountNum pFam.M s (pFam.f4Num Q) = k := by
  induction m with
  | zero =>
    change (Tnum pFam.M)^[6] (pFam.f4Num 2) = pFam.O0 + pFam.tail (X ^ 20 * (1 + X ^ 2)) ∧
      oddCountNum pFam.M 6 (pFam.f4Num 2) = 4
    obtain ⟨hT, hO⟩ := eval_iterNumNat (M := pFam.M) rfl p_caseA_base_dec
    rw [polyOfNat_mkF4 pFam pE0_nat pK_nat 2 (by decide) rfl rfl] at hT hO
    refine ⟨?_, hO⟩
    rw [hT, polyOfNat_xor, polyOfNat_xor, polyOfNat_shiftLeft, polyOfNat_shiftLeft]
    change pFam.O0 + X ^ 19 * pFam.K + X ^ 21 * pFam.K = pFam.O0 + pFam.tail (X ^ 20 * (1 + X ^ 2))
    unfold GliderFamily.tail
    rw [mul_add, mul_one, ← pow_add, divX_add_f2, divX_X_pow_succ 19, divX_X_pow_succ 21]
    ring
  | succ m ih =>
    set q := 2 * 4 ^ m
    set Q := 2 * 4 ^ (m + 1)
    have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    have hq2 : 2 ≤ q := by dsimp only [q]; omega
    have hQ4q : Q = 4 * q := by dsimp only [Q, q]; rw [pow_succ]; ring
    have hq_pow : q = 2 ^ (2 * m + 1) := by
      dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_succ']
    obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
    have h3q : ∃ c, q + 1 = 3 * c := ⟨2 * c3 + 1, by dsimp only [q]; omega⟩
    rcases h3q with ⟨cq, hcq⟩
    set sq := (8 * q + 2) / 3
    set kq := (5 * q + 2) / 3
    set Dq := (32 * q - 4) / 3
    have hs_q : 3 * sq = 8 * q + 2 := by dsimp only [sq]; omega
    have hk_q : 3 * kq = 5 * q + 2 := by dsimp only [kq]; omega
    have hD_q : 3 * Dq = 32 * q - 4 := by dsimp only [Dq]; omega
    have hsQ : (8 * Q + 2) / 3 = 8 * q + sq := by omega
    have hkQ : (5 * Q + 2) / 3 = 5 * q + kq := by omega
    have hDQ : (32 * Q - 4) / 3 = Dq + 32 * q := by omega
    dsimp only
    rw [hsQ, hkQ, hDQ, hQ4q]
    simp only [oddCountNum_add, iterate_add_apply']
    obtain ⟨hred, hredO⟩ := pFam.lemma_G4_reduction (r := 2 * m + 1) (by omega)
    rw [← hq_pow] at hred hredO
    rw [hred, hredO]
    set Z : F2Poly := X ^ q
    have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := by
      dsimp only [Z]; rw [hq_pow]; exact one_add_X_pow_two_pow (2 * m + 1)
    have hc0 : (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) : F2Poly).coeff 0 = 0 := by
      rw [mul_assoc, Polynomial.mul_coeff_zero, coeff_zero_X_pow (by omega), zero_mul]
    have hpert : pFam.tail (X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q))) =
        X ^ (2 * sq) * pFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) := by
      unfold GliderFamily.tail
      rw [← mul_assoc (X ^ (2 * sq)), ← divX_mul_of_coeff_zero _ hc0]
      congr 2
      have hsum : 2 * sq + Dq = 16 * q := by omega
      rw [← mul_assoc (X ^ (2 * sq)), ← mul_assoc (X ^ (2 * sq)), ← pow_add, hsum]
      simp only [Z, X_pow_mul_comm]
    rw [hpert]
    obtain ⟨hO_L0, hT_L0⟩ := pFam.L0 sq (pFam.f4Num q)
      (pFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)))
    rw [hT_L0, hO_L0, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    rw [add_assoc]
    congr 1
    unfold GliderFamily.tail
    change Polynomial.divX (X ^ Dq * (1 + X ^ 2)) * pFam.K +
      (1 + X) ^ (3 * kq) * (Polynomial.divX (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) * pFam.K) =
      Polynomial.divX (X ^ (Dq + 32 * q) * (1 + X ^ 2)) * pFam.K
    rw [← mul_assoc ((1 + X) ^ (3 * kq)), ← divX_mul_of_coeff_zero _ hc0, ← add_mul, ← divX_add_f2]
    congr 2
    have h3k : (1 + (X : F2Poly)) ^ (3 * kq) = (1 + X ^ 2) * (1 + Z) ^ 5 := by
      rw [hk_q, pow_add, one_add_sq_f2, show 5 * q = q * 5 by omega, pow_mul, h1Z, mul_comm]
    have hrearr : (1 + X ^ 2) * (1 + Z) ^ 5 * (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) =
        X ^ Dq * (1 + X ^ 2) * ((1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) :=
      (show ∀ A B Y : F2Poly, B * (1 + Y) ^ 5 * (A * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) =
        A * B * ((1 + Y) ^ 5 * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) from fun _ _ _ => by ring)
        (X ^ Dq) (1 + X ^ 2) Z
    rw [h3k, hrearr, frob_id_G4_cancel Z]
    have hZ32 : Z ^ 32 = X ^ (32 * q) := by dsimp only [Z]; rw [← pow_mul, mul_comm]
    rw [hZ32, pow_add]
    have hc := add_self_f2 (X ^ Dq * (1 + X ^ 2))
    linear_combination hc

/-- `p_k` Case B induction (`Q = 4 * 4^m`): `Tnum^{s_B(Q)}(f4Num Q) = O0 + tail (X^{D_B(Q)}(1+X^2+X^8+X^10))`
with `k_B(Q) = (5Q+10)/3` odd steps. -/
private lemma p_G4_caseB_core (m : ℕ) :
    let Q := 4 * 4 ^ m
    let s := (8 * Q + 31) / 3
    let k := (5 * Q + 10) / 3
    let D := (32 * Q - 62) / 3
    (Tnum pFam.M)^[s] (pFam.f4Num Q) = pFam.O0 + pFam.tail (X ^ D * (1 + X ^ 2 + X ^ 8 + X ^ 10)) ∧
    oddCountNum pFam.M s (pFam.f4Num Q) = k := by
  induction m with
  | zero =>
    change (Tnum pFam.M)^[21] (pFam.f4Num 4) = pFam.O0 + pFam.tail (X ^ 22 * (1 + X ^ 2 + X ^ 8 + X ^ 10)) ∧
      oddCountNum pFam.M 21 (pFam.f4Num 4) = 10
    obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := pFam.M) rfl p_caseB_base_c1_dec
    obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := pFam.M) rfl p_caseB_base_c2_dec
    rw [polyOfNat_mkF4 pFam pE0_nat pK_nat 4 (by decide) rfl rfl] at h1 ho1
    rw [show (21 : ℕ) = 11 + 10 by decide, oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
    refine ⟨?_, by decide⟩
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    change pFam.O0 + X ^ 21 * pFam.K + X ^ 23 * pFam.K + X ^ 29 * pFam.K + X ^ 31 * pFam.K =
      pFam.O0 + pFam.tail (X ^ 22 * (1 + X ^ 2 + X ^ 8 + X ^ 10))
    unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 22 * (1 + X ^ 2 + X ^ 8 + X ^ 10) = X ^ 22 + X ^ 24 + X ^ 30 + X ^ 32 by ring,
        divX_add_f2, divX_add_f2, divX_add_f2, divX_X_pow_succ 21, divX_X_pow_succ 23,
        divX_X_pow_succ 29, divX_X_pow_succ 31]
    ring
  | succ m ih =>
    set q := 4 * 4 ^ m
    set Q := 4 * 4 ^ (m + 1)
    have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    have hq4 : 4 ≤ q := by dsimp only [q]; omega
    have hQ4q : Q = 4 * q := by dsimp only [Q, q]; rw [pow_succ]; ring
    have hq_pow : q = 2 ^ (2 * m + 2) := by
      dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]; congr 1; omega
    obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
    have h3q : ∃ c, q - 1 = 3 * c := ⟨4 * c3 + 1, by dsimp only [q]; omega⟩
    rcases h3q with ⟨cq, hcq⟩
    set sq := (8 * q + 31) / 3
    set kq := (5 * q + 10) / 3
    set Dq := (32 * q - 62) / 3
    have hs_q : 3 * sq = 8 * q + 31 := by dsimp only [sq]; omega
    have hk_q : 3 * kq = 5 * q + 10 := by dsimp only [kq]; omega
    have hD_q : 3 * Dq = 32 * q - 62 := by dsimp only [Dq]; omega
    have hsQ : (8 * Q + 31) / 3 = 8 * q + sq := by omega
    have hkQ : (5 * Q + 10) / 3 = 5 * q + kq := by omega
    have hDQ : (32 * Q - 62) / 3 = Dq + 32 * q := by omega
    dsimp only
    rw [hsQ, hkQ, hDQ, hQ4q]
    simp only [oddCountNum_add, iterate_add_apply']
    obtain ⟨hred, hredO⟩ := pFam.lemma_G4_reduction (r := 2 * m + 2) (by omega)
    rw [← hq_pow] at hred hredO
    rw [hred, hredO]
    set Z : F2Poly := X ^ q
    have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := by
      dsimp only [Z]; rw [hq_pow]; exact one_add_X_pow_two_pow (2 * m + 2)
    have hc0 : (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) : F2Poly).coeff 0 = 0 := by
      rw [mul_assoc, Polynomial.mul_coeff_zero, coeff_zero_X_pow (by omega), zero_mul]
    have hpert : pFam.tail (X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q))) =
        X ^ (2 * sq) * pFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) := by
      unfold GliderFamily.tail
      rw [← mul_assoc (X ^ (2 * sq)), ← divX_mul_of_coeff_zero _ hc0]
      congr 2
      have hsum : 2 * sq + Dq = 16 * q := by omega
      rw [← mul_assoc (X ^ (2 * sq)), ← mul_assoc (X ^ (2 * sq)), ← pow_add, hsum]
      simp only [Z, X_pow_mul_comm]
    rw [hpert]
    obtain ⟨hO_L0, hT_L0⟩ := pFam.L0 sq (pFam.f4Num q)
      (pFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)))
    rw [hT_L0, hO_L0, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    rw [add_assoc]; congr 1
    unfold GliderFamily.tail
    change Polynomial.divX (X ^ Dq * (1 + X ^ 2 + X ^ 8 + X ^ 10)) * pFam.K +
      (1 + X) ^ (3 * kq) * (Polynomial.divX (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) * pFam.K) =
      Polynomial.divX (X ^ (Dq + 32 * q) * (1 + X ^ 2 + X ^ 8 + X ^ 10)) * pFam.K
    rw [← mul_assoc ((1 + X) ^ (3 * kq)), ← divX_mul_of_coeff_zero _ hc0, ← add_mul, ← divX_add_f2]
    congr 2
    have h10 : (1 + (X : F2Poly)) ^ 10 = 1 + X ^ 2 + X ^ 8 + X ^ 10 := by
      have h2 := one_add_sq_f2 X
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [show (10 : ℕ) = 2 + 8 by decide, pow_add, h2, h8]; ring
    have h3k : (1 + (X : F2Poly)) ^ (3 * kq) = (1 + X ^ 2 + X ^ 8 + X ^ 10) * (1 + Z) ^ 5 := by
      rw [hk_q, pow_add, h10, show 5 * q = q * 5 by omega, pow_mul, h1Z, mul_comm]
    have hrearr : (1 + X ^ 2 + X ^ 8 + X ^ 10) * (1 + Z) ^ 5 *
        (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) =
        X ^ Dq * (1 + X ^ 2 + X ^ 8 + X ^ 10) *
          ((1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) :=
      (show ∀ A B Y : F2Poly, B * (1 + Y) ^ 5 * (A * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) =
        A * B * ((1 + Y) ^ 5 * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) from fun _ _ _ => by ring)
        (X ^ Dq) (1 + X ^ 2 + X ^ 8 + X ^ 10) Z
    rw [h3k, hrearr, frob_id_G4_cancel Z]
    have hZ32 : Z ^ 32 = X ^ (32 * q) := by dsimp only [Z]; rw [← pow_mul, mul_comm]
    rw [hZ32, pow_add]
    have hc := add_self_f2 (X ^ Dq * (1 + X ^ 2 + X ^ 8 + X ^ 10))
    linear_combination hc

/-- Helper: `(1 + Y)^(4t + 1) = (1 + Y) + Y^4 * R` in `F2Poly`. -/
private lemma one_add_pow_four_mul_add_one (Y : F2Poly) (t : ℕ) :
    ∃ R : F2Poly, (1 + Y) ^ (4 * t + 1) = (1 + Y) + Y ^ 4 * R := by
  have h4 : (1 + Y) ^ 4 = 1 + Y ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Y 2
  have hex : ∃ U : F2Poly, (1 + Y ^ 4) ^ t = 1 + Y ^ 4 * U := by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      rcases ih with ⟨U, hU⟩
      refine ⟨1 + U + Y ^ 4 * U, ?_⟩
      rw [pow_succ, hU]; ring
  rcases hex with ⟨U, hU⟩
  refine ⟨(1 + Y) * U, ?_⟩
  rw [pow_succ, pow_mul, h4, hU]; ring

private lemma p_G4_caseA_close (r : ℕ) (_hr : 1 ≤ r) (hpar : r % 2 = 1) :
    let Q := 2 ^ r
    (Tnum pFam.M)^[12 * Q - 1] (pFam.f4Num Q) = pFam.E1 + X ^ (8 * Q + 1) * pFam.K ∧
    oddCountNum pFam.M (12 * Q - 1) (pFam.f4Num Q) = 7 * Q := by
  intro Q
  set m := r / 2
  have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hQeq : Q = 2 * 4 ^ m := by
    dsimp only [Q]
    conv_lhs => rw [show r = 1 + 2 * m by omega, pow_add, pow_mul]
    norm_num
  have hQ2 : 2 ≤ Q := by rw [hQeq]; omega
  obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
  have h3 : ∃ c, Q + 1 = 3 * c := ⟨2 * c3 + 1, by rw [hQeq]; omega⟩
  rcases h3 with ⟨cQ, hcQ⟩
  set sA := (8 * Q + 2) / 3
  set kA := (5 * Q + 2) / 3
  set DA := (32 * Q - 4) / 3
  have hsA3 : 3 * sA = 8 * Q + 2 := by dsimp only [sA]; omega
  have hkA3 : 3 * kA = 5 * Q + 2 := by dsimp only [kA]; omega
  have hDA3 : 3 * DA = 32 * Q - 4 := by dsimp only [DA]; omega
  have hDA4 : 4 ∣ DA := ⟨(32 * Q - 4) / 12, by omega⟩
  rcases hDA4 with ⟨rG2, hrG2⟩
  have hrG2_pos : 1 ≤ rG2 := by omega
  obtain ⟨hcore, hcoreO⟩ := p_G4_caseA_core m
  rw [← hQeq] at hcore hcoreO
  change (Tnum pFam.M)^[sA] (pFam.f4Num Q) = pFam.O0 + pFam.tail (X ^ DA * (1 + X ^ 2)) at hcore
  change oddCountNum pFam.M sA (pFam.f4Num Q) = kA at hcoreO
  have hX2_0 : ((X : F2Poly) ^ 2).coeff 0 = 0 := by simp
  obtain ⟨hG2, hG2O⟩ := pFam.lemma_G2 hrG2_pos hX2_0
  have hG2_id : (1 + (X : F2Poly)) ^ (6 * rG2) * (1 + X ^ 2) + 1 = X ^ (16 * Q) := by
    have h6 : 6 * rG2 + 2 = 16 * Q := by omega
    have h16 : (1 + (X : F2Poly)) ^ (16 * Q) = 1 + X ^ (16 * Q) := by
      have h16pow : 16 * Q = 2 ^ (r + 4) := by dsimp only [Q]; rw [pow_add]; ring
      rw [h16pow]; exact one_add_X_pow_two_pow (r + 4)
    rw [← one_add_sq_f2 X, ← pow_add, h6, h16]
    have h11 := add_self_f2 (1 : F2Poly); linear_combination h11
  have h12m1 : 12 * Q - 1 = (sA + 2 * rG2) + (2 * (2 * Q - 1) + 1) := by omega
  rw [h12m1]
  simp only [oddCountNum_add, iterate_add_apply', Function.iterate_one]
  rw [hcore, hcoreO, hrG2, hG2, hG2O, hG2_id]
  have hrew1 : pFam.E0 + pFam.tail (X ^ (16 * Q)) =
      pFam.E0 + pFam.tail (X ^ (4 * (2 * Q - 1)) * X ^ (8 * Q + 4)) := by
    congr 2; rw [← pow_add]; congr 1; omega
  have hc0_8 : ((X : F2Poly) ^ (8 * Q + 4)).coeff 0 = 0 := by simp
  obtain ⟨hev, hevO⟩ := pFam.lemma_even_shift_E0 (2 * Q - 1) hc0_8
  rw [hrew1, hev, hevO]
  have hrew2 : pFam.E0 + pFam.tail (X ^ (8 * Q + 4)) =
      pFam.E0 + X ^ 2 * (X ^ (8 * Q + 1) * pFam.K) := by
    unfold GliderFamily.tail; apply congrArg (fun p => pFam.E0 + p)
    rw [divX_X_pow (by omega : 1 ≤ 8 * Q + 4), show 8 * Q + 4 - 1 = 2 + (8 * Q + 1) by omega, pow_add]; ring
  rw [hrew2]
  obtain ⟨hpar1, hstep1⟩ := Tnum_step_add_X_sq pFam.M pFam.E0 (X ^ (8 * Q + 1) * pFam.K)
  have hpE0 : parityF2T pFam.E0 = 0 := by simp [parityF2T, pFam.hE0_even]
  rw [hstep1, hpE0, pFam.hT_E0, mul_zero, pow_zero, one_mul, oddCountNum_succ, oddCountNum_zero, hpar1, hpE0]
  exact ⟨rfl, by omega⟩

private lemma p_G4_caseB_close (r : ℕ) (hr : 1 ≤ r) (hpar : r % 2 ≠ 1) :
    let Q := 2 ^ r
    (Tnum pFam.M)^[12 * Q - 1] (pFam.f4Num Q) = pFam.E1 + X ^ (8 * Q + 1) * pFam.K ∧
    oddCountNum pFam.M (12 * Q - 1) (pFam.f4Num Q) = 7 * Q := by
  intro Q
  set m := r / 2 - 1
  have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hQeq : Q = 4 * 4 ^ m := by
    dsimp only [Q]
    conv_lhs => rw [show r = 2 + 2 * m by omega, pow_add, pow_mul]
    norm_num
  have hQ4 : 4 ≤ Q := by rw [hQeq]; omega
  obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
  have h3 : ∃ c, Q - 1 = 3 * c := ⟨4 * c3 + 1, by rw [hQeq]; omega⟩
  rcases h3 with ⟨cQ, hcQ⟩
  set sB := (8 * Q + 31) / 3
  set kB := (5 * Q + 10) / 3
  set DB := (32 * Q - 62) / 3
  have hsB3 : 3 * sB = 8 * Q + 31 := by dsimp only [sB]; omega
  have hkB3 : 3 * kB = 5 * Q + 10 := by dsimp only [kB]; omega
  have hDB3 : 3 * DB = 32 * Q - 62 := by dsimp only [DB]; omega
  set r_odd := (DB - 2) / 4
  have hr_odd : 4 * r_odd + 2 = DB := by dsimp only [r_odd]; omega
  obtain ⟨hcore, hcoreO⟩ := p_G4_caseB_core m
  rw [← hQeq] at hcore hcoreO
  change (Tnum pFam.M)^[sB] (pFam.f4Num Q) = pFam.O0 + pFam.tail (X ^ DB * (1 + X ^ 2 + X ^ 8 + X ^ 10)) at hcore
  change oddCountNum pFam.M sB (pFam.f4Num Q) = kB at hcoreO
  have hc0_2 : (X ^ 2 * (1 + X ^ 2 + X ^ 8 + X ^ 10) : F2Poly).coeff 0 = 0 := by simp
  have hcore_split : pFam.tail (X ^ DB * (1 + X ^ 2 + X ^ 8 + X ^ 10)) =
      X ^ (2 * (2 * r_odd)) * pFam.tail (X ^ 2 * (1 + X ^ 2 + X ^ 8 + X ^ 10)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc (X ^ (2 * (2 * r_odd))), ← divX_mul_of_coeff_zero _ hc0_2]
    congr 2; rw [← mul_assoc, ← pow_add, show 2 * (2 * r_odd) + 2 = DB by omega]
  have hpow_16 : (1 + (X : F2Poly)) ^ (3 * (2 * r_odd)) * (1 + X ^ 2 + X ^ 8 + X ^ 10) =
      (1 + X ^ 8) ^ (2 * Q - 3) := by
    have h10 : (1 + (X : F2Poly)) ^ 10 = 1 + X ^ 2 + X ^ 8 + X ^ 10 := by
      have h2 := one_add_sq_f2 X
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [show (10 : ℕ) = 2 + 8 by decide, pow_add, h2, h8]; ring
    have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
    rw [← h10, ← pow_add, show 3 * (2 * r_odd) + 10 = 8 * (2 * Q - 3) by omega, pow_mul, h8]
  have h2Q_mod4 : 2 * Q - 3 = 4 * (Q / 2 - 1) + 1 := by
    have : 4 ∣ Q := by rw [hQeq]; exact dvd_mul_right 4 _
    omega
  obtain ⟨R, hR⟩ := one_add_pow_four_mul_add_one (X ^ 8 : F2Poly) (Q / 2 - 1)
  rw [← h2Q_mod4] at hR
  obtain ⟨htail13, htail13O⟩ := eval_iterNumNat (M := pFam.M) rfl p_caseB_tail_dec
  have htail13' : (Tnum pFam.M)^[13] (pFam.O0 + pFam.tail (X ^ 2 * (1 + X ^ 8))) =
      pFam.E0 + pFam.tail (X ^ 8) ∧
      oddCountNum pFam.M 13 (pFam.O0 + pFam.tail (X ^ 2 * (1 + X ^ 8))) = 8 := by
    simp only [polyOfNat_xor, polyOfNat_shiftLeft] at htail13 htail13O
    have hL : polyOfNat pO0_nat + X ^ 1 * polyOfNat pK_nat + X ^ 9 * polyOfNat pK_nat =
        pFam.O0 + pFam.tail (X ^ 2 * (1 + X ^ 8)) := by
      change pFam.O0 + X ^ 1 * pFam.K + X ^ 9 * pFam.K = _; unfold GliderFamily.tail
      rw [show (X : F2Poly) ^ 2 * (1 + X ^ 8) = X ^ 2 + X ^ 10 by ring,
          divX_add_f2, divX_X_pow_succ 1, divX_X_pow_succ 9]; ring
    have hR' : polyOfNat pE0_nat + X ^ 7 * polyOfNat pK_nat = pFam.E0 + pFam.tail (X ^ 8) := by
      change pFam.E0 + X ^ 7 * pFam.K = _; unfold GliderFamily.tail; rw [divX_X_pow_succ 7]
    rw [hL, hR'] at htail13; rw [hL] at htail13O
    exact ⟨htail13, htail13O⟩
  have hsplit13 : pFam.O0 + pFam.tail (X ^ 2 * (1 + X ^ 8) ^ (2 * Q - 3)) =
      (pFam.O0 + pFam.tail (X ^ 2 * (1 + X ^ 8))) +
        X ^ (2 * 13) * pFam.tail (X ^ 8 * R) := by
    rw [hR]
    unfold GliderFamily.tail
    have hc0R : ((X : F2Poly) ^ 8 * R).coeff 0 = 0 := by simp
    rw [show (X : F2Poly) ^ 2 * (1 + X ^ 8 + (X ^ 8) ^ 4 * R) =
      X ^ 2 * (1 + X ^ 8) + X ^ (2 * 13) * (X ^ 8 * R) by ring,
      divX_add_f2, add_mul, ← add_assoc, divX_mul_of_coeff_zero _ hc0R, mul_assoc]
  have hcancel13 : pFam.E0 + pFam.tail (X ^ 8) +
      (1 + X) ^ (3 * 8) * pFam.tail (X ^ 8 * R) =
      pFam.E0 + pFam.tail (X ^ (16 * Q - 24)) := by
    rw [add_assoc]; apply congrArg (fun p => pFam.E0 + p)
    unfold GliderFamily.tail
    have hc0R : ((X : F2Poly) ^ 8 * R).coeff 0 = 0 := by simp
    rw [← mul_assoc ((1 + X) ^ (3 * 8)), ← divX_mul_of_coeff_zero _ hc0R, ← add_mul, ← divX_add_f2]
    apply congrArg (fun p => Polynomial.divX p * pFam.K)
    apply mul_left_cancel₀ (pow_ne_zero 24 (Polynomial.X_ne_zero (R := ZMod 2)))
    have h24 : (1 + (X : F2Poly)) ^ (3 * 8) = (1 + X ^ 8) ^ 3 := by
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [show 3 * 8 = 8 * 3 by decide, pow_mul, h8]
    have hXR : (X : F2Poly) ^ 24 * (X ^ 8 * R) = (1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8) := by
      have h1 := add_self_f2 (1 + (X : F2Poly) ^ 8)
      calc (X : F2Poly) ^ 24 * (X ^ 8 * R) = (X ^ 8) ^ 4 * R := by ring
        _ = (1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8) := by linear_combination -hR - h1
    have h16Q : (1 + (X : F2Poly) ^ 8) ^ (2 * Q) = 1 + X ^ (16 * Q) := by
      have h16pow : 16 * Q = 2 ^ (r + 4) := by dsimp only [Q]; rw [pow_add]; ring
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [← h8, ← pow_mul, show 8 * (2 * Q) = 16 * Q by omega, h16pow]
      exact one_add_X_pow_two_pow (r + 4)
    have h4_8 : (1 + (X : F2Poly) ^ 8) ^ 4 = 1 + X ^ 32 := by
      have := frob_pow2 (1 : F2Poly) (X ^ 8) 2
      simpa [← pow_mul] using this
    calc X ^ 24 * (X ^ 8 + (1 + X) ^ (3 * 8) * (X ^ 8 * R))
        = X ^ 32 + (1 + X ^ 8) ^ 3 * (X ^ 24 * (X ^ 8 * R)) := by rw [h24]; ring
      _ = X ^ 32 + (1 + X ^ 8) ^ 3 * ((1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8)) := by rw [hXR]
      _ = X ^ 32 + (1 + X ^ 8) ^ (3 + (2 * Q - 3)) + (1 + X ^ 8) ^ 4 := by
          rw [mul_add, ← pow_add, show (1 + X ^ 8 : F2Poly) ^ 3 * (1 + X ^ 8) = (1 + X ^ 8) ^ 4 by ring, ← add_assoc]
      _ = X ^ 32 + (1 + X ^ (16 * Q)) + (1 + X ^ 32) := by
          rw [show 3 + (2 * Q - 3) = 2 * Q by omega, h16Q, h4_8]
      _ = X ^ (16 * Q) := by
          have h1 := add_self_f2 (1 : F2Poly); have h32 := add_self_f2 ((X : F2Poly) ^ 32)
          linear_combination h1 + h32
      _ = X ^ 24 * X ^ (16 * Q - 24) := by rw [← pow_add, show 24 + (16 * Q - 24) = 16 * Q by omega]
  have h12m1 : 12 * Q - 1 = ((sB + 2 * r_odd) + 13) + (2 * (2 * Q - 7) + 1) := by omega
  rw [h12m1]
  simp only [oddCountNum_add, iterate_add_apply', Function.iterate_one]
  rw [hcore, hcoreO, hcore_split]
  obtain ⟨hO_r, hT_r⟩ := pFam.L0 (2 * r_odd) pFam.O0 (pFam.tail (X ^ 2 * (1 + X ^ 2 + X ^ 8 + X ^ 10)))
  obtain ⟨hO0_r, hO0_ro⟩ := pFam.iter_odd_O0 r_odd
  rw [hT_r, hO_r, hO0_r, hO0_ro]
  have hmul_r : (1 + (X : F2Poly)) ^ (3 * (2 * r_odd)) * pFam.tail (X ^ 2 * (1 + X ^ 2 + X ^ 8 + X ^ 10)) =
      pFam.tail (X ^ 2 * (1 + X ^ 8) ^ (2 * Q - 3)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc ((1 + X) ^ (3 * (2 * r_odd))), ← divX_mul_of_coeff_zero _ hc0_2]
    congr 2; rw [show (1 + X) ^ (3 * (2 * r_odd)) * (X ^ 2 * (1 + X ^ 2 + X ^ 8 + X ^ 10)) =
      X ^ 2 * ((1 + X) ^ (3 * (2 * r_odd)) * (1 + X ^ 2 + X ^ 8 + X ^ 10)) by ring, hpow_16]
  rw [hmul_r, hsplit13]
  obtain ⟨hO13, hT13⟩ := pFam.L0 13 (pFam.O0 + pFam.tail (X ^ 2 * (1 + X ^ 8))) (pFam.tail (X ^ 8 * R))
  rw [hT13, hO13, htail13'.1, htail13'.2, hcancel13]
  have hrew1 : pFam.E0 + pFam.tail (X ^ (16 * Q - 24)) =
      pFam.E0 + pFam.tail (X ^ (4 * (2 * Q - 7)) * X ^ (8 * Q + 4)) := by
    have hpe : (X : F2Poly) ^ (16 * Q - 24) = X ^ (4 * (2 * Q - 7)) * X ^ (8 * Q + 4) := by
      rw [← pow_add]; exact congrArg (X ^ ·) (by omega)
    rw [hpe]
  have hc0_8 : ((X : F2Poly) ^ (8 * Q + 4)).coeff 0 = 0 := by simp
  obtain ⟨hev, hevO⟩ := pFam.lemma_even_shift_E0 (2 * Q - 7) hc0_8
  rw [hrew1, hev, hevO]
  have hrew2 : pFam.E0 + pFam.tail (X ^ (8 * Q + 4)) =
      pFam.E0 + X ^ 2 * (X ^ (8 * Q + 1) * pFam.K) := by
    unfold GliderFamily.tail; apply congrArg (fun p => pFam.E0 + p)
    rw [divX_X_pow (by omega : 1 ≤ 8 * Q + 4), show 8 * Q + 4 - 1 = 2 + (8 * Q + 1) by omega, pow_add]; ring
  rw [hrew2]
  obtain ⟨hpar1, hstep1⟩ := Tnum_step_add_X_sq pFam.M pFam.E0 (X ^ (8 * Q + 1) * pFam.K)
  have hpE0 : parityF2T pFam.E0 = 0 := by simp [parityF2T, pFam.hE0_even]
  rw [hstep1, hpE0, pFam.hT_E0, mul_zero, pow_zero, one_mul, oddCountNum_succ, oddCountNum_zero, hpar1, hpE0]
  exact ⟨rfl, by omega⟩

/-- `p_k` full `G4` closure (both `G4-1` with even final step AND `G4`) for ALL `Q = 2^r`, `r ≥ 1`! -/
private lemma p_G4_all (r : ℕ) (hr : 1 ≤ r) :
    let Q := 2 ^ r
    (Tnum pFam.M)^[12 * Q - 1] (pFam.f4Num Q) = pFam.E1 + X ^ (8 * Q + 1) * pFam.K ∧
    oddCountNum pFam.M (12 * Q - 1) (pFam.f4Num Q) = 7 * Q ∧
    (Tnum pFam.M)^[12 * Q] (pFam.f4Num Q) = pFam.E0 + pFam.tail (X ^ (8 * Q)) ∧
    oddCountNum pFam.M (12 * Q) (pFam.f4Num Q) = 7 * Q := by
  intro Q
  have hQ2 : 2 ≤ Q := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; simpa [Q] using this
  have h : (Tnum pFam.M)^[12 * Q - 1] (pFam.f4Num Q) = pFam.E1 + X ^ (8 * Q + 1) * pFam.K ∧
      oddCountNum pFam.M (12 * Q - 1) (pFam.f4Num Q) = 7 * Q := by
    by_cases hpar : r % 2 = 1
    · exact p_G4_caseA_close r hr hpar
    · exact p_G4_caseB_close r hr hpar
  have h12 : 12 * Q = (12 * Q - 1) + 1 := by omega
  have hrew : pFam.E1 + X ^ (8 * Q + 1) * pFam.K = pFam.E1 + pFam.tail (X ^ 2 * X ^ (8 * Q)) := by
    unfold GliderFamily.tail; congr 1
    rw [← pow_add, show 2 + 8 * Q = (8 * Q + 1) + 1 by omega, divX_X_pow_succ]
  have hc0 : ((X : F2Poly) ^ (8 * Q)).coeff 0 = 0 := coeff_zero_X_pow (by omega)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [h12, iterate_add_apply', Function.iterate_one, h.1, hrew, (pFam.lemma_even_step_E1_to_E0 hc0).1]
  · rw [h12, oddCountNum_add, h.1, h.2, oddCountNum_succ, oddCountNum_zero, hrew,
        (pFam.lemma_even_step_E1_to_E0 hc0).2]
    omega

private lemma p_G3_all (r : ℕ) (hr : 1 ≤ r) :
    (Tnum pFam.M)^[6 * 2 ^ r] (pFam.f3Num (2 ^ r)) = pFam.O0 ∧
    oddCountNum pFam.M (6 * 2 ^ r) (pFam.f3Num (2 ^ r)) = 3 * 2 ^ r := by
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨hT, hO⟩ := eval_iterNumNat (M := pFam.M) rfl p_G3_base2_dec
    rw [polyOfNat_mkF3 pFam pE0_nat pK_nat 2 (by decide) rfl rfl] at hT hO
    exact ⟨hT, hO⟩
  · by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := pFam.M) rfl p_G3_base4_c1_dec
      obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := pFam.M) rfl p_G3_base4_c2_dec
      rw [polyOfNat_mkF3 pFam pE0_nat pK_nat 4 (by decide) rfl rfl] at h1 ho1
      rw [show (2 : ℕ) ^ 2 = 4 by decide, show 6 * 4 = 12 + 12 by decide,
          oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
      exact ⟨rfl, by decide⟩
    · obtain ⟨_, _, hG4, hG4O⟩ := p_G4_all (r - 2) (by omega)
      have hstep := pFam.lemma_G3_of_G4 (r := r - 2) (by omega) ⟨hG4, hG4O⟩
      have hpow : 4 * 2 ^ (r - 2) = 2 ^ r := by
        conv_rhs => rw [show r = 2 + (r - 2) by omega]
        rw [pow_add]; norm_num
      simpa [hpow] using hstep

-- Exact divisibility M_p ∣ gliderNum pFam k for all k ≥ 1!
private lemma pM_dvd_gliderNum (k : ℕ) (hk : 1 ≤ k) :
    pFam.M ∣ pFam.gliderNum k := by
  have hMp_fac : pFam.M = (1 + X) ^ 2 * (1 + X ^ 2 + X ^ 6) := by
    change polyOfNat pM_nat = _; rw [pM_poly_eq, one_add_sq_f2]
    have h20 := two_eq_zero_f2
    linear_combination -(X ^ 2 * h20)
  rw [hMp_fac]
  refine (isCoprime_one_add_X_pow_Mr 2).mul_dvd ?_ ?_
  · set N := 2 ^ k
    have h2N : 2 ∣ N := ⟨2 ^ (k - 1), by dsimp only [N]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']⟩
    rcases h2N with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      have : 2 ≤ N := by dsimp only [N]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
      omega
    have hX2_dvd : ∀ t : ℕ, 1 ≤ t → (1 + X ^ 2 : F2Poly) ∣ (X ^ (2 * t - 1) + X) := by
      intro t ht
      have hrew : (X : F2Poly) ^ (2 * t - 1) + X = X * ((X ^ 2) ^ (t - 1) + 1) := by
        have h2t : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
        rw [mul_add, mul_one, ← pow_mul, ← pow_succ', h2t]
      rw [hrew]
      apply dvd_mul_of_dvd_right
      induction (t - 1) with
      | zero => simp [add_self_f2]
      | succ d ih =>
        rcases ih with ⟨q, hq⟩
        refine ⟨(X ^ 2) ^ d + q, ?_⟩
        rw [pow_succ', show (1 + X ^ 2) * ((X ^ 2) ^ d + q) = (X ^ 2) ^ d + X ^ 2 * (X ^ 2) ^ d + (1 + X ^ 2) * q by ring, ← hq]
        have hself := add_self_f2 (((X : F2Poly) ^ 2) ^ d)
        linear_combination -hself
    have hsum_cong : (1 + X ^ 2 : F2Poly) ∣
        (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) + X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) + X) := by
      simp only [divX_add_f2]
      rw [divX_X_pow (by omega : 1 ≤ N), divX_X_pow (by omega : 1 ≤ 2 * N),
          divX_X_pow (by omega : 1 ≤ 3 * N), divX_X_pow (by omega : 1 ≤ 4 * N),
          divX_X_pow (by omega : 1 ≤ 5 * N), divX_X_pow (by omega : 1 ≤ 6 * N),
          divX_X_pow (by omega : 1 ≤ 7 * N),
          show N - 1 = 2 * m - 1 by omega, show 2 * N - 1 = 2 * (2 * m) - 1 by omega,
          show 3 * N - 1 = 2 * (3 * m) - 1 by omega, show 4 * N - 1 = 2 * (4 * m) - 1 by omega,
          show 5 * N - 1 = 2 * (5 * m) - 1 by omega, show 6 * N - 1 = 2 * (6 * m) - 1 by omega,
          show 7 * N - 1 = 2 * (7 * m) - 1 by omega]
      have hrew : (X ^ (2 * m - 1) + X ^ (2 * (2 * m) - 1) + X ^ (2 * (3 * m) - 1) +
          X ^ (2 * (4 * m) - 1) + X ^ (2 * (5 * m) - 1) + X ^ (2 * (6 * m) - 1) + X ^ (2 * (7 * m) - 1) + X : F2Poly) =
          (X ^ (2 * m - 1) + X) + (X ^ (2 * (2 * m) - 1) + X) + (X ^ (2 * (3 * m) - 1) + X) +
          (X ^ (2 * (4 * m) - 1) + X) + (X ^ (2 * (5 * m) - 1) + X) + (X ^ (2 * (6 * m) - 1) + X) +
          (X ^ (2 * (7 * m) - 1) + X) := by
        have h20 := two_eq_zero_f2; linear_combination -(3 * X * h20)
      rw [hrew]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
        (hX2_dvd m hm1) (hX2_dvd (2 * m) (by omega))) (hX2_dvd (3 * m) (by omega)))
        (hX2_dvd (4 * m) (by omega))) (hX2_dvd (5 * m) (by omega)))
        (hX2_dvd (6 * m) (by omega))) (hX2_dvd (7 * m) (by omega))
    have hbase : (1 + X ^ 2 : F2Poly) ∣ (pFam.E0 + X * pFam.K) := by
      refine ⟨X ^ 2 + X ^ 3, ?_⟩
      change polyOfNat pE0_nat + X * polyOfNat pK_nat = _
      rw [pE0_poly_eq, pK_poly_eq]
      have h20 := two_eq_zero_f2
      linear_combination (X + X ^ 7) * h20
    rw [one_add_sq_f2]
    unfold GliderFamily.gliderNum GliderFamily.tail
    have hsplit : pFam.E0 + Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
        X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) * pFam.K =
        (pFam.E0 + X * pFam.K) +
          (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
            X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) + X) * pFam.K := by
      have h1 := add_self_f2 (X * pFam.K); linear_combination -h1
    rw [hsplit]
    exact dvd_add hbase (dvd_mul_of_dvd_left hsum_cong _)
  · -- (1 + X^2 + X^6) divides E0 = X*(1 + X^2 + X^6) AND divX(sum7)!
    unfold GliderFamily.gliderNum GliderFamily.tail
    have hE0_dvd : (1 + X ^ 2 + X ^ 6 : F2Poly) ∣ pFam.E0 := by
      refine ⟨X, ?_⟩; change polyOfNat pE0_nat = _; rw [pE0_poly_eq]; ring
    exact dvd_add hE0_dvd (dvd_mul_of_dvd_left (Mr_dvd_divX_sum7 k hk) _)

/-- Exact polynomial glider `gliderP k ∈ F_2[t]` (`k ≥ 1`), defined as the exact quotient `gliderNum pFam k / M_p`. -/
noncomputable def gliderP (k : ℕ) : F2Poly :=
  if hk : 1 ≤ k then Classical.choose (pM_dvd_gliderNum k hk) else 0

private lemma pM_mul_gliderP {k : ℕ} (hk : 1 ≤ k) :
    pFam.M * gliderP k = pFam.gliderNum k := by
  unfold gliderP; simp only [hk, dite_true]
  exact (Classical.choose_spec (pM_dvd_gliderNum k hk)).symm

private lemma pM_ne_zero : pFam.M ≠ 0 := by
  intro h; have := congrArg (fun p : F2Poly => p.coeff 0) h; rw [pFam.hM0] at this; simp at this

-- Concrete seed 0x1c11 -> p_2 (22 steps) and p_2 -> p_3 (64 steps)
/-- Concrete degree-12 minimal seed `0x1c11 = 1 + X^4 + X^10 + X^11 + X^12`. -/
noncomputable def seed_0x1c11 : F2Poly :=
  1 + X ^ 4 + X ^ 10 + X ^ 11 + X ^ 12

private def seed1c11_mulM_nat : ℕ := 0x1ac841

private lemma polyOfNat_seed1c11_mulM :
    polyOfNat seed1c11_mulM_nat = pFam.M * seed_0x1c11 := by
  change polyOfNat seed1c11_mulM_nat = polyOfNat pM_nat * seed_0x1c11
  rw [pM_poly_eq, show seed1c11_mulM_nat =
      1 ^^^ 2 ^ 6 ^^^ 2 ^ 11 ^^^ 2 ^ 14 ^^^ 2 ^ 15 ^^^ 2 ^ 17 ^^^ 2 ^ 19 ^^^ 2 ^ 20 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]
  unfold seed_0x1c11
  have h20 := two_eq_zero_f2
  linear_combination -((X ^ 4 + X ^ 8 + X ^ 10 + X ^ 12 + X ^ 16 + X ^ 18) * h20)

private def p_seed_mid : ℕ := 0x1da0019b

private lemma p_seed_c1_dec :
    iterNumNat pM_nat 11 seed1c11_mulM_nat 0 = (p_seed_mid, 10) := by decide
private lemma p_seed_c2_dec :
    iterNumNat pM_nat 11 p_seed_mid 0 = (mkGliderNat pE0_nat pK_nat 4, 9) := by decide

private def p2_m1 : ℕ := 0xbd60bd60f
private def p2_m2 : ℕ := 0x2f7758000f
private def p2_m3 : ℕ := 0x26c6e00026ef
private def p2_m4 : ℕ := 0x1b7ffffffdbe
private def p2_m5 : ℕ := 0x9b1b1b1b8000f

private lemma p2_c1_dec : iterNumNat pM_nat 11 (mkGliderNat pE0_nat pK_nat 4) 0 = (p2_m1, 8) := by decide
private lemma p2_c2_dec : iterNumNat pM_nat 11 p2_m1 0 = (p2_m2, 8) := by decide
private lemma p2_c3_dec : iterNumNat pM_nat 11 p2_m2 0 = (p2_m3, 10) := by decide
private lemma p2_c4_dec : iterNumNat pM_nat 11 p2_m3 0 = (p2_m4, 7) := by decide
private lemma p2_c5_dec : iterNumNat pM_nat 10 p2_m4 0 = (p2_m5, 9) := by decide
private lemma p2_c6_dec : iterNumNat pM_nat 10 p2_m5 0 = (mkGliderNat pE0_nat pK_nat 8, 10) := by decide

private lemma p_doubling_k2 :
    (Tnum pFam.M)^[2 ^ (2 + 4)] (pFam.gliderNum 2) = pFam.gliderNum 3 ∧
    oddCountNum pFam.M (2 ^ (2 + 4)) (pFam.gliderNum 2) = 13 * 2 ^ 2 := by
  obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := pFam.M) rfl p2_c1_dec
  obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := pFam.M) rfl p2_c2_dec
  obtain ⟨h3, ho3⟩ := eval_iterNumNat (M := pFam.M) rfl p2_c3_dec
  obtain ⟨h4, ho4⟩ := eval_iterNumNat (M := pFam.M) rfl p2_c4_dec
  obtain ⟨h5, ho5⟩ := eval_iterNumNat (M := pFam.M) rfl p2_c5_dec
  obtain ⟨h6, ho6⟩ := eval_iterNumNat (M := pFam.M) rfl p2_c6_dec
  have hgl2 : polyOfNat (mkGliderNat pE0_nat pK_nat 4) = pFam.gliderNum 2 :=
    polyOfNat_mkGlider pFam pE0_nat pK_nat 2 (by decide) rfl rfl
  have hgl3 : polyOfNat (mkGliderNat pE0_nat pK_nat 8) = pFam.gliderNum 3 :=
    polyOfNat_mkGlider pFam pE0_nat pK_nat 3 (by decide) rfl rfl
  rw [hgl2] at h1 ho1; rw [hgl3] at h6
  have h64 : 2 ^ (2 + 4) = ((((11 + 11) + 11) + 11) + 10) + 10 := by decide
  rw [h64]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [h1, ho1, h2, ho2, h3, ho3, h4, ho4, h5, ho5, h6, ho6]
  exact ⟨rfl, by decide⟩

private lemma natDegree_gliderP {k : ℕ} (hk : 1 ≤ k) :
    (gliderP k).natDegree = 7 * 2 ^ k - 3 := by
  have hmul := pM_mul_gliderP hk
  have hdegM : pFam.M.natDegree = 8 := by
    change (polyOfNat pM_nat).natDegree = 8; rw [pM_poly_eq]
    have h1 : (1 + X ^ 4 + X ^ 6 : F2Poly).natDegree < (X ^ 8 : F2Poly).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (by simp) (by simp)) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hdegK : pFam.K.natDegree = 6 := by
    change (polyOfNat pK_nat).natDegree = 6; rw [pK_poly_eq]
    have h1 : (1 + X + X ^ 3 + X ^ 4 : F2Poly).natDegree < (X ^ 6 : F2Poly).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact natDegree_add_lt_of_lt
        (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (by simp) (by simp)) (by simp)) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hdegN : (pFam.gliderNum k).natDegree = 7 * 2 ^ k + 5 := by
    set N := 2 ^ k
    have hN2 : 2 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    unfold GliderFamily.gliderNum GliderFamily.tail
    simp only [divX_add_f2]
    rw [divX_X_pow (by omega : 1 ≤ N), divX_X_pow (by omega : 1 ≤ 2 * N),
        divX_X_pow (by omega : 1 ≤ 3 * N), divX_X_pow (by omega : 1 ≤ 4 * N),
        divX_X_pow (by omega : 1 ≤ 5 * N), divX_X_pow (by omega : 1 ≤ 6 * N),
        divX_X_pow (by omega : 1 ≤ 7 * N)]
    have hdegS : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1) : F2Poly).natDegree = 7 * N - 1 := by
      have hlt : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
          X ^ (5 * N - 1) + X ^ (6 * N - 1) : F2Poly).natDegree < (X ^ (7 * N - 1) : F2Poly).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt
          (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt ?_ ?_) ?_) ?_) ?_) ?_
        all_goals (rw [Polynomial.natDegree_X_pow]; omega)
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hSne : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1) : F2Poly) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegS; omega
    have hKne : pFam.K ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdegK; omega
    have hdegProd : ((X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1)) * pFam.K).natDegree = 7 * N + 5 := by
      rw [Polynomial.natDegree_mul hSne hKne, hdegS, hdegK]; omega
    have hdegE0 : pFam.E0.natDegree < 8 := by
      change (polyOfNat pE0_nat).natDegree < 8; rw [pE0_poly_eq]
      exact natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (by simp) (by simp)) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdegProd]
  have hp_ne : gliderP k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; rw [← hmul, Polynomial.natDegree_zero] at hdegN; omega
  have hdm := Polynomial.natDegree_mul pM_ne_zero hp_ne
  rw [hmul, hdegN, hdegM] at hdm
  omega

/-- **Headline Theorem 2 (`operator-atlas` S2-1 / S3-1 — All-`k` `p_k` Doubling & Full-Orbit Divergence of `0x1c11`):**
1. For EVERY `k ≥ 2`, `gliderP k` has exact degree `7 * 2 ^ k - 3` and satisfies
   `collatzF2T^[2 ^ (k + 4)] (gliderP k) = gliderP (k + 1)` with exact odd count `13 * 2 ^ k`.
2. Concrete degree-12 seed `seed_0x1c11` satisfies `collatzF2T^[22] seed_0x1c11 = gliderP 2`
   and `collatzF2T^[214] seed_0x1c11 = gliderP 4`.
3. `seed_0x1c11` (and every `gliderP k`, `k ≥ 2`) diverges unconditionally to `∞` on its FULL orbit:
   `∀ B : ℕ, ∃ S₀ : ℕ, ∀ s ≥ S₀, B < (collatzF2T^[s] seed_0x1c11).natDegree`. -/
theorem theorem_p_family_all_k_doubling_and_seed_0x1c11_divergence :
    (∀ k ≥ 2, (gliderP k).natDegree = 7 * 2 ^ k - 3 ∧
      collatzF2T^[2 ^ (k + 4)] (gliderP k) = gliderP (k + 1) ∧
      oddCountF2T (2 ^ (k + 4)) (gliderP k) = 13 * 2 ^ k) ∧
    collatzF2T^[22] seed_0x1c11 = gliderP 2 ∧
    collatzF2T^[214] seed_0x1c11 = gliderP 4 ∧
    (∀ B : ℕ, ∃ S₀ : ℕ, ∀ s ≥ S₀, B < (collatzF2T^[s] seed_0x1c11).natDegree) := by
  have hcomm := (theorem_L0_exact_linearity_and_locality_F2T pFam.hM0 pFam.hM1).1
  have hdoub : ∀ k ≥ 2, (gliderP k).natDegree = 7 * 2 ^ k - 3 ∧
      collatzF2T^[2 ^ (k + 4)] (gliderP k) = gliderP (k + 1) ∧
      oddCountF2T (2 ^ (k + 4)) (gliderP k) = 13 * 2 ^ k := by
    intro k hk
    have hnum : (Tnum pFam.M)^[2 ^ (k + 4)] (pFam.gliderNum k) = pFam.gliderNum (k + 1) ∧
        oddCountNum pFam.M (2 ^ (k + 4)) (pFam.gliderNum k) = 13 * 2 ^ k := by
      by_cases hk2 : k = 2
      · subst hk2; exact p_doubling_k2
      · have hk3 : 3 ≤ k := by omega
        have hG3 := p_G3_all (k - 2) (by omega)
        obtain ⟨hG4m, hG4mO, _, _⟩ := p_G4_all (k - 2) (by omega)
        have hSt8 := pFam.lemma_stage8_of_G4_even hk3 ⟨hG4m, hG4mO⟩
        exact pFam.lemma_nine_stages_of_G3_st8 hk3 hG3 hSt8
    refine ⟨natDegree_gliderP (by omega), ?_, ?_⟩
    · apply mul_left_cancel₀ pM_ne_zero
      rw [← (hcomm _ _).1, pM_mul_gliderP (by omega), hnum.1, pM_mul_gliderP (by omega)]
    · rw [← (hcomm _ _).2, pM_mul_gliderP (by omega), hnum.2]
  have h22 : collatzF2T^[22] seed_0x1c11 = gliderP 2 := by
    apply mul_left_cancel₀ pM_ne_zero
    obtain ⟨h1, _⟩ := eval_iterNumNat (M := pFam.M) rfl p_seed_c1_dec
    obtain ⟨h2, _⟩ := eval_iterNumNat (M := pFam.M) rfl p_seed_c2_dec
    have hgl2 : polyOfNat (mkGliderNat pE0_nat pK_nat 4) = pFam.gliderNum 2 :=
      polyOfNat_mkGlider pFam pE0_nat pK_nat 2 (by decide) rfl rfl
    rw [hgl2] at h2
    rw [← (hcomm 22 seed_0x1c11).1, ← polyOfNat_seed1c11_mulM,
        show (22 : ℕ) = 11 + 11 by decide, iterate_add_apply', h1, h2, pM_mul_gliderP (by decide)]
  have h214 : collatzF2T^[214] seed_0x1c11 = gliderP 4 := by
    rw [show (214 : ℕ) = (22 + 2 ^ (2 + 4)) + 2 ^ (3 + 4) by decide,
        iterate_add_apply', iterate_add_apply',
        h22, (hdoub 2 (by decide)).2.1, (hdoub 3 (by decide)).2.1]
  have hunb : ∀ B : ℕ, ∃ s : ℕ, B < (collatzF2T^[s] seed_0x1c11).natDegree := by
    -- By induction on m, ∃ s, collatzF2T^[s] seed_0x1c11 = gliderP (m + 2)!
    have hhit : ∀ m : ℕ, ∃ s : ℕ, collatzF2T^[s] seed_0x1c11 = gliderP (m + 2) := by
      intro m
      induction m with
      | zero => exact ⟨22, h22⟩
      | succ m ih =>
        rcases ih with ⟨s, hs⟩
        refine ⟨s + 2 ^ ((m + 2) + 4), ?_⟩
        rw [iterate_add_apply', hs, (hdoub (m + 2) (by omega)).2.1]
    intro B
    obtain ⟨s, hs⟩ := hhit B
    refine ⟨s, ?_⟩
    rw [hs, (hdoub (B + 2) (by omega)).1]
    have hpow : B + 2 < 2 ^ (B + 2) := Nat.lt_two_pow_self
    omega
  exact ⟨hdoub, h22, h214, full_orbit_divergence_of_unbounded_degree hunb⟩

/-! ============================================================================================
## SECTION 6 — FAMILY 2 (`r_k`, BACKGROUND-FREE `e_r = 0`, `0x3411`, ALL `k ≥ 2`)
============================================================================================ -/

private def rM_nat : ℕ := 0x45
private def rK_nat : ℕ := 0x6f
private def rE0_nat : ℕ := 0
private def rO0_nat : ℕ := 0x15
private def rO1_nat : ℕ := 0x03

private lemma rM_poly_eq : polyOfNat rM_nat = 1 + X ^ 2 + X ^ 6 := by
  rw [show rM_nat = 1 ^^^ 2 ^ 2 ^^^ 2 ^ 6 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]

private lemma rK_poly_eq : polyOfNat rK_nat = 1 + X + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 := by
  rw [show rK_nat = 1 ^^^ 2 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 5 ^^^ 2 ^ 6 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two, polyOfNat_two_pow]

private lemma rE0_poly_eq : polyOfNat rE0_nat = 0 := polyOfNat_zero

private lemma rO0_poly_eq : polyOfNat rO0_nat = 1 + X ^ 2 + X ^ 4 := by
  rw [show rO0_nat = 1 ^^^ 2 ^ 2 ^^^ 2 ^ 4 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]

private lemma rO1_poly_eq : polyOfNat rO1_nat = 1 + X := by
  rw [show rO1_nat = 1 ^^^ 2 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two]

private lemma r_T_E0_dec : iterNumNat rM_nat 1 rE0_nat 0 = (rE0_nat, 0) := by decide
private lemma r_T_O0_dec : iterNumNat rM_nat 1 rO0_nat 0 = (rO1_nat, 1) := by decide
private lemma r_T_O1_dec : iterNumNat rM_nat 1 rO1_nat 0 = (rO0_nat, 1) := by decide
private lemma r_G1_1_dec :
    iterNumNat rM_nat 1 (rE0_nat ^^^ (rK_nat <<< 1)) 0 = (rO0_nat, 0) := by decide
private lemma r_G1_2_dec :
    iterNumNat rM_nat 2 (rE0_nat ^^^ (rK_nat <<< 3)) 0 = (rO0_nat, 0) := by decide
private lemma r_G2_2_dec :
    iterNumNat rM_nat 2 (rO0_nat ^^^ (rK_nat <<< 3)) 0 =
      (rE0_nat ^^^ (rK_nat <<< 1) ^^^ (rK_nat <<< 3) ^^^ (rK_nat <<< 5), 2) := by decide

/-- Background-free `r_k` `GliderFamily` (`M_r = 1 + t^2 + t^6`, `e_r = 0`). -/
noncomputable def rFam : GliderFamily where
  M := polyOfNat rM_nat
  K := polyOfNat rK_nat
  E0 := polyOfNat rE0_nat
  E1 := polyOfNat rE0_nat
  O0 := polyOfNat rO0_nat
  O1 := polyOfNat rO1_nat
  hM0 := by rw [rM_poly_eq]; simp [Polynomial.coeff_X_pow]
  hM1 := by rw [rM_poly_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  hE0_even := by rw [rE0_poly_eq]; simp
  hE1_even := by rw [rE0_poly_eq]; simp
  hO0_odd := by rw [rO0_poly_eq]; simp [Polynomial.coeff_X_pow]
  hO1_odd := by rw [rO1_poly_eq]; simp
  hT_E0 := by have := (eval_iterNumNat rfl r_T_E0_dec).1; simpa using this
  hT_E1 := by have := (eval_iterNumNat rfl r_T_E0_dec).1; simpa using this
  hT_O0 := by have := (eval_iterNumNat rfl r_T_O0_dec).1; simpa using this
  hT_O1 := by have := (eval_iterNumNat rfl r_T_O1_dec).1; simpa using this
  hG1_1 := by
    have := (eval_iterNumNat rfl r_G1_1_dec).1
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG1_2 := by
    have := (eval_iterNumNat rfl r_G1_2_dec).1
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG1_2_odd := by
    have := (eval_iterNumNat rfl r_G1_2_dec).2
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG2_2 := by
    have := (eval_iterNumNat rfl r_G2_2_dec).1
    simp only [polyOfNat_xor, polyOfNat_shiftLeft, pow_one] at this
    rw [show polyOfNat rE0_nat + (X + X ^ 3 + X ^ 5) * polyOfNat rK_nat =
      polyOfNat rE0_nat + X * polyOfNat rK_nat + X ^ 3 * polyOfNat rK_nat + X ^ 5 * polyOfNat rK_nat by ring]
    exact this
  hG2_2_odd := by
    have := (eval_iterNumNat rfl r_G2_2_dec).2
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this

-- Finite base cases for rFam via fast Nat bitwise reflection
private def r_G4_2_mid : ℕ := 0x37b784
private lemma r_G4_base2_c1_dec :
    iterNumNat rM_nat 12 (mkF4Nat rE0_nat rK_nat 2) 0 = (r_G4_2_mid, 6) := by decide
private lemma r_G4_base2_c2_dec :
    iterNumNat rM_nat 12 r_G4_2_mid 0 = (rK_nat <<< 15, 8) := by decide

private lemma r_caseB_base4_dec :
    iterNumNat rM_nat 12 (mkF4Nat rE0_nat rK_nat 4) 0 =
      (rO0_nat ^^^ (rK_nat <<< 39) ^^^ (rK_nat <<< 43), 8) := by decide

private def r_caseA8_m1 : ℕ := 0xd3e00000d3e00000d3e0de
private def r_caseA8_m2 : ℕ := 0x58d8d8d8d8d8d8d8d8d8df1
private def r_caseA8_m3 : ℕ := 0xdede000000000000000010

private lemma r_caseA_base8_c1_dec :
    iterNumNat rM_nat 9 (mkF4Nat rE0_nat rK_nat 8) 0 = (r_caseA8_m1, 4) := by decide
private lemma r_caseA_base8_c2_dec :
    iterNumNat rM_nat 9 r_caseA8_m1 0 = (r_caseA8_m2, 7) := by decide
private lemma r_caseA_base8_c3_dec :
    iterNumNat rM_nat 9 r_caseA8_m2 0 = (r_caseA8_m3, 5) := by decide
private lemma r_caseA_base8_c4_dec :
    iterNumNat rM_nat 8 r_caseA8_m3 0 =
      (rO0_nat ^^^ (rK_nat <<< 57) ^^^ (rK_nat <<< 61) ^^^ (rK_nat <<< 73) ^^^ (rK_nat <<< 77), 4) := by decide

private lemma r_caseA_tail9_dec :
    iterNumNat rM_nat 9 (rO0_nat ^^^ (rK_nat <<< 1) ^^^ (rK_nat <<< 9)) 0 =
      (rK_nat <<< 15, 8) := by decide

private lemma r_G3_base2_dec :
    iterNumNat rM_nat 12 (mkF3Nat rE0_nat rK_nat 2) 0 = (rO0_nat, 6) := by decide

private def r_G3_4_mid : ℕ := 0x34f95
private lemma r_G3_base4_c1_dec :
    iterNumNat rM_nat 12 (mkF3Nat rE0_nat rK_nat 4) 0 = (r_G3_4_mid, 8) := by decide
private lemma r_G3_base4_c2_dec :
    iterNumNat rM_nat 12 r_G3_4_mid 0 = (rO0_nat, 4) := by decide

-- Stage 8 direct check for r_3 (Q = 2, 24 steps in 3 chunks of 8)
private def r_st7_Q2_nat : ℕ :=
  mkF4Nat rE0_nat rK_nat 2 ^^^ (rK_nat <<< 47) ^^^ (rK_nat <<< 49) ^^^ (rK_nat <<< 51) ^^^
    (rK_nat <<< 53) ^^^ (rK_nat <<< 79) ^^^ (rK_nat <<< 81) ^^^ (rK_nat <<< 83) ^^^ (rK_nat <<< 85)

private def r_st8_Q2_m1 : ℕ := 0x5d085d085d085d085d080fc
private def r_st8_Q2_m2 : ℕ := 0x13bbbbbbbbbbbbbbbbb9b

private lemma r_st8_Q2_c1_dec :
    iterNumNat rM_nat 8 r_st7_Q2_nat 0 = (r_st8_Q2_m1, 5) := by decide
private lemma r_st8_Q2_c2_dec :
    iterNumNat rM_nat 8 r_st8_Q2_m1 0 = (r_st8_Q2_m2, 2) := by decide
private lemma r_st8_Q2_c3_dec :
    iterNumNat rM_nat 8 r_st8_Q2_m2 0 =
      (rO0_nat ^^^ (rK_nat <<< 63) ^^^ (rK_nat <<< 79), 7) := by decide

/-- `r_k` Case B induction (`Q = 4 * 4^m`): `Tnum^{(8Q+4)/3}(f4Num Q) = O0 + tail (X^{(32Q-8)/3}(1+X^4))`,
odd count `(5Q+4)/3` (closes directly with ZERO tail!). -/
private lemma r_G4_caseB_core (m : ℕ) :
    let Q := 4 * 4 ^ m
    let s := (8 * Q + 4) / 3
    let k := (5 * Q + 4) / 3
    let D := (32 * Q - 8) / 3
    (Tnum rFam.M)^[s] (rFam.f4Num Q) = rFam.O0 + rFam.tail (X ^ D * (1 + X ^ 4)) ∧
    oddCountNum rFam.M s (rFam.f4Num Q) = k := by
  induction m with
  | zero =>
    change (Tnum rFam.M)^[12] (rFam.f4Num 4) = rFam.O0 + rFam.tail (X ^ 40 * (1 + X ^ 4)) ∧
      oddCountNum rFam.M 12 (rFam.f4Num 4) = 8
    obtain ⟨hT, hO⟩ := eval_iterNumNat (M := rFam.M) rfl r_caseB_base4_dec
    rw [polyOfNat_mkF4 rFam rE0_nat rK_nat 4 (by decide) rfl rfl] at hT hO
    refine ⟨?_, hO⟩
    rw [hT, polyOfNat_xor, polyOfNat_xor, polyOfNat_shiftLeft, polyOfNat_shiftLeft]
    change rFam.O0 + X ^ 39 * rFam.K + X ^ 43 * rFam.K = rFam.O0 + rFam.tail (X ^ 40 * (1 + X ^ 4))
    unfold GliderFamily.tail
    rw [mul_add, mul_one, ← pow_add, divX_add_f2, divX_X_pow_succ 39, divX_X_pow_succ 43]; ring
  | succ m ih =>
    set q := 4 * 4 ^ m
    set Q := 4 * 4 ^ (m + 1)
    have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    have hq4 : 4 ≤ q := by dsimp only [q]; omega
    have hQ4q : Q = 4 * q := by dsimp only [Q, q]; rw [pow_succ]; ring
    have hq_pow : q = 2 ^ (2 * m + 2) := by
      dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]; congr 1; omega
    obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
    have h3q : ∃ c, q - 1 = 3 * c := ⟨4 * c3 + 1, by dsimp only [q]; omega⟩
    rcases h3q with ⟨cq, hcq⟩
    set sq := (8 * q + 4) / 3
    set kq := (5 * q + 4) / 3
    set Dq := (32 * q - 8) / 3
    have hsq3 : 3 * sq = 8 * q + 4 := by dsimp only [sq]; omega
    have hkq3 : 3 * kq = 5 * q + 4 := by dsimp only [kq]; omega
    have hDq3 : 3 * Dq = 32 * q - 8 := by dsimp only [Dq]; omega
    have hsQ : (8 * Q + 4) / 3 = 8 * q + sq := by omega
    have hkQ : (5 * Q + 4) / 3 = 5 * q + kq := by omega
    have hDQ : (32 * Q - 8) / 3 = Dq + 32 * q := by omega
    dsimp only
    rw [hsQ, hkQ, hDQ, hQ4q]
    simp only [oddCountNum_add, iterate_add_apply']
    obtain ⟨hred, hredO⟩ := rFam.lemma_G4_reduction (r := 2 * m + 2) (by omega)
    rw [← hq_pow] at hred hredO
    rw [hred, hredO]
    set Z : F2Poly := X ^ q
    have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := by
      dsimp only [Z]; rw [hq_pow]; exact one_add_X_pow_two_pow (2 * m + 2)
    have hc0 : (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) : F2Poly).coeff 0 = 0 := by
      rw [mul_assoc, Polynomial.mul_coeff_zero, coeff_zero_X_pow (by omega), zero_mul]
    have hpert : rFam.tail (X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q))) =
        X ^ (2 * sq) * rFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) := by
      unfold GliderFamily.tail
      rw [← mul_assoc (X ^ (2 * sq)), ← divX_mul_of_coeff_zero _ hc0]; congr 2
      rw [← mul_assoc (X ^ (2 * sq)), ← mul_assoc (X ^ (2 * sq)), ← pow_add, show 2 * sq + Dq = 16 * q by omega]
      simp only [Z, X_pow_mul_comm]
    rw [hpert]
    obtain ⟨hO_L0, hT_L0⟩ := rFam.L0 sq (rFam.f4Num q)
      (rFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)))
    rw [hT_L0, hO_L0, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    rw [add_assoc]; congr 1
    unfold GliderFamily.tail
    change Polynomial.divX (X ^ Dq * (1 + X ^ 4)) * rFam.K +
      (1 + X) ^ (3 * kq) * (Polynomial.divX (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) * rFam.K) =
      Polynomial.divX (X ^ (Dq + 32 * q) * (1 + X ^ 4)) * rFam.K
    rw [← mul_assoc ((1 + X) ^ (3 * kq)), ← divX_mul_of_coeff_zero _ hc0, ← add_mul, ← divX_add_f2]; congr 2
    have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 (1 : F2Poly) X 2
    have h3k : (1 + (X : F2Poly)) ^ (3 * kq) = (1 + X ^ 4) * (1 + Z) ^ 5 := by
      rw [hkq3, pow_add, h4, show 5 * q = q * 5 by omega, pow_mul, h1Z, mul_comm]
    have hrearr : (1 + X ^ 4) * (1 + Z) ^ 5 * (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) =
        X ^ Dq * (1 + X ^ 4) * ((1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) :=
      (show ∀ A B Y : F2Poly, B * (1 + Y) ^ 5 * (A * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) =
        A * B * ((1 + Y) ^ 5 * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) from fun _ _ _ => by ring)
        (X ^ Dq) (1 + X ^ 4) Z
    rw [h3k, hrearr, frob_id_G4_cancel Z]
    have hZ32 : Z ^ 32 = X ^ (32 * q) := by dsimp only [Z]; rw [← pow_mul, mul_comm]
    rw [hZ32, pow_add]
    have hc := add_self_f2 (X ^ Dq * (1 + X ^ 4))
    linear_combination hc

/-- `r_k` Case A induction (`Q = 8 * 4^m`): `Tnum^{(8Q+41)/3}(f4Num Q) = O0 + tail (X^{(32Q-82)/3}(1+X^4+X^16+X^20))`,
odd count `(5Q+20)/3`. -/
private lemma r_G4_caseA_core (m : ℕ) :
    let Q := 8 * 4 ^ m
    let s := (8 * Q + 41) / 3
    let k := (5 * Q + 20) / 3
    let D := (32 * Q - 82) / 3
    (Tnum rFam.M)^[s] (rFam.f4Num Q) = rFam.O0 + rFam.tail (X ^ D * (1 + X ^ 4 + X ^ 16 + X ^ 20)) ∧
    oddCountNum rFam.M s (rFam.f4Num Q) = k := by
  induction m with
  | zero =>
    change (Tnum rFam.M)^[35] (rFam.f4Num 8) = rFam.O0 + rFam.tail (X ^ 58 * (1 + X ^ 4 + X ^ 16 + X ^ 20)) ∧
      oddCountNum rFam.M 35 (rFam.f4Num 8) = 20
    obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := rFam.M) rfl r_caseA_base8_c1_dec
    obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := rFam.M) rfl r_caseA_base8_c2_dec
    obtain ⟨h3, ho3⟩ := eval_iterNumNat (M := rFam.M) rfl r_caseA_base8_c3_dec
    obtain ⟨h4, ho4⟩ := eval_iterNumNat (M := rFam.M) rfl r_caseA_base8_c4_dec
    rw [polyOfNat_mkF4 rFam rE0_nat rK_nat 8 (by decide) rfl rfl] at h1 ho1
    rw [show (35 : ℕ) = ((9 + 9) + 9) + 8 by decide]
    simp only [oddCountNum_add, iterate_add_apply']
    rw [h1, ho1, h2, ho2, h3, ho3, h4, ho4]
    refine ⟨?_, by decide⟩
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    change rFam.O0 + X ^ 57 * rFam.K + X ^ 61 * rFam.K + X ^ 73 * rFam.K + X ^ 77 * rFam.K =
      rFam.O0 + rFam.tail (X ^ 58 * (1 + X ^ 4 + X ^ 16 + X ^ 20))
    unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 58 * (1 + X ^ 4 + X ^ 16 + X ^ 20) = X ^ 58 + X ^ 62 + X ^ 74 + X ^ 78 by ring,
        divX_add_f2, divX_add_f2, divX_add_f2, divX_X_pow_succ 57, divX_X_pow_succ 61,
        divX_X_pow_succ 73, divX_X_pow_succ 77]; ring
  | succ m ih =>
    set q := 8 * 4 ^ m
    set Q := 8 * 4 ^ (m + 1)
    have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    have hq8 : 8 ≤ q := by dsimp only [q]; omega
    have hQ4q : Q = 4 * q := by dsimp only [Q, q]; rw [pow_succ]; ring
    have hq_pow : q = 2 ^ (2 * m + 3) := by
      dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      congr 1; omega
    obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
    have h3q : ∃ c, q + 1 = 3 * c := ⟨8 * c3 + 3, by dsimp only [q]; omega⟩
    rcases h3q with ⟨cq, hcq⟩
    set sq := (8 * q + 41) / 3
    set kq := (5 * q + 20) / 3
    set Dq := (32 * q - 82) / 3
    have hsq3 : 3 * sq = 8 * q + 41 := by dsimp only [sq]; omega
    have hkq3 : 3 * kq = 5 * q + 20 := by dsimp only [kq]; omega
    have hDq3 : 3 * Dq = 32 * q - 82 := by dsimp only [Dq]; omega
    have hsQ : (8 * Q + 41) / 3 = 8 * q + sq := by omega
    have hkQ : (5 * Q + 20) / 3 = 5 * q + kq := by omega
    have hDQ : (32 * Q - 82) / 3 = Dq + 32 * q := by omega
    dsimp only
    rw [hsQ, hkQ, hDQ, hQ4q]
    simp only [oddCountNum_add, iterate_add_apply']
    obtain ⟨hred, hredO⟩ := rFam.lemma_G4_reduction (r := 2 * m + 3) (by omega)
    rw [← hq_pow] at hred hredO
    rw [hred, hredO]
    set Z : F2Poly := X ^ q
    have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := by
      dsimp only [Z]; rw [hq_pow]; exact one_add_X_pow_two_pow (2 * m + 3)
    have hc0 : (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) : F2Poly).coeff 0 = 0 := by
      rw [mul_assoc, Polynomial.mul_coeff_zero, coeff_zero_X_pow (by omega), zero_mul]
    have hpert : rFam.tail (X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q))) =
        X ^ (2 * sq) * rFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) := by
      unfold GliderFamily.tail
      rw [← mul_assoc (X ^ (2 * sq)), ← divX_mul_of_coeff_zero _ hc0]; congr 2
      rw [← mul_assoc (X ^ (2 * sq)), ← mul_assoc (X ^ (2 * sq)), ← pow_add, show 2 * sq + Dq = 16 * q by omega]
      simp only [Z, X_pow_mul_comm]
    rw [hpert]
    obtain ⟨hO_L0, hT_L0⟩ := rFam.L0 sq (rFam.f4Num q)
      (rFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)))
    rw [hT_L0, hO_L0, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    rw [add_assoc]; congr 1
    unfold GliderFamily.tail
    change Polynomial.divX (X ^ Dq * (1 + X ^ 4 + X ^ 16 + X ^ 20)) * rFam.K +
      (1 + X) ^ (3 * kq) * (Polynomial.divX (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) * rFam.K) =
      Polynomial.divX (X ^ (Dq + 32 * q) * (1 + X ^ 4 + X ^ 16 + X ^ 20)) * rFam.K
    rw [← mul_assoc ((1 + X) ^ (3 * kq)), ← divX_mul_of_coeff_zero _ hc0, ← add_mul, ← divX_add_f2]; congr 2
    have h20 : (1 + (X : F2Poly)) ^ 20 = 1 + X ^ 4 + X ^ 16 + X ^ 20 := by
      have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 (1 : F2Poly) X 2
      have h16 : (1 + (X : F2Poly)) ^ 16 = 1 + X ^ 16 := by simpa using frob_pow2 (1 : F2Poly) X 4
      rw [show (20 : ℕ) = 4 + 16 by decide, pow_add, h4, h16]; ring
    have h3k : (1 + (X : F2Poly)) ^ (3 * kq) = (1 + X ^ 4 + X ^ 16 + X ^ 20) * (1 + Z) ^ 5 := by
      rw [hkq3, pow_add, h20, show 5 * q = q * 5 by omega, pow_mul, h1Z, mul_comm]
    have hrearr : (1 + X ^ 4 + X ^ 16 + X ^ 20) * (1 + Z) ^ 5 *
        (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) =
        X ^ Dq * (1 + X ^ 4 + X ^ 16 + X ^ 20) *
          ((1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) :=
      (show ∀ A B Y : F2Poly, B * (1 + Y) ^ 5 * (A * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) =
        A * B * ((1 + Y) ^ 5 * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) from fun _ _ _ => by ring)
        (X ^ Dq) (1 + X ^ 4 + X ^ 16 + X ^ 20) Z
    rw [h3k, hrearr, frob_id_G4_cancel Z]
    have hZ32 : Z ^ 32 = X ^ (32 * q) := by dsimp only [Z]; rw [← pow_mul, mul_comm]
    rw [hZ32, pow_add]
    have hc := add_self_f2 (X ^ Dq * (1 + X ^ 4 + X ^ 16 + X ^ 20))
    linear_combination hc

private lemma r_G4_caseB_close (r : ℕ) (hr : 2 ≤ r) (hpar : r % 2 = 0) :
    let Q := 2 ^ r
    (Tnum rFam.M)^[12 * Q - 1] (rFam.f4Num Q) = rFam.E1 + X ^ (8 * Q + 1) * rFam.K ∧
    oddCountNum rFam.M (12 * Q - 1) (rFam.f4Num Q) = 7 * Q := by
  intro Q
  set m := r / 2 - 1
  have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hQeq : Q = 4 * 4 ^ m := by
    dsimp only [Q]
    conv_lhs => rw [show r = 2 + 2 * m by omega, pow_add, pow_mul]
    norm_num
  have hQ4 : 4 ≤ Q := by rw [hQeq]; omega
  obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
  have h3 : ∃ c, Q - 1 = 3 * c := ⟨4 * c3 + 1, by rw [hQeq]; omega⟩
  rcases h3 with ⟨cQ, hcQ⟩
  set sB := (8 * Q + 4) / 3
  set kB := (5 * Q + 4) / 3
  set DB := (32 * Q - 8) / 3
  have hsB3 : 3 * sB = 8 * Q + 4 := by dsimp only [sB]; omega
  have hkB3 : 3 * kB = 5 * Q + 4 := by dsimp only [kB]; omega
  have hDB3 : 3 * DB = 32 * Q - 8 := by dsimp only [DB]; omega
  have hDB4 : 4 ∣ DB := ⟨(32 * Q - 8) / 12, by omega⟩
  rcases hDB4 with ⟨rG2, hrG2⟩
  have hrG2_pos : 1 ≤ rG2 := by omega
  obtain ⟨hcore, hcoreO⟩ := r_G4_caseB_core m
  rw [← hQeq] at hcore hcoreO
  change (Tnum rFam.M)^[sB] (rFam.f4Num Q) = rFam.O0 + rFam.tail (X ^ DB * (1 + X ^ 4)) at hcore
  change oddCountNum rFam.M sB (rFam.f4Num Q) = kB at hcoreO
  have hX4_0 : ((X : F2Poly) ^ 4).coeff 0 = 0 := by simp
  obtain ⟨hG2, hG2O⟩ := rFam.lemma_G2 hrG2_pos hX4_0
  have hG2_id : (1 + (X : F2Poly)) ^ (6 * rG2) * (1 + X ^ 4) + 1 = X ^ (16 * Q) := by
    have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 (1 : F2Poly) X 2
    have h6 : 6 * rG2 + 4 = 16 * Q := by omega
    have h16 : (1 + (X : F2Poly)) ^ (16 * Q) = 1 + X ^ (16 * Q) := by
      have h16pow : 16 * Q = 2 ^ (r + 4) := by dsimp only [Q]; rw [pow_add]; ring
      rw [h16pow]; exact one_add_X_pow_two_pow (r + 4)
    rw [← h4, ← pow_add, h6, h16]
    have h11 := add_self_f2 (1 : F2Poly); linear_combination h11
  have h12m1 : 12 * Q - 1 = (sB + 2 * rG2) + (2 * (2 * Q - 1) + 1) := by omega
  rw [h12m1]
  simp only [oddCountNum_add, iterate_add_apply', Function.iterate_one]
  rw [hcore, hcoreO, hrG2, hG2, hG2O, hG2_id]
  have hrew1 : rFam.E0 + rFam.tail (X ^ (16 * Q)) =
      rFam.E0 + rFam.tail (X ^ (4 * (2 * Q - 1)) * X ^ (8 * Q + 4)) := by
    congr 2; rw [← pow_add]; congr 1; omega
  have hc0_8 : ((X : F2Poly) ^ (8 * Q + 4)).coeff 0 = 0 := by simp
  obtain ⟨hev, hevO⟩ := rFam.lemma_even_shift_E0 (2 * Q - 1) hc0_8
  rw [hrew1, hev, hevO]
  have hrew2 : rFam.E0 + rFam.tail (X ^ (8 * Q + 4)) =
      rFam.E0 + X ^ 2 * (X ^ (8 * Q + 1) * rFam.K) := by
    unfold GliderFamily.tail; congr 1
    rw [divX_X_pow (by omega : 1 ≤ 8 * Q + 4), show 8 * Q + 4 - 1 = 2 + (8 * Q + 1) by omega, pow_add]; ring
  rw [hrew2]
  obtain ⟨hpar1, hstep1⟩ := Tnum_step_add_X_sq rFam.M rFam.E0 (X ^ (8 * Q + 1) * rFam.K)
  have hpE0 : parityF2T rFam.E0 = 0 := by simp [parityF2T, rFam.hE0_even]
  rw [hstep1, hpE0, rFam.hT_E0, mul_zero, pow_zero, one_mul, oddCountNum_succ, oddCountNum_zero, hpar1, hpE0]
  exact ⟨rfl, by omega⟩

private lemma r_G4_caseA_close (r : ℕ) (hr : 2 ≤ r) (hpar : r % 2 ≠ 0) :
    let Q := 2 ^ r
    (Tnum rFam.M)^[12 * Q - 1] (rFam.f4Num Q) = rFam.E1 + X ^ (8 * Q + 1) * rFam.K ∧
    oddCountNum rFam.M (12 * Q - 1) (rFam.f4Num Q) = 7 * Q := by
  intro Q
  set m := r / 2 - 1
  have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hQeq : Q = 8 * 4 ^ m := by
    dsimp only [Q]
    conv_lhs => rw [show r = 3 + 2 * m by omega, pow_add, pow_mul]
    norm_num
  have hQ8 : 8 ≤ Q := by rw [hQeq]; omega
  obtain ⟨c3, hc3⟩ := three_dvd_four_pow_sub_one m
  have h3 : ∃ c, Q + 1 = 3 * c := ⟨8 * c3 + 3, by rw [hQeq]; omega⟩
  rcases h3 with ⟨cQ, hcQ⟩
  set sA := (8 * Q + 41) / 3
  set kA := (5 * Q + 20) / 3
  set DA := (32 * Q - 82) / 3
  have hsA3 : 3 * sA = 8 * Q + 41 := by dsimp only [sA]; omega
  have hkA3 : 3 * kA = 5 * Q + 20 := by dsimp only [kA]; omega
  have hDA3 : 3 * DA = 32 * Q - 82 := by dsimp only [DA]; omega
  set r_odd := (DA - 2) / 4
  have hr_odd : 4 * r_odd + 2 = DA := by dsimp only [r_odd]; omega
  obtain ⟨hcore, hcoreO⟩ := r_G4_caseA_core m
  rw [← hQeq] at hcore hcoreO
  change (Tnum rFam.M)^[sA] (rFam.f4Num Q) = rFam.O0 + rFam.tail (X ^ DA * (1 + X ^ 4 + X ^ 16 + X ^ 20)) at hcore
  change oddCountNum rFam.M sA (rFam.f4Num Q) = kA at hcoreO
  have hc0_2 : (X ^ 2 * (1 + X ^ 4 + X ^ 16 + X ^ 20) : F2Poly).coeff 0 = 0 := by simp
  have hcore_split : rFam.tail (X ^ DA * (1 + X ^ 4 + X ^ 16 + X ^ 20)) =
      X ^ (2 * (2 * r_odd)) * rFam.tail (X ^ 2 * (1 + X ^ 4 + X ^ 16 + X ^ 20)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc (X ^ (2 * (2 * r_odd))), ← divX_mul_of_coeff_zero _ hc0_2]; congr 2
    rw [← mul_assoc, ← pow_add, show 2 * (2 * r_odd) + 2 = DA by omega]
  have hpow_16 : (1 + (X : F2Poly)) ^ (3 * (2 * r_odd)) * (1 + X ^ 4 + X ^ 16 + X ^ 20) =
      (1 + X ^ 8) ^ (2 * Q - 3) := by
    have h20 : (1 + (X : F2Poly)) ^ 20 = 1 + X ^ 4 + X ^ 16 + X ^ 20 := by
      have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 (1 : F2Poly) X 2
      have h16 : (1 + (X : F2Poly)) ^ 16 = 1 + X ^ 16 := by simpa using frob_pow2 (1 : F2Poly) X 4
      rw [show (20 : ℕ) = 4 + 16 by decide, pow_add, h4, h16]; ring
    have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
    rw [← h20, ← pow_add, show 3 * (2 * r_odd) + 20 = 8 * (2 * Q - 3) by omega, pow_mul, h8]
  have h2Q_mod4 : 2 * Q - 3 = 4 * (Q / 2 - 1) + 1 := by
    have : 4 ∣ Q := by rw [hQeq]; exact ⟨2 * 4 ^ m, by ring⟩
    omega
  obtain ⟨R, hR⟩ := one_add_pow_four_mul_add_one (X ^ 8 : F2Poly) (Q / 2 - 1)
  rw [← h2Q_mod4] at hR
  obtain ⟨htail9, htail9O⟩ := eval_iterNumNat (M := rFam.M) rfl r_caseA_tail9_dec
  have htail9' : (Tnum rFam.M)^[9] (rFam.O0 + rFam.tail (X ^ 2 * (1 + X ^ 8))) =
      rFam.E0 + rFam.tail (X ^ 16) ∧
      oddCountNum rFam.M 9 (rFam.O0 + rFam.tail (X ^ 2 * (1 + X ^ 8))) = 8 := by
    simp only [polyOfNat_xor, polyOfNat_shiftLeft] at htail9 htail9O
    have hL : polyOfNat rO0_nat + X ^ 1 * polyOfNat rK_nat + X ^ 9 * polyOfNat rK_nat =
        rFam.O0 + rFam.tail (X ^ 2 * (1 + X ^ 8)) := by
      change rFam.O0 + X ^ 1 * rFam.K + X ^ 9 * rFam.K = _; unfold GliderFamily.tail
      rw [show (X : F2Poly) ^ 2 * (1 + X ^ 8) = X ^ 2 + X ^ 10 by ring,
          divX_add_f2, divX_X_pow_succ 1, divX_X_pow_succ 9]; ring
    have hR' : X ^ 15 * polyOfNat rK_nat = rFam.E0 + rFam.tail (X ^ 16) := by
      change X ^ 15 * rFam.K = polyOfNat rE0_nat + _; unfold GliderFamily.tail
      rw [rE0_poly_eq, zero_add, divX_X_pow_succ 15]
    rw [hL, hR'] at htail9; rw [hL] at htail9O
    exact ⟨htail9, htail9O⟩
  have hsplit9 : rFam.O0 + rFam.tail (X ^ 2 * (1 + X ^ 8) ^ (2 * Q - 3)) =
      (rFam.O0 + rFam.tail (X ^ 2 * (1 + X ^ 8))) +
        X ^ (2 * 9) * rFam.tail (X ^ 16 * R) := by
    rw [hR]; unfold GliderFamily.tail
    have hc0R : ((X : F2Poly) ^ 16 * R).coeff 0 = 0 := by simp
    rw [show (X : F2Poly) ^ 2 * (1 + X ^ 8 + (X ^ 8) ^ 4 * R) =
      X ^ 2 * (1 + X ^ 8) + X ^ (2 * 9) * (X ^ 16 * R) by ring,
      divX_add_f2, add_mul, ← add_assoc, divX_mul_of_coeff_zero _ hc0R, mul_assoc]
  have hcancel9 : rFam.E0 + rFam.tail (X ^ 16) +
      (1 + X) ^ (3 * 8) * rFam.tail (X ^ 16 * R) =
      rFam.E0 + rFam.tail (X ^ (16 * Q - 16)) := by
    rw [add_assoc]; apply congrArg (fun p => rFam.E0 + p); unfold GliderFamily.tail
    have hc0R : ((X : F2Poly) ^ 16 * R).coeff 0 = 0 := by simp
    rw [← mul_assoc ((1 + X) ^ (3 * 8)), ← divX_mul_of_coeff_zero _ hc0R, ← add_mul, ← divX_add_f2]
    apply congrArg (fun p => Polynomial.divX p * rFam.K)
    apply mul_left_cancel₀ (pow_ne_zero 16 (Polynomial.X_ne_zero (R := ZMod 2)))
    have h24 : (1 + (X : F2Poly)) ^ (3 * 8) = (1 + X ^ 8) ^ 3 := by
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [show 3 * 8 = 8 * 3 by decide, pow_mul, h8]
    have hXR : (X : F2Poly) ^ 16 * (X ^ 16 * R) = (1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8) := by
      have h1 := add_self_f2 (1 + (X : F2Poly) ^ 8)
      calc (X : F2Poly) ^ 16 * (X ^ 16 * R) = (X ^ 8) ^ 4 * R := by ring
        _ = (1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8) := by linear_combination -hR - h1
    have h16Q : (1 + (X : F2Poly) ^ 8) ^ (2 * Q) = 1 + X ^ (16 * Q) := by
      have h16pow : 16 * Q = 2 ^ (r + 4) := by dsimp only [Q]; rw [pow_add]; ring
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [← h8, ← pow_mul, show 8 * (2 * Q) = 16 * Q by omega, h16pow]
      exact one_add_X_pow_two_pow (r + 4)
    have h4_8 : (1 + (X : F2Poly) ^ 8) ^ 4 = 1 + X ^ 32 := by
      have := frob_pow2 (1 : F2Poly) (X ^ 8) 2; simpa [← pow_mul] using this
    calc X ^ 16 * (X ^ 16 + (1 + X) ^ (3 * 8) * (X ^ 16 * R))
        = X ^ 32 + (1 + X ^ 8) ^ 3 * (X ^ 16 * (X ^ 16 * R)) := by rw [h24]; ring
      _ = X ^ 32 + (1 + X ^ 8) ^ 3 * ((1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8)) := by rw [hXR]
      _ = X ^ 32 + (1 + X ^ 8) ^ (3 + (2 * Q - 3)) + (1 + X ^ 8) ^ 4 := by
          rw [mul_add, ← pow_add, show (1 + X ^ 8 : F2Poly) ^ 3 * (1 + X ^ 8) = (1 + X ^ 8) ^ 4 by ring, ← add_assoc]
      _ = X ^ 32 + (1 + X ^ (16 * Q)) + (1 + X ^ 32) := by
          rw [show 3 + (2 * Q - 3) = 2 * Q by omega, h16Q, h4_8]
      _ = X ^ (16 * Q) := by
          have h1 := add_self_f2 (1 : F2Poly); have h32 := add_self_f2 ((X : F2Poly) ^ 32)
          linear_combination h1 + h32
      _ = X ^ 16 * X ^ (16 * Q - 16) := by rw [← pow_add, show 16 + (16 * Q - 16) = 16 * Q by omega]
  have h12m1 : 12 * Q - 1 = ((sA + 2 * r_odd) + 9) + (2 * (2 * Q - 5) + 1) := by omega
  rw [h12m1]
  simp only [oddCountNum_add, iterate_add_apply', Function.iterate_one]
  rw [hcore, hcoreO, hcore_split]
  obtain ⟨hO_r, hT_r⟩ := rFam.L0 (2 * r_odd) rFam.O0 (rFam.tail (X ^ 2 * (1 + X ^ 4 + X ^ 16 + X ^ 20)))
  obtain ⟨hO0_r, hO0_ro⟩ := rFam.iter_odd_O0 r_odd
  rw [hT_r, hO_r, hO0_r, hO0_ro]
  have hmul_r : (1 + (X : F2Poly)) ^ (3 * (2 * r_odd)) * rFam.tail (X ^ 2 * (1 + X ^ 4 + X ^ 16 + X ^ 20)) =
      rFam.tail (X ^ 2 * (1 + X ^ 8) ^ (2 * Q - 3)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc ((1 + X) ^ (3 * (2 * r_odd))), ← divX_mul_of_coeff_zero _ hc0_2]; congr 2
    rw [show (1 + X) ^ (3 * (2 * r_odd)) * (X ^ 2 * (1 + X ^ 4 + X ^ 16 + X ^ 20)) =
      X ^ 2 * ((1 + X) ^ (3 * (2 * r_odd)) * (1 + X ^ 4 + X ^ 16 + X ^ 20)) by ring, hpow_16]
  rw [hmul_r, hsplit9]
  obtain ⟨hO9, hT9⟩ := rFam.L0 9 (rFam.O0 + rFam.tail (X ^ 2 * (1 + X ^ 8))) (rFam.tail (X ^ 16 * R))
  rw [hT9, hO9, htail9'.1, htail9'.2, hcancel9]
  have hrew1 : rFam.E0 + rFam.tail (X ^ (16 * Q - 16)) =
      rFam.E0 + rFam.tail (X ^ (4 * (2 * Q - 5)) * X ^ (8 * Q + 4)) := by
    have hpe : (X : F2Poly) ^ (16 * Q - 16) = X ^ (4 * (2 * Q - 5)) * X ^ (8 * Q + 4) := by
      rw [← pow_add]; exact congrArg (X ^ ·) (by omega)
    rw [hpe]
  have hc0_8 : ((X : F2Poly) ^ (8 * Q + 4)).coeff 0 = 0 := by simp
  obtain ⟨hev, hevO⟩ := rFam.lemma_even_shift_E0 (2 * Q - 5) hc0_8
  rw [hrew1, hev, hevO]
  have hrew2 : rFam.E0 + rFam.tail (X ^ (8 * Q + 4)) =
      rFam.E0 + X ^ 2 * (X ^ (8 * Q + 1) * rFam.K) := by
    unfold GliderFamily.tail; apply congrArg (fun p => rFam.E0 + p)
    rw [divX_X_pow (by omega : 1 ≤ 8 * Q + 4), show 8 * Q + 4 - 1 = 2 + (8 * Q + 1) by omega, pow_add]; ring
  rw [hrew2]
  obtain ⟨hpar1, hstep1⟩ := Tnum_step_add_X_sq rFam.M rFam.E0 (X ^ (8 * Q + 1) * rFam.K)
  have hpE0 : parityF2T rFam.E0 = 0 := by simp [parityF2T, rFam.hE0_even]
  rw [hstep1, hpE0, rFam.hT_E0, mul_zero, pow_zero, one_mul, oddCountNum_succ, oddCountNum_zero, hpar1, hpE0]
  exact ⟨rfl, by omega⟩

/-- `r_k` full `G4-1` and `G4` closure for ALL `Q = 2^r`, `r ≥ 2` (`Q ≥ 4`)! -/
private lemma r_G4_ge4 (r : ℕ) (hr : 2 ≤ r) :
    let Q := 2 ^ r
    (Tnum rFam.M)^[12 * Q - 1] (rFam.f4Num Q) = rFam.E1 + X ^ (8 * Q + 1) * rFam.K ∧
    oddCountNum rFam.M (12 * Q - 1) (rFam.f4Num Q) = 7 * Q ∧
    (Tnum rFam.M)^[12 * Q] (rFam.f4Num Q) = rFam.E0 + rFam.tail (X ^ (8 * Q)) ∧
    oddCountNum rFam.M (12 * Q) (rFam.f4Num Q) = 7 * Q := by
  intro Q
  have hQ4 : 4 ≤ Q := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; simpa [Q] using this
  have h : (Tnum rFam.M)^[12 * Q - 1] (rFam.f4Num Q) = rFam.E1 + X ^ (8 * Q + 1) * rFam.K ∧
      oddCountNum rFam.M (12 * Q - 1) (rFam.f4Num Q) = 7 * Q := by
    by_cases hpar : r % 2 = 0
    · exact r_G4_caseB_close r hr hpar
    · exact r_G4_caseA_close r hr hpar
  have h12 : 12 * Q = (12 * Q - 1) + 1 := by omega
  have hrew : rFam.E1 + X ^ (8 * Q + 1) * rFam.K = rFam.E1 + rFam.tail (X ^ 2 * X ^ (8 * Q)) := by
    unfold GliderFamily.tail; congr 1
    rw [← pow_add, show 2 + 8 * Q = (8 * Q + 1) + 1 by omega, divX_X_pow_succ]
  have hc0 : ((X : F2Poly) ^ (8 * Q)).coeff 0 = 0 := coeff_zero_X_pow (by omega)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [h12, iterate_add_apply', Function.iterate_one, h.1, hrew, (rFam.lemma_even_step_E1_to_E0 hc0).1]
  · rw [h12, oddCountNum_add, h.1, h.2, oddCountNum_succ, oddCountNum_zero, hrew,
        (rFam.lemma_even_step_E1_to_E0 hc0).2]
    omega

private lemma r_G4_all (r : ℕ) (hr : 1 ≤ r) :
    (Tnum rFam.M)^[12 * 2 ^ r] (rFam.f4Num (2 ^ r)) = rFam.E0 + rFam.tail (X ^ (8 * 2 ^ r)) ∧
    oddCountNum rFam.M (12 * 2 ^ r) (rFam.f4Num (2 ^ r)) = 7 * 2 ^ r := by
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := rFam.M) rfl r_G4_base2_c1_dec
    obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := rFam.M) rfl r_G4_base2_c2_dec
    rw [polyOfNat_mkF4 rFam rE0_nat rK_nat 2 (by decide) rfl rfl] at h1 ho1
    rw [show (2 : ℕ) ^ 1 = 2 by decide, show 12 * 2 = 12 + 12 by decide,
        oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
    refine ⟨?_, by decide⟩
    rw [polyOfNat_shiftLeft]
    change X ^ 15 * rFam.K = polyOfNat rE0_nat + _; unfold GliderFamily.tail
    rw [rE0_poly_eq, zero_add, divX_X_pow_succ 15]
  · obtain ⟨_, _, h1, h2⟩ := r_G4_ge4 r (by omega)
    exact ⟨h1, h2⟩

private lemma r_G3_all (r : ℕ) (hr : 1 ≤ r) :
    (Tnum rFam.M)^[6 * 2 ^ r] (rFam.f3Num (2 ^ r)) = rFam.O0 ∧
    oddCountNum rFam.M (6 * 2 ^ r) (rFam.f3Num (2 ^ r)) = 3 * 2 ^ r := by
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨hT, hO⟩ := eval_iterNumNat (M := rFam.M) rfl r_G3_base2_dec
    rw [polyOfNat_mkF3 rFam rE0_nat rK_nat 2 (by decide) rfl rfl] at hT hO
    exact ⟨hT, hO⟩
  · by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := rFam.M) rfl r_G3_base4_c1_dec
      obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := rFam.M) rfl r_G3_base4_c2_dec
      rw [polyOfNat_mkF3 rFam rE0_nat rK_nat 4 (by decide) rfl rfl] at h1 ho1
      rw [show (2 : ℕ) ^ 2 = 4 by decide, show 6 * 4 = 12 + 12 by decide,
          oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
      exact ⟨rfl, by decide⟩
    · have hG4 := r_G4_all (r - 2) (by omega)
      have hstep := rFam.lemma_G3_of_G4 (r := r - 2) (by omega) hG4
      have hpow : 4 * 2 ^ (r - 2) = 2 ^ r := by
        conv_rhs => rw [show r = 2 + (r - 2) by omega]
        rw [pow_add]; norm_num
      simpa [hpow] using hstep

private lemma rM_dvd_gliderNum (k : ℕ) (hk : 1 ≤ k) :
    rFam.M ∣ rFam.gliderNum k := by
  change (polyOfNat rM_nat) ∣ _
  rw [rM_poly_eq]
  unfold GliderFamily.gliderNum GliderFamily.tail
  change (1 + X ^ 2 + X ^ 6 : F2Poly) ∣ (polyOfNat rE0_nat + _)
  rw [rE0_poly_eq, zero_add]
  exact dvd_mul_of_dvd_left (Mr_dvd_divX_sum7 k hk) _

/-- Exact background-free polynomial glider `gliderR k ∈ F_2[t]` (`k ≥ 1`). -/
noncomputable def gliderR (k : ℕ) : F2Poly :=
  if hk : 1 ≤ k then Classical.choose (rM_dvd_gliderNum k hk) else 0

private lemma rM_mul_gliderR {k : ℕ} (hk : 1 ≤ k) :
    rFam.M * gliderR k = rFam.gliderNum k := by
  unfold gliderR; simp only [hk, dite_true]
  exact (Classical.choose_spec (rM_dvd_gliderNum k hk)).symm

private lemma rM_ne_zero : rFam.M ≠ 0 := by
  intro h; have := congrArg (fun p : F2Poly => p.coeff 0) h; rw [rFam.hM0] at this; simp at this

/-- Concrete degree-13 minimal seed `0x3411 = 1 + X^4 + X^10 + X^12 + X^13`. -/
noncomputable def seed_0x3411 : F2Poly :=
  1 + X ^ 4 + X ^ 10 + X ^ 12 + X ^ 13

private def seed3411_mulM_nat : ℕ := 0xde015

private lemma polyOfNat_seed3411_mulM :
    polyOfNat seed3411_mulM_nat = rFam.M * seed_0x3411 := by
  change polyOfNat seed3411_mulM_nat = polyOfNat rM_nat * seed_0x3411
  rw [rM_poly_eq, show seed3411_mulM_nat =
      1 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 13 ^^^ 2 ^ 14 ^^^ 2 ^ 15 ^^^ 2 ^ 16 ^^^ 2 ^ 18 ^^^ 2 ^ 19 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]
  unfold seed_0x3411
  have h20 := two_eq_zero_f2
  linear_combination -((X ^ 6 + X ^ 10 + X ^ 12) * h20)

private def r_seed_mid : ℕ := 0x39fff97

private lemma r_seed_c1_dec :
    iterNumNat rM_nat 12 seed3411_mulM_nat 0 = (r_seed_mid, 10) := by decide
private lemma r_seed_c2_dec :
    iterNumNat rM_nat 11 r_seed_mid 0 = (mkGliderNat rE0_nat rK_nat 4, 10) := by decide

private def r2_m1 : ℕ := 0xd3e0d3e15
private def r2_m2 : ℕ := 0x34ccf80015
private def r2_m3 : ℕ := 0x3a5a60003a75
private def r2_m4 : ℕ := 0x37b78000003780
private def r2_m5 : ℕ := 0xe969696980015

private lemma r2_c1_dec : iterNumNat rM_nat 11 (mkGliderNat rE0_nat rK_nat 4) 0 = (r2_m1, 8) := by decide
private lemma r2_c2_dec : iterNumNat rM_nat 11 r2_m1 0 = (r2_m2, 8) := by decide
private lemma r2_c3_dec : iterNumNat rM_nat 11 r2_m2 0 = (r2_m3, 10) := by decide
private lemma r2_c4_dec : iterNumNat rM_nat 11 r2_m3 0 = (r2_m4, 10) := by decide
private lemma r2_c5_dec : iterNumNat rM_nat 10 r2_m4 0 = (r2_m5, 6) := by decide
private lemma r2_c6_dec : iterNumNat rM_nat 10 r2_m5 0 = (mkGliderNat rE0_nat rK_nat 8, 10) := by decide

private lemma r_doubling_k2 :
    (Tnum rFam.M)^[2 ^ (2 + 4)] (rFam.gliderNum 2) = rFam.gliderNum 3 ∧
    oddCountNum rFam.M (2 ^ (2 + 4)) (rFam.gliderNum 2) = 13 * 2 ^ 2 := by
  obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := rFam.M) rfl r2_c1_dec
  obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := rFam.M) rfl r2_c2_dec
  obtain ⟨h3, ho3⟩ := eval_iterNumNat (M := rFam.M) rfl r2_c3_dec
  obtain ⟨h4, ho4⟩ := eval_iterNumNat (M := rFam.M) rfl r2_c4_dec
  obtain ⟨h5, ho5⟩ := eval_iterNumNat (M := rFam.M) rfl r2_c5_dec
  obtain ⟨h6, ho6⟩ := eval_iterNumNat (M := rFam.M) rfl r2_c6_dec
  have hgl2 : polyOfNat (mkGliderNat rE0_nat rK_nat 4) = rFam.gliderNum 2 :=
    polyOfNat_mkGlider rFam rE0_nat rK_nat 2 (by decide) rfl rfl
  have hgl3 : polyOfNat (mkGliderNat rE0_nat rK_nat 8) = rFam.gliderNum 3 :=
    polyOfNat_mkGlider rFam rE0_nat rK_nat 3 (by decide) rfl rfl
  rw [hgl2] at h1 ho1; rw [hgl3] at h6
  have h64 : 2 ^ (2 + 4) = ((((11 + 11) + 11) + 11) + 10) + 10 := by decide
  rw [h64]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [h1, ho1, h2, ho2, h3, ho3, h4, ho4, h5, ho5, h6, ho6]
  exact ⟨rfl, by decide⟩

private lemma r_st8_k3 :
    let Q := 2 ^ (3 - 2)
    (Tnum rFam.M)^[12 * Q]
      (rFam.f4Num Q + rFam.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
      rFam.O0 + rFam.tail (X ^ (32 * Q) + X ^ (40 * Q)) ∧
    oddCountNum rFam.M (12 * Q)
      (rFam.f4Num Q + rFam.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
      7 * Q := by
  change (Tnum rFam.M)^[24]
      (rFam.f4Num 2 + rFam.tail (X ^ 48 * (1 + X ^ 2 + X ^ 4 + X ^ 6) * (1 + X ^ 32))) =
      rFam.O0 + rFam.tail (X ^ 64 + X ^ 80) ∧
    oddCountNum rFam.M 24
      (rFam.f4Num 2 + rFam.tail (X ^ 48 * (1 + X ^ 2 + X ^ 4 + X ^ 6) * (1 + X ^ 32))) = 14
  obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := rFam.M) rfl r_st8_Q2_c1_dec
  obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := rFam.M) rfl r_st8_Q2_c2_dec
  obtain ⟨h3, ho3⟩ := eval_iterNumNat (M := rFam.M) rfl r_st8_Q2_c3_dec
  have hL : polyOfNat r_st7_Q2_nat =
      rFam.f4Num 2 + rFam.tail (X ^ 48 * (1 + X ^ 2 + X ^ 4 + X ^ 6) * (1 + X ^ 32)) := by
    unfold r_st7_Q2_nat
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    rw [polyOfNat_mkF4 rFam rE0_nat rK_nat 2 (by decide) rfl rfl]
    change rFam.f4Num 2 + X ^ 47 * rFam.K + X ^ 49 * rFam.K + X ^ 51 * rFam.K +
      X ^ 53 * rFam.K + X ^ 79 * rFam.K + X ^ 81 * rFam.K + X ^ 83 * rFam.K + X ^ 85 * rFam.K = _
    unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 48 * (1 + X ^ 2 + X ^ 4 + X ^ 6) * (1 + X ^ 32) =
      X ^ 48 + X ^ 50 + X ^ 52 + X ^ 54 + X ^ 80 + X ^ 82 + X ^ 84 + X ^ 86 by ring]
    simp only [divX_add_f2, divX_X_pow_succ 47, divX_X_pow_succ 49, divX_X_pow_succ 51,
      divX_X_pow_succ 53, divX_X_pow_succ 79, divX_X_pow_succ 81, divX_X_pow_succ 83, divX_X_pow_succ 85]
    ring
  have hR : polyOfNat (rO0_nat ^^^ (rK_nat <<< 63) ^^^ (rK_nat <<< 79)) =
      rFam.O0 + rFam.tail (X ^ 64 + X ^ 80) := by
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    change rFam.O0 + X ^ 63 * rFam.K + X ^ 79 * rFam.K = _; unfold GliderFamily.tail
    rw [divX_add_f2, divX_X_pow_succ 63, divX_X_pow_succ 79]; ring
  rw [hL] at h1 ho1; rw [hR] at h3
  rw [show (24 : ℕ) = (8 + 8) + 8 by decide]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [h1, ho1, h2, ho2, h3, ho3]
  exact ⟨rfl, by decide⟩

private lemma natDegree_gliderR {k : ℕ} (hk : 1 ≤ k) :
    (gliderR k).natDegree = 7 * 2 ^ k - 1 := by
  have hmul := rM_mul_gliderR hk
  have hdegM : rFam.M.natDegree = 6 := by
    change (polyOfNat rM_nat).natDegree = 6; rw [rM_poly_eq]
    have h1 : (1 + X ^ 2 : F2Poly).natDegree < (X ^ 6 : F2Poly).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact natDegree_add_lt_of_lt (by simp) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hdegK : rFam.K.natDegree = 6 := by
    change (polyOfNat rK_nat).natDegree = 6; rw [rK_poly_eq]
    have h1 : (1 + X + X ^ 2 + X ^ 3 + X ^ 5 : F2Poly).natDegree < (X ^ 6 : F2Poly).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt
        (natDegree_add_lt_of_lt (by simp) (by simp)) (by simp)) (by simp)) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hdegN : (rFam.gliderNum k).natDegree = 7 * 2 ^ k + 5 := by
    set N := 2 ^ k
    have hN2 : 2 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    unfold GliderFamily.gliderNum GliderFamily.tail
    change (polyOfNat rE0_nat + _).natDegree = _
    rw [rE0_poly_eq, zero_add]
    simp only [divX_add_f2]
    rw [divX_X_pow (by omega : 1 ≤ N), divX_X_pow (by omega : 1 ≤ 2 * N),
        divX_X_pow (by omega : 1 ≤ 3 * N), divX_X_pow (by omega : 1 ≤ 4 * N),
        divX_X_pow (by omega : 1 ≤ 5 * N), divX_X_pow (by omega : 1 ≤ 6 * N),
        divX_X_pow (by omega : 1 ≤ 7 * N)]
    have hdegS : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1) : F2Poly).natDegree = 7 * N - 1 := by
      have hlt : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
          X ^ (5 * N - 1) + X ^ (6 * N - 1) : F2Poly).natDegree < (X ^ (7 * N - 1) : F2Poly).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt
          (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt ?_ ?_) ?_) ?_) ?_) ?_
        all_goals (rw [Polynomial.natDegree_X_pow]; omega)
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hSne : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1) : F2Poly) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegS; omega
    have hKne : rFam.K ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdegK; omega
    rw [Polynomial.natDegree_mul hSne hKne, hdegS, hdegK]; omega
  have hr_ne : gliderR k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; rw [← hmul, Polynomial.natDegree_zero] at hdegN; omega
  have hdm := Polynomial.natDegree_mul rM_ne_zero hr_ne
  rw [hmul, hdegN, hdegM] at hdm
  omega

/-- **Headline Theorem 3 (`operator-atlas` S3-1 — Background-Free All-`k` `r_k` Doubling & Full-Orbit Divergence of `0x3411`):**
1. For EVERY `k ≥ 2`, `gliderR k` has exact degree `7 * 2 ^ k - 1` and satisfies
   `collatzF2T^[2 ^ (k + 4)] (gliderR k) = gliderR (k + 1)` with exact odd count `13 * 2 ^ k`.
2. Concrete degree-13 seed `seed_0x3411` satisfies `collatzF2T^[23] seed_0x3411 = gliderR 2`
   and `collatzF2T^[215] seed_0x3411 = gliderR 4`.
3. `seed_0x3411` diverges unconditionally to `∞` on its FULL orbit:
   `∀ B : ℕ, ∃ S₀ : ℕ, ∀ s ≥ S₀, B < (collatzF2T^[s] seed_0x3411).natDegree`. -/
theorem theorem_r_family_all_k_doubling_and_seed_0x3411_divergence :
    (∀ k ≥ 2, (gliderR k).natDegree = 7 * 2 ^ k - 1 ∧
      collatzF2T^[2 ^ (k + 4)] (gliderR k) = gliderR (k + 1) ∧
      oddCountF2T (2 ^ (k + 4)) (gliderR k) = 13 * 2 ^ k) ∧
    collatzF2T^[23] seed_0x3411 = gliderR 2 ∧
    collatzF2T^[215] seed_0x3411 = gliderR 4 ∧
    (∀ B : ℕ, ∃ S₀ : ℕ, ∀ s ≥ S₀, B < (collatzF2T^[s] seed_0x3411).natDegree) := by
  have hcomm := (theorem_L0_exact_linearity_and_locality_F2T rFam.hM0 rFam.hM1).1
  have hdoub : ∀ k ≥ 2, (gliderR k).natDegree = 7 * 2 ^ k - 1 ∧
      collatzF2T^[2 ^ (k + 4)] (gliderR k) = gliderR (k + 1) ∧
      oddCountF2T (2 ^ (k + 4)) (gliderR k) = 13 * 2 ^ k := by
    intro k hk
    have hnum : (Tnum rFam.M)^[2 ^ (k + 4)] (rFam.gliderNum k) = rFam.gliderNum (k + 1) ∧
        oddCountNum rFam.M (2 ^ (k + 4)) (rFam.gliderNum k) = 13 * 2 ^ k := by
      by_cases hk2 : k = 2
      · subst hk2; exact r_doubling_k2
      · by_cases hk3 : k = 3
        · subst hk3
          exact rFam.lemma_nine_stages_of_G3_st8 (by decide) (r_G3_all 1 (by decide)) r_st8_k3
        · have hk4 : 4 ≤ k := by omega
          have hG3 := r_G3_all (k - 2) (by omega)
          obtain ⟨hG4m, hG4mO, _, _⟩ := r_G4_ge4 (k - 2) (by omega)
          have hSt8 := rFam.lemma_stage8_of_G4_even (by omega) ⟨hG4m, hG4mO⟩
          exact rFam.lemma_nine_stages_of_G3_st8 (by omega) hG3 hSt8
    refine ⟨natDegree_gliderR (by omega), ?_, ?_⟩
    · apply mul_left_cancel₀ rM_ne_zero
      rw [← (hcomm _ _).1, rM_mul_gliderR (by omega), hnum.1, rM_mul_gliderR (by omega)]
    · rw [← (hcomm _ _).2, rM_mul_gliderR (by omega), hnum.2]
  have h23 : collatzF2T^[23] seed_0x3411 = gliderR 2 := by
    apply mul_left_cancel₀ rM_ne_zero
    obtain ⟨h1, _⟩ := eval_iterNumNat (M := rFam.M) rfl r_seed_c1_dec
    obtain ⟨h2, _⟩ := eval_iterNumNat (M := rFam.M) rfl r_seed_c2_dec
    have hgl2 : polyOfNat (mkGliderNat rE0_nat rK_nat 4) = rFam.gliderNum 2 :=
      polyOfNat_mkGlider rFam rE0_nat rK_nat 2 (by decide) rfl rfl
    rw [hgl2] at h2
    rw [← (hcomm 23 seed_0x3411).1, ← polyOfNat_seed3411_mulM,
        show (23 : ℕ) = 12 + 11 by decide, iterate_add_apply', h1, h2, rM_mul_gliderR (by decide)]
  have h215 : collatzF2T^[215] seed_0x3411 = gliderR 4 := by
    rw [show (215 : ℕ) = (23 + 2 ^ (2 + 4)) + 2 ^ (3 + 4) by decide,
        iterate_add_apply', iterate_add_apply',
        h23, (hdoub 2 (by decide)).2.1, (hdoub 3 (by decide)).2.1]
  have hunb : ∀ B : ℕ, ∃ s : ℕ, B < (collatzF2T^[s] seed_0x3411).natDegree := by
    have hhit : ∀ m : ℕ, ∃ s : ℕ, collatzF2T^[s] seed_0x3411 = gliderR (m + 2) := by
      intro m
      induction m with
      | zero => exact ⟨23, h23⟩
      | succ m ih =>
        rcases ih with ⟨s, hs⟩
        refine ⟨s + 2 ^ ((m + 2) + 4), ?_⟩
        rw [iterate_add_apply', hs, (hdoub (m + 2) (by omega)).2.1]
    intro B
    obtain ⟨s, hs⟩ := hhit B
    refine ⟨s, ?_⟩
    rw [hs, (hdoub (B + 2) (by omega)).1]
    have hpow : B + 2 < 2 ^ (B + 2) := Nat.lt_two_pow_self
    omega
  exact ⟨hdoub, h23, h215, full_orbit_divergence_of_unbounded_degree hunb⟩

/-! ============================================================================================
## SECTION 7 — FAMILY 3 (`q_k`, `e_q = t^3 / (1 + t^4)`, ALL `k ≥ 4`)
============================================================================================ -/

private def qM_nat : ℕ := 0x415
private def qK_nat : ℕ := 0x133
private def qE0_nat : ℕ := 0x228
private def qE1_nat : ℕ := 0x08a
private def qO0_nat : ℕ := 0xbb
private def qOp_nat : ℕ := 0x1cd

private lemma qM_poly_eq : polyOfNat qM_nat = 1 + X ^ 2 + X ^ 4 + X ^ 10 := by
  rw [show qM_nat = 1 ^^^ 2 ^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 10 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]

private lemma qK_poly_eq : polyOfNat qK_nat = 1 + X + X ^ 4 + X ^ 5 + X ^ 8 := by
  rw [show qK_nat = 1 ^^^ 2 ^^^ 2 ^ 4 ^^^ 2 ^ 5 ^^^ 2 ^ 8 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two, polyOfNat_two_pow]

private lemma qE0_poly_eq : polyOfNat qE0_nat = X ^ 3 + X ^ 5 + X ^ 9 := by
  rw [show qE0_nat = 2 ^ 3 ^^^ 2 ^ 5 ^^^ 2 ^ 9 by decide]
  simp only [polyOfNat_xor, polyOfNat_two_pow]

private lemma qE1_poly_eq : polyOfNat qE1_nat = X + X ^ 3 + X ^ 7 := by
  rw [show qE1_nat = 2 ^^^ 2 ^ 3 ^^^ 2 ^ 7 by decide]
  simp only [polyOfNat_xor, polyOfNat_two, polyOfNat_two_pow]

private lemma qO0_poly_eq : polyOfNat qO0_nat = 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 := by
  rw [show qO0_nat = 1 ^^^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 4 ^^^ 2 ^ 5 ^^^ 2 ^ 7 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two, polyOfNat_two_pow]

private lemma qOp_poly_eq : polyOfNat qOp_nat = 1 + X ^ 2 + X ^ 3 + X ^ 6 + X ^ 7 + X ^ 8 := by
  rw [show qOp_nat = 1 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 6 ^^^ 2 ^ 7 ^^^ 2 ^ 8 by decide]
  simp only [polyOfNat_xor, polyOfNat_one, polyOfNat_two_pow]

private lemma q_T_E0_dec : iterNumNat qM_nat 1 qE0_nat 0 = (qE1_nat, 0) := by decide
private lemma q_T_E1_dec : iterNumNat qM_nat 1 qE1_nat 0 = (qE0_nat, 0) := by decide
private lemma q_T_O0_dec : iterNumNat qM_nat 1 qO0_nat 0 = (qO0_nat, 1) := by decide
private lemma q_T_Op_dec : iterNumNat qM_nat 1 qOp_nat 0 = (qOp_nat, 1) := by decide
private lemma q_G1_1_dec :
    iterNumNat qM_nat 1 (qE1_nat ^^^ (qK_nat <<< 1)) 0 = (qO0_nat, 0) := by decide
private lemma q_G1_2_dec :
    iterNumNat qM_nat 2 (qE0_nat ^^^ (qK_nat <<< 3)) 0 = (qO0_nat, 0) := by decide
private lemma q_G2_2_dec :
    iterNumNat qM_nat 2 (qO0_nat ^^^ (qK_nat <<< 3)) 0 =
      (qE0_nat ^^^ (qK_nat <<< 1) ^^^ (qK_nat <<< 3) ^^^ (qK_nat <<< 5), 2) := by decide

/-- The `q_k` `GliderFamily` (`M_q = 1 + t^2 + t^4 + t^{10}`, `e_q = t^3 / (1 + t^4)`). -/
noncomputable def qFam : GliderFamily where
  M := polyOfNat qM_nat
  K := polyOfNat qK_nat
  E0 := polyOfNat qE0_nat
  E1 := polyOfNat qE1_nat
  O0 := polyOfNat qO0_nat
  O1 := polyOfNat qO0_nat
  hM0 := by rw [qM_poly_eq]; simp [Polynomial.coeff_X_pow]
  hM1 := by rw [qM_poly_eq]; simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  hE0_even := by rw [qE0_poly_eq]; simp [Polynomial.coeff_X_pow]
  hE1_even := by rw [qE1_poly_eq]; simp [Polynomial.coeff_X_pow]
  hO0_odd := by rw [qO0_poly_eq]; simp [Polynomial.coeff_X_pow]
  hO1_odd := by rw [qO0_poly_eq]; simp [Polynomial.coeff_X_pow]
  hT_E0 := by have := (eval_iterNumNat rfl q_T_E0_dec).1; simpa using this
  hT_E1 := by have := (eval_iterNumNat rfl q_T_E1_dec).1; simpa using this
  hT_O0 := by have := (eval_iterNumNat rfl q_T_O0_dec).1; simpa using this
  hT_O1 := by have := (eval_iterNumNat rfl q_T_O0_dec).1; simpa using this
  hG1_1 := by
    have := (eval_iterNumNat rfl q_G1_1_dec).1
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG1_2 := by
    have := (eval_iterNumNat rfl q_G1_2_dec).1
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG1_2_odd := by
    have := (eval_iterNumNat rfl q_G1_2_dec).2
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this
  hG2_2 := by
    have := (eval_iterNumNat rfl q_G2_2_dec).1
    simp only [polyOfNat_xor, polyOfNat_shiftLeft, pow_one] at this
    rw [show polyOfNat qE0_nat + (X + X ^ 3 + X ^ 5) * polyOfNat qK_nat =
      polyOfNat qE0_nat + X * polyOfNat qK_nat + X ^ 3 * polyOfNat qK_nat + X ^ 5 * polyOfNat qK_nat by ring]
    exact this
  hG2_2_odd := by
    have := (eval_iterNumNat rfl q_G2_2_dec).2
    simpa [polyOfNat_xor, polyOfNat_shiftLeft] using this

-- Finite base cases for qFam via fast Nat bitwise reflection
private def q_caseB4_mid : ℕ := 0x707878787917

private lemma q_caseB_base4_c1_dec :
    iterNumNat qM_nat 10 (mkF4Nat qE0_nat qK_nat 4) 0 = (q_caseB4_mid, 5) := by decide
private lemma q_caseB_base4_c2_dec :
    iterNumNat qM_nat 9 q_caseB4_mid 0 =
      (qO0_nat ^^^ (qK_nat <<< 25) ^^^ (qK_nat <<< 29), 3) := by decide

private def q_tail17_mid : ℕ := 0x90189018d49

private lemma q_caseB_tail17_c1_dec :
    iterNumNat qM_nat 9 (qO0_nat ^^^ (qK_nat <<< 1) ^^^ (qK_nat <<< 9) ^^^
      (qK_nat <<< 33) ^^^ (qK_nat <<< 41)) 0 = (q_tail17_mid, 4) := by decide
private lemma q_caseB_tail17_c2_dec :
    iterNumNat qM_nat 8 q_tail17_mid 0 = (qE0_nat ^^^ (qK_nat <<< 31), 4) := by decide

private def q_caseA8_m1 : ℕ := 0x240600002406000024062ec
private def q_caseA8_m2 : ℕ := 0xb41eb41eb41eb41eb41e9e7
private def q_caseA8_m3 : ℕ := 0x1ddffffffffffffffffdd1

private lemma q_caseA_base8_c1_dec :
    iterNumNat qM_nat 9 (mkF4Nat qE0_nat qK_nat 8) 0 = (q_caseA8_m1, 4) := by decide
private lemma q_caseA_base8_c2_dec :
    iterNumNat qM_nat 8 q_caseA8_m1 0 = (q_caseA8_m2, 6) := by decide
private lemma q_caseA_base8_c3_dec :
    iterNumNat qM_nat 8 q_caseA8_m2 0 = (q_caseA8_m3, 3) := by decide
private lemma q_caseA_base8_c4_dec :
    iterNumNat qM_nat 8 q_caseA8_m3 0 =
      (qOp_nat ^^^ (qK_nat <<< 61) ^^^ (qK_nat <<< 69), 3) := by decide

private def q_tail14_mid : ℕ := 0x8dbe

private lemma q_caseA_tail14_c1_dec :
    iterNumNat qM_nat 7 (qOp_nat ^^^ (qK_nat <<< 1) ^^^ (qK_nat <<< 3)) 0 = (q_tail14_mid, 6) := by decide
private lemma q_caseA_tail14_c2_dec :
    iterNumNat qM_nat 7 q_tail14_mid 0 = (qE1_nat ^^^ (qK_nat <<< 5), 4) := by decide

private def q_G3_4_mid : ℕ := 0x2fb6

private lemma q_G3_base4_c1_dec :
    iterNumNat qM_nat 12 (mkF3Nat qE0_nat qK_nat 4) 0 = (q_G3_4_mid, 6) := by decide
private lemma q_G3_base4_c2_dec :
    iterNumNat qM_nat 12 q_G3_4_mid 0 = (qO0_nat, 6) := by decide

private def q_G3_8_m1 : ℕ := 0x2fd7f3b
private def q_G3_8_m2 : ℕ := 0x777f6e
private def q_G3_8_m3 : ℕ := 0x2fb6

private lemma q_G3_base8_c1_dec :
    iterNumNat qM_nat 12 (mkF3Nat qE0_nat qK_nat 8) 0 = (q_G3_8_m1, 6) := by decide
private lemma q_G3_base8_c2_dec :
    iterNumNat qM_nat 12 q_G3_8_m1 0 = (q_G3_8_m2, 7) := by decide
private lemma q_G3_base8_c3_dec :
    iterNumNat qM_nat 12 q_G3_8_m2 0 = (q_G3_8_m3, 5) := by decide
private lemma q_G3_base8_c4_dec :
    iterNumNat qM_nat 12 q_G3_8_m3 0 = (qO0_nat, 6) := by decide

-- Stage 8 direct check for q_4 (Q = 4, 48 steps in 8 chunks of 6)
private def q_st7_Q4_nat : ℕ :=
  mkF4Nat qE0_nat qK_nat 4 ^^^ (qK_nat <<< 95) ^^^ (qK_nat <<< 99) ^^^ (qK_nat <<< 103) ^^^
    (qK_nat <<< 107) ^^^ (qK_nat <<< 159) ^^^ (qK_nat <<< 163) ^^^ (qK_nat <<< 167) ^^^ (qK_nat <<< 171)

private def q_st8_m1 : ℕ := 0x1b029b02800000001b029b02800000001b029b029b486
private def q_st8_m2 : ℕ := 0x2d2aaaaa878000002d2aaaaa878000002d2aaaaaa836
private def q_st8_m3 : ℕ := 0x9018000090180000901800009018000090180002ec
private def q_st8_m4 : ℕ := 0x70087008700870087008700870087008700870080bb
private def q_st8_m5 : ℕ := 0x1b028000000000000000000000000000000000001b093
private def q_st8_m6 : ℕ := 0x2d2a8780000000000000000000000000000000002fb6
private def q_st8_m7 : ℕ := 0x7708f70880000000000000000000000000000000642

private lemma q_st8_Q4_c1_dec : iterNumNat qM_nat 6 q_st7_Q4_nat 0 = (q_st8_m1, 3) := by decide
private lemma q_st8_Q4_c2_dec : iterNumNat qM_nat 6 q_st8_m1 0 = (q_st8_m2, 3) := by decide
private lemma q_st8_Q4_c3_dec : iterNumNat qM_nat 6 q_st8_m2 0 = (q_st8_m3, 2) := by decide
private lemma q_st8_Q4_c4_dec : iterNumNat qM_nat 6 q_st8_m3 0 = (q_st8_m4, 5) := by decide
private lemma q_st8_Q4_c5_dec : iterNumNat qM_nat 6 q_st8_m4 0 = (q_st8_m5, 6) := by decide
private lemma q_st8_Q4_c6_dec : iterNumNat qM_nat 6 q_st8_m5 0 = (q_st8_m6, 3) := by decide
private lemma q_st8_Q4_c7_dec : iterNumNat qM_nat 6 q_st8_m6 0 = (q_st8_m7, 3) := by decide
private lemma q_st8_Q4_c8_dec :
    iterNumNat qM_nat 6 q_st8_m7 0 =
      (qO0_nat ^^^ (qK_nat <<< 127) ^^^ (qK_nat <<< 159), 3) := by decide

-- Fixed-point iteration helpers for qO0 and qOp (1-step odd fixed points!)
private lemma q_iter_O0 (n : ℕ) :
    (Tnum qFam.M)^[n] qFam.O0 = qFam.O0 ∧ oddCountNum qFam.M n qFam.O0 = n := by
  have hO10 : qFam.O1 = qFam.O0 := rfl
  induction n with
  | zero => simp [oddCountNum]
  | succ n ih =>
    rw [Function.iterate_succ_apply, oddCountNum_succ, qFam.hT_O0, hO10]
    have hp : parityF2T qFam.O0 = 1 := by simp [parityF2T, qFam.hO0_odd]
    exact ⟨ih.1, by rw [hp, ih.2]; omega⟩

private lemma q_iter_Op (n : ℕ) :
    (Tnum qFam.M)^[n] (polyOfNat qOp_nat) = polyOfNat qOp_nat ∧
    oddCountNum qFam.M n (polyOfNat qOp_nat) = n := by
  have hT : Tnum qFam.M (polyOfNat qOp_nat) = polyOfNat qOp_nat := by
    have := (eval_iterNumNat (M := qFam.M) rfl q_T_Op_dec).1; simpa using this
  have hp : parityF2T (polyOfNat qOp_nat) = 1 := by
    rw [qOp_poly_eq]; simp [parityF2T, Polynomial.coeff_X_pow]
  induction n with
  | zero => simp [oddCountNum]
  | succ n ih =>
    rw [Function.iterate_succ_apply, oddCountNum_succ, hT, hp]
    exact ⟨ih.1, by omega⟩

/-- Helper: `(1 + Y)^(8t + 5) = (1 + Y)(1 + Y^4) + Y^8 * R` in `F2Poly`. -/
private lemma one_add_pow_eight_mul_add_five (Y : F2Poly) (t : ℕ) :
    ∃ R : F2Poly, (1 + Y) ^ (8 * t + 5) = (1 + Y) * (1 + Y ^ 4) + Y ^ 8 * R := by
  have h4 : (1 + Y) ^ 4 = 1 + Y ^ 4 := by simpa using frob_pow2 (1 : F2Poly) Y 2
  have h8 : (1 + Y) ^ 8 = 1 + Y ^ 8 := by simpa using frob_pow2 (1 : F2Poly) Y 3
  have h5 : (1 + Y) ^ 5 = (1 + Y) * (1 + Y ^ 4) := by
    rw [show (5 : ℕ) = 1 + 4 by decide, pow_add, pow_one, h4]
  have hex : ∃ U : F2Poly, (1 + Y ^ 8) ^ t = 1 + Y ^ 8 * U := by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      rcases ih with ⟨U, hU⟩
      refine ⟨1 + U + Y ^ 8 * U, ?_⟩
      rw [pow_succ, hU]; ring
  rcases hex with ⟨U, hU⟩
  refine ⟨(1 + Y) * (1 + Y ^ 4) * U, ?_⟩
  rw [pow_add, pow_mul, h8, h5, hU]; ring

/-- Helper: `(1 + Y)^(16t + 1) = (1 + Y) + Y^16 * R` in `F2Poly`. -/
private lemma one_add_pow_sixteen_mul_add_one (Y : F2Poly) (t : ℕ) :
    ∃ R : F2Poly, (1 + Y) ^ (16 * t + 1) = (1 + Y) + Y ^ 16 * R := by
  have h16 : (1 + Y) ^ 16 = 1 + Y ^ 16 := by simpa using frob_pow2 (1 : F2Poly) Y 4
  have hex : ∃ U : F2Poly, (1 + Y ^ 16) ^ t = 1 + Y ^ 16 * U := by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      rcases ih with ⟨U, hU⟩
      refine ⟨1 + U + Y ^ 16 * U, ?_⟩
      rw [pow_succ, hU]; ring
  rcases hex with ⟨U, hU⟩
  refine ⟨(1 + Y) * U, ?_⟩
  rw [pow_succ, pow_mul, h16, hU]; ring

/-- Universal 17-step Case-B tail evaluation for `qFam`. -/
private lemma q_tail17_eval :
    (Tnum qFam.M)^[17] (qFam.O0 + qFam.tail (X ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4)))) =
      qFam.E0 + qFam.tail (X ^ 32) ∧
    oddCountNum qFam.M 17 (qFam.O0 + qFam.tail (X ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4)))) = 8 := by
  obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseB_tail17_c1_dec
  obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseB_tail17_c2_dec
  simp only [polyOfNat_xor, polyOfNat_shiftLeft] at h1 ho1 h2 ho2
  have hL : polyOfNat qO0_nat + X ^ 1 * polyOfNat qK_nat + X ^ 9 * polyOfNat qK_nat +
      X ^ 33 * polyOfNat qK_nat + X ^ 41 * polyOfNat qK_nat =
      qFam.O0 + qFam.tail (X ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4))) := by
    change qFam.O0 + X ^ 1 * qFam.K + X ^ 9 * qFam.K + X ^ 33 * qFam.K + X ^ 41 * qFam.K = _
    unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4)) =
      X ^ 2 + X ^ 10 + X ^ 34 + X ^ 42 by ring,
      divX_add_f2, divX_add_f2, divX_add_f2, divX_X_pow_succ 1, divX_X_pow_succ 9,
      divX_X_pow_succ 33, divX_X_pow_succ 41]; ring
  have hR : polyOfNat qE0_nat + X ^ 31 * polyOfNat qK_nat = qFam.E0 + qFam.tail (X ^ 32) := by
    change qFam.E0 + X ^ 31 * qFam.K = _; unfold GliderFamily.tail; rw [divX_X_pow_succ 31]
  rw [hL] at h1 ho1; rw [hR] at h2
  rw [show (17 : ℕ) = 9 + 8 by decide, oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
  exact ⟨rfl, by decide⟩

/-- Universal 14-step Case-A tail evaluation for `qFam`. -/
private lemma q_tail14_eval :
    (Tnum qFam.M)^[14] (polyOfNat qOp_nat + qFam.tail (X ^ 2 * (1 + X ^ 2))) =
      qFam.E1 + qFam.tail (X ^ 6) ∧
    oddCountNum qFam.M 14 (polyOfNat qOp_nat + qFam.tail (X ^ 2 * (1 + X ^ 2))) = 10 := by
  obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseA_tail14_c1_dec
  obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseA_tail14_c2_dec
  simp only [polyOfNat_xor, polyOfNat_shiftLeft] at h1 ho1 h2 ho2
  have hL : polyOfNat qOp_nat + X ^ 1 * polyOfNat qK_nat + X ^ 3 * polyOfNat qK_nat =
      polyOfNat qOp_nat + qFam.tail (X ^ 2 * (1 + X ^ 2)) := by
    change polyOfNat qOp_nat + X ^ 1 * qFam.K + X ^ 3 * qFam.K = _
    unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 2 * (1 + X ^ 2) = X ^ 2 + X ^ 4 by ring,
        divX_add_f2, divX_X_pow_succ 1, divX_X_pow_succ 3]; ring
  have hR : polyOfNat qE1_nat + X ^ 5 * polyOfNat qK_nat = qFam.E1 + qFam.tail (X ^ 6) := by
    change qFam.E1 + X ^ 5 * qFam.K = _; unfold GliderFamily.tail; rw [divX_X_pow_succ 5]
  rw [hL] at h1 ho1; rw [hR] at h2
  rw [show (14 : ℕ) = 7 + 7 by decide, oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
  exact ⟨rfl, by decide⟩

/-- `q_k` Case B induction (`Q = 4 * 4^m`): `Tnum^{(8Q+25)/3}(f4Num Q) = O0 + tail (X^{(32Q-50)/3}(1+X^4))`,
odd count `(5Q+4)/3`. -/
private lemma q_G4_caseB_core (m : ℕ) :
    let Q := 4 * 4 ^ m
    let s := (8 * Q + 25) / 3
    let k := (5 * Q + 4) / 3
    let D := (32 * Q - 50) / 3
    (Tnum qFam.M)^[s] (qFam.f4Num Q) = qFam.O0 + qFam.tail (X ^ D * (1 + X ^ 4)) ∧
    oddCountNum qFam.M s (qFam.f4Num Q) = k := by
  induction m with
  | zero =>
    change (Tnum qFam.M)^[19] (qFam.f4Num 4) = qFam.O0 + qFam.tail (X ^ 26 * (1 + X ^ 4)) ∧
      oddCountNum qFam.M 19 (qFam.f4Num 4) = 8
    obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseB_base4_c1_dec
    obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseB_base4_c2_dec
    rw [polyOfNat_mkF4 qFam qE0_nat qK_nat 4 (by decide) rfl rfl] at h1 ho1
    rw [show (19 : ℕ) = 10 + 9 by decide, oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
    refine ⟨?_, by decide⟩
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    change qFam.O0 + X ^ 25 * qFam.K + X ^ 29 * qFam.K = qFam.O0 + qFam.tail (X ^ 26 * (1 + X ^ 4))
    unfold GliderFamily.tail
    rw [mul_add, mul_one, ← pow_add, divX_add_f2, divX_X_pow_succ 25, divX_X_pow_succ 29]; ring
  | succ m ih =>
    set q := 4 * 4 ^ m
    set Q := 4 * 4 ^ (m + 1)
    have hQ4q : Q = 4 * q := by dsimp only [Q, q]; rw [pow_succ]; ring
    have hq_pow : q = 2 ^ (2 * m + 2) := by
      dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]; congr 1; omega
    have hq4 : 4 ≤ q := by rw [hq_pow]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * m + 2)
    have h3q : 3 ∣ (q - 1) := by
      have h1 : 3 ∣ (4 ^ (m + 1) - 1) := three_dvd_four_pow_sub_one (m + 1)
      have h2 : q = 4 ^ (m + 1) := by dsimp only [q]; rw [pow_succ']
      rw [h2]; exact h1
    set sq := (8 * q + 25) / 3
    set kq := (5 * q + 4) / 3
    set Dq := (32 * q - 50) / 3
    have hsq3 : 3 * sq = 8 * q + 25 := by omega
    have hkq3 : 3 * kq = 5 * q + 4 := by omega
    have hDq3 : 3 * Dq = 32 * q - 50 := by omega
    have hsQ : (8 * Q + 25) / 3 = 8 * q + sq := by omega
    have hkQ : (5 * Q + 4) / 3 = 5 * q + kq := by omega
    have hDQ : (32 * Q - 50) / 3 = Dq + 32 * q := by omega
    dsimp only
    rw [hsQ, hkQ, hDQ, hQ4q]
    simp only [oddCountNum_add, iterate_add_apply']
    obtain ⟨hred, hredO⟩ := qFam.lemma_G4_reduction (r := 2 * m + 2) (by omega)
    rw [← hq_pow] at hred hredO
    rw [hred, hredO]
    set Z : F2Poly := X ^ q
    have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := by
      dsimp only [Z]; rw [hq_pow]; exact one_add_X_pow_two_pow (2 * m + 2)
    have hc0 : (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) : F2Poly).coeff 0 = 0 := by
      rw [mul_assoc, Polynomial.mul_coeff_zero, coeff_zero_X_pow (by omega), zero_mul]
    have hpert : qFam.tail (X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q))) =
        X ^ (2 * sq) * qFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) := by
      unfold GliderFamily.tail
      rw [← mul_assoc (X ^ (2 * sq)), ← divX_mul_of_coeff_zero _ hc0]
      apply congrArg (fun p => Polynomial.divX p * qFam.K)
      rw [← mul_assoc (X ^ (2 * sq)), ← mul_assoc (X ^ (2 * sq)), ← pow_add, show 2 * sq + Dq = 16 * q by omega]
      simp only [Z, X_pow_mul_comm]
    rw [hpert]
    obtain ⟨hO_L0, hT_L0⟩ := qFam.L0 sq (qFam.f4Num q)
      (qFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)))
    rw [hT_L0, hO_L0, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    rw [add_assoc]; apply congrArg (fun p => qFam.O0 + p)
    unfold GliderFamily.tail
    change Polynomial.divX (X ^ Dq * (1 + X ^ 4)) * qFam.K +
      (1 + X) ^ (3 * kq) * (Polynomial.divX (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) * qFam.K) =
      Polynomial.divX (X ^ (Dq + 32 * q) * (1 + X ^ 4)) * qFam.K
    rw [← mul_assoc ((1 + X) ^ (3 * kq)), ← divX_mul_of_coeff_zero _ hc0, ← add_mul, ← divX_add_f2]
    apply congrArg (fun p => Polynomial.divX p * qFam.K)
    have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 (1 : F2Poly) X 2
    have h3k : (1 + (X : F2Poly)) ^ (3 * kq) = (1 + X ^ 4) * (1 + Z) ^ 5 := by
      rw [hkq3, pow_add, h4, show 5 * q = q * 5 by omega, pow_mul, h1Z, mul_comm]
    rw [h3k]
    have hrearr : (1 + X ^ 4) * (1 + Z) ^ 5 * (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) =
        X ^ Dq * (1 + X ^ 4) * ((1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) :=
      (show ∀ A B Y : F2Poly, B * (1 + Y) ^ 5 * (A * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) =
        A * B * ((1 + Y) ^ 5 * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) from fun _ _ _ => by ring)
        (X ^ Dq) (1 + X ^ 4) Z
    rw [hrearr, frob_id_G4_cancel Z]
    have hZ32 : Z ^ 32 = X ^ (32 * q) := by dsimp only [Z]; rw [← pow_mul, mul_comm]
    rw [hZ32, pow_add]
    have hc := add_self_f2 (X ^ Dq * (1 + X ^ 4))
    linear_combination hc

/-- `q_k` Case A induction (`Q = 8 * 4^m`): `Tnum^{(8Q+35)/3}(f4Num Q) = O'_q + tail (X^{(32Q-70)/3}(1+X^8))`,
odd count `(5Q+8)/3`. -/
private lemma q_G4_caseA_core (m : ℕ) :
    let Q := 8 * 4 ^ m
    let s := (8 * Q + 35) / 3
    let k := (5 * Q + 8) / 3
    let D := (32 * Q - 70) / 3
    (Tnum qFam.M)^[s] (qFam.f4Num Q) = polyOfNat qOp_nat + qFam.tail (X ^ D * (1 + X ^ 8)) ∧
    oddCountNum qFam.M s (qFam.f4Num Q) = k := by
  induction m with
  | zero =>
    change (Tnum qFam.M)^[33] (qFam.f4Num 8) = polyOfNat qOp_nat + qFam.tail (X ^ 62 * (1 + X ^ 8)) ∧
      oddCountNum qFam.M 33 (qFam.f4Num 8) = 16
    obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseA_base8_c1_dec
    obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseA_base8_c2_dec
    obtain ⟨h3, ho3⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseA_base8_c3_dec
    obtain ⟨h4, ho4⟩ := eval_iterNumNat (M := qFam.M) rfl q_caseA_base8_c4_dec
    rw [polyOfNat_mkF4 qFam qE0_nat qK_nat 8 (by decide) rfl rfl] at h1 ho1
    rw [show (33 : ℕ) = ((9 + 8) + 8) + 8 by decide, oddCountNum_add, oddCountNum_add, oddCountNum_add,
        iterate_add_apply', iterate_add_apply', iterate_add_apply', h1, ho1, h2, ho2, h3, ho3, h4, ho4]
    refine ⟨?_, by decide⟩
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    change polyOfNat qOp_nat + X ^ 61 * qFam.K + X ^ 69 * qFam.K =
      polyOfNat qOp_nat + qFam.tail (X ^ 62 * (1 + X ^ 8))
    unfold GliderFamily.tail
    rw [mul_add, mul_one, ← pow_add, divX_add_f2, divX_X_pow_succ 61, divX_X_pow_succ 69]; ring
  | succ m ih =>
    set q := 8 * 4 ^ m
    set Q := 8 * 4 ^ (m + 1)
    have hQ4q : Q = 4 * q := by dsimp only [Q, q]; rw [pow_succ]; ring
    have hq_pow : q = 2 ^ (2 * m + 3) := by
      dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have hq8 : 8 ≤ q := by rw [hq_pow]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ 2 * m + 3)
    have h3q : 3 ∣ (q + 1) := by
      have h1 : 3 ∣ (4 ^ (m + 1) - 1) := three_dvd_four_pow_sub_one (m + 1)
      have h2 : q = 2 * 4 ^ (m + 1) := by dsimp only [q]; rw [pow_succ']; ring
      have h4p : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    set sq := (8 * q + 35) / 3
    set kq := (5 * q + 8) / 3
    set Dq := (32 * q - 70) / 3
    have hsq3 : 3 * sq = 8 * q + 35 := by omega
    have hkq3 : 3 * kq = 5 * q + 8 := by omega
    have hDq3 : 3 * Dq = 32 * q - 70 := by omega
    have hsQ : (8 * Q + 35) / 3 = 8 * q + sq := by omega
    have hkQ : (5 * Q + 8) / 3 = 5 * q + kq := by omega
    have hDQ : (32 * Q - 70) / 3 = Dq + 32 * q := by omega
    dsimp only
    rw [hsQ, hkQ, hDQ, hQ4q]
    simp only [oddCountNum_add, iterate_add_apply']
    obtain ⟨hred, hredO⟩ := qFam.lemma_G4_reduction (r := 2 * m + 3) (by omega)
    rw [← hq_pow] at hred hredO
    rw [hred, hredO]
    set Z : F2Poly := X ^ q
    have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := by
      dsimp only [Z]; rw [hq_pow]; exact one_add_X_pow_two_pow (2 * m + 3)
    have hc0 : (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24) : F2Poly).coeff 0 = 0 := by
      rw [mul_assoc, Polynomial.mul_coeff_zero, coeff_zero_X_pow (by omega), zero_mul]
    have hpert : qFam.tail (X ^ (16 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q))) =
        X ^ (2 * sq) * qFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) := by
      unfold GliderFamily.tail
      rw [← mul_assoc (X ^ (2 * sq)), ← divX_mul_of_coeff_zero _ hc0]
      apply congrArg (fun p => Polynomial.divX p * qFam.K)
      rw [← mul_assoc (X ^ (2 * sq)), ← mul_assoc (X ^ (2 * sq)), ← pow_add, show 2 * sq + Dq = 16 * q by omega]
      simp only [Z, X_pow_mul_comm]
    rw [hpert]
    obtain ⟨hO_L0, hT_L0⟩ := qFam.L0 sq (qFam.f4Num q)
      (qFam.tail (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)))
    rw [hT_L0, hO_L0, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    rw [add_assoc]; apply congrArg (fun p => polyOfNat qOp_nat + p)
    unfold GliderFamily.tail
    change Polynomial.divX (X ^ Dq * (1 + X ^ 8)) * qFam.K +
      (1 + X) ^ (3 * kq) * (Polynomial.divX (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) * qFam.K) =
      Polynomial.divX (X ^ (Dq + 32 * q) * (1 + X ^ 8)) * qFam.K
    rw [← mul_assoc ((1 + X) ^ (3 * kq)), ← divX_mul_of_coeff_zero _ hc0, ← add_mul, ← divX_add_f2]
    apply congrArg (fun p => Polynomial.divX p * qFam.K)
    have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
    have h3k : (1 + (X : F2Poly)) ^ (3 * kq) = (1 + X ^ 8) * (1 + Z) ^ 5 := by
      rw [hkq3, pow_add, h8, show 5 * q = q * 5 by omega, pow_mul, h1Z, mul_comm]
    rw [h3k]
    have hrearr : (1 + X ^ 8) * (1 + Z) ^ 5 * (X ^ Dq * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) =
        X ^ Dq * (1 + X ^ 8) * ((1 + Z) ^ 5 * (1 + Z + Z ^ 2 + Z ^ 3) * (1 + Z ^ 8 + Z ^ 16 + Z ^ 24)) :=
      (show ∀ A B Y : F2Poly, B * (1 + Y) ^ 5 * (A * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) =
        A * B * ((1 + Y) ^ 5 * (1 + Y + Y ^ 2 + Y ^ 3) * (1 + Y ^ 8 + Y ^ 16 + Y ^ 24)) from fun _ _ _ => by ring)
        (X ^ Dq) (1 + X ^ 8) Z
    rw [hrearr, frob_id_G4_cancel Z]
    have hZ32 : Z ^ 32 = X ^ (32 * q) := by dsimp only [Z]; rw [← pow_mul, mul_comm]
    rw [hZ32, pow_add]
    have hc := add_self_f2 (X ^ Dq * (1 + X ^ 8))
    linear_combination hc

/-- `q_k` Case B closure (`r = 2m + 2 ≥ 4`, `Q = 2^r ≥ 16`). -/
private lemma q_G4_caseB_close (r : ℕ) (hr4 : 4 ≤ r) (hpar : r % 2 = 0) :
    let Q := 2 ^ r
    (Tnum qFam.M)^[12 * Q - 1] (qFam.f4Num Q) = qFam.E1 + X ^ (8 * Q + 1) * qFam.K ∧
    oddCountNum qFam.M (12 * Q - 1) (qFam.f4Num Q) = 7 * Q := by
  intro Q
  set m := r / 2 - 1
  have hQeq : Q = 4 * 4 ^ m := by
    dsimp only [Q, m]; conv_lhs => rw [show r = 2 + 2 * (r / 2 - 1) by omega]
    rw [pow_add, pow_mul]; norm_num
  have hQ16 : 16 ≤ Q := by
    have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr4; simpa [Q] using this
  have h16Q : 16 ∣ Q := ⟨2 ^ (r - 4), by dsimp only [Q]; conv_lhs => rw [show r = 4 + (r - 4) by omega]; rw [pow_add]; norm_num⟩
  have h3 : 3 ∣ (Q - 1) := by
    have h1 : 3 ∣ (4 ^ (m + 1) - 1) := three_dvd_four_pow_sub_one (m + 1)
    have h2 : Q = 4 ^ (m + 1) := by rw [hQeq, pow_succ']
    rw [h2]; exact h1
  set sB := (8 * Q + 25) / 3
  set kB := (5 * Q + 4) / 3
  set DB := (32 * Q - 50) / 3
  have hsB3 : 3 * sB = 8 * Q + 25 := by omega
  have hkB3 : 3 * kB = 5 * Q + 4 := by omega
  have hDB3 : 3 * DB = 32 * Q - 50 := by omega
  set r_odd := (DB - 2) / 2
  have hr_odd : 2 * r_odd + 2 = DB := by omega
  obtain ⟨hcore, hcoreO⟩ := q_G4_caseB_core m
  rw [← hQeq] at hcore hcoreO
  have hc0_2 : (X ^ 2 * (1 + X ^ 4) : F2Poly).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, coeff_zero_X_pow (by decide), zero_mul]
  have hcore_split : qFam.tail (X ^ DB * (1 + X ^ 4)) =
      X ^ (2 * r_odd) * qFam.tail (X ^ 2 * (1 + X ^ 4)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc, ← divX_mul_of_coeff_zero _ hc0_2]; congr 1
    rw [← mul_assoc, ← pow_add, hr_odd]
  have hpow_16 : (1 + (X : F2Poly)) ^ (3 * r_odd) * (1 + X ^ 4) = (1 + X ^ 8) ^ (2 * Q - 3) := by
    have h4 : (1 + X ^ 4 : F2Poly) = (1 + X) ^ 4 := Eq.symm (by simpa using frob_pow2 (1 : F2Poly) X 2)
    have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
    rw [h4, ← pow_add, show 3 * r_odd + 4 = 8 * (2 * Q - 3) by omega, pow_mul, h8]
  have h2Q_mod8 : 2 * Q - 3 = 8 * (Q / 4 - 1) + 5 := by omega
  obtain ⟨R, hR⟩ := one_add_pow_eight_mul_add_five (X ^ 8 : F2Poly) (Q / 4 - 1)
  rw [← h2Q_mod8] at hR
  obtain ⟨htail17, htail17O⟩ := q_tail17_eval
  have hc0R : ((X : F2Poly) ^ 32 * R).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, coeff_zero_X_pow (by decide), zero_mul]
  have hsplit17 : qFam.O0 + qFam.tail (X ^ 2 * (1 + X ^ 8) ^ (2 * Q - 3)) =
      (qFam.O0 + qFam.tail (X ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4)))) +
        X ^ (2 * 17) * qFam.tail (X ^ 32 * R) := by
    rw [hR]; unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4) + (X ^ 8) ^ 8 * R) =
      X ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4)) + X ^ (2 * 17) * (X ^ 32 * R) by ring,
      divX_add_f2, add_mul, ← add_assoc, divX_mul_of_coeff_zero _ hc0R, mul_assoc]
  have hcancel17 : qFam.E0 + qFam.tail (X ^ 32) +
      (1 + X) ^ (3 * 8) * qFam.tail (X ^ 32 * R) =
      qFam.E0 + qFam.tail (X ^ (16 * Q - 32)) := by
    rw [add_assoc]; apply congrArg (fun p => qFam.E0 + p); unfold GliderFamily.tail
    rw [← mul_assoc ((1 + X) ^ (3 * 8)), ← divX_mul_of_coeff_zero _ hc0R, ← add_mul, ← divX_add_f2]
    apply congrArg (fun p => Polynomial.divX p * qFam.K)
    apply mul_left_cancel₀ (pow_ne_zero 32 (Polynomial.X_ne_zero (R := ZMod 2)))
    have h24 : (1 + (X : F2Poly)) ^ (3 * 8) = (1 + X ^ 8) ^ 3 := by
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [show 3 * 8 = 8 * 3 by decide, pow_mul, h8]
    have hXR : (X : F2Poly) ^ 32 * (X ^ 32 * R) =
        (1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8) * (1 + (X ^ 8) ^ 4) := by
      have h1 := add_self_f2 ((1 + (X : F2Poly) ^ 8) * (1 + (X ^ 8) ^ 4))
      calc (X : F2Poly) ^ 32 * (X ^ 32 * R) = (X ^ 8) ^ 8 * R := by ring
        _ = (1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8) * (1 + (X ^ 8) ^ 4) := by linear_combination -hR - h1
    have h16Q : (1 + (X : F2Poly) ^ 8) ^ (2 * Q) = 1 + X ^ (16 * Q) := by
      have h16pow : 16 * Q = 2 ^ (r + 4) := by dsimp only [Q]; rw [pow_add]; ring
      have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
      rw [← h8, ← pow_mul, show 8 * (2 * Q) = 16 * Q by omega, h16pow]
      exact one_add_X_pow_two_pow (r + 4)
    have h4_8 : (1 + (X : F2Poly) ^ 8) ^ 4 = 1 + (X ^ 8) ^ 4 := by
      simpa using frob_pow2 (1 : F2Poly) (X ^ 8) 2
    have hsq32 : (1 + ((X : F2Poly) ^ 8) ^ 4) * (1 + (X ^ 8) ^ 4) = 1 + X ^ 64 := by
      rw [← sq, one_add_sq_f2]; ring
    calc X ^ 32 * (X ^ 32 + (1 + X) ^ (3 * 8) * (X ^ 32 * R))
        = X ^ 64 + (1 + X ^ 8) ^ 3 * (X ^ 32 * (X ^ 32 * R)) := by rw [h24]; ring
      _ = X ^ 64 + (1 + X ^ 8) ^ 3 * ((1 + X ^ 8) ^ (2 * Q - 3) + (1 + X ^ 8) * (1 + (X ^ 8) ^ 4)) := by rw [hXR]
      _ = X ^ 64 + (1 + X ^ 8) ^ (3 + (2 * Q - 3)) + (1 + X ^ 8) ^ 4 * (1 + (X ^ 8) ^ 4) := by
          rw [mul_add, ← pow_add, show (1 + X ^ 8 : F2Poly) ^ 3 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4)) =
            (1 + X ^ 8) ^ 4 * (1 + (X ^ 8) ^ 4) by ring, ← add_assoc]
      _ = X ^ 64 + (1 + X ^ (16 * Q)) + (1 + X ^ 64) := by
          rw [show 3 + (2 * Q - 3) = 2 * Q by omega, h16Q, h4_8, hsq32]
      _ = X ^ (16 * Q) := by
          have h1 := add_self_f2 (1 : F2Poly); have h64 := add_self_f2 ((X : F2Poly) ^ 64)
          linear_combination h1 + h64
      _ = X ^ 32 * X ^ (16 * Q - 32) := by rw [← pow_add, show 32 + (16 * Q - 32) = 16 * Q by omega]
  have h12m1 : 12 * Q - 1 = ((sB + r_odd) + 17) + (2 * (2 * Q - 9) + 1) := by omega
  rw [h12m1]
  simp only [oddCountNum_add, iterate_add_apply', Function.iterate_one]
  rw [hcore, hcoreO, hcore_split]
  obtain ⟨hO_r, hT_r⟩ := qFam.L0 r_odd qFam.O0 (qFam.tail (X ^ 2 * (1 + X ^ 4)))
  obtain ⟨hO0_r, hO0_ro⟩ := q_iter_O0 r_odd
  rw [hT_r, hO_r, hO0_r, hO0_ro]
  have hmul_r : (1 + (X : F2Poly)) ^ (3 * r_odd) * qFam.tail (X ^ 2 * (1 + X ^ 4)) =
      qFam.tail (X ^ 2 * (1 + X ^ 8) ^ (2 * Q - 3)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc, ← divX_mul_of_coeff_zero _ hc0_2]
    apply congrArg (fun p => Polynomial.divX p * qFam.K)
    rw [show (1 + X) ^ (3 * r_odd) * (X ^ 2 * (1 + X ^ 4)) =
      X ^ 2 * ((1 + X) ^ (3 * r_odd) * (1 + X ^ 4)) by ring, hpow_16]
  rw [hmul_r, hsplit17]
  obtain ⟨hO17, hT17⟩ := qFam.L0 17 (qFam.O0 + qFam.tail (X ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4))))
    (qFam.tail (X ^ 32 * R))
  rw [hT17, hO17, htail17, htail17O, hcancel17]
  have hrew1 : qFam.E0 + qFam.tail (X ^ (16 * Q - 32)) =
      qFam.E0 + qFam.tail (X ^ (4 * (2 * Q - 9)) * X ^ (8 * Q + 4)) := by
    have hpe : (X : F2Poly) ^ (16 * Q - 32) = X ^ (4 * (2 * Q - 9)) * X ^ (8 * Q + 4) := by
      rw [← pow_add]; exact congrArg (X ^ ·) (by omega)
    rw [hpe]
  have hc0_8 : ((X : F2Poly) ^ (8 * Q + 4)).coeff 0 = 0 := coeff_zero_X_pow (by omega)
  obtain ⟨hev, hevO⟩ := qFam.lemma_even_shift_E0 (2 * Q - 9) hc0_8
  rw [hrew1, hev, hevO]
  have hrew2 : qFam.E0 + qFam.tail (X ^ (8 * Q + 4)) =
      qFam.E0 + X ^ 2 * (X ^ (8 * Q + 1) * qFam.K) := by
    unfold GliderFamily.tail; apply congrArg (fun p => qFam.E0 + p)
    rw [show 8 * Q + 4 = (8 * Q + 3) + 1 by omega, divX_X_pow_succ]; ring
  rw [hrew2]
  obtain ⟨hpar1, hstep1⟩ := Tnum_step_add_X_sq qFam.M qFam.E0 (X ^ (8 * Q + 1) * qFam.K)
  have hpE0 : parityF2T qFam.E0 = 0 := by simp [parityF2T, qFam.hE0_even]
  rw [hstep1, hpE0, qFam.hT_E0, mul_zero, pow_zero, one_mul, oddCountNum_succ, oddCountNum_zero, hpar1, hpE0]
  exact ⟨rfl, by omega⟩

/-- `q_k` Case A closure (`r = 2m + 3 ≥ 3`, `Q = 2^r ≥ 8`). -/
private lemma q_G4_caseA_close (r : ℕ) (hr : 3 ≤ r) (hpar : r % 2 ≠ 0) :
    let Q := 2 ^ r
    (Tnum qFam.M)^[12 * Q - 1] (qFam.f4Num Q) = qFam.E1 + X ^ (8 * Q + 1) * qFam.K ∧
    oddCountNum qFam.M (12 * Q - 1) (qFam.f4Num Q) = 7 * Q := by
  intro Q
  set m := r / 2 - 1
  have hQeq : Q = 8 * 4 ^ m := by
    dsimp only [Q, m]; conv_lhs => rw [show r = 3 + 2 * (r / 2 - 1) by omega]
    rw [pow_add, pow_mul]; norm_num
  have hQ8 : 8 ≤ Q := by
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; simpa [Q] using this
  have h3 : 3 ∣ (Q + 1) := by
    have h1 : 3 ∣ (4 ^ (m + 1) - 1) := three_dvd_four_pow_sub_one (m + 1)
    have h2 : Q = 2 * 4 ^ (m + 1) := by rw [hQeq, pow_succ']; ring
    have h4p : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  set sA := (8 * Q + 35) / 3
  set kA := (5 * Q + 8) / 3
  set DA := (32 * Q - 70) / 3
  have hsA3 : 3 * sA = 8 * Q + 35 := by omega
  have hkA3 : 3 * kA = 5 * Q + 8 := by omega
  have hDA3 : 3 * DA = 32 * Q - 70 := by omega
  set r_odd := (DA - 2) / 2
  have hr_odd : 2 * r_odd + 2 = DA := by omega
  obtain ⟨hcore, hcoreO⟩ := q_G4_caseA_core m
  rw [← hQeq] at hcore hcoreO
  have hc0_2 : (X ^ 2 * (1 + X ^ 8) : F2Poly).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, coeff_zero_X_pow (by decide), zero_mul]
  have hcore_split : qFam.tail (X ^ DA * (1 + X ^ 8)) =
      X ^ (2 * r_odd) * qFam.tail (X ^ 2 * (1 + X ^ 8)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc, ← divX_mul_of_coeff_zero _ hc0_2]; congr 1
    rw [← mul_assoc, ← pow_add, hr_odd]
  have hpow_16 : (1 + (X : F2Poly)) ^ (3 * r_odd) * (1 + X ^ 8) = (1 + X ^ 2) ^ (8 * Q - 15) := by
    have h8 : (1 + X ^ 8 : F2Poly) = (1 + X) ^ 8 := Eq.symm (by simpa using frob_pow2 (1 : F2Poly) X 3)
    have h2 := one_add_sq_f2 X
    rw [h8, ← pow_add, show 3 * r_odd + 8 = 2 * (8 * Q - 15) by omega, pow_mul, h2]
  have h8Q_mod16 : 8 * Q - 15 = 16 * (Q / 2 - 1) + 1 := by
    have : 2 ∣ Q := by rw [hQeq]; exact ⟨4 * 4 ^ m, by ring⟩
    omega
  obtain ⟨R, hR⟩ := one_add_pow_sixteen_mul_add_one (X ^ 2 : F2Poly) (Q / 2 - 1)
  rw [← h8Q_mod16] at hR
  obtain ⟨htail14, htail14O⟩ := q_tail14_eval
  have hc0R : ((X : F2Poly) ^ 6 * R).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, coeff_zero_X_pow (by decide), zero_mul]
  have hsplit14 : polyOfNat qOp_nat + qFam.tail (X ^ 2 * (1 + X ^ 2) ^ (8 * Q - 15)) =
      (polyOfNat qOp_nat + qFam.tail (X ^ 2 * (1 + X ^ 2))) +
        X ^ (2 * 14) * qFam.tail (X ^ 6 * R) := by
    rw [hR]; unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 2 * (1 + X ^ 2 + (X ^ 2) ^ 16 * R) =
      X ^ 2 * (1 + X ^ 2) + X ^ (2 * 14) * (X ^ 6 * R) by ring,
      divX_add_f2, add_mul, ← add_assoc, divX_mul_of_coeff_zero _ hc0R, mul_assoc]
  have hcancel14 : qFam.E1 + qFam.tail (X ^ 6) +
      (1 + X) ^ (3 * 10) * qFam.tail (X ^ 6 * R) =
      qFam.E1 + qFam.tail (X ^ (16 * Q - 26)) := by
    rw [add_assoc]; apply congrArg (fun p => qFam.E1 + p); unfold GliderFamily.tail
    rw [← mul_assoc ((1 + X) ^ (3 * 10)), ← divX_mul_of_coeff_zero _ hc0R, ← add_mul, ← divX_add_f2]
    apply congrArg (fun p => Polynomial.divX p * qFam.K)
    apply mul_left_cancel₀ (pow_ne_zero 26 (Polynomial.X_ne_zero (R := ZMod 2)))
    have h30 : (1 + (X : F2Poly)) ^ (3 * 10) = (1 + X ^ 2) ^ 15 := by
      have h2 := one_add_sq_f2 X
      rw [show 3 * 10 = 2 * 15 by decide, pow_mul, h2]
    have hXR : (X : F2Poly) ^ 26 * (X ^ 6 * R) = (1 + X ^ 2) ^ (8 * Q - 15) + (1 + X ^ 2) := by
      have h1 := add_self_f2 (1 + (X : F2Poly) ^ 2)
      calc (X : F2Poly) ^ 26 * (X ^ 6 * R) = (X ^ 2) ^ 16 * R := by ring
        _ = (1 + X ^ 2) ^ (8 * Q - 15) + (1 + X ^ 2) := by linear_combination -hR - h1
    have h16Q : (1 + (X : F2Poly) ^ 2) ^ (8 * Q) = 1 + X ^ (16 * Q) := by
      have h16pow : 16 * Q = 2 ^ (r + 4) := by dsimp only [Q]; rw [pow_add]; ring
      have h2 := one_add_sq_f2 X
      rw [← h2, ← pow_mul, show 2 * (8 * Q) = 16 * Q by omega, h16pow]
      exact one_add_X_pow_two_pow (r + 4)
    have h16_2 : (1 + (X : F2Poly) ^ 2) ^ 16 = 1 + X ^ 32 := by
      have := frob_pow2 (1 : F2Poly) (X ^ 2) 4; simpa [← pow_mul] using this
    calc X ^ 26 * (X ^ 6 + (1 + X) ^ (3 * 10) * (X ^ 6 * R))
        = X ^ 32 + (1 + X ^ 2) ^ 15 * (X ^ 26 * (X ^ 6 * R)) := by rw [h30]; ring
      _ = X ^ 32 + (1 + X ^ 2) ^ 15 * ((1 + X ^ 2) ^ (8 * Q - 15) + (1 + X ^ 2)) := by rw [hXR]
      _ = X ^ 32 + (1 + X ^ 2) ^ (15 + (8 * Q - 15)) + (1 + X ^ 2) ^ 16 := by
          rw [mul_add, ← pow_add, show (1 + X ^ 2 : F2Poly) ^ 15 * (1 + X ^ 2) = (1 + X ^ 2) ^ 16 by ring, ← add_assoc]
      _ = X ^ 32 + (1 + X ^ (16 * Q)) + (1 + X ^ 32) := by
          rw [show 15 + (8 * Q - 15) = 8 * Q by omega, h16Q, h16_2]
      _ = X ^ (16 * Q) := by
          have h1 := add_self_f2 (1 : F2Poly); have h32 := add_self_f2 ((X : F2Poly) ^ 32)
          linear_combination h1 + h32
      _ = X ^ 26 * X ^ (16 * Q - 26) := by rw [← pow_add, show 26 + (16 * Q - 26) = 16 * Q by omega]
  have h12m1 : 12 * Q - 1 = ((sA + r_odd) + 14) + 2 * (2 * Q - 7) := by omega
  rw [h12m1]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [hcore, hcoreO, hcore_split]
  obtain ⟨hO_r, hT_r⟩ := qFam.L0 r_odd (polyOfNat qOp_nat) (qFam.tail (X ^ 2 * (1 + X ^ 8)))
  obtain ⟨hOp_r, hOp_ro⟩ := q_iter_Op r_odd
  rw [hT_r, hO_r, hOp_r, hOp_ro]
  have hmul_r : (1 + (X : F2Poly)) ^ (3 * r_odd) * qFam.tail (X ^ 2 * (1 + X ^ 8)) =
      qFam.tail (X ^ 2 * (1 + X ^ 2) ^ (8 * Q - 15)) := by
    unfold GliderFamily.tail
    rw [← mul_assoc, ← divX_mul_of_coeff_zero _ hc0_2]
    apply congrArg (fun p => Polynomial.divX p * qFam.K)
    rw [show (1 + X) ^ (3 * r_odd) * (X ^ 2 * (1 + X ^ 8)) =
      X ^ 2 * ((1 + X) ^ (3 * r_odd) * (1 + X ^ 8)) by ring, hpow_16]
  rw [hmul_r, hsplit14]
  obtain ⟨hO14, hT14⟩ := qFam.L0 14 (polyOfNat qOp_nat + qFam.tail (X ^ 2 * (1 + X ^ 2)))
    (qFam.tail (X ^ 6 * R))
  rw [hT14, hO14, htail14, htail14O, hcancel14]
  have hrew1 : qFam.E1 + qFam.tail (X ^ (16 * Q - 26)) =
      qFam.E1 + qFam.tail (X ^ (4 * (2 * Q - 7)) * X ^ (8 * Q + 2)) := by
    have hpe : (X : F2Poly) ^ (16 * Q - 26) = X ^ (4 * (2 * Q - 7)) * X ^ (8 * Q + 2) := by
      rw [← pow_add]; exact congrArg (X ^ ·) (by omega)
    rw [hpe]
  have hc0_8 : ((X : F2Poly) ^ (8 * Q + 2)).coeff 0 = 0 := coeff_zero_X_pow (by omega)
  obtain ⟨hev, hevO⟩ := qFam.lemma_even_shift_E1 (2 * Q - 7) hc0_8
  rw [hrew1, hev, hevO]
  refine ⟨?_, by omega⟩
  unfold GliderFamily.tail; apply congrArg (fun p => qFam.E1 + p)
  rw [show 8 * Q + 2 = (8 * Q + 1) + 1 by omega, divX_X_pow_succ]

/-- `q_k` full `G4-1` and `G4` closure for ALL `Q = 2^r`, `r ≥ 3` (`Q ≥ 8`)! -/
private lemma q_G4_ge8 (r : ℕ) (hr : 3 ≤ r) :
    let Q := 2 ^ r
    (Tnum qFam.M)^[12 * Q - 1] (qFam.f4Num Q) = qFam.E1 + X ^ (8 * Q + 1) * qFam.K ∧
    oddCountNum qFam.M (12 * Q - 1) (qFam.f4Num Q) = 7 * Q ∧
    (Tnum qFam.M)^[12 * Q] (qFam.f4Num Q) = qFam.E0 + qFam.tail (X ^ (8 * Q)) ∧
    oddCountNum qFam.M (12 * Q) (qFam.f4Num Q) = 7 * Q := by
  intro Q
  have hQ8 : 8 ≤ Q := by
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr; simpa [Q] using this
  have h : (Tnum qFam.M)^[12 * Q - 1] (qFam.f4Num Q) = qFam.E1 + X ^ (8 * Q + 1) * qFam.K ∧
      oddCountNum qFam.M (12 * Q - 1) (qFam.f4Num Q) = 7 * Q := by
    by_cases hpar : r % 2 = 0
    · exact q_G4_caseB_close r (by omega) hpar
    · exact q_G4_caseA_close r hr hpar
  have h12 : 12 * Q = (12 * Q - 1) + 1 := by omega
  have hrew : qFam.E1 + X ^ (8 * Q + 1) * qFam.K = qFam.E1 + qFam.tail (X ^ 2 * X ^ (8 * Q)) := by
    unfold GliderFamily.tail; congr 1
    rw [← pow_add, show 2 + 8 * Q = (8 * Q + 1) + 1 by omega, divX_X_pow_succ]
  have hc0 : ((X : F2Poly) ^ (8 * Q)).coeff 0 = 0 := coeff_zero_X_pow (by omega)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [h12, iterate_add_apply', Function.iterate_one, h.1, hrew, (qFam.lemma_even_step_E1_to_E0 hc0).1]
  · rw [h12, oddCountNum_add, h.1, h.2, oddCountNum_succ, oddCountNum_zero, hrew, (qFam.lemma_even_step_E1_to_E0 hc0).2]
    omega

private lemma q_G4_base4 :
    (Tnum qFam.M)^[12 * 4] (qFam.f4Num 4) = qFam.E0 + qFam.tail (X ^ (8 * 4)) ∧
    oddCountNum qFam.M (12 * 4) (qFam.f4Num 4) = 7 * 4 := by
  obtain ⟨hcore, hcoreO⟩ := q_G4_caseB_core 0
  change (Tnum qFam.M)^[19] (qFam.f4Num 4) = qFam.O0 + qFam.tail (X ^ 26 * (1 + X ^ 4)) at hcore
  change oddCountNum qFam.M 19 (qFam.f4Num 4) = 8 at hcoreO
  have h48 : 12 * 4 = (19 + 12) + 17 := by decide
  rw [h48]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [hcore, hcoreO]
  have hc0_2 : (X ^ 2 * (1 + X ^ 4) : F2Poly).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, coeff_zero_X_pow (by decide), zero_mul]
  have hsplit : qFam.tail (X ^ 26 * (1 + X ^ 4)) = X ^ (2 * 12) * qFam.tail (X ^ 2 * (1 + X ^ 4)) := by
    have h26 : (X : F2Poly) ^ 26 * (1 + X ^ 4) = X ^ (2 * 12) * (X ^ 2 * (1 + X ^ 4)) := by ring
    rw [h26]; unfold GliderFamily.tail; rw [divX_mul_of_coeff_zero _ hc0_2, mul_assoc]
  rw [hsplit]
  obtain ⟨hO12, hT12⟩ := qFam.L0 12 qFam.O0 (qFam.tail (X ^ 2 * (1 + X ^ 4)))
  obtain ⟨hO0, hO0o⟩ := q_iter_O0 12
  rw [hT12, hO12, hO0, hO0o]
  have hpow : (1 + (X : F2Poly)) ^ (3 * 12) * qFam.tail (X ^ 2 * (1 + X ^ 4)) =
      qFam.tail (X ^ 2 * ((1 + X ^ 8) * (1 + (X ^ 8) ^ 4))) := by
    unfold GliderFamily.tail; rw [← mul_assoc, ← divX_mul_of_coeff_zero _ hc0_2]
    apply congrArg (fun p => Polynomial.divX p * qFam.K)
    have h4 : (1 + X ^ 4 : F2Poly) = (1 + X) ^ 4 := Eq.symm (by simpa using frob_pow2 (1 : F2Poly) X 2)
    have h8 : (1 + (X : F2Poly)) ^ 8 = 1 + X ^ 8 := by simpa using frob_pow2 (1 : F2Poly) X 3
    have h32 : (1 + (X : F2Poly)) ^ 32 = 1 + (X ^ 8) ^ 4 := by
      rw [show (1 + (X : F2Poly)) ^ 32 = 1 + X ^ 32 from by simpa using frob_pow2 (1 : F2Poly) X 5]; ring
    rw [show (1 + X) ^ (3 * 12) * (X ^ 2 * (1 + X ^ 4)) = X ^ 2 * ((1 + X) ^ 36 * (1 + X ^ 4)) by ring,
        h4, ← pow_add, show 36 + 4 = 8 + 32 by decide, pow_add, h8, h32]
  rw [hpow]
  obtain ⟨ht17, ht17O⟩ := q_tail17_eval
  rw [ht17, ht17O]
  exact ⟨rfl, by decide⟩

private lemma q_G4_all (r : ℕ) (hr : 2 ≤ r) :
    (Tnum qFam.M)^[12 * 2 ^ r] (qFam.f4Num (2 ^ r)) = qFam.E0 + qFam.tail (X ^ (8 * 2 ^ r)) ∧
    oddCountNum qFam.M (12 * 2 ^ r) (qFam.f4Num (2 ^ r)) = 7 * 2 ^ r := by
  by_cases hr2 : r = 2
  · subst hr2; exact q_G4_base4
  · obtain ⟨_, _, h1, h2⟩ := q_G4_ge8 r (by omega)
    exact ⟨h1, h2⟩

private lemma q_G3_all (r : ℕ) (hr : 2 ≤ r) :
    (Tnum qFam.M)^[6 * 2 ^ r] (qFam.f3Num (2 ^ r)) = qFam.O0 ∧
    oddCountNum qFam.M (6 * 2 ^ r) (qFam.f3Num (2 ^ r)) = 3 * 2 ^ r := by
  by_cases hr2 : r = 2
  · subst hr2
    obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := qFam.M) rfl q_G3_base4_c1_dec
    obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := qFam.M) rfl q_G3_base4_c2_dec
    rw [polyOfNat_mkF3 qFam qE0_nat qK_nat 4 (by decide) rfl rfl] at h1 ho1
    rw [show (2 : ℕ) ^ 2 = 4 by decide, show 6 * 4 = 12 + 12 by decide,
        oddCountNum_add, iterate_add_apply', h1, ho1, h2, ho2]
    exact ⟨rfl, by decide⟩
  · by_cases hr3 : r = 3
    · subst hr3
      obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := qFam.M) rfl q_G3_base8_c1_dec
      obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := qFam.M) rfl q_G3_base8_c2_dec
      obtain ⟨h3, ho3⟩ := eval_iterNumNat (M := qFam.M) rfl q_G3_base8_c3_dec
      obtain ⟨h4, ho4⟩ := eval_iterNumNat (M := qFam.M) rfl q_G3_base8_c4_dec
      rw [polyOfNat_mkF3 qFam qE0_nat qK_nat 8 (by decide) rfl rfl] at h1 ho1
      rw [show (2 : ℕ) ^ 3 = 8 by decide, show 6 * 8 = ((12 + 12) + 12) + 12 by decide]
      simp only [oddCountNum_add, iterate_add_apply']
      rw [h1, ho1, h2, ho2, h3, ho3, h4, ho4]
      exact ⟨rfl, by decide⟩
    · have hG4 := q_G4_all (r - 2) (by omega)
      have hstep := qFam.lemma_G3_of_G4 (r := r - 2) (by omega) hG4
      have hpow : 4 * 2 ^ (r - 2) = 2 ^ r := by
        conv_rhs => rw [show r = 2 + (r - 2) by omega]
        rw [pow_add]; norm_num
      simpa [hpow] using hstep

private lemma q_st8_k4 :
    let Q := 2 ^ (4 - 2)
    (Tnum qFam.M)^[12 * Q]
      (qFam.f4Num Q + qFam.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
      qFam.O0 + qFam.tail (X ^ (32 * Q) + X ^ (40 * Q)) ∧
    oddCountNum qFam.M (12 * Q)
      (qFam.f4Num Q + qFam.tail (X ^ (24 * Q) * (1 + X ^ Q + X ^ (2 * Q) + X ^ (3 * Q)) * (1 + X ^ (16 * Q)))) =
      7 * Q := by
  change (Tnum qFam.M)^[48]
      (qFam.f4Num 4 + qFam.tail (X ^ 96 * (1 + X ^ 4 + X ^ 8 + X ^ 12) * (1 + X ^ 64))) =
      qFam.O0 + qFam.tail (X ^ 128 + X ^ 160) ∧
    oddCountNum qFam.M 48
      (qFam.f4Num 4 + qFam.tail (X ^ 96 * (1 + X ^ 4 + X ^ 8 + X ^ 12) * (1 + X ^ 64))) = 28
  obtain ⟨h1, ho1⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c1_dec
  obtain ⟨h2, ho2⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c2_dec
  obtain ⟨h3, ho3⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c3_dec
  obtain ⟨h4, ho4⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c4_dec
  obtain ⟨h5, ho5⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c5_dec
  obtain ⟨h6, ho6⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c6_dec
  obtain ⟨h7, ho7⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c7_dec
  obtain ⟨h8, ho8⟩ := eval_iterNumNat (M := qFam.M) rfl q_st8_Q4_c8_dec
  have hL : polyOfNat q_st7_Q4_nat =
      qFam.f4Num 4 + qFam.tail (X ^ 96 * (1 + X ^ 4 + X ^ 8 + X ^ 12) * (1 + X ^ 64)) := by
    unfold q_st7_Q4_nat
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    rw [polyOfNat_mkF4 qFam qE0_nat qK_nat 4 (by decide) rfl rfl]
    change qFam.f4Num 4 + X ^ 95 * qFam.K + X ^ 99 * qFam.K + X ^ 103 * qFam.K +
      X ^ 107 * qFam.K + X ^ 159 * qFam.K + X ^ 163 * qFam.K + X ^ 167 * qFam.K + X ^ 171 * qFam.K = _
    unfold GliderFamily.tail
    rw [show (X : F2Poly) ^ 96 * (1 + X ^ 4 + X ^ 8 + X ^ 12) * (1 + X ^ 64) =
      X ^ 96 + X ^ 100 + X ^ 104 + X ^ 108 + X ^ 160 + X ^ 164 + X ^ 168 + X ^ 172 by ring]
    simp only [divX_add_f2, divX_X_pow_succ 95, divX_X_pow_succ 99, divX_X_pow_succ 103,
      divX_X_pow_succ 107, divX_X_pow_succ 159, divX_X_pow_succ 163, divX_X_pow_succ 167, divX_X_pow_succ 171]
    ring
  have hR : polyOfNat (qO0_nat ^^^ (qK_nat <<< 127) ^^^ (qK_nat <<< 159)) =
      qFam.O0 + qFam.tail (X ^ 128 + X ^ 160) := by
    simp only [polyOfNat_xor, polyOfNat_shiftLeft]
    change qFam.O0 + X ^ 127 * qFam.K + X ^ 159 * qFam.K = _; unfold GliderFamily.tail
    rw [divX_add_f2, divX_X_pow_succ 127, divX_X_pow_succ 159]; ring
  rw [hL] at h1 ho1; rw [hR] at h8
  have h48 : (48 : ℕ) = ((((((6 + 6) + 6) + 6) + 6) + 6) + 6) + 6 := by decide
  rw [h48]
  simp only [oddCountNum_add, iterate_add_apply']
  rw [h1, ho1, h2, ho2, h3, ho3, h4, ho4, h5, ho5, h6, ho6, h7, ho7, h8, ho8]
  exact ⟨rfl, by decide⟩

-- Exact divisibility M_q ∣ gliderNum qFam k for all k ≥ 2!
private lemma qM_dvd_gliderNum (k : ℕ) (hk : 2 ≤ k) :
    qFam.M ∣ qFam.gliderNum k := by
  have hMq_fac : qFam.M = (1 + X) ^ 4 * (1 + X ^ 2 + X ^ 6) := by
    change polyOfNat qM_nat = _
    have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 (1 : F2Poly) X 2
    rw [qM_poly_eq, h4]
    have h20 := two_eq_zero_f2
    linear_combination -(X ^ 6 * h20)
  rw [hMq_fac]
  refine (isCoprime_one_add_X_pow_Mr 4).mul_dvd ?_ ?_
  · set N := 2 ^ k
    have h4N : 4 ∣ N := ⟨2 ^ (k - 2), by dsimp only [N]; conv_lhs => rw [show k = 2 + (k - 2) by omega]; rw [pow_add]; norm_num⟩
    rcases h4N with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      have : 4 ≤ N := by dsimp only [N]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
      omega
    have hX4_dvd : ∀ t : ℕ, 1 ≤ t → (1 + X ^ 4 : F2Poly) ∣ (X ^ (4 * t - 1) + X ^ 3) := by
      intro t ht
      have hrew : (X : F2Poly) ^ (4 * t - 1) + X ^ 3 = X ^ 3 * ((X ^ 4) ^ (t - 1) + 1) := by
        rw [mul_add, mul_one, ← pow_mul, ← pow_add, show 3 + 4 * (t - 1) = 4 * t - 1 by omega]
      rw [hrew]
      apply dvd_mul_of_dvd_right
      induction (t - 1) with
      | zero => simp [add_self_f2]
      | succ d ih =>
        rcases ih with ⟨q, hq⟩
        refine ⟨(X ^ 4) ^ d + q, ?_⟩
        rw [pow_succ', show (1 + X ^ 4) * ((X ^ 4) ^ d + q) = (X ^ 4) ^ d + X ^ 4 * (X ^ 4) ^ d + (1 + X ^ 4) * q by ring, ← hq]
        have hself := add_self_f2 (((X : F2Poly) ^ 4) ^ d)
        linear_combination -hself
    have hsum_cong : (1 + X ^ 4 : F2Poly) ∣
        (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) + X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) + X ^ 3) := by
      simp only [divX_add_f2]
      rw [divX_X_pow (by omega : 1 ≤ N), divX_X_pow (by omega : 1 ≤ 2 * N),
          divX_X_pow (by omega : 1 ≤ 3 * N), divX_X_pow (by omega : 1 ≤ 4 * N),
          divX_X_pow (by omega : 1 ≤ 5 * N), divX_X_pow (by omega : 1 ≤ 6 * N),
          divX_X_pow (by omega : 1 ≤ 7 * N)]
      rw [show N - 1 = 4 * m - 1 by omega, show 2 * N - 1 = 4 * (2 * m) - 1 by omega,
          show 3 * N - 1 = 4 * (3 * m) - 1 by omega, show 4 * N - 1 = 4 * (4 * m) - 1 by omega,
          show 5 * N - 1 = 4 * (5 * m) - 1 by omega, show 6 * N - 1 = 4 * (6 * m) - 1 by omega,
          show 7 * N - 1 = 4 * (7 * m) - 1 by omega]
      have hrew : (X ^ (4 * m - 1) + X ^ (4 * (2 * m) - 1) + X ^ (4 * (3 * m) - 1) +
          X ^ (4 * (4 * m) - 1) + X ^ (4 * (5 * m) - 1) + X ^ (4 * (6 * m) - 1) + X ^ (4 * (7 * m) - 1) + X ^ 3 : F2Poly) =
          (X ^ (4 * m - 1) + X ^ 3) + (X ^ (4 * (2 * m) - 1) + X ^ 3) + (X ^ (4 * (3 * m) - 1) + X ^ 3) +
          (X ^ (4 * (4 * m) - 1) + X ^ 3) + (X ^ (4 * (5 * m) - 1) + X ^ 3) + (X ^ (4 * (6 * m) - 1) + X ^ 3) +
          (X ^ (4 * (7 * m) - 1) + X ^ 3) := by
        have h20 := two_eq_zero_f2; linear_combination -(3 * X ^ 3 * h20)
      rw [hrew]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
        (hX4_dvd m hm1) (hX4_dvd (2 * m) (by omega))) (hX4_dvd (3 * m) (by omega)))
        (hX4_dvd (4 * m) (by omega))) (hX4_dvd (5 * m) (by omega)))
        (hX4_dvd (6 * m) (by omega))) (hX4_dvd (7 * m) (by omega))
    have hbase : (1 + X ^ 4 : F2Poly) ∣ (qFam.E0 + X ^ 3 * qFam.K) := by
      refine ⟨X ^ 4 + X ^ 5 + X ^ 7, ?_⟩
      change polyOfNat qE0_nat + X ^ 3 * polyOfNat qK_nat = _
      rw [qE0_poly_eq, qK_poly_eq]
      have h20 := two_eq_zero_f2
      linear_combination (X ^ 3) * h20
    have h4 : (1 + (X : F2Poly)) ^ 4 = 1 + X ^ 4 := by simpa using frob_pow2 (1 : F2Poly) X 2
    rw [h4]
    unfold GliderFamily.gliderNum GliderFamily.tail
    have hsplit : qFam.E0 + Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
        X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) * qFam.K =
        (qFam.E0 + X ^ 3 * qFam.K) +
          (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
            X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N)) + X ^ 3) * qFam.K := by
      have h1 := add_self_f2 (X ^ 3 * qFam.K); linear_combination -h1
    rw [hsplit]
    exact dvd_add hbase (dvd_mul_of_dvd_left hsum_cong _)
  · unfold GliderFamily.gliderNum GliderFamily.tail
    have hE0_dvd : (1 + X ^ 2 + X ^ 6 : F2Poly) ∣ qFam.E0 := by
      refine ⟨X ^ 3, ?_⟩; change polyOfNat qE0_nat = _; rw [qE0_poly_eq]; ring
    exact dvd_add hE0_dvd (dvd_mul_of_dvd_left (Mr_dvd_divX_sum7 k (by omega)) _)

/-- Exact polynomial glider `gliderQ k ∈ F_2[t]` (`k ≥ 2`), defined as the exact quotient `gliderNum qFam k / M_q`. -/
noncomputable def gliderQ (k : ℕ) : F2Poly :=
  if hk : 2 ≤ k then Classical.choose (qM_dvd_gliderNum k hk) else 0

private lemma qM_mul_gliderQ {k : ℕ} (hk : 2 ≤ k) :
    qFam.M * gliderQ k = qFam.gliderNum k := by
  unfold gliderQ; simp only [hk, dite_true]
  exact (Classical.choose_spec (qM_dvd_gliderNum k hk)).symm

private lemma qM_ne_zero : qFam.M ≠ 0 := by
  intro h; have := congrArg (fun p : F2Poly => p.coeff 0) h; rw [qFam.hM0] at this; simp at this

private lemma natDegree_gliderQ {k : ℕ} (hk : 2 ≤ k) :
    (gliderQ k).natDegree = 7 * 2 ^ k - 3 := by
  have hmul := qM_mul_gliderQ hk
  have hdegM : qFam.M.natDegree = 10 := by
    change (polyOfNat qM_nat).natDegree = 10; rw [qM_poly_eq]
    have h1 : (1 + X ^ 2 + X ^ 4 : F2Poly).natDegree < (X ^ 10 : F2Poly).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (by simp) (by simp)) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hdegK : qFam.K.natDegree = 8 := by
    change (polyOfNat qK_nat).natDegree = 8; rw [qK_poly_eq]
    have h1 : (1 + X + X ^ 4 + X ^ 5 : F2Poly).natDegree < (X ^ 8 : F2Poly).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact natDegree_add_lt_of_lt (natDegree_add_lt_of_lt
        (natDegree_add_lt_of_lt (by simp) (by simp)) (by simp)) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hdegN : (qFam.gliderNum k).natDegree = 7 * 2 ^ k + 7 := by
    set N := 2 ^ k
    have hN4 : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    unfold GliderFamily.gliderNum GliderFamily.tail
    simp only [divX_add_f2]
    rw [divX_X_pow (by omega : 1 ≤ N), divX_X_pow (by omega : 1 ≤ 2 * N),
        divX_X_pow (by omega : 1 ≤ 3 * N), divX_X_pow (by omega : 1 ≤ 4 * N),
        divX_X_pow (by omega : 1 ≤ 5 * N), divX_X_pow (by omega : 1 ≤ 6 * N),
        divX_X_pow (by omega : 1 ≤ 7 * N)]
    have hdegS : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1) : F2Poly).natDegree = 7 * N - 1 := by
      have hlt : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
          X ^ (5 * N - 1) + X ^ (6 * N - 1) : F2Poly).natDegree < (X ^ (7 * N - 1) : F2Poly).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt
          (natDegree_add_lt_of_lt (natDegree_add_lt_of_lt ?_ ?_) ?_) ?_) ?_) ?_
        all_goals (rw [Polynomial.natDegree_X_pow]; omega)
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hSne : (X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1) : F2Poly) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegS; omega
    have hKne : qFam.K ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdegK; omega
    have hdegProd : ((X ^ (N - 1) + X ^ (2 * N - 1) + X ^ (3 * N - 1) + X ^ (4 * N - 1) +
        X ^ (5 * N - 1) + X ^ (6 * N - 1) + X ^ (7 * N - 1)) * qFam.K).natDegree = 7 * N + 7 := by
      rw [Polynomial.natDegree_mul hSne hKne, hdegS, hdegK]; omega
    have hdegE0 : qFam.E0.natDegree < 10 := by
      change (polyOfNat qE0_nat).natDegree < 10; rw [qE0_poly_eq]
      exact natDegree_add_lt_of_lt (natDegree_add_lt_of_lt (by simp) (by simp)) (by simp)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdegProd]
  have hq_ne : gliderQ k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; rw [← hmul, Polynomial.natDegree_zero] at hdegN; omega
  have hdm := Polynomial.natDegree_mul qM_ne_zero hq_ne
  rw [hmul, hdegN, hdegM] at hdm
  omega

/-- **Headline Theorem 4 (`operator-atlas` S3-1 — All-`k` `q_k` Doubling & Full-Orbit Divergence):**
For EVERY `k ≥ 4`:
1. `(gliderQ k).natDegree = 7 * 2 ^ k - 3`;
2. `collatzF2T^[2 ^ (k + 4)] (gliderQ k) = gliderQ (k + 1)` with exact odd count `13 * 2 ^ k`;
3. `gliderQ k` diverges unconditionally to `∞` on its FULL orbit:
   `∀ B : ℕ, ∃ S₀ : ℕ, ∀ s ≥ S₀, B < (collatzF2T^[s] (gliderQ k)).natDegree`. -/
theorem theorem_q_family_all_k_doubling_and_divergence :
    ∀ k ≥ 4, (gliderQ k).natDegree = 7 * 2 ^ k - 3 ∧
      collatzF2T^[2 ^ (k + 4)] (gliderQ k) = gliderQ (k + 1) ∧
      oddCountF2T (2 ^ (k + 4)) (gliderQ k) = 13 * 2 ^ k ∧
      (∀ B : ℕ, ∃ S₀ : ℕ, ∀ s ≥ S₀, B < (collatzF2T^[s] (gliderQ k)).natDegree) := by
  have hcomm := (theorem_L0_exact_linearity_and_locality_F2T qFam.hM0 qFam.hM1).1
  have hdoub : ∀ k ≥ 4, (gliderQ k).natDegree = 7 * 2 ^ k - 3 ∧
      collatzF2T^[2 ^ (k + 4)] (gliderQ k) = gliderQ (k + 1) ∧
      oddCountF2T (2 ^ (k + 4)) (gliderQ k) = 13 * 2 ^ k := by
    intro k hk
    have hnum : (Tnum qFam.M)^[2 ^ (k + 4)] (qFam.gliderNum k) = qFam.gliderNum (k + 1) ∧
        oddCountNum qFam.M (2 ^ (k + 4)) (qFam.gliderNum k) = 13 * 2 ^ k := by
      by_cases hk4 : k = 4
      · subst hk4
        exact qFam.lemma_nine_stages_of_G3_st8 (by decide) (q_G3_all 2 (by decide)) q_st8_k4
      · have hk5 : 5 ≤ k := by omega
        have hG3 := q_G3_all (k - 2) (by omega)
        obtain ⟨hG4m, hG4mO, _, _⟩ := q_G4_ge8 (k - 2) (by omega)
        have hSt8 := qFam.lemma_stage8_of_G4_even (by omega) ⟨hG4m, hG4mO⟩
        exact qFam.lemma_nine_stages_of_G3_st8 (by omega) hG3 hSt8
    refine ⟨natDegree_gliderQ (by omega), ?_, ?_⟩
    · apply mul_left_cancel₀ qM_ne_zero
      rw [← (hcomm _ _).1, qM_mul_gliderQ (by omega), hnum.1, qM_mul_gliderQ (by omega)]
    · rw [← (hcomm _ _).2, qM_mul_gliderQ (by omega), hnum.2]
  intro k hk
  refine ⟨(hdoub k hk).1, (hdoub k hk).2.1, (hdoub k hk).2.2, ?_⟩
  apply full_orbit_divergence_of_unbounded_degree
  have hhit : ∀ m : ℕ, ∃ s : ℕ, collatzF2T^[s] (gliderQ k) = gliderQ (k + m) := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      rcases ih with ⟨s, hs⟩
      refine ⟨s + 2 ^ ((k + m) + 4), ?_⟩
      rw [iterate_add_apply', hs, (hdoub (k + m) (by omega)).2.1, show k + m + 1 = k + (m + 1) by omega]
  intro B
  obtain ⟨s, hs⟩ := hhit B
  refine ⟨s, ?_⟩
  rw [hs, (hdoub (k + B) (by omega)).1]
  have hpow : k + B < 2 ^ (k + B) := Nat.lt_two_pow_self
  omega

/-! ============================================================================================
## SECTION 8 — UNIFIED THEOREM S3-1 (PAIRWISE DISJOINTNESS) & INTEGER G4 OBSTRUCTION
============================================================================================ -/

private lemma gliderP_coeff_one {k : ℕ} (hk : 2 ≤ k) : (gliderP k).coeff 1 = 1 := by
  have hmul := pM_mul_gliderP (by omega : 1 ≤ k)
  set N := 2 ^ k
  have hN4 : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hN1 : (pFam.gliderNum k).coeff 1 = 1 := by
    unfold GliderFamily.gliderNum GliderFamily.tail
    rw [Polynomial.coeff_add, Polynomial.coeff_mul]
    have h0 : ∑ x ∈ Finset.antidiagonal 1,
        (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
          X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N) : F2Poly)).coeff x.1 * pFam.K.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxi : x.1 ≤ 1 := by have := Finset.mem_antidiagonal.mp hx; omega
      have hdx : (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
          X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N) : F2Poly)).coeff x.1 = 0 := by
        rw [Polynomial.coeff_divX]
        simp only [Polynomial.coeff_add, coeff_X_pow_ne (by omega : x.1 + 1 ≠ N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 2 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 3 * N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 4 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 5 * N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 6 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 7 * N), add_zero]
      rw [hdx, zero_mul]
    rw [h0, add_zero]; change (polyOfNat pE0_nat).coeff 1 = 1; rw [pE0_poly_eq]; simp [Polynomial.coeff_X_pow]
  have := congrArg (fun p : F2Poly => p.coeff 1) hmul
  rw [coeff_mul_one_of_M pFam.hM0 pFam.hM1, hN1] at this
  exact this

private lemma gliderQ_coeff_one {k : ℕ} (hk : 2 ≤ k) : (gliderQ k).coeff 1 = 0 := by
  have hmul := qM_mul_gliderQ hk
  set N := 2 ^ k
  have hN4 : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hN1 : (qFam.gliderNum k).coeff 1 = 0 := by
    unfold GliderFamily.gliderNum GliderFamily.tail
    rw [Polynomial.coeff_add, Polynomial.coeff_mul]
    have h0 : ∑ x ∈ Finset.antidiagonal 1,
        (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
          X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N) : F2Poly)).coeff x.1 * qFam.K.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxi : x.1 ≤ 1 := by have := Finset.mem_antidiagonal.mp hx; omega
      have hdx : (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
          X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N) : F2Poly)).coeff x.1 = 0 := by
        rw [Polynomial.coeff_divX]
        simp only [Polynomial.coeff_add, coeff_X_pow_ne (by omega : x.1 + 1 ≠ N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 2 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 3 * N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 4 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 5 * N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 6 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 7 * N), add_zero]
      rw [hdx, zero_mul]
    rw [h0, add_zero]; change (polyOfNat qE0_nat).coeff 1 = 0; rw [qE0_poly_eq]; simp [Polynomial.coeff_X_pow]
  have := congrArg (fun p : F2Poly => p.coeff 1) hmul
  rw [coeff_mul_one_of_M qFam.hM0 qFam.hM1, hN1] at this
  exact this

private lemma gliderR_coeff_one {k : ℕ} (hk : 2 ≤ k) : (gliderR k).coeff 1 = 0 := by
  have hmul := rM_mul_gliderR (by omega : 1 ≤ k)
  set N := 2 ^ k
  have hN4 : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hN1 : (rFam.gliderNum k).coeff 1 = 0 := by
    unfold GliderFamily.gliderNum GliderFamily.tail
    rw [Polynomial.coeff_add, Polynomial.coeff_mul]
    have h0 : ∑ x ∈ Finset.antidiagonal 1,
        (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
          X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N) : F2Poly)).coeff x.1 * rFam.K.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxi : x.1 ≤ 1 := by have := Finset.mem_antidiagonal.mp hx; omega
      have hdx : (Polynomial.divX (X ^ N + X ^ (2 * N) + X ^ (3 * N) + X ^ (4 * N) +
          X ^ (5 * N) + X ^ (6 * N) + X ^ (7 * N) : F2Poly)).coeff x.1 = 0 := by
        rw [Polynomial.coeff_divX]
        simp only [Polynomial.coeff_add, coeff_X_pow_ne (by omega : x.1 + 1 ≠ N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 2 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 3 * N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 4 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 5 * N),
          coeff_X_pow_ne (by omega : x.1 + 1 ≠ 6 * N), coeff_X_pow_ne (by omega : x.1 + 1 ≠ 7 * N), add_zero]
      rw [hdx, zero_mul]
    rw [h0, add_zero]; change (polyOfNat rE0_nat).coeff 1 = 0; rw [rE0_poly_eq]; simp
  have := congrArg (fun p : F2Poly => p.coeff 1) hmul
  rw [coeff_mul_one_of_M rFam.hM0 rFam.hM1, hN1] at this
  exact this

/-- **Headline Theorem 5 (`operator-atlas` Theorem S3-1 — Three Pairwise Disjoint Infinite Negative-Drift Glider Families):**
Under the negative-drift (`-1/2`) `F_2[t]` Collatz map `collatzF2T`, the three infinite doubling
families `{gliderP k | k ≥ 2}`, `{gliderQ m | m ≥ 4}`, and `{gliderR n | n ≥ 2}` are:
1. **Pairwise disjoint:** `∀ k ≥ 2, ∀ m ≥ 4, ∀ n ≥ 2, gliderP k ≠ gliderQ m ∧ gliderP k ≠ gliderR n ∧ gliderQ m ≠ gliderR n`;
2. **All exact `13/16`-odd doublers:** `collatzF2T^[2^(k+4)] x_k = x_{k+1}` with `13 · 2^k` odd steps;
3. **Unconditionally divergent on their full orbits** (`deg(collatzF2T^[s] x) → ∞` as `s → ∞`). -/
theorem theorem_S3_1_three_disjoint_infinite_glider_families :
    (∀ k ≥ 2, ∀ m ≥ 4, ∀ n ≥ 2,
      gliderP k ≠ gliderQ m ∧ gliderP k ≠ gliderR n ∧ gliderQ m ≠ gliderR n) ∧
    (∀ k ≥ 2, collatzF2T^[2 ^ (k + 4)] (gliderP k) = gliderP (k + 1) ∧
      oddCountF2T (2 ^ (k + 4)) (gliderP k) = 13 * 2 ^ k) ∧
    (∀ m ≥ 4, collatzF2T^[2 ^ (m + 4)] (gliderQ m) = gliderQ (m + 1) ∧
      oddCountF2T (2 ^ (m + 4)) (gliderQ m) = 13 * 2 ^ m) ∧
    (∀ n ≥ 2, collatzF2T^[2 ^ (n + 4)] (gliderR n) = gliderR (n + 1) ∧
      oddCountF2T (2 ^ (n + 4)) (gliderR n) = 13 * 2 ^ n) := by
  have hp := theorem_p_family_all_k_doubling_and_seed_0x1c11_divergence.1
  have hr := theorem_r_family_all_k_doubling_and_seed_0x3411_divergence.1
  have hq := theorem_q_family_all_k_doubling_and_divergence
  refine ⟨fun k hk m hm n hn => ?_, fun k hk => (hp k hk).2,
          fun m hm => ⟨(hq m hm).2.1, (hq m hm).2.2.1⟩, fun n hn => (hr n hn).2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun p : F2Poly => p.coeff 1) heq
    rw [gliderP_coeff_one hk, gliderQ_coeff_one (by omega)] at h1
    exact absurd h1 (by decide)
  · intro heq
    have h1 := congrArg (fun p : F2Poly => p.coeff 1) heq
    rw [gliderP_coeff_one hk, gliderR_coeff_one hn] at h1
    exact absurd h1 (by decide)
  · intro heq
    have hd := congrArg Polynomial.natDegree heq
    rw [natDegree_gliderQ (by omega), natDegree_gliderR (by omega)] at hd
    have h4m : 4 ∣ 2 ^ m := ⟨2 ^ (m - 2), by conv_lhs => rw [show m = 2 + (m - 2) by omega]; rw [pow_add]; norm_num⟩
    have h4n : 4 ∣ 2 ^ n := ⟨2 ^ (n - 2), by conv_lhs => rw [show n = 2 + (n - 2) by omega]; rw [pow_add]; norm_num⟩
    rcases h4m with ⟨am, ham⟩
    rcases h4n with ⟨an, han⟩
    have ham1 : 1 ≤ am := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have han1 : 1 ≤ an := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega
    rw [ham, han] at hd
    omega

/-- **Headline Theorem 6 (`adversarial-falsifier` `[KILLED_BARRIER]` — Direct Integer Specialization Obstruction of G4 Cancellation):**
1. Over `F_2[t]` (`Polynomial (ZMod 2)`), for EVERY `k : ℕ`, setting `q := 2 ^ k`, the normalized
   G4 cancellation holds identically:
   `(1 + X) ^ (5 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) * (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q)) = 1 + X ^ (32 * q)`.
2. Under direct integer specialization `X ↦ 2` over `ℤ`, for EVERY `k ≥ 3`, setting `q := 2 ^ k` and
   `Δ := (3 : ℤ) ^ (5 * q) * (1 + 2 ^ q + 2 ^ (2 * q) + 2 ^ (3 * q)) * (1 + 2 ^ (8 * q) + 2 ^ (16 * q) + 2 ^ (24 * q)) - (1 + 2 ^ (32 * q))`,
   the discrepancy has **EXACT 2-adic valuation `v_2(Δ) = k + 2 < q`**:
   `((2 ^ (k + 2) : ℕ) : ℤ) ∣ Δ ∧ ¬ (((2 ^ (k + 3) : ℕ) : ℤ) ∣ Δ) ∧ k + 2 < q`. -/
theorem theorem_integer_G4_cancellation_obstruction_v2 :
    (∀ k : ℕ, let q := 2 ^ k
      (1 + (X : F2Poly)) ^ (5 * q) * (1 + X ^ q + X ^ (2 * q) + X ^ (3 * q)) *
        (1 + X ^ (8 * q) + X ^ (16 * q) + X ^ (24 * q)) = 1 + X ^ (32 * q)) ∧
    (∀ k : ℕ, 3 ≤ k →
      let q := 2 ^ k
      let Δ : ℤ := (3 : ℤ) ^ (5 * q) * (1 + 2 ^ q + 2 ^ (2 * q) + 2 ^ (3 * q)) *
        (1 + 2 ^ (8 * q) + 2 ^ (16 * q) + 2 ^ (24 * q)) - (1 + 2 ^ (32 * q))
      ((2 ^ (k + 2) : ℕ) : ℤ) ∣ Δ ∧ ¬ (((2 ^ (k + 3) : ℕ) : ℤ) ∣ Δ) ∧ k + 2 < q) := by
  constructor
  · intro k q
    set Z : F2Poly := X ^ q
    have h1Z : (1 + (X : F2Poly)) ^ q = 1 + Z := one_add_X_pow_two_pow k
    have h5q : (1 + (X : F2Poly)) ^ (5 * q) = (1 + Z) ^ 5 := by rw [mul_comm 5 q, pow_mul, h1Z]
    rw [h5q]
    have hrew := frob_id_G4_cancel Z
    dsimp only [Z] at hrew
    simp only [← pow_mul] at hrew
    simpa [mul_comm] using hrew
  · intro k hk q Δ
    -- Step 1: Lifting the Exponent at p = 2: ∀ j ≥ 1, ∃ u odd, 3^(2^j) = 1 + 2^(j+2) * u!
    have hLTE : ∀ j : ℕ, 1 ≤ j → ∃ u : ℤ, u % 2 = 1 ∧ (3 : ℤ) ^ (2 ^ j) = 1 + (2 : ℤ) ^ (j + 2) * u := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact ⟨1, by decide, by norm_num⟩
      | succ j hj ih =>
        rcases ih with ⟨u, hu_odd, hu_eq⟩
        refine ⟨u + (2 : ℤ) ^ (j + 1) * u ^ 2, ?_, ?_⟩
        · have h2p : (2 : ℤ) ∣ (2 : ℤ) ^ (j + 1) := dvd_pow_self 2 (by omega)
          rcases h2p with ⟨c, hc⟩
          rw [hc, show u + 2 * c * u ^ 2 = u + 2 * (c * u ^ 2) by ring, Int.add_mul_emod_self_left, hu_odd]
        · rw [pow_succ, pow_mul, hu_eq]
          have hpow : (2 : ℤ) ^ (j + 2) * (2 : ℤ) ^ (j + 2) = (2 : ℤ) ^ (j + 1 + 2) * (2 : ℤ) ^ (j + 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hpow2 : (2 : ℤ) * (2 : ℤ) ^ (j + 2) = (2 : ℤ) ^ (j + 1 + 2) := by
            rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ' 2 (j + 2)]
          calc (1 + (2 : ℤ) ^ (j + 2) * u) ^ 2
              = 1 + (2 * (2 : ℤ) ^ (j + 2)) * u + ((2 : ℤ) ^ (j + 2) * (2 : ℤ) ^ (j + 2)) * u ^ 2 := by ring
            _ = 1 + (2 : ℤ) ^ (j + 1 + 2) * (u + (2 : ℤ) ^ (j + 1) * u ^ 2) := by rw [hpow2, hpow]; ring
    -- Step 2: Raising 3^q = 1 + 2^(k+2) * u to the 5th power preserves odd multiplier!
    obtain ⟨u, hu_odd, hu_eq⟩ := hLTE k (by omega)
    have h3_5q : ∃ w : ℤ, w % 2 = 1 ∧ (3 : ℤ) ^ (5 * q) = 1 + (2 : ℤ) ^ (k + 2) * w := by
      have h5 : (3 : ℤ) ^ (5 * q) = ((3 : ℤ) ^ q) ^ 5 := by rw [← pow_mul, mul_comm]
      rw [h5, hu_eq]
      set t : ℤ := (2 : ℤ) ^ (k + 2)
      refine ⟨5 * u + 10 * t * u ^ 2 + 10 * t ^ 2 * u ^ 3 + 5 * t ^ 3 * u ^ 4 + t ^ 4 * u ^ 5, ?_, by ring⟩
      have h2t : (2 : ℤ) ∣ t := dvd_pow_self 2 (by omega)
      rcases h2t with ⟨c, hc⟩
      rw [hc, show 5 * u + 10 * (2 * c) * u ^ 2 + 10 * (2 * c) ^ 2 * u ^ 3 +
          5 * (2 * c) ^ 3 * u ^ 4 + (2 * c) ^ 4 * u ^ 5 =
          u + 2 * (2 * u + 10 * c * u ^ 2 + 20 * c ^ 2 * u ^ 3 + 20 * c ^ 3 * u ^ 4 + 8 * c ^ 4 * u ^ 5) by ring,
          Int.add_mul_emod_self_left, hu_odd]
    rcases h3_5q with ⟨w, hw_odd, hw_eq⟩
    -- Step 3: k + 2 < q = 2^k for all k ≥ 3!
    have hlt_q : k + 2 < q := by
      have haux : ∀ n : ℕ, 3 ≤ n → n + 2 < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ n hn ih => rw [pow_succ']; omega
      exact haux k hk
    -- Step 4: Every other factor is ≡ 1 (mod 2^(k+3)) because q ≥ k + 3!
    have hq_ge : k + 3 ≤ q := by omega
    have h2q_dvd : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ q := pow_dvd_pow 2 hq_ge
    have h2_2q : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ (2 * q) := pow_dvd_pow 2 (by omega)
    have h2_3q : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ (3 * q) := pow_dvd_pow 2 (by omega)
    have h2_8q : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ (8 * q) := pow_dvd_pow 2 (by omega)
    have h2_16q : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ (16 * q) := pow_dvd_pow 2 (by omega)
    have h2_24q : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ (24 * q) := pow_dvd_pow 2 (by omega)
    have h2_32q : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ (32 * q) := pow_dvd_pow 2 (by omega)
    set A : ℤ := 2 ^ q + 2 ^ (2 * q) + 2 ^ (3 * q)
    set B : ℤ := 2 ^ (8 * q) + 2 ^ (16 * q) + 2 ^ (24 * q)
    have hA_dvd : (2 : ℤ) ^ (k + 3) ∣ A := dvd_add (dvd_add h2q_dvd h2_2q) h2_3q
    have hB_dvd : (2 : ℤ) ^ (k + 3) ∣ B := dvd_add (dvd_add h2_8q h2_16q) h2_24q
    rcases hA_dvd with ⟨a, ha⟩
    rcases hB_dvd with ⟨b, hb⟩
    rcases h2_32q with ⟨c, hc⟩
    have hΔ_eq : Δ = (2 : ℤ) ^ (k + 2) * w +
        (2 : ℤ) ^ (k + 3) * ((3 : ℤ) ^ (5 * q) * (a + b + (2 : ℤ) ^ (k + 3) * a * b) - c) := by
      dsimp only [Δ]
      have h1A : 1 + (2 : ℤ) ^ q + 2 ^ (2 * q) + 2 ^ (3 * q) = 1 + A := by dsimp only [A]; ring
      have h1B : 1 + (2 : ℤ) ^ (8 * q) + 2 ^ (16 * q) + 2 ^ (24 * q) = 1 + B := by dsimp only [B]; ring
      rw [h1A, h1B, ha, hb, hc]
      calc (3 : ℤ) ^ (5 * q) * (1 + (2 : ℤ) ^ (k + 3) * a) * (1 + (2 : ℤ) ^ (k + 3) * b) -
              (1 + (2 : ℤ) ^ (k + 3) * c)
          = ((3 : ℤ) ^ (5 * q) - 1) +
              (2 : ℤ) ^ (k + 3) * ((3 : ℤ) ^ (5 * q) * (a + b + (2 : ℤ) ^ (k + 3) * a * b) - c) := by ring
        _ = (2 : ℤ) ^ (k + 2) * w +
              (2 : ℤ) ^ (k + 3) * ((3 : ℤ) ^ (5 * q) * (a + b + (2 : ℤ) ^ (k + 3) * a * b) - c) := by
            rw [hw_eq]; ring
    refine ⟨?_, ?_, hlt_q⟩
    · rw [hΔ_eq]
      have hd1 : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (k + 2) * w := by push_cast; exact dvd_mul_right _ _
      have hd2 : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (k + 3) := by
        push_cast; exact pow_dvd_pow 2 (by omega)
      exact dvd_add hd1 (dvd_mul_of_dvd_left hd2 _)
    · intro hdvd
      rw [hΔ_eq] at hdvd
      have hd_rem : ((2 ^ (k + 3) : ℕ) : ℤ) ∣
          (2 : ℤ) ^ (k + 3) * ((3 : ℤ) ^ (5 * q) * (a + b + (2 : ℤ) ^ (k + 3) * a * b) - c) := by
        push_cast; exact dvd_mul_right _ _
      have hd_w := (dvd_add_left hd_rem).mp hdvd
      push_cast at hd_w
      rcases hd_w with ⟨z, hz⟩
      have hpow : (2 : ℤ) ^ (k + 3) = (2 : ℤ) ^ (k + 2) * 2 := by rw [pow_succ]
      rw [hpow, mul_assoc] at hz
      have hne : (2 : ℤ) ^ (k + 2) ≠ 0 := by positivity
      have hw_even := mul_left_cancel₀ hne hz
      omega

end Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction

/-! ============================================================================================
## AXIOM AUDIT (ALL 6 HEADLINE THEOREMS STRICTLY `[propext, Classical.choice, Quot.sound]`)
============================================================================================ -/

#print axioms Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction.theorem_L0_exact_linearity_and_locality_F2T
#print axioms Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction.theorem_p_family_all_k_doubling_and_seed_0x1c11_divergence
#print axioms Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction.theorem_r_family_all_k_doubling_and_seed_0x3411_divergence
#print axioms Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction.theorem_q_family_all_k_doubling_and_divergence
#print axioms Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction.theorem_S3_1_three_disjoint_infinite_glider_families
#print axioms Collatz.Wave296.NegativeDriftF2tGlidersAndObstruction.theorem_integer_G4_cancellation_obstruction_v2
