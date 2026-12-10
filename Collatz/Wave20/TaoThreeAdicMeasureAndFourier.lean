import Collatz.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Wave 20A — Tao (2022)'s Projective `3`-Adic Syracuse Measure `μ` on `ℤ₃`: Exact Pullback Law, Exponential `L^∞` / `L^2` Decay, Exact Fourier Recursion (Eq. 6.1), Parseval Spectral Decay & `5n + 1` Parity

This self-contained module formalizes three pillars using zero measure theory, purely finite
sums over exact rationals (`ℚ`) and complex exponentials (`ℂ`), strictly targeted Mathlib
imports, and standard Lean axioms only:

## Pillar 1 — Exact `3`-Adic Syracuse Pullback Law, Projective Consistency on `ℤ₃`, Non-Atomicity (`L^∞ ≤ (2/3)^m`) & Exponential Collision Decay (`L^2 ≤ (5/9)^m`)
- **`two_pow_ord3_modEq`:** Exact period `ord3 m = 2 * 3 ^ (m - 1)` with `2 ^ ord3 m ≡ 1 [MOD 3 ^ m]`.
- **`tao_syracuse_markov_m_step_mixing`:** Exact `m`-step nilpotent mixing to `taoMu m` and
  stationarity under `syrMarkovStep m`.
- **`tao_mu_exact_pullback_identity`:** Exact level-to-level pullback law expressing `taoMu (m + 1)`
  explicitly in terms of `taoMu m` (and vanishing on multiples of `3`).
- **`tao_mu_projective_consistency` & `tao_mu_prob_dist`:** Inverse-limit projective consistency
  on `ℤ₃`, non-negativity, and unit total mass for all `m ≥ 1`.
- **`tao_mu_linf_exp_decay` & `tao_mu_nonatomic`:** Sharp residue-resolved `L^∞` bounds
  (`≤ (1/3) * (2/3)^(m-1)` for `y ≡ 1 mod 3`, `≤ (2/3)^m` for `y ≡ 2 mod 3`), establishing
  non-atomicity of Tao's `3`-adic measure on `ℤ₃`.
- **`tao_mu_l2_step_contraction` & `tao_mu_l2_exp_decay`:** Exact Cauchy-Schwarz contraction
  `‖μ_{m+1}‖₂² ≤ (5/9) ‖μ_m‖₂²` and universal exponential decay `‖μ_m‖₂² ≤ (5/9)^m`.

## Pillar 2 — Exact Fourier Transform `\widehat{μ}_m(ξ)` on `ℤ / 3^m ℤ`, Tao (2022) Eq. (6.1) Recursion, Exact Parseval Identity & Exponential Frequency-Concentration Bound
- **`tao_fourier_projection_compatibility`:** `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ` and
  `fourierMu m 0 = 1`.
- **`tao_fourier_recursion`:** Exact Tao (2022) Equation (6.1) Fourier recursion expressing
  `fourierMu (m + 1) ξ` via `fourierMu m (inv2 (m + 1) a * ξ)`.
- **`tao_fourier_parseval_and_exp_decay` & `tao_fourier_large_set_exp_small`:** Exact finite
  Parseval identity on `ℤ / 3^m ℤ`, exponential spectral-energy bound `≤ (5/3)^m`, and
  Chebyshev exponential frequency-concentration bound `(1 / ε^2) * (5/9)^m`.
- **`tao_fourier_mod_3_exact_and_spectral_gap`:** Exact closed forms `‖fourierMu 1 1‖^2 = 1/3`
  and `‖fourierMu 1 2‖^2 = 1/3`, plus universal strict spectral gap `‖fourierMu m ξ‖ < 1`
  for all `m ≥ 1` and all `ξ` with `¬ (3 ^ m ∣ ξ)`.

## Pillar 3 — Exact `5n + 1` Analogue on `ℤ₅` (Archimedean Drift Calibration)
- **`tao_mu5_projective_and_exp_decay`:** Exact `5`-adic stationary measure `taoMu5 m` on
  `Fin (5 ^ m)` with projective consistency on `ℤ₅`, `L^∞ ≤ (8/15)^m`, and `L^2 ≤ (17/45)^m`.
- **`three_vs_five_adic_fourier_parity`:** Proves that BOTH `3n + 1` on `ℤ₃` and `5n + 1` on `ℤ₅`
  enjoy exponential `p`-adic `L^∞`/`L^2` decay — in fact `5n + 1` decays strictly faster
  (`8/15 < 2/3` and `17/45 < 5/9`) — showing that `p`-adic Fourier decay alone does not
  separate `3n + 1` from `5n + 1` and must be paired with the Archimedean drift sign
  (`3 < 2^2 < 5`).
-/

set_option maxRecDepth 65536

namespace Collatz.Wave20.TaoThreeAdicMeasureAndFourier

/-!
===============================================================================
SHARED ELEMENTARY FINITE-SUM HELPERS
===============================================================================
-/

section SharedHelpers

private theorem sum_fin_pow_succ {R : Type*} [AddCommMonoid R] (p m : ℕ) (hp : 0 < p)
    (f : Fin (p ^ (m + 1)) → R) :
    ∑ y : Fin (p ^ (m + 1)), f y =
      ∑ r : Fin (p ^ m), ∑ q : Fin p,
        f ⟨r.val + q.val * p ^ m, by
            have hr := r.isLt
            have hq := q.isLt
            rw [pow_succ]
            nlinarith⟩ := by
  have hN : 0 < p ^ m := Nat.pow_pos hp
  let e : Fin (p ^ (m + 1)) ≃ Fin (p ^ m) × Fin p :=
    { toFun := fun y =>
        (⟨y.val % p ^ m, Nat.mod_lt _ hN⟩,
         ⟨y.val / p ^ m, Nat.div_lt_of_lt_mul (by
           have hy := y.isLt
           have hcomm : p ^ (m + 1) = p ^ m * p := pow_succ p m
           nlinarith)⟩)
      invFun := fun rq =>
        ⟨rq.1.val + rq.2.val * p ^ m, by
          have hr := rq.1.isLt
          have hq := rq.2.isLt
          rw [pow_succ]
          nlinarith⟩
      left_inv := fun y => by
        apply Fin.ext
        dsimp
        have h := Nat.mod_add_div y.val (p ^ m)
        nlinarith
      right_inv := fun ⟨r, q⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.isLt, zero_add] }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun y => by
    dsimp [e]
    congr 1
    apply Fin.ext
    dsimp
    have h := Nat.mod_add_div y.val (p ^ m)
    nlinarith

private theorem sum_Icc_mul {R : Type*} [AddCommMonoid R] (L p : ℕ) (hL : 0 < L)
    (g : ℕ → R) :
    ∑ a ∈ Finset.Icc 1 (L * p), g a =
      ∑ t : Fin p, ∑ j ∈ Finset.Icc 1 L, g (j + t.val * L) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun a ha => (⟨(a - 1) / L, by
        simp only [Finset.mem_Icc] at ha
        exact Nat.div_lt_of_lt_mul (by omega)⟩,
      (a - 1) % L + 1))
    ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    have hmod : (a - 1) % L < L := Nat.mod_lt _ hL
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_Icc] at ha₁ ha₂
    simp only [Prod.mk.injEq, Fin.ext_iff] at heq
    have hq : (a₁ - 1) / L = (a₂ - 1) / L := heq.1
    have hr : (a₁ - 1) % L = (a₂ - 1) % L := by omega
    have h1 := Nat.div_add_mod (a₁ - 1) L
    have h2 := Nat.div_add_mod (a₂ - 1) L
    rw [hq, hr] at h1
    omega
  · intro ⟨t, j⟩ htj
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at htj
    have ht := t.isLt
    refine ⟨j + t.val * L, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      constructor
      · omega
      · nlinarith
    · apply Prod.ext
      · apply Fin.ext
        dsimp
        have hsub : j + t.val * L - 1 = (j - 1) + t.val * L := by omega
        rw [hsub, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
      · dsimp
        have hsub : j + t.val * L - 1 = (j - 1) + t.val * L := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    dsimp
    have h := Nat.mod_add_div (a - 1) L
    have hmul : (a - 1) / L * L = L * ((a - 1) / L) := Nat.mul_comm _ _
    congr 1
    omega

private theorem sum_pow_two_Icc (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, (2 : ℚ) ^ (L - a) = (2 : ℚ) ^ L - 1 := by
  have hbij :
      ∑ a ∈ Finset.Icc 1 L, (2 : ℚ) ^ (L - a) =
        ∑ j ∈ Finset.range L, (2 : ℚ) ^ j := by
    refine Finset.sum_bij (fun a _ => L - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      simp only [Finset.mem_range]
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨L - j, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro _ _; rfl
  rw [hbij]
  have hg := geom_sum_eq (by norm_num : (2 : ℚ) ≠ 1) L
  linarith

private theorem sum_pow_two_residue_mod (d K r : ℕ) (hd : 0 < d) (hr : r < d) :
    ∑ a ∈ (Finset.Icc 1 (d * K)).filter (fun a => a % d = r), (2 : ℚ) ^ (d * K - a) =
      (if r = 0 then (1 : ℚ) else (2 : ℚ) ^ (d - r)) *
        (((2 : ℚ) ^ (d * K) - 1) / ((2 : ℚ) ^ d - 1)) := by
  have h2d_ne : (2 : ℚ) ^ d ≠ 1 := by
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ d := by
      calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
        _ ≤ (2 : ℚ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by decide) hd
    linarith
  have hgeom :
      ∑ j ∈ Finset.range K, ((2 : ℚ) ^ d) ^ j =
        ((2 : ℚ) ^ (d * K) - 1) / ((2 : ℚ) ^ d - 1) := by
    rw [geom_sum_eq h2d_ne K, ← pow_mul]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, one_mul, ← hgeom]
    refine Finset.sum_bij (fun a _ => K - a / d) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      simp only [Finset.mem_range]
      have hdvd : a = d * (a / d) := by
        have h := Nat.div_add_mod a d
        omega
      have hpos : 1 ≤ a / d := by
        by_contra h0
        have hz : a / d = 0 := by
          rcases Nat.eq_zero_or_pos (a / d) with h' | h'
          · exact h'
          · exact absurd h' h0
        rw [hz, mul_zero] at hdvd
        omega
      have hle : a / d ≤ K := Nat.div_le_of_le_mul ha.1.2
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      have h1 := Nat.div_add_mod a₁ d
      have h2 := Nat.div_add_mod a₂ d
      have hle1 : a₁ / d ≤ K := Nat.div_le_of_le_mul ha₁.1.2
      have hle2 : a₂ / d ≤ K := Nat.div_le_of_le_mul ha₂.1.2
      have hq : a₁ / d = a₂ / d := by omega
      nlinarith
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨d * (K - j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, Nat.mul_mod_right d (K - j)⟩
        · have : 1 ≤ K - j := by omega
          nlinarith
        · exact Nat.mul_le_mul_left d (by omega)
      · rw [Nat.mul_div_cancel_left _ hd]
        omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have h := Nat.div_add_mod a d
      have haeq : a = d * (a / d) := by omega
      have hexp : d * K - a = d * (K - a / d) := by
        conv_lhs => rw [haeq]
        rw [← Nat.mul_sub]
      rw [hexp, pow_mul]
  · simp only [hr0, ↓reduceIte, ← hgeom, Finset.mul_sum]
    have hdiv_lt : ∀ a, a ≤ d * K → a % d = r → a / d < K := by
      intro a hale hmod
      have h := Nat.div_add_mod a d
      have hlt_mul : d * (a / d) < d * K := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
    refine Finset.sum_bij (fun a _ => K - 1 - a / d) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      simp only [Finset.mem_range]
      have hlt := hdiv_lt a ha.1.2 ha.2
      generalize a / d = q at hlt ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      have h1 := Nat.div_add_mod a₁ d
      have h2 := Nat.div_add_mod a₂ d
      have hlt1 := hdiv_lt a₁ ha₁.1.2 ha₁.2
      have hlt2 := hdiv_lt a₂ ha₂.1.2 ha₂.2
      have hq : a₁ / d = a₂ / d := by omega
      nlinarith
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨d * (K - 1 - j) + r, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have hle : d * (K - 1 - j) + d ≤ d * K := by
            have : K - 1 - j + 1 ≤ K := by omega
            calc d * (K - 1 - j) + d = d * (K - 1 - j + 1) := by ring
              _ ≤ d * K := Nat.mul_le_mul_left d this
          omega
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
        omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have h := Nat.div_add_mod a d
      have hlt := hdiv_lt a ha.1.2 ha.2
      have hKpos : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with rfl | h'
        · exact absurd hlt (Nat.not_lt_zero _)
        · exact h'
      have hexp : d * K - a = (d - r) + d * (K - 1 - a / d) := by
        have hK : d * K = d + d * (K - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
        have hsub : d * (K - 1 - a / d) = d * (K - 1) - d * (a / d) := Nat.mul_sub _ _ _
        have hle : d * (a / d) ≤ d * (K - 1) :=
          Nat.mul_le_mul_left d (Nat.le_sub_one_of_lt hlt)
        omega
      rw [hexp, pow_add, pow_mul]

private theorem weighted_sq_le {ι : Type*} (s : Finset ι) (w f : ι → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (f i) ^ 2) := by
  have hnonneg :
      (0 : ℚ) ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) ^ 2 =
        2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * (f i) ^ 2) - (∑ i ∈ s, w i * f i) ^ 2) := by
    have hterm : ∀ i j,
        w i * w j * (f i - f j) ^ 2 =
          (w i * (f i) ^ 2) * w j + w i * (w j * (f j) ^ 2) - 2 * ((w i * f i) * (w j * f j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem sum_step_collapse_factor (L p : ℕ) (hL : 0 < L) :
    ∑ t : Fin p, (2 : ℚ) ^ (L * (p - 1 - t.val)) =
      ((2 : ℚ) ^ (L * p) - 1) / ((2 : ℚ) ^ L - 1) := by
  have hbij :
      ∑ t : Fin p, (2 : ℚ) ^ (L * (p - 1 - t.val)) =
        ∑ k ∈ Finset.range p, ((2 : ℚ) ^ L) ^ k := by
    refine Finset.sum_bij (fun t _ => p - 1 - t.val) ?_ ?_ ?_ ?_
    · intro t _; simp only [Finset.mem_range]; omega
    · intro t₁ _ t₂ _ heq; apply Fin.ext; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨p - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro t _; rw [pow_mul]
  rw [hbij]
  have h2L_ne : (2 : ℚ) ^ L ≠ 1 := by
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ L := by
      calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
        _ ≤ (2 : ℚ) ^ L := by exact_mod_cast Nat.pow_le_pow_right (by decide) hL
    linarith
  rw [geom_sum_eq h2L_ne p, ← pow_mul]

private theorem mod_sub_one_div_lt (p m n : ℕ) (hp : 0 < p) :
    ((n % p ^ (m + 1)) - 1) / p < p ^ m := by
  have hlt : n % p ^ (m + 1) < p ^ m * p := by
    rw [← pow_succ]; exact Nat.mod_lt _ (Nat.pow_pos hp)
  have hpos : 0 < p ^ m * p := Nat.mul_pos (Nat.pow_pos hp) hp
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)

end SharedHelpers

/-!
===============================================================================
PILLAR 1: TAO (2022)'s EXACT 3-ADIC SYRACUSE PULLBACK LAW, PROJECTIVE
CONSISTENCY ON `ℤ₃`, NON-ATOMICITY (`L^∞ ≤ (2/3)^m`) & `L^2` DECAY (`(5/9)^m`)
===============================================================================
-/

section Pillar1ThreeAdicMeasure

/-- Exact multiplicative order of `2` modulo `3 ^ m`: `ord3 m = 2 * 3 ^ (m - 1)` (`m ≥ 1`). -/
def ord3 (m : ℕ) : ℕ := 2 * 3 ^ (m - 1)

private theorem ord3_pos (m : ℕ) : 0 < ord3 m := by
  unfold ord3; positivity

private theorem ord3_ge_two (m : ℕ) : 2 ≤ ord3 m := by
  unfold ord3
  have h1 : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem ord3_succ {m : ℕ} (hm : 1 ≤ m) : ord3 (m + 1) = ord3 m * 3 := by
  unfold ord3
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

private theorem denom_ord3_pos (m : ℕ) : (0 : ℚ) < (2 : ℚ) ^ ord3 m - 1 := by
  have hge : 2 ≤ ord3 m := ord3_ge_two m
  have h2 : (4 : ℚ) ≤ (2 : ℚ) ^ ord3 m := by
    calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      _ ≤ (2 : ℚ) ^ ord3 m := by exact_mod_cast Nat.pow_le_pow_right (by decide) hge
  linarith

/-- **Pillar 1.1 — Exact Periodicity of `2 ^ a` Modulo `3 ^ m`:**
For every `m ≥ 1`, `2 ^ (2 * 3 ^ (m - 1)) ≡ 1 [MOD 3 ^ m]` and `2 ^ ord3 m % 3 ^ m = 1`. -/
theorem two_pow_ord3_modEq {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ord3 m ≡ 1 [MOD 3 ^ m] ∧ 2 ^ ord3 m % 3 ^ m = 1 := by
  have hmod : ∀ k : ℕ, 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hge1 : 1 ≤ 2 ^ (2 * 3 ^ k) := Nat.one_le_pow _ _ (by decide)
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hge1).mp ih.symm
      have heq : 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * q := by omega
      have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul, show 2 * 3 ^ k * 3 = 2 * 3 ^ (k + 1) by ring]
      have hexp :
          (1 + 3 ^ (k + 1) * q) ^ 3 =
            1 + 3 ^ (k + 2) * (q + 3 ^ (k + 1) * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) := by
        have h3a : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
        have h3b : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by rw [h3a]; ring
        have h3c : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
          rw [← pow_add, show k + 2 + (2 * k + 1) = (k + 1) * 3 by omega, pow_mul]
        calc
          (1 + 3 ^ (k + 1) * q) ^ 3
              = 1 + (3 * 3 ^ (k + 1)) * q + (3 * (3 ^ (k + 1)) ^ 2) * q ^ 2 +
                  ((3 ^ (k + 1)) ^ 3) * q ^ 3 := by ring
          _ = 1 + 3 ^ (k + 2) * q + (3 ^ (k + 2) * 3 ^ (k + 1)) * q ^ 2 +
                (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * q ^ 3 := by rw [← h3a, ← h3b, ← h3c]
          _ = 1 + 3 ^ (k + 2) * (q + 3 ^ (k + 1) * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) := by ring
      rw [hpow, heq, hexp]
      have h0 : 3 ^ (k + 2) * (q + 3 ^ (k + 1) * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) ≡
          0 [MOD 3 ^ (k + 2)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have h1 := h0.add_left 1
      rw [Nat.add_zero] at h1
      exact h1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 ^ ord3 (k + 1) ≡ 1 [MOD 3 ^ (k + 1)] := by simpa [ord3] using hmod k
  have hgt : 1 < 3 ^ (k + 1) := by
    have : 3 ≤ 3 ^ (k + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨h1, ?_⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt hgt] at h1
  exact h1

/-- Exact finite-sum Syracuse Markov transition probability `P_m(x, y)` on `Fin (3 ^ m)`. -/
def syrTransProb (m : ℕ) (x y : Fin (3 ^ m)) : ℚ :=
  (∑ a ∈ Finset.Icc 1 (ord3 m),
    if (2 ^ a * y.val) % 3 ^ m = (3 * x.val + 1) % 3 ^ m then
      (2 : ℚ) ^ (ord3 m - a)
    else 0) / ((2 : ℚ) ^ ord3 m - 1)

/-- One step of the Syracuse Markov operator `P_m` acting on `ν : Fin (3 ^ m) → ℚ`. -/
def syrMarkovStep (m : ℕ) (ν : Fin (3 ^ m) → ℚ) (y : Fin (3 ^ m)) : ℚ :=
  ∑ x : Fin (3 ^ m), ν x * syrTransProb m x y

/-- `k`-fold iteration of `syrMarkovStep m`. -/
def syrMarkovIter (m : ℕ) : ℕ → (Fin (3 ^ m) → ℚ) → (Fin (3 ^ m) → ℚ)
  | 0, ν => ν
  | k + 1, ν => syrMarkovIter m k (syrMarkovStep m ν)

/-- Tao's stationary measure `μ_m` on `ℤ / 3 ^ m ℤ`, obtained by `m` steps of `P_m` from
the point mass at `1 mod 3 ^ m`. -/
def taoMu (m : ℕ) : Fin (3 ^ m) → ℚ :=
  syrMarkovIter m m (fun x => if x.val = 1 % 3 ^ m then 1 else 0)

/-! ### Projection `proj3`, exact pullback `liftMap3`, and functoriality -/

private def proj3 (m : ℕ) (ν : Fin (3 ^ (m + 1)) → ℚ) (r : Fin (3 ^ m)) : ℚ :=
  ν ⟨r.val, by have := r.isLt; rw [pow_succ]; omega⟩ +
  ν ⟨r.val + 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ +
  ν ⟨r.val + 2 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩

private def stepMap3 (m a : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ m) :=
  ⟨(2 ^ (ord3 m - a) * (3 * x.val + 1)) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩

private def stepW3 (m a : ℕ) : ℚ :=
  (2 : ℚ) ^ (ord3 m - a) / ((2 : ℚ) ^ ord3 m - 1)

private def pullbackPre3 (m a : ℕ) (y : Fin (3 ^ (m + 1))) : Fin (3 ^ m) :=
  ⟨((2 ^ a * y.val % 3 ^ (m + 1)) - 1) / 3, mod_sub_one_div_lt 3 m (2 ^ a * y.val) (by decide)⟩

private def pullbackImg3 (m a : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ (m + 1)) :=
  ⟨(2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩

private def liftMap3 (m : ℕ) (μ : Fin (3 ^ m) → ℚ) (y : Fin (3 ^ (m + 1))) : ℚ :=
  (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
    if (2 ^ a * y.val) % 3 = 1 then
      (2 : ℚ) ^ (ord3 (m + 1) - a) * μ (pullbackPre3 m a y)
    else 0) / ((2 : ℚ) ^ ord3 (m + 1) - 1)

private theorem syrMarkovIter_succ_right (m k : ℕ) (ν : Fin (3 ^ m) → ℚ) :
    syrMarkovIter m (k + 1) ν = syrMarkovStep m (syrMarkovIter m k ν) := by
  induction k generalizing ν with
  | zero => rfl
  | succ k ih => exact ih (syrMarkovStep m ν)

private theorem syr_cond_iff_stepMap3 {m a : ℕ} (hm : 1 ≤ m)
    (ha : a ∈ Finset.Icc 1 (ord3 m)) (x y : Fin (3 ^ m)) :
    (2 ^ a * y.val) % 3 ^ m = (3 * x.val + 1) % 3 ^ m ↔ y = stepMap3 m a x := by
  simp only [Finset.mem_Icc] at ha
  have hord := (two_pow_ord3_modEq hm).1
  have hadd : a + (ord3 m - a) = ord3 m := by omega
  constructor
  · intro h
    apply Fin.ext
    change y.val = (2 ^ (ord3 m - a) * (3 * x.val + 1)) % 3 ^ m
    have hm1 : 2 ^ a * y.val ≡ 3 * x.val + 1 [MOD 3 ^ m] := h
    have hm2 : 2 ^ (ord3 m - a) * (2 ^ a * y.val) ≡
        2 ^ (ord3 m - a) * (3 * x.val + 1) [MOD 3 ^ m] := hm1.mul_left _
    have hpow : 2 ^ (ord3 m - a) * (2 ^ a * y.val) = 2 ^ ord3 m * y.val := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha.2]
    rw [hpow] at hm2
    have h1 : 2 ^ ord3 m * y.val ≡ 1 * y.val [MOD 3 ^ m] := hord.mul_right y.val
    rw [one_mul] at h1
    have hfin : y.val ≡ 2 ^ (ord3 m - a) * (3 * x.val + 1) [MOD 3 ^ m] := h1.symm.trans hm2
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] at hfin
    exact hfin
  · rintro rfl
    change (2 ^ a * ((2 ^ (ord3 m - a) * (3 * x.val + 1)) % 3 ^ m)) % 3 ^ m =
      (3 * x.val + 1) % 3 ^ m
    have hm1 : 2 ^ a * ((2 ^ (ord3 m - a) * (3 * x.val + 1)) % 3 ^ m) ≡
        2 ^ a * (2 ^ (ord3 m - a) * (3 * x.val + 1)) [MOD 3 ^ m] :=
      (Nat.mod_modEq _ _).mul_left _
    have hpow : 2 ^ a * (2 ^ (ord3 m - a) * (3 * x.val + 1)) =
        2 ^ ord3 m * (3 * x.val + 1) := by
      rw [← mul_assoc, ← pow_add, hadd]
    rw [hpow] at hm1
    have h2 : 2 ^ ord3 m * (3 * x.val + 1) ≡ 1 * (3 * x.val + 1) [MOD 3 ^ m] :=
      hord.mul_right _
    rw [one_mul] at h2
    exact hm1.trans h2

private theorem syrTransProb_eq_sum_stepW3 {m : ℕ} (hm : 1 ≤ m) (x y : Fin (3 ^ m)) :
    syrTransProb m x y =
      ∑ a ∈ Finset.Icc 1 (ord3 m), if y = stepMap3 m a x then stepW3 m a else 0 := by
  unfold syrTransProb stepW3
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hy : y = stepMap3 m a x
  · have hcond := (syr_cond_iff_stepMap3 hm ha x y).mpr hy
    simp only [hcond, ↓reduceIte]
    simp only [hy, ↓reduceIte]
  · have hcond : (2 ^ a * y.val) % 3 ^ m ≠ (3 * x.val + 1) % 3 ^ m :=
      fun h => hy ((syr_cond_iff_stepMap3 hm ha x y).mp h)
    simp [hcond, hy]

private theorem sum_proj3 (m : ℕ) (ν : Fin (3 ^ (m + 1)) → ℚ) :
    ∑ r : Fin (3 ^ m), proj3 m ν r = ∑ x : Fin (3 ^ (m + 1)), ν x := by
  rw [sum_fin_pow_succ 3 m (by decide) ν]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_three]
  unfold proj3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]

private theorem syrMarkovStep_eq_liftMap3 (m : ℕ) (ν : Fin (3 ^ (m + 1)) → ℚ) :
    syrMarkovStep (m + 1) ν = liftMap3 m (proj3 m ν) := by
  funext y
  unfold syrMarkovStep syrTransProb liftMap3
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  set z := (2 ^ a * y.val) % 3 ^ (m + 1)
  have hz_mod3 : z % 3 = (2 ^ a * y.val) % 3 := by
    dsimp [z]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))
  rw [sum_fin_pow_succ 3 m (by decide)]
  have hinner :
      ∀ r : Fin (3 ^ m),
        (∑ q : Fin 3,
          ν ⟨r.val + q.val * 3 ^ m, by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ *
            if z = (3 * (r.val + q.val * 3 ^ m) + 1) % 3 ^ (m + 1) then
              (2 : ℚ) ^ (ord3 (m + 1) - a)
            else 0) =
          if z = 3 * r.val + 1 then (2 : ℚ) ^ (ord3 (m + 1) - a) * proj3 m ν r else 0 := by
    intro r
    have hr3 : 3 * r.val + 1 < 3 ^ (m + 1) := by
      have := r.isLt; rw [pow_succ]; omega
    have hqmod : ∀ q : Fin 3,
        (3 * (r.val + q.val * 3 ^ m) + 1) % 3 ^ (m + 1) = 3 * r.val + 1 := by
      intro q
      have hrewrite : 3 * (r.val + q.val * 3 ^ m) + 1 = (3 * r.val + 1) + q.val * 3 ^ (m + 1) := by
        rw [pow_succ]; ring
      rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr3]
    simp_rw [hqmod]
    rw [Fin.sum_univ_three]
    unfold proj3
    by_cases hzr : z = 3 * r.val + 1
    · simp only [hzr, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
      ring
    · simp [hzr]
  simp_rw [hinner]
  by_cases hmod : (2 ^ a * y.val) % 3 = 1
  · simp only [hmod, ↓reduceIte]
    have hz1 : z % 3 = 1 := hz_mod3.trans hmod
    set r0 : Fin (3 ^ m) := pullbackPre3 m a y
    have hr0_eq : 3 * r0.val + 1 = z := by dsimp [r0, pullbackPre3, z]; omega
    rw [Finset.sum_eq_single r0]
    · simp [hr0_eq]
    · intro r _ hne
      have hne' : z ≠ 3 * r.val + 1 := by
        intro h
        apply hne
        apply Fin.ext
        dsimp [r0, pullbackPre3, z]
        omega
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ r0) h
  · simp only [hmod, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : z ≠ 3 * r.val + 1 := by
      intro h
      have : z % 3 = 1 := by rw [h]; omega
      exact hmod (hz_mod3.symm.trans this)
    simp [hne]

private theorem proj3_syrMarkovStep {m : ℕ} (hm : 1 ≤ m) (ν : Fin (3 ^ (m + 1)) → ℚ) :
    proj3 m (syrMarkovStep (m + 1) ν) = syrMarkovStep m (proj3 m ν) := by
  funext r
  have hm1 : 1 ≤ m + 1 := by omega
  have hord : ord3 (m + 1) = ord3 m * 3 := ord3_succ hm
  have hproj_sum : ∀ f : Fin (3 ^ (m + 1)) → ℚ,
      proj3 m f r = ∑ q : Fin 3,
        f ⟨r.val + q.val * 3 ^ m, by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ := by
    intro f
    rw [Fin.sum_univ_three]
    unfold proj3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
  have hlhs :
      proj3 m (syrMarkovStep (m + 1) ν) r =
        ∑ x : Fin (3 ^ (m + 1)), ν x *
          ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
            if (stepMap3 (m + 1) a x).val % 3 ^ m = r.val then stepW3 (m + 1) a else 0 := by
    rw [hproj_sum]
    unfold syrMarkovStep
    simp_rw [syrTransProb_eq_sum_stepW3 hm1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    set y := stepMap3 (m + 1) a x
    have hy_lt : y.val < 3 ^ m * 3 := by simpa [pow_succ] using y.isLt
    have hq_lt : y.val / 3 ^ m < 3 := Nat.div_lt_of_lt_mul (by nlinarith)
    by_cases hmod : y.val % 3 ^ m = r.val
    · simp only [hmod, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨y.val / 3 ^ m, hq_lt⟩]
      · have hy_eq : (⟨r.val + y.val / 3 ^ m * 3 ^ m,
            by have := r.isLt; have hpow : 3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m; nlinarith⟩ :
            Fin (3 ^ (m + 1))) = y := by
          apply Fin.ext; dsimp; have := Nat.mod_add_div y.val (3 ^ m); nlinarith
        simp [hy_eq]
      · intro q _ hne
        have hneq : (⟨r.val + q.val * 3 ^ m,
            by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ : Fin (3 ^ (m + 1))) ≠ y := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          apply hne
          apply Fin.ext
          dsimp
          rw [← hv, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt r.isLt, zero_add]
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hmod, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hneq : (⟨r.val + q.val * 3 ^ m,
          by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ : Fin (3 ^ (m + 1))) ≠ y := by
        intro h
        apply hmod
        rw [← h]; dsimp
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      simp [hneq]
  rw [hlhs]
  have hinner :
      ∀ x : Fin (3 ^ (m + 1)),
        (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (stepMap3 (m + 1) a x).val % 3 ^ m = r.val then stepW3 (m + 1) a else 0) =
        syrTransProb m ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ r := by
    intro x
    rw [syrTransProb_eq_sum_stepW3 hm, hord, sum_Icc_mul (ord3 m) 3 (ord3_pos m), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hstep_mod : ∀ t : Fin 3,
        (stepMap3 (m + 1) (j + t.val * ord3 m) x).val % 3 ^ m =
          (stepMap3 m j ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩).val := by
      intro t
      dsimp [stepMap3]
      rw [Nat.mod_mod_of_dvd _ ⟨3, pow_succ 3 m⟩]
      have hsub : ord3 (m + 1) - (j + t.val * ord3 m) =
          (ord3 m - j) + ord3 m * (2 - t.val) := by
        have ht := t.isLt
        rw [hord]
        have h1 : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
        rcases h1 with h | h | h <;> (rw [h]; omega)
      rw [hsub, pow_add, pow_mul]
      have h1 : (2 ^ ord3 m) ^ (2 - t.val) ≡ 1 ^ (2 - t.val) [MOD 3 ^ m] :=
        (two_pow_ord3_modEq hm).1.pow _
      rw [one_pow] at h1
      have h2 : 3 * x.val + 1 ≡ 3 * (x.val % 3 ^ m) + 1 [MOD 3 ^ m] :=
        (((Nat.mod_modEq x.val (3 ^ m)).symm.mul_left 3).add_right 1)
      have h3 : 2 ^ (ord3 m - j) * (2 ^ ord3 m) ^ (2 - t.val) * (3 * x.val + 1) ≡
          2 ^ (ord3 m - j) * 1 * (3 * (x.val % 3 ^ m) + 1) [MOD 3 ^ m] :=
        (h1.mul_left _).mul h2
      rw [mul_one] at h3
      exact h3
    simp_rw [hstep_mod]
    have hiff :
        (stepMap3 m j ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩).val = r.val ↔
          r = stepMap3 m j ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
      constructor
      · intro h; exact Fin.ext h.symm
      · intro h; exact congrArg Fin.val h.symm
    by_cases hr : r = stepMap3 m j ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩
    · have hval : (stepMap3 m j ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩).val = r.val :=
        hiff.mpr hr
      simp only [hval, hr, ↓reduceIte]
      unfold stepW3
      rw [← Finset.sum_div, hord]
      have hpow_eq : ∀ t : Fin 3,
          (2 : ℚ) ^ (ord3 m * 3 - (j + t.val * ord3 m)) =
            (2 : ℚ) ^ (ord3 m - j) * (2 : ℚ) ^ (ord3 m * (3 - 1 - t.val)) := by
        intro t
        have ht := t.isLt
        rw [← pow_add]
        congr 1
        have h1 : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
        rcases h1 with h | h | h <;> (rw [h]; omega)
      simp_rw [hpow_eq, ← Finset.mul_sum]
      rw [sum_step_collapse_factor (ord3 m) 3 (ord3_pos m)]
      have hden1 : (2 : ℚ) ^ (ord3 m * 3) - 1 ≠ 0 := by
        rw [← hord]; exact ne_of_gt (denom_ord3_pos (m + 1))
      have hden0 : (2 : ℚ) ^ ord3 m - 1 ≠ 0 := ne_of_gt (denom_ord3_pos m)
      field_simp [hden1, hden0]
    · have hval : (stepMap3 m j ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩).val ≠ r.val :=
        fun h => hr (hiff.mp h)
      simp [hval, hr]
  simp_rw [hinner]
  rw [sum_fin_pow_succ 3 m (by decide)]
  unfold syrMarkovStep
  refine Finset.sum_congr rfl fun x0 _ => ?_
  have hmod_x0 : ∀ q : Fin 3,
      (⟨(x0.val + q.val * 3 ^ m) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ m)) = x0 := by
    intro q
    apply Fin.ext
    dsimp
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x0.isLt]
  simp_rw [hmod_x0]
  rw [Fin.sum_univ_three]
  unfold proj3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
  ring

private theorem proj3_syrMarkovIter {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ν : Fin (3 ^ (m + 1)) → ℚ) :
    proj3 m (syrMarkovIter (m + 1) k ν) = syrMarkovIter m k (proj3 m ν) := by
  induction k generalizing ν with
  | zero => rfl
  | succ k ih =>
    change proj3 m (syrMarkovIter (m + 1) k (syrMarkovStep (m + 1) ν)) =
      syrMarkovIter m k (syrMarkovStep m (proj3 m ν))
    rw [ih, proj3_syrMarkovStep hm]

private theorem syrMarkovStep_one_eq (ν : Fin (3 ^ 1) → ℚ) (hsum : ∑ x : Fin (3 ^ 1), ν x = 1) :
    syrMarkovStep 1 ν = fun y =>
      if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
  funext y
  unfold syrMarkovStep syrTransProb
  have hord1 : ord3 1 = 2 := by decide
  have htrans : ∀ x : Fin (3 ^ 1),
      (∑ a ∈ Finset.Icc 1 (ord3 1),
        if (2 ^ a * y.val) % 3 ^ 1 = (3 * x.val + 1) % 3 ^ 1 then
          (2 : ℚ) ^ (ord3 1 - a)
        else 0) / ((2 : ℚ) ^ ord3 1 - 1) =
        if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
    intro x
    rw [hord1]
    have hx : (3 * x.val + 1) % 3 ^ 1 = 1 := by omega
    rw [hx]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by have := y.isLt; omega
    rcases hy with h | h | h <;> simp [h] <;> norm_num
  simp_rw [htrans, ← Finset.sum_mul, hsum, one_mul]

private theorem delta_one_sum (m : ℕ) :
    ∑ x : Fin (3 ^ m), (if x.val = 1 % 3 ^ m then (1 : ℚ) else 0) = 1 := by
  have h1 : 1 % 3 ^ m < 3 ^ m := Nat.mod_lt 1 (by positivity)
  rw [Finset.sum_eq_single ⟨1 % 3 ^ m, h1⟩]
  · simp
  · intro x _ hne
    have : x.val ≠ 1 % 3 ^ m := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Pillar 1.2 — Exact `m`-Step Mixing & Stationarity of `taoMu m`:**
For every `m ≥ 1` and every `ν : Fin (3 ^ m) → ℚ` with `∑ x, ν x = 1`,
`syrMarkovIter m m ν = taoMu m`, and `syrMarkovStep m (taoMu m) = taoMu m`. -/
theorem tao_syracuse_markov_m_step_mixing {m : ℕ} (hm : 1 ≤ m) :
    (∀ ν : Fin (3 ^ m) → ℚ, ∑ x : Fin (3 ^ m), ν x = 1 → syrMarkovIter m m ν = taoMu m) ∧
    syrMarkovStep m (taoMu m) = taoMu m := by
  have hmix : ∀ k : ℕ, 1 ≤ k →
      ∀ ν : Fin (3 ^ k) → ℚ, ∑ x : Fin (3 ^ k), ν x = 1 → syrMarkovIter k k ν = taoMu k := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    induction n with
    | zero =>
      intro ν hν
      unfold taoMu
      change syrMarkovStep 1 ν = syrMarkovStep 1 (fun x => if x.val = 1 % 3 ^ 1 then 1 else 0)
      rw [syrMarkovStep_one_eq ν hν, syrMarkovStep_one_eq _ (delta_one_sum 1)]
    | succ n ih =>
      intro ν hν
      have hn1 : 1 ≤ n + 1 := by omega
      have hproj_sum : ∑ r : Fin (3 ^ (n + 1)), proj3 (n + 1) ν r = 1 := by
        rw [sum_proj3, hν]
      have hdelta_sum : ∑ r : Fin (3 ^ (n + 1)),
          proj3 (n + 1) (fun x => if x.val = 1 % 3 ^ (n + 2) then 1 else 0) r = 1 := by
        rw [sum_proj3, delta_one_sum]
      calc syrMarkovIter (n + 2) (n + 2) ν
          = syrMarkovStep (n + 2) (syrMarkovIter (n + 2) (n + 1) ν) :=
            syrMarkovIter_succ_right (n + 2) (n + 1) ν
        _ = liftMap3 (n + 1) (proj3 (n + 1) (syrMarkovIter (n + 2) (n + 1) ν)) :=
            syrMarkovStep_eq_liftMap3 (n + 1) _
        _ = liftMap3 (n + 1) (syrMarkovIter (n + 1) (n + 1) (proj3 (n + 1) ν)) := by
            rw [proj3_syrMarkovIter hn1]
        _ = liftMap3 (n + 1) (taoMu (n + 1)) := by
            rw [ih hn1 _ hproj_sum]
        _ = liftMap3 (n + 1) (syrMarkovIter (n + 1) (n + 1)
              (proj3 (n + 1) (fun x => if x.val = 1 % 3 ^ (n + 2) then 1 else 0))) := by
            rw [ih hn1 _ hdelta_sum]
        _ = liftMap3 (n + 1) (proj3 (n + 1) (syrMarkovIter (n + 2) (n + 1)
              (fun x => if x.val = 1 % 3 ^ (n + 2) then 1 else 0))) := by
            rw [proj3_syrMarkovIter hn1]
        _ = syrMarkovStep (n + 2) (syrMarkovIter (n + 2) (n + 1)
              (fun x => if x.val = 1 % 3 ^ (n + 2) then 1 else 0)) :=
            (syrMarkovStep_eq_liftMap3 (n + 1) _).symm
        _ = taoMu (n + 2) := (syrMarkovIter_succ_right (n + 2) (n + 1) _).symm
  refine ⟨hmix m hm, ?_⟩
  have hstat : syrMarkovStep m (taoMu m) =
      syrMarkovIter m m (syrMarkovStep m (fun x => if x.val = 1 % 3 ^ m then 1 else 0)) := by
    unfold taoMu
    rw [← syrMarkovIter_succ_right]
    rfl
  rw [hstat]
  apply hmix m hm
  unfold syrMarkovStep
  rw [Finset.sum_comm]
  have hrow : ∀ x : Fin (3 ^ m), ∑ y : Fin (3 ^ m), syrTransProb m x y = 1 := by
    intro x
    simp_rw [syrTransProb_eq_sum_stepW3 hm]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ Finset.Icc 1 (ord3 m),
        (∑ y : Fin (3 ^ m), if y = stepMap3 m a x then stepW3 m a else 0) = stepW3 m a := by
      intro a _
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    unfold stepW3
    rw [← Finset.sum_div, sum_pow_two_Icc, div_self (ne_of_gt (denom_ord3_pos m))]
  simp_rw [← Finset.mul_sum, hrow, mul_one]
  exact delta_one_sum m

/-- **Pillar 1.3 — Exact `3`-Adic Syracuse Pullback Identity:**
For every `m ≥ 1` and every `y : Fin (3 ^ (m + 1))`:
1. If `3 ∣ y.val`, then `taoMu (m + 1) y = 0`.
2. If `¬ (3 ∣ y.val)`, then `taoMu (m + 1) y` equals the exact weighted pullback over
   `a ∈ Finset.Icc 1 (ord3 (m + 1))` of `taoMu m`. -/
theorem tao_mu_exact_pullback_identity {m : ℕ} (hm : 1 ≤ m) (y : Fin (3 ^ (m + 1))) :
    (3 ∣ y.val → taoMu (m + 1) y = 0) ∧
    (¬ (3 ∣ y.val) →
      taoMu (m + 1) y =
        (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (2 ^ a * y.val) % 3 = 1 then
            (2 : ℚ) ^ (ord3 (m + 1) - a) *
              taoMu m ⟨((2 ^ a * y.val % 3 ^ (m + 1)) - 1) / 3,
                mod_sub_one_div_lt 3 m (2 ^ a * y.val) (by decide)⟩
          else 0) / ((2 : ℚ) ^ ord3 (m + 1) - 1)) := by
  have hpull : taoMu (m + 1) = liftMap3 m (taoMu m) := by
    have hsum : ∑ r : Fin (3 ^ m),
        proj3 m (fun x => if x.val = 1 % 3 ^ (m + 1) then 1 else 0) r = 1 := by
      rw [sum_proj3, delta_one_sum]
    calc taoMu (m + 1)
        = syrMarkovStep (m + 1) (syrMarkovIter (m + 1) m
            (fun x => if x.val = 1 % 3 ^ (m + 1) then 1 else 0)) :=
          syrMarkovIter_succ_right (m + 1) m _
      _ = liftMap3 m (proj3 m (syrMarkovIter (m + 1) m
            (fun x => if x.val = 1 % 3 ^ (m + 1) then 1 else 0))) :=
          syrMarkovStep_eq_liftMap3 m _
      _ = liftMap3 m (syrMarkovIter m m (proj3 m
            (fun x => if x.val = 1 % 3 ^ (m + 1) then 1 else 0))) := by
          rw [proj3_syrMarkovIter hm]
      _ = liftMap3 m (taoMu m) := by
          rw [(tao_syracuse_markov_m_step_mixing hm).1 _ hsum]
  rw [hpull]
  constructor
  · intro hdvd
    unfold liftMap3
    rw [Finset.sum_eq_zero, zero_div]
    intro a _
    have h0 : (2 ^ a * y.val) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
    simp [h0]
  · intro _; rfl

/-- **Pillar 1.4a — Projective Consistency of `taoMu` on `ℤ₃` (Inverse-Limit Compatibility):**
For every `m ≥ 1` and every `r : Fin (3 ^ m)`, summing `taoMu (m + 1)` over the three lifts
`r`, `r + 3 ^ m`, `r + 2 * 3 ^ m` recovers `taoMu m r` identically. -/
theorem tao_mu_projective_consistency {m : ℕ} (hm : 1 ≤ m) (r : Fin (3 ^ m)) :
    taoMu (m + 1) ⟨r.val, by have := r.isLt; rw [pow_succ]; omega⟩ +
    taoMu (m + 1) ⟨r.val + 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ +
    taoMu (m + 1) ⟨r.val + 2 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ =
    taoMu m r := by
  change proj3 m (taoMu (m + 1)) r = taoMu m r
  have hproj : proj3 m (taoMu (m + 1)) = taoMu m := by
    have hsum : ∑ x : Fin (3 ^ m),
        proj3 m (fun z => if z.val = 1 % 3 ^ (m + 1) then 1 else 0) x = 1 := by
      rw [sum_proj3, delta_one_sum]
    calc proj3 m (taoMu (m + 1))
        = syrMarkovIter m (m + 1) (proj3 m
            (fun z => if z.val = 1 % 3 ^ (m + 1) then 1 else 0)) :=
          proj3_syrMarkovIter hm (m + 1) _
      _ = syrMarkovStep m (syrMarkovIter m m (proj3 m
            (fun z => if z.val = 1 % 3 ^ (m + 1) then 1 else 0))) :=
          syrMarkovIter_succ_right m m _
      _ = syrMarkovStep m (taoMu m) := by
          rw [(tao_syracuse_markov_m_step_mixing hm).1 _ hsum]
      _ = taoMu m := (tao_syracuse_markov_m_step_mixing hm).2
  rw [hproj]

/-- **Pillar 1.4b — Probability Distribution Properties of `taoMu m`:**
For every `m ≥ 1`, `taoMu m y ≥ 0` for all `y` and `∑ y : Fin (3 ^ m), taoMu m y = 1`. -/
theorem tao_mu_prob_dist {m : ℕ} (hm : 1 ≤ m) :
    (∀ y : Fin (3 ^ m), 0 ≤ taoMu m y) ∧ ∑ y : Fin (3 ^ m), taoMu m y = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero =>
    have h1 : taoMu 1 = fun y => if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
      unfold taoMu
      exact syrMarkovStep_one_eq _ (delta_one_sum 1)
    rw [h1]
    constructor
    · intro y; dsimp; split_ifs <;> norm_num
    · change ∑ y : Fin 3, (if y.val = 0 then (0 : ℚ) else if y.val = 1 then 1 / 3 else 2 / 3) = 1
      rw [Fin.sum_univ_three]; norm_num
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    obtain ⟨hnonneg, hsum⟩ := ih hk1
    constructor
    · intro y
      by_cases h3 : 3 ∣ y.val
      · rw [(tao_mu_exact_pullback_identity hk1 y).1 h3]
      · rw [(tao_mu_exact_pullback_identity hk1 y).2 h3]
        apply div_nonneg _ (denom_ord3_pos (k + 2)).le
        refine Finset.sum_nonneg fun a _ => ?_
        split_ifs
        · exact mul_nonneg (by positivity) (hnonneg _)
        · exact le_rfl
    · rw [← sum_proj3 (k + 1) (taoMu (k + 2))]
      have heq : ∀ r : Fin (3 ^ (k + 1)), proj3 (k + 1) (taoMu (k + 2)) r = taoMu (k + 1) r :=
        tao_mu_projective_consistency hk1
      simp_rw [heq]
      exact hsum

private theorem two_pow_mod_three (a : ℕ) :
    (2 ^ a) % 3 = if a % 2 = 0 then 1 else 2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : a % 2 = 0
    · have h1 : (a + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (a + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem two_pow_mul_mod_three_eq_one_iff (a y : ℕ) :
    (2 ^ a * y) % 3 = 1 ↔ (y % 3 = 1 ∧ a % 2 = 0) ∨ (y % 3 = 2 ∧ a % 2 = 1) := by
  rw [Nat.mul_mod, two_pow_mod_three]
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hy with hy' | hy' | hy' <;> rcases ha with ha' | ha' <;> simp [hy', ha']

private theorem sum_stepW3_mod2 (m r : ℕ) (hr : r < 2) :
    ∑ a ∈ (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => a % 2 = r),
      (2 : ℚ) ^ (ord3 (m + 1) - a) / ((2 : ℚ) ^ ord3 (m + 1) - 1) =
      if r = 0 then 1 / 3 else 2 / 3 := by
  rw [← Finset.sum_div]
  have hord : ord3 (m + 1) = 2 * 3 ^ m := rfl
  rw [hord, sum_pow_two_residue_mod 2 (3 ^ m) r (by decide) hr]
  have hden : (2 : ℚ) ^ (2 * 3 ^ m) - 1 ≠ 0 := ne_of_gt (denom_ord3_pos (m + 1))
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte, one_mul]; field_simp [hden]; norm_num
  · have hr1 : r = 1 := by omega
    subst hr1; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; field_simp [hden]; norm_num

/-- **Pillar 1.5a — Exponential `L^∞` Decay of `taoMu m`:**
For every `m ≥ 1` and every `y : Fin (3 ^ m)`:
- `y.val % 3 = 1 → taoMu m y ≤ (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ (m - 1)`,
- `y.val % 3 = 2 → taoMu m y ≤ (2 / 3 : ℚ) ^ m`,
- `taoMu m y ≤ (2 / 3 : ℚ) ^ m`. -/
theorem tao_mu_linf_exp_decay {m : ℕ} (hm : 1 ≤ m) (y : Fin (3 ^ m)) :
    (y.val % 3 = 1 → taoMu m y ≤ (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ (m - 1)) ∧
    (y.val % 3 = 2 → taoMu m y ≤ (2 / 3 : ℚ) ^ m) ∧
    taoMu m y ≤ (2 / 3 : ℚ) ^ m := by
  have hall : ∀ k : ℕ, 1 ≤ k → ∀ z : Fin (3 ^ k),
      (z.val % 3 = 1 → taoMu k z ≤ (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ (k - 1)) ∧
      (z.val % 3 = 2 → taoMu k z ≤ (2 / 3 : ℚ) ^ k) ∧
      taoMu k z ≤ (2 / 3 : ℚ) ^ k := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    induction n with
    | zero =>
      intro z
      have h1 : taoMu 1 = fun w => if w.val = 0 then 0 else if w.val = 1 then 1 / 3 else 2 / 3 := by
        unfold taoMu; exact syrMarkovStep_one_eq _ (delta_one_sum 1)
      rw [h1]
      have hz : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 := by have := z.isLt; omega
      rcases hz with h | h | h <;> simp [h] <;> norm_num
    | succ n ih =>
      intro z
      have hn1 : 1 ≤ n + 1 := by omega
      have hih_max : ∀ x : Fin (3 ^ (n + 1)), taoMu (n + 1) x ≤ (2 / 3 : ℚ) ^ (n + 1) :=
        fun x => (ih hn1 x).2.2
      have h1_bound : z.val % 3 = 1 → taoMu (n + 2) z ≤ (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ (n + 1) := by
        intro hz1
        have hndvd : ¬ (3 ∣ z.val) := by omega
        have hfilt :
            (∑ a ∈ Finset.Icc 1 (ord3 (n + 2)),
              (if (2 ^ a * z.val) % 3 = 1 then
                (2 : ℚ) ^ (ord3 (n + 2) - a) * taoMu (n + 1) (pullbackPre3 (n + 1) a z)
              else 0) / ((2 : ℚ) ^ ord3 (n + 2) - 1)) ≤
            ∑ a ∈ (Finset.Icc 1 (ord3 (n + 2))).filter (fun a => a % 2 = 0),
              ((2 : ℚ) ^ (ord3 (n + 2) - a) / ((2 : ℚ) ^ ord3 (n + 2) - 1)) *
                (2 / 3 : ℚ) ^ (n + 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun a _ => ?_
          have hiff : (2 ^ a * z.val) % 3 = 1 ↔ a % 2 = 0 := by
            rw [two_pow_mul_mod_three_eq_one_iff, hz1]; simp
          by_cases ha : a % 2 = 0
          · simp only [hiff.mpr ha, ha, ↓reduceIte]
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left (hih_max _)
              (div_nonneg (by positivity) (denom_ord3_pos (n + 2)).le)
          · simp [show ¬ ((2 ^ a * z.val) % 3 = 1) from fun h => ha (hiff.mp h), ha]
        calc taoMu (n + 2) z
            = ∑ a ∈ Finset.Icc 1 (ord3 (n + 2)),
                (if (2 ^ a * z.val) % 3 = 1 then
                  (2 : ℚ) ^ (ord3 (n + 2) - a) * taoMu (n + 1) (pullbackPre3 (n + 1) a z)
                else 0) / ((2 : ℚ) ^ ord3 (n + 2) - 1) := by
                rw [(tao_mu_exact_pullback_identity hn1 z).2 hndvd, Finset.sum_div]; rfl
          _ ≤ _ := hfilt
          _ = (∑ a ∈ (Finset.Icc 1 (ord3 (n + 2))).filter (fun a => a % 2 = 0),
                (2 : ℚ) ^ (ord3 (n + 2) - a) / ((2 : ℚ) ^ ord3 (n + 2) - 1)) *
              (2 / 3 : ℚ) ^ (n + 1) := (Finset.sum_mul _ _ _).symm
          _ = (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ (n + 1) := by
                rw [sum_stepW3_mod2 (n + 1) 0 (by decide)]; simp
      have h2_bound : z.val % 3 = 2 → taoMu (n + 2) z ≤ (2 / 3 : ℚ) ^ (n + 2) := by
        intro hz2
        have hndvd : ¬ (3 ∣ z.val) := by omega
        have hfilt :
            (∑ a ∈ Finset.Icc 1 (ord3 (n + 2)),
              (if (2 ^ a * z.val) % 3 = 1 then
                (2 : ℚ) ^ (ord3 (n + 2) - a) * taoMu (n + 1) (pullbackPre3 (n + 1) a z)
              else 0) / ((2 : ℚ) ^ ord3 (n + 2) - 1)) ≤
            ∑ a ∈ (Finset.Icc 1 (ord3 (n + 2))).filter (fun a => a % 2 = 1),
              ((2 : ℚ) ^ (ord3 (n + 2) - a) / ((2 : ℚ) ^ ord3 (n + 2) - 1)) *
                (2 / 3 : ℚ) ^ (n + 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun a _ => ?_
          have hiff : (2 ^ a * z.val) % 3 = 1 ↔ a % 2 = 1 := by
            rw [two_pow_mul_mod_three_eq_one_iff, hz2]; simp
          by_cases ha : a % 2 = 1
          · simp only [hiff.mpr ha, ha, ↓reduceIte]
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left (hih_max _)
              (div_nonneg (by positivity) (denom_ord3_pos (n + 2)).le)
          · simp [show ¬ ((2 ^ a * z.val) % 3 = 1) from fun h => ha (hiff.mp h), ha]
        calc taoMu (n + 2) z
            = ∑ a ∈ Finset.Icc 1 (ord3 (n + 2)),
                (if (2 ^ a * z.val) % 3 = 1 then
                  (2 : ℚ) ^ (ord3 (n + 2) - a) * taoMu (n + 1) (pullbackPre3 (n + 1) a z)
                else 0) / ((2 : ℚ) ^ ord3 (n + 2) - 1) := by
                rw [(tao_mu_exact_pullback_identity hn1 z).2 hndvd, Finset.sum_div]; rfl
          _ ≤ _ := hfilt
          _ = (∑ a ∈ (Finset.Icc 1 (ord3 (n + 2))).filter (fun a => a % 2 = 1),
                (2 : ℚ) ^ (ord3 (n + 2) - a) / ((2 : ℚ) ^ ord3 (n + 2) - 1)) *
              (2 / 3 : ℚ) ^ (n + 1) := (Finset.sum_mul _ _ _).symm
          _ = (2 / 3 : ℚ) * (2 / 3 : ℚ) ^ (n + 1) := by
                rw [sum_stepW3_mod2 (n + 1) 1 (by decide)]; simp
          _ = (2 / 3 : ℚ) ^ (n + 2) := by ring
      refine ⟨h1_bound, h2_bound, ?_⟩
      have hz : z.val % 3 = 0 ∨ z.val % 3 = 1 ∨ z.val % 3 = 2 := by omega
      rcases hz with h0 | h1 | h2
      · rw [(tao_mu_exact_pullback_identity hn1 z).1 (Nat.dvd_of_mod_eq_zero h0)]
        positivity
      · calc taoMu (n + 2) z
            ≤ (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ (n + 1) := h1_bound h1
          _ ≤ (2 / 3 : ℚ) * (2 / 3 : ℚ) ^ (n + 1) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (2 / 3 : ℚ) ^ (n + 2) := by ring
      · exact h2_bound h2
  exact hall m hm y

/-- **Pillar 1.5b — Non-Atomicity of Tao's `3`-Adic Measure on `ℤ₃`:**
For every `ε > 0`, there exists `m ≥ 1` such that every cylinder `y : Fin (3 ^ m)` has
measure `< ε`. -/
theorem tao_mu_nonatomic :
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧ ∀ y : Fin (3 ^ m), (taoMu m y : ℝ) < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  refine ⟨n + 1, by omega, fun y => ?_⟩
  have hq : taoMu (n + 1) y ≤ (2 / 3 : ℚ) ^ (n + 1) := (tao_mu_linf_exp_decay (by omega) y).2.2
  have hr : (taoMu (n + 1) y : ℝ) ≤ (2 / 3 : ℝ) ^ (n + 1) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hq
  have hbern : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      push_cast
      have h1 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
      calc (1 : ℝ) + ((k : ℝ) + 1) / 2
          ≤ (1 + (k : ℝ) / 2) * (3 / 2) := by linarith
        _ ≤ (3 / 2 : ℝ) ^ k * (3 / 2) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]
  have hgt : (1 : ℝ) / ε < (3 / 2 : ℝ) ^ (n + 1) := by
    have hb := hbern (n + 1)
    push_cast at hb
    have h2 : (1 : ℝ) / ε < (n : ℝ) / 2 := by
      have : 2 * (1 / ε) < (n : ℝ) := by simpa [div_eq_mul_inv] using hn
      linarith
    linarith
  have hinv : (2 / 3 : ℝ) ^ (n + 1) < ε := by
    have hprod : (2 / 3 : ℝ) ^ (n + 1) * (3 / 2 : ℝ) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : 1 < ε * (3 / 2 : ℝ) ^ (n + 1) := by
      have := mul_lt_mul_of_pos_left hgt hε
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
    nlinarith
  exact lt_of_le_of_lt hr hinv

/-! ### Exact Bijection `y ↔ ((2^a * y % 3^(m+1)) - 1) / 3` and `L^2` Contraction -/

private theorem pullback_bijection3 {m a : ℕ} (ha : a ∈ Finset.Icc 1 (ord3 (m + 1)))
    {R : Type*} [AddCommMonoid R] (g : Fin (3 ^ (m + 1)) → R) :
    (∑ y : Fin (3 ^ (m + 1)), if (2 ^ a * y.val) % 3 = 1 then g y else 0) =
      ∑ x : Fin (3 ^ m), g (pullbackImg3 m a x) := by
  simp only [Finset.mem_Icc] at ha
  have hm1 : 1 ≤ m + 1 := by omega
  have hord := (two_pow_ord3_modEq hm1).1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ => pullbackPre3 m a y) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    have hval := congrArg Fin.val heq
    dsimp [pullbackPre3] at hval
    have hm_z1 : (2 ^ a * y₁.val % 3 ^ (m + 1)) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hy₁
    have hm_z2 : (2 ^ a * y₂.val % 3 ^ (m + 1)) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hy₂
    have hmod_eq : 2 ^ a * y₁.val ≡ 2 ^ a * y₂.val [MOD 3 ^ (m + 1)] := by
      change 2 ^ a * y₁.val % 3 ^ (m + 1) = 2 ^ a * y₂.val % 3 ^ (m + 1)
      omega
    have hcop : Nat.Coprime (2 ^ a) (3 ^ (m + 1)) := (by decide : Nat.Coprime 2 3).pow _ _
    have hy_mod : y₁.val ≡ y₂.val [MOD 3 ^ (m + 1)] :=
      Nat.ModEq.cancel_left_of_coprime hcop.symm hmod_eq
    rw [Nat.ModEq, Nat.mod_eq_of_lt y₁.isLt, Nat.mod_eq_of_lt y₂.isLt] at hy_mod
    exact Fin.ext hy_mod
  · intro x _
    refine ⟨pullbackImg3 m a x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmul : 2 ^ a * (pullbackImg3 m a x).val ≡ 3 * x.val + 1 [MOD 3 ^ (m + 1)] := by
        dsimp [pullbackImg3]
        have h1 : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
            2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
          (Nat.mod_modEq _ _).mul_left _
        have hpow : 2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) =
            2 ^ ord3 (m + 1) * (3 * x.val + 1) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
        rw [hpow] at h1
        exact h1.trans (by simpa [one_mul] using hord.mul_right (3 * x.val + 1))
      have hmod3 : 2 ^ a * (pullbackImg3 m a x).val ≡ 3 * x.val + 1 [MOD 3] :=
        hmul.of_dvd (dvd_pow_self 3 (by omega))
      rw [Nat.ModEq] at hmod3
      omega
    · apply Fin.ext
      dsimp [pullbackPre3, pullbackImg3]
      have hmul : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
          3 * x.val + 1 [MOD 3 ^ (m + 1)] := by
        have h1 : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
            2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
          (Nat.mod_modEq _ _).mul_left _
        have hpow : 2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) =
            2 ^ ord3 (m + 1) * (3 * x.val + 1) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
        rw [hpow] at h1
        exact h1.trans (by simpa [one_mul] using hord.mul_right (3 * x.val + 1))
      have hx3 : 3 * x.val + 1 < 3 ^ (m + 1) := by have := x.isLt; rw [pow_succ]; omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx3] at hmul
      rw [hmul]
      omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    congr 1
    apply Fin.ext
    dsimp [pullbackImg3, pullbackPre3]
    have hm_z : (2 ^ a * y.val % 3 ^ (m + 1)) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hy
    have hz_eq : 3 * ((2 ^ a * y.val % 3 ^ (m + 1) - 1) / 3) + 1 =
        2 ^ a * y.val % 3 ^ (m + 1) := by omega
    rw [hz_eq]
    have h1 : 2 ^ (ord3 (m + 1) - a) * (2 ^ a * y.val % 3 ^ (m + 1)) ≡
        2 ^ (ord3 (m + 1) - a) * (2 ^ a * y.val) [MOD 3 ^ (m + 1)] :=
      (Nat.mod_modEq _ _).mul_left _
    have hpow : 2 ^ (ord3 (m + 1) - a) * (2 ^ a * y.val) = 2 ^ ord3 (m + 1) * y.val := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha.2]
    rw [hpow] at h1
    have h2 : 2 ^ ord3 (m + 1) * y.val ≡ y.val [MOD 3 ^ (m + 1)] := by
      simpa [one_mul] using hord.mul_right y.val
    have hfin := h1.trans h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] at hfin
    exact hfin.symm

private theorem pullbackPre3_pullbackImg3 {m a : ℕ} (ha : a ∈ Finset.Icc 1 (ord3 (m + 1)))
    (x : Fin (3 ^ m)) :
    pullbackPre3 m a (pullbackImg3 m a x) = x := by
  simp only [Finset.mem_Icc] at ha
  have hm1 : 1 ≤ m + 1 := by omega
  have hord := (two_pow_ord3_modEq hm1).1
  apply Fin.ext
  dsimp [pullbackPre3, pullbackImg3]
  have h1 : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
      2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
    (Nat.mod_modEq _ _).mul_left _
  have hpow : 2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) =
      2 ^ ord3 (m + 1) * (3 * x.val + 1) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
  rw [hpow] at h1
  have hmul : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
      3 * x.val + 1 [MOD 3 ^ (m + 1)] :=
    h1.trans (by simpa [one_mul] using hord.mul_right (3 * x.val + 1))
  have hx3 : 3 * x.val + 1 < 3 ^ (m + 1) := by have := x.isLt; rw [pow_succ]; omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx3] at hmul
  rw [hmul]
  omega

/-- **Pillar 1.6a — Exact One-Step `L^2` Contraction (`5 / 9`):**
For every `m ≥ 1`, `∑ y : Fin (3 ^ (m + 1)), (taoMu (m + 1) y) ^ 2 ≤ (5 / 9) * ∑ x : Fin (3 ^ m), (taoMu m x) ^ 2`. -/
theorem tao_mu_l2_step_contraction {m : ℕ} (hm : 1 ≤ m) :
    ∑ y : Fin (3 ^ (m + 1)), (taoMu (m + 1) y) ^ 2 ≤
      (5 / 9 : ℚ) * ∑ x : Fin (3 ^ m), (taoMu m x) ^ 2 := by
  have hpt : ∀ y : Fin (3 ^ (m + 1)),
      (taoMu (m + 1) y) ^ 2 ≤
        (if y.val % 3 = 0 then 0 else if y.val % 3 = 1 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) *
          ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
            if (2 ^ a * y.val) % 3 = 1 then
              stepW3 (m + 1) a * (taoMu m (pullbackPre3 m a y)) ^ 2
            else 0 := by
    intro y
    by_cases h0 : y.val % 3 = 0
    · rw [(tao_mu_exact_pullback_identity hm y).1 (Nat.dvd_of_mod_eq_zero h0)]
      simp [h0]
    · have hndvd : ¬ (3 ∣ y.val) := by omega
      have hy_eq : taoMu (m + 1) y =
          ∑ a ∈ (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1),
            stepW3 (m + 1) a * taoMu m (pullbackPre3 m a y) := by
        rw [(tao_mu_exact_pullback_identity hm y).2 hndvd, Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · unfold stepW3 pullbackPre3; rw [mul_div_right_comm]
        · simp
      have hcs := weighted_sq_le
        ((Finset.Icc 1 (ord3 (m + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1))
        (fun a => stepW3 (m + 1) a)
        (fun a => taoMu m (pullbackPre3 m a y))
        (fun a _ => div_nonneg (by positivity) (denom_ord3_pos (m + 1)).le)
      have hsum_w :
          ∑ a ∈ (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1),
            stepW3 (m + 1) a =
            if y.val % 3 = 1 then (1 / 3 : ℚ) else (2 / 3 : ℚ) := by
        have hy12 : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
        rcases hy12 with h1 | h2
        · simp only [h1, ↓reduceIte]
          have hfilt :
              (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1) =
                (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => a % 2 = 0) := by
            ext a; simp only [Finset.mem_filter, two_pow_mul_mod_three_eq_one_iff, h1]; simp
          rw [hfilt]
          simpa [stepW3] using sum_stepW3_mod2 m 0 (by decide)
        · simp only [h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          have hfilt :
              (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1) =
                (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => a % 2 = 1) := by
            ext a; simp only [Finset.mem_filter, two_pow_mul_mod_three_eq_one_iff, h2]; simp
          rw [hfilt]
          simpa [stepW3] using sum_stepW3_mod2 m 1 (by decide)
      rw [hy_eq, ← hsum_w, ← Finset.sum_filter]
      simp only [h0, ↓reduceIte]
      exact hcs
  calc ∑ y : Fin (3 ^ (m + 1)), (taoMu (m + 1) y) ^ 2
      ≤ ∑ y : Fin (3 ^ (m + 1)),
          (if y.val % 3 = 0 then 0 else if y.val % 3 = 1 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) *
            ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
              if (2 ^ a * y.val) % 3 = 1 then
                stepW3 (m + 1) a * (taoMu m (pullbackPre3 m a y)) ^ 2
              else 0 := Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW3 (m + 1) a *
            (∑ y : Fin (3 ^ (m + 1)),
              if (2 ^ a * y.val) % 3 = 1 then (taoMu m (pullbackPre3 m a y)) ^ 2 else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hcond : (2 ^ a * y.val) % 3 = 1
        · simp only [hcond, ↓reduceIte]
          have hpair := (two_pow_mul_mod_three_eq_one_iff a y.val).mp hcond
          rcases hpair with ⟨hy1, ha0⟩ | ⟨hy2, ha1⟩
          · simp [hy1, ha0, mul_assoc]
          · have ha0 : a % 2 ≠ 0 := by omega
            simp [hy2, ha0, mul_assoc]
        · simp [hcond]
    _ = ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW3 (m + 1) a *
            (∑ x : Fin (3 ^ m), (taoMu m x) ^ 2) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        congr 1
        rw [pullback_bijection3 ha (fun y => (taoMu m (pullbackPre3 m a y)) ^ 2)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pullbackPre3_pullbackImg3 ha]
    _ = (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW3 (m + 1) a) *
          (∑ x : Fin (3 ^ m), (taoMu m x) ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = (5 / 9 : ℚ) * ∑ x : Fin (3 ^ m), (taoMu m x) ^ 2 := by
        congr 1
        have hsplit :
            ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
              (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW3 (m + 1) a =
            (1 / 3 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => a % 2 = 0),
                stepW3 (m + 1) a) +
            (2 / 3 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => a % 2 = 1),
                stepW3 (m + 1) a) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
        rw [hsplit]
        have hev := sum_stepW3_mod2 m 0 (by decide)
        have hod := sum_stepW3_mod2 m 1 (by decide)
        unfold stepW3 at *
        rw [hev, hod]
        norm_num

/-- **Pillar 1.6b — Exponential `L^2` (Collision-Probability) Decay for All `m ≥ 1`:**
For every `m ≥ 1`, `∑ y : Fin (3 ^ m), (taoMu m y) ^ 2 ≤ (5 / 9 : ℚ) ^ m`. -/
theorem tao_mu_l2_exp_decay {m : ℕ} (hm : 1 ≤ m) :
    ∑ y : Fin (3 ^ m), (taoMu m y) ^ 2 ≤ (5 / 9 : ℚ) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero =>
    have h1 : taoMu 1 = fun y => if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
      unfold taoMu; exact syrMarkovStep_one_eq _ (delta_one_sum 1)
    rw [h1]
    change ∑ y : Fin 3, (if y.val = 0 then (0 : ℚ) else if y.val = 1 then 1 / 3 else 2 / 3) ^ 2 ≤ (5 / 9 : ℚ) ^ 1
    rw [Fin.sum_univ_three]
    norm_num
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    calc ∑ y : Fin (3 ^ (k + 2)), (taoMu (k + 2) y) ^ 2
        ≤ (5 / 9 : ℚ) * ∑ x : Fin (3 ^ (k + 1)), (taoMu (k + 1) x) ^ 2 :=
          tao_mu_l2_step_contraction hk1
      _ ≤ (5 / 9 : ℚ) * (5 / 9 : ℚ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (ih hk1) (by norm_num)
      _ = (5 / 9 : ℚ) ^ (k + 2) := by ring

end Pillar1ThreeAdicMeasure

/-!
===============================================================================
PILLAR 2: EXACT FOURIER TRANSFORM `\widehat{μ}_m(ξ)` ON `ℤ / 3^m ℤ`,
TAO (2022) EQ. (6.1) RECURSION, PARSEVAL IDENTITY & SPECTRAL GAP
===============================================================================
-/

section Pillar2ThreeAdicFourier

/-- Standard additive character `e_{3^m}(k) = exp(2πi k / 3^m)` on `ℤ / 3^m ℤ`. -/
noncomputable def e3 (m : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ))

/-- Explicit modular inverse of `2^a` modulo `3^m`: `inv2 m a = ((3^m + 1) / 2) ^ a`. -/
def inv2 (m a : ℕ) : ℕ := ((3 ^ m + 1) / 2) ^ a

/-- Exact finite Fourier transform `\widehat{μ}_m(ξ)` of Tao's measure `taoMu m` on `ℤ / 3^m ℤ`. -/
noncomputable def fourierMu (m : ℕ) (ξ : ℕ) : ℂ :=
  ∑ y : Fin (3 ^ m), (taoMu m y : ℂ) * e3 m (ξ * y.val)

private theorem e3_zero (m : ℕ) : e3 m 0 = 1 := by
  unfold e3; simp

private theorem e3_add (m a b : ℕ) : e3 m (a + b) = e3 m a * e3 m b := by
  unfold e3
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem e3_mul_pow (m a b : ℕ) : e3 m (a * b) = (e3 m b) ^ a := by
  induction a with
  | zero => simp [e3_zero]
  | succ a ih =>
    rw [Nat.succ_mul, e3_add, ih, pow_succ]

private theorem e3_pow_period (m k : ℕ) : e3 m (k * 3 ^ m) = 1 := by
  unfold e3
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have harg : 2 * Real.pi * Complex.I * ((k * 3 ^ m : ℕ) : ℂ) / (3 ^ m : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [h3ne]
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem e3_modEq {m a b : ℕ} (h : a ≡ b [MOD 3 ^ m]) : e3 m a = e3 m b := by
  have hmod : ∀ n : ℕ, e3 m n = e3 m (n % 3 ^ m) := by
    intro n
    have hdiv := Nat.mod_add_div n (3 ^ m)
    conv_lhs => rw [← hdiv, mul_comm (3 ^ m) (n / 3 ^ m)]
    rw [e3_add, e3_pow_period, mul_one]
  rw [hmod a, hmod b, h]

private theorem e3_succ_three_mul (m k : ℕ) : e3 (m + 1) (3 * k) = e3 m k := by
  unfold e3
  congr 1
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast
  rw [pow_succ]
  field_simp [h3ne]

private theorem norm_e3 (m k : ℕ) : ‖e3 m k‖ = 1 := by
  unfold e3
  have harg :
      2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ) =
        ((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem e3_eq_one_iff (m k : ℕ) : e3 m k = 1 ↔ 3 ^ m ∣ k := by
  constructor
  · intro h
    have hre : (e3 m k).re = 1 := by rw [h]; simp
    have harg :
        e3 m k = Complex.exp (((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      unfold e3; congr 1; push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re] at hre
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hre
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
    have h3ne : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hkeq : (k : ℝ) = (n : ℝ) * (3 ^ m : ℝ) := by
      have h1 : (2 * Real.pi) * ((k : ℝ) / (3 ^ m : ℝ)) = (2 * Real.pi) * (n : ℝ) := by
        calc (2 * Real.pi) * ((k : ℝ) / (3 ^ m : ℝ))
            = 2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) := by ring
          _ = (n : ℝ) * (2 * Real.pi) := hn.symm
          _ = (2 * Real.pi) * (n : ℝ) := by ring
      have h2 := mul_left_cancel₀ hpi h1
      exact (div_eq_iff h3ne).mp h2
    have hkz : (k : ℤ) = n * (3 ^ m : ℤ) := by exact_mod_cast hkeq
    have hn_nonneg : 0 ≤ n := by
      by_contra hlt
      have hlt' : n < 0 := not_le.mp hlt
      have h3p : (0 : ℤ) < 3 ^ m := by positivity
      nlinarith
    lift n to ℕ using hn_nonneg
    have hkn : k = n * 3 ^ m := by exact_mod_cast hkz
    exact ⟨n, by linarith⟩
  · rintro ⟨q, rfl⟩
    rw [mul_comm]
    exact e3_pow_period m q

private theorem inv2_mul_two_modEq (m a : ℕ) : 2 ^ a * inv2 m a ≡ 1 [MOD 3 ^ m] := by
  unfold inv2
  rw [← mul_pow]
  have hodd : 3 ^ m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hbase : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  rw [hbase]
  have h1 : 3 ^ m + 1 ≡ 1 [MOD 3 ^ m] := by
    simp [Nat.ModEq]
  simpa [one_pow] using h1.pow a

private theorem inv2_modEq_two_pow_sub {m a : ℕ} (hm : 1 ≤ m)
    (ha : a ∈ Finset.Icc 1 (ord3 m)) :
    inv2 m a ≡ 2 ^ (ord3 m - a) [MOD 3 ^ m] := by
  simp only [Finset.mem_Icc] at ha
  have h1 : 2 ^ a * inv2 m a ≡ 1 [MOD 3 ^ m] := inv2_mul_two_modEq m a
  have h2 : 2 ^ a * 2 ^ (ord3 m - a) ≡ 1 [MOD 3 ^ m] := by
    rw [← pow_add, Nat.add_sub_of_le ha.2]
    exact (two_pow_ord3_modEq hm).1
  have hcop : Nat.Coprime (2 ^ a) (3 ^ m) := (by decide : Nat.Coprime 2 3).pow _ _
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h1.trans h2.symm)

/-- **Pillar 2.1 — Fourier Projection Compatibility & Normalization:**
For every `m ≥ 1` and `ξ : ℕ`, `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ` and
`fourierMu m 0 = 1`. -/
theorem tao_fourier_projection_compatibility {m : ℕ} (hm : 1 ≤ m) (ξ : ℕ) :
    fourierMu (m + 1) (3 * ξ) = fourierMu m ξ ∧ fourierMu m 0 = 1 := by
  constructor
  · unfold fourierMu
    rw [sum_fin_pow_succ 3 m (by decide)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he_eq : ∀ q : Fin 3,
        e3 (m + 1) (3 * ξ * (r.val + q.val * 3 ^ m)) = e3 m (ξ * r.val) := by
      intro q
      rw [mul_assoc, e3_succ_three_mul]
      apply e3_modEq
      have hmod : ξ * (r.val + q.val * 3 ^ m) = ξ * r.val + (ξ * q.val) * 3 ^ m := by ring
      rw [hmod]
      exact (Nat.ModEq.add_left (ξ * r.val) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))).trans
        (by simp [Nat.ModEq])
    simp_rw [he_eq, ← Finset.sum_mul, Fin.sum_univ_three]
    have hproj := tao_mu_projective_consistency hm r
    have hprojC :
        (taoMu (m + 1) ⟨r.val + 0 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : ℂ) +
        (taoMu (m + 1) ⟨r.val + 1 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : ℂ) +
        (taoMu (m + 1) ⟨r.val + 2 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : ℂ) =
        (taoMu m r : ℂ) := by
      have h0 : (⟨r.val + 0 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : Fin (3 ^ (m + 1))) =
          ⟨r.val, by have := r.isLt; rw [pow_succ]; omega⟩ := by apply Fin.ext; simp
      have h1 : (⟨r.val + 1 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : Fin (3 ^ (m + 1))) =
          ⟨r.val + 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ := by apply Fin.ext; simp
      rw [h0, h1]
      exact_mod_cast hproj
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hprojC]
  · unfold fourierMu
    simp_rw [zero_mul, e3_zero, mul_one]
    have hsum := (tao_mu_prob_dist hm).2
    exact_mod_cast hsum

/-- **Pillar 2.2 — Exact Tao (2022) Equation (6.1) Fourier Recursion:**
For every `m ≥ 1` and every `ξ : ℕ`:
`fourierMu (m + 1) ξ = (1 / (2 ^ ord3 (m + 1) - 1)) * ∑ a ∈ Icc 1 (ord3 (m + 1)), 2 ^ (ord3 (m + 1) - a) * e3 (m + 1) (inv2 (m + 1) a * ξ) * fourierMu m (inv2 (m + 1) a * ξ)`. -/
theorem tao_fourier_recursion {m : ℕ} (hm : 1 ≤ m) (ξ : ℕ) :
    fourierMu (m + 1) ξ =
      (1 / ((2 : ℂ) ^ ord3 (m + 1) - 1)) *
        ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          (2 : ℂ) ^ (ord3 (m + 1) - a) *
            e3 (m + 1) (inv2 (m + 1) a * ξ) *
            fourierMu m (inv2 (m + 1) a * ξ) := by
  have hm1 : 1 ≤ m + 1 := by omega
  unfold fourierMu
  have hterm : ∀ y : Fin (3 ^ (m + 1)),
      (taoMu (m + 1) y : ℂ) * e3 (m + 1) (ξ * y.val) =
        (1 / ((2 : ℂ) ^ ord3 (m + 1) - 1)) *
          ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
            (2 : ℂ) ^ (ord3 (m + 1) - a) *
              (if (2 ^ a * y.val) % 3 = 1 then
                (taoMu m (pullbackPre3 m a y) : ℂ) * e3 (m + 1) (ξ * y.val)
              else 0) := by
    intro y
    by_cases h3 : 3 ∣ y.val
    · rw [(tao_mu_exact_pullback_identity hm y).1 h3]
      simp only [Rat.cast_zero, zero_mul]
      symm
      rw [Finset.sum_eq_zero, mul_zero]
      intro a _
      have h0 : (2 ^ a * y.val) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3 _)
      simp [h0]
    · rw [(tao_mu_exact_pullback_identity hm y).2 h3]
      push_cast
      rw [div_eq_mul_inv, mul_comm _ (((2 : ℂ) ^ ord3 (m + 1) - 1)⁻¹), mul_assoc, one_div]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · unfold pullbackPre3; push_cast; ring
      · simp
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_sum, pullback_bijection3 (R := ℂ) ha
    (fun y => (taoMu m (pullbackPre3 m a y) : ℂ) * e3 (m + 1) (ξ * y.val)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pullbackPre3_pullbackImg3 ha]
  have he_img :
      e3 (m + 1) (ξ * (pullbackImg3 m a x).val) =
        e3 (m + 1) (inv2 (m + 1) a * ξ) * e3 m (inv2 (m + 1) a * ξ * x.val) := by
    have hinv := inv2_modEq_two_pow_sub hm1 ha
    have hmod1 : ξ * (pullbackImg3 m a x).val ≡
        inv2 (m + 1) a * ξ * (3 * x.val + 1) [MOD 3 ^ (m + 1)] := by
      dsimp [pullbackImg3]
      have h1 : ξ * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
          ξ * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
        (Nat.mod_modEq _ _).mul_left ξ
      have h2 : ξ * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) =
          2 ^ (ord3 (m + 1) - a) * (ξ * (3 * x.val + 1)) := by ring
      have h3 : 2 ^ (ord3 (m + 1) - a) * (ξ * (3 * x.val + 1)) ≡
          inv2 (m + 1) a * (ξ * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
        hinv.symm.mul_right _
      have h4 : inv2 (m + 1) a * (ξ * (3 * x.val + 1)) =
          inv2 (m + 1) a * ξ * (3 * x.val + 1) := by ring
      rw [h2] at h1
      rw [h4] at h3
      exact h1.trans h3
    rw [e3_modEq hmod1]
    have hsplit : inv2 (m + 1) a * ξ * (3 * x.val + 1) =
        inv2 (m + 1) a * ξ + 3 * (inv2 (m + 1) a * ξ * x.val) := by ring
    rw [hsplit, e3_add, e3_succ_three_mul]
  rw [he_img]
  ring

/-! ### Exact Orthogonality, Parseval Identity, Exponential Decay & Spectral Gap -/

private theorem conj_e3 (m k : ℕ) :
    starRingEnd ℂ (e3 m k) =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ))) := by
  unfold e3
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat,
    map_pow]
  ring

private theorem e3_orthogonality (m : ℕ) (y₁ y₂ : Fin (3 ^ m)) :
    ∑ ξ ∈ Finset.range (3 ^ m),
      e3 m (ξ * y₁.val) * starRingEnd ℂ (e3 m (ξ * y₂.val)) =
      if y₁ = y₂ then (3 ^ m : ℂ) else 0 := by
  set ζ : ℂ := e3 m y₁.val * starRingEnd ℂ (e3 m y₂.val)
  have hterm : ∀ ξ : ℕ,
      e3 m (ξ * y₁.val) * starRingEnd ℂ (e3 m (ξ * y₂.val)) = ζ ^ ξ := by
    intro ξ
    rw [e3_mul_pow, e3_mul_pow, map_pow, ← mul_pow]
  simp_rw [hterm]
  by_cases heq : y₁ = y₂
  · subst heq
    have hζ : ζ = 1 := by
      dsimp [ζ]
      rw [conj_e3]
      unfold e3
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp [hζ]
  · simp only [heq, ↓reduceIte]
    have hζ_pow : ζ ^ (3 ^ m) = 1 := by
      dsimp [ζ]
      rw [mul_pow, ← e3_mul_pow, ← map_pow, ← e3_mul_pow, mul_comm (3 ^ m), mul_comm (3 ^ m),
          e3_pow_period, e3_pow_period, map_one, one_mul]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have he3_eq : e3 m y₁.val = e3 m y₂.val := by
        have hmul : e3 m y₁.val * starRingEnd ℂ (e3 m y₂.val) = 1 := h1
        have hinv : starRingEnd ℂ (e3 m y₂.val) * e3 m y₂.val = 1 := by
          rw [mul_comm, conj_e3]; unfold e3; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        calc e3 m y₁.val
            = e3 m y₁.val * (starRingEnd ℂ (e3 m y₂.val) * e3 m y₂.val) := by rw [hinv, mul_one]
          _ = (e3 m y₁.val * starRingEnd ℂ (e3 m y₂.val)) * e3 m y₂.val := by rw [mul_assoc]
          _ = e3 m y₂.val := by rw [hmul, one_mul]
      rcases le_total y₁.val y₂.val with hle | hle
      · have hdiff : e3 m (y₂.val - y₁.val) = 1 := by
          have hadd : e3 m y₁.val * e3 m (y₂.val - y₁.val) = e3 m y₁.val := by
            rw [← e3_add, Nat.add_sub_of_le hle, he3_eq]
          have hne0 : e3 m y₁.val ≠ 0 := Complex.exp_ne_zero _
          exact mul_left_cancel₀ hne0 (by simpa [mul_one] using hadd)
        have hdvd := (e3_eq_one_iff m (y₂.val - y₁.val)).mp hdiff
        have hlt : y₂.val - y₁.val < 3 ^ m := by have := y₂.isLt; omega
        have h0 : y₂.val - y₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact heq (Fin.ext (by omega))
      · have hdiff : e3 m (y₁.val - y₂.val) = 1 := by
          have hadd : e3 m y₂.val * e3 m (y₁.val - y₂.val) = e3 m y₂.val := by
            rw [← e3_add, Nat.add_sub_of_le hle, he3_eq]
          have hne0 : e3 m y₂.val ≠ 0 := Complex.exp_ne_zero _
          exact mul_left_cancel₀ hne0 (by simpa [mul_one] using hadd)
        have hdvd := (e3_eq_one_iff m (y₁.val - y₂.val)).mp hdiff
        have hlt : y₁.val - y₂.val < 3 ^ m := by have := y₁.isLt; omega
        have h0 : y₁.val - y₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact heq (Fin.ext (by omega))
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

/-- **Pillar 2.3a — Exact Finite Parseval Identity & Exponential Spectral Decay on `ℤ / 3^m ℤ`:**
For every `m ≥ 1`:
1. `∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 = (3 ^ m : ℝ) * ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2`,
2. `∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 ≤ (5 / 3 : ℝ) ^ m`. -/
theorem tao_fourier_parseval_and_exp_decay {m : ℕ} (hm : 1 ≤ m) :
    (∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 =
      (3 ^ m : ℝ) * ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2) ∧
    (∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 ≤ (5 / 3 : ℝ) ^ m) := by
  have hparseval :
      ∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 =
        (3 ^ m : ℝ) * ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp_rw [hnorm_sq]
    unfold fourierMu
    have hexp :
        ∑ ξ ∈ Finset.range (3 ^ m),
          (∑ y₁ : Fin (3 ^ m), (taoMu m y₁ : ℂ) * e3 m (ξ * y₁.val)) *
            starRingEnd ℂ (∑ y₂ : Fin (3 ^ m), (taoMu m y₂ : ℂ) * e3 m (ξ * y₂.val)) =
        ∑ y₁ : Fin (3 ^ m), ∑ y₂ : Fin (3 ^ m),
          (taoMu m y₁ : ℂ) * (taoMu m y₂ : ℂ) *
            (∑ ξ ∈ Finset.range (3 ^ m),
              e3 m (ξ * y₁.val) * starRingEnd ℂ (e3 m (ξ * y₂.val))) := by
      have hconj_rat : ∀ q : ℚ, starRingEnd ℂ (q : ℂ) = (q : ℂ) := by
        intro q
        have h : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
        rw [h, Complex.conj_ofReal]
      simp_rw [map_sum, map_mul, hconj_rat, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      refine Finset.sum_congr rfl fun ξ _ => ?_
      ring
    rw [hexp]
    simp_rw [e3_orthogonality]
    have hdiag : ∀ y₁ : Fin (3 ^ m),
        (∑ y₂ : Fin (3 ^ m), (taoMu m y₁ : ℂ) * (taoMu m y₂ : ℂ) *
          if y₁ = y₂ then (3 ^ m : ℂ) else 0) =
        (3 ^ m : ℂ) * (taoMu m y₁ : ℂ) ^ 2 := by
      intro y₁
      rw [Finset.sum_eq_single y₁]
      · simp only [↓reduceIte]; ring
      · intro y₂ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ y₁) h
    simp_rw [hdiag, ← Finset.mul_sum]
  refine ⟨hparseval, ?_⟩
  rw [hparseval]
  have hl2 : (∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2) ≤ (5 / 9 : ℝ) ^ m := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (tao_mu_l2_exp_decay hm)
  calc (3 ^ m : ℝ) * ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2
      ≤ (3 ^ m : ℝ) * (5 / 9 : ℝ) ^ m := mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = (5 / 3 : ℝ) ^ m := by
        rw [← mul_pow]
        norm_num

/-- **Pillar 2.3b — Chebyshev Exponential Frequency-Concentration Bound:**
For every `m ≥ 1` and every `ε > 0`, the fraction of frequencies `ξ ∈ Finset.range (3 ^ m)`
satisfying `‖fourierMu m ξ‖ ≥ ε` is at most `(1 / ε ^ 2) * (5 / 9 : ℝ) ^ m`. -/
theorem tao_fourier_large_set_exp_small {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (((Finset.range (3 ^ m)).filter (fun ξ => ε ≤ ‖fourierMu m ξ‖)).card : ℝ) / (3 ^ m : ℝ) ≤
      (1 / ε ^ 2) * (5 / 9 : ℝ) ^ m := by
  set S := (Finset.range (3 ^ m)).filter (fun ξ => ε ≤ ‖fourierMu m ξ‖)
  have h1 : (S.card : ℝ) * ε ^ 2 ≤ ∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 := by
    calc (S.card : ℝ) * ε ^ 2
        = ∑ _ξ ∈ S, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ S, ‖fourierMu m ξ‖ ^ 2 := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          have hge : ε ≤ ‖fourierMu m ξ‖ := (Finset.mem_filter.mp hξ).2
          nlinarith
      _ ≤ ∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h2 : (S.card : ℝ) * ε ^ 2 ≤ (5 / 3 : ℝ) ^ m :=
    le_trans h1 (tao_fourier_parseval_and_exp_decay hm).2
  have h3pos : (0 : ℝ) < (3 ^ m : ℝ) := by positivity
  have hε2pos : (0 : ℝ) < ε ^ 2 := by positivity
  rw [div_le_iff₀ h3pos]
  have hmul : (1 / ε ^ 2) * (5 / 9 : ℝ) ^ m * (3 ^ m : ℝ) = ((5 / 3 : ℝ) ^ m) / ε ^ 2 := by
    rw [mul_assoc, ← mul_pow]
    norm_num
    ring
  rw [hmul, le_div_iff₀ hε2pos]
  exact h2

private theorem taoMu_one_two_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < taoMu m ⟨1, by
        have : 3 ≤ 3 ^ m := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
        omega⟩ ∧
    0 < taoMu m ⟨2, by
        have : 3 ≤ 3 ^ m := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
        omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero =>
    have h1 : taoMu 1 = fun y => if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
      unfold taoMu; exact syrMarkovStep_one_eq _ (delta_one_sum 1)
    rw [h1]
    constructor <;> norm_num
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have h1_prev := (ih hk1).1
    have hord_ge : 2 ≤ ord3 (k + 2) := ord3_ge_two (k + 2)
    have hpow_ge : 9 ≤ 3 ^ (k + 2) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_prev : 3 ≤ 3 ^ (k + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hnonneg : ∀ x : Fin (3 ^ (k + 1)), 0 ≤ taoMu (k + 1) x := (tao_mu_prob_dist hk1).1
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ ord3 (k + 2) - 1 := denom_ord3_pos (k + 2)
    constructor
    · rw [(tao_mu_exact_pullback_identity hk1 ⟨1, by omega⟩).2 (by change ¬ (3 ∣ 1); decide)]
      apply div_pos _ hden_pos
      have hterm_pos :
          0 < (if (2 ^ 2 * 1) % 3 = 1 then
                (2 : ℚ) ^ (ord3 (k + 2) - 2) *
                  taoMu (k + 1) ⟨((2 ^ 2 * 1 % 3 ^ (k + 2)) - 1) / 3,
                    mod_sub_one_div_lt 3 (k + 1) (2 ^ 2 * 1) (by decide)⟩
              else 0) := by
        have hmod : 4 % 3 ^ (k + 2) = 4 := Nat.mod_eq_of_lt (by omega)
        simp only [show (2 ^ 2 * 1) % 3 = 1 by decide, ↓reduceIte]
        have hidx : (⟨((2 ^ 2 * 1 % 3 ^ (k + 2)) - 1) / 3,
            mod_sub_one_div_lt 3 (k + 1) (2 ^ 2 * 1) (by decide)⟩ : Fin (3 ^ (k + 1))) =
            ⟨1, by omega⟩ := by apply Fin.ext; dsimp; rw [hmod]
        rw [hidx]
        exact mul_pos (by positivity) h1_prev
      have hmem : (2 : ℕ) ∈ Finset.Icc 1 (ord3 (k + 2)) := by
        simp only [Finset.mem_Icc]; omega
      calc (0 : ℚ) < _ := hterm_pos
        _ ≤ _ := Finset.single_le_sum (f := fun a =>
              if (2 ^ a * 1) % 3 = 1 then
                (2 : ℚ) ^ (ord3 (k + 2) - a) *
                  taoMu (k + 1) ⟨((2 ^ a * 1 % 3 ^ (k + 2)) - 1) / 3,
                    mod_sub_one_div_lt 3 (k + 1) (2 ^ a * 1) (by decide)⟩
              else 0)
            (fun a _ => by split_ifs; exact mul_nonneg (by positivity) (hnonneg _); exact le_rfl)
            hmem
    · rw [(tao_mu_exact_pullback_identity hk1 ⟨2, by omega⟩).2 (by change ¬ (3 ∣ 2); decide)]
      apply div_pos _ hden_pos
      have hterm_pos :
          0 < (if (2 ^ 1 * 2) % 3 = 1 then
                (2 : ℚ) ^ (ord3 (k + 2) - 1) *
                  taoMu (k + 1) ⟨((2 ^ 1 * 2 % 3 ^ (k + 2)) - 1) / 3,
                    mod_sub_one_div_lt 3 (k + 1) (2 ^ 1 * 2) (by decide)⟩
              else 0) := by
        have hmod : 4 % 3 ^ (k + 2) = 4 := Nat.mod_eq_of_lt (by omega)
        simp only [show (2 ^ 1 * 2) % 3 = 1 by decide, ↓reduceIte]
        have hidx : (⟨((2 ^ 1 * 2 % 3 ^ (k + 2)) - 1) / 3,
            mod_sub_one_div_lt 3 (k + 1) (2 ^ 1 * 2) (by decide)⟩ : Fin (3 ^ (k + 1))) =
            ⟨1, by omega⟩ := by apply Fin.ext; dsimp; rw [hmod]
        rw [hidx]
        exact mul_pos (by positivity) h1_prev
      have hmem : (1 : ℕ) ∈ Finset.Icc 1 (ord3 (k + 2)) := by
        simp only [Finset.mem_Icc]; omega
      calc (0 : ℚ) < _ := hterm_pos
        _ ≤ _ := Finset.single_le_sum (f := fun a =>
              if (2 ^ a * 2) % 3 = 1 then
                (2 : ℚ) ^ (ord3 (k + 2) - a) *
                  taoMu (k + 1) ⟨((2 ^ a * 2 % 3 ^ (k + 2)) - 1) / 3,
                    mod_sub_one_div_lt 3 (k + 1) (2 ^ a * 2) (by decide)⟩
              else 0)
            (fun a _ => by split_ifs; exact mul_nonneg (by positivity) (hnonneg _); exact le_rfl)
            hmem

/-- **Pillar 2.4 — Exact `m = 1` Squared Fourier Norms & Universal Strict Spectral Gap:**
1. `‖fourierMu 1 1‖ ^ 2 = 1 / 3` and `‖fourierMu 1 2‖ ^ 2 = 1 / 3`.
2. For every `m ≥ 1` and every `ξ : ℕ` with `¬ (3 ^ m ∣ ξ)`, `‖fourierMu m ξ‖ < 1`. -/
theorem tao_fourier_mod_3_exact_and_spectral_gap :
    (‖fourierMu 1 1‖ ^ 2 = (1 / 3 : ℝ) ∧ ‖fourierMu 1 2‖ ^ 2 = (1 / 3 : ℝ)) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ^ m ∣ ξ) → ‖fourierMu m ξ‖ < 1) := by
  constructor
  · have hmu1 : taoMu 1 = fun y => if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
      unfold taoMu; exact syrMarkovStep_one_eq _ (delta_one_sum 1)
    set ω : ℂ := e3 1 1
    have hω3 : ω ^ 3 = 1 := by
      dsimp [ω]; rw [← e3_mul_pow, mul_one]; simpa using e3_pow_period 1 1
    have hω_ne : ω ≠ 1 := by
      intro h; have := (e3_eq_one_iff 1 1).mp h; omega
    have hcyc : 1 + ω + ω ^ 2 = 0 := by
      have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
    have hconj_ω : starRingEnd ℂ ω = ω ^ 2 := by
      have hmul : ω * starRingEnd ℂ ω = 1 := by
        dsimp [ω]; rw [conj_e3]; unfold e3; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hmul2 : ω * ω ^ 2 = 1 := by linear_combination hω3
      have hne0 : ω ≠ 0 := Complex.exp_ne_zero _
      exact mul_left_cancel₀ hne0 (hmul.trans hmul2.symm)
    have hf1 : fourierMu 1 1 = (1 / 3 : ℂ) * ω + (2 / 3 : ℂ) * ω ^ 2 := by
      unfold fourierMu
      rw [hmu1]
      change ∑ y : Fin 3, ((if y.val = 0 then (0 : ℚ) else if y.val = 1 then 1 / 3 else 2 / 3 : ℚ) : ℂ) * e3 1 (1 * y.val) = _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, ↓reduceIte,
        OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul, zero_add]
      have h2 : e3 1 2 = ω ^ 2 := by
        dsimp [ω]; rw [← e3_mul_pow, mul_one]
      rw [h2]
      push_cast
      rfl
    have hf2 : fourierMu 1 2 = (1 / 3 : ℂ) * ω ^ 2 + (2 / 3 : ℂ) * ω := by
      unfold fourierMu
      rw [hmu1]
      change ∑ y : Fin 3, ((if y.val = 0 then (0 : ℚ) else if y.val = 1 then 1 / 3 else 2 / 3 : ℚ) : ℂ) * e3 1 (2 * y.val) = _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, ↓reduceIte,
        OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul, zero_add]
      have h2 : e3 1 2 = ω ^ 2 := by
        dsimp [ω]; rw [← e3_mul_pow, mul_one]
      have h4 : e3 1 4 = ω := by
        dsimp [ω]; exact e3_modEq (by decide : 4 ≡ 1 [MOD 3 ^ 1])
      rw [h2, show (2 * 2 : ℕ) = 4 by rfl, h4]
      push_cast
      rfl
    have hnorm1 : ‖fourierMu 1 1‖ ^ 2 = (1 / 3 : ℝ) := by
      apply Complex.ofReal_injective
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hf1]
      simp only [map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat, hconj_ω]
      push_cast
      linear_combination (2 / 9 : ℂ) * hcyc + (5 / 9 + 4 / 9 * ω ^ 3 + 2 / 9 * ω ^ 2 + 2 / 9 * ω) * hω3
    have hnorm2 : ‖fourierMu 1 2‖ ^ 2 = (1 / 3 : ℝ) := by
      have hconj : starRingEnd ℂ (fourierMu 1 1) = fourierMu 1 2 := by
        rw [hf1, hf2]
        simp only [map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat, hconj_ω]
        have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
        linear_combination (2 / 3 : ℂ) * hω4
      rw [← hconj, Complex.norm_conj]
      exact hnorm1
    exact ⟨hnorm1, hnorm2⟩
  · intro m hm ξ hndvd
    have h3m_ge : 3 ≤ 3 ^ m := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
    let y1 : Fin (3 ^ m) := ⟨1, by omega⟩
    let y2 : Fin (3 ^ m) := ⟨2, by omega⟩
    have hy12_ne : y1 ≠ y2 := by intro h; have := congrArg Fin.val h; dsimp [y1, y2] at this; omega
    obtain ⟨hp1, hp2⟩ := taoMu_one_two_pos hm
    obtain ⟨hnonneg, hsum1⟩ := tao_mu_prob_dist hm
    set p : ℝ := (taoMu m y1 : ℝ)
    set q : ℝ := (taoMu m y2 : ℝ)
    have hp_pos : 0 < p := Rat.cast_pos.mpr hp1
    have hq_pos : 0 < q := Rat.cast_pos.mpr hp2
    set z : ℂ := e3 m ξ
    have hz_norm : ‖z‖ = 1 := norm_e3 m ξ
    have hz_ne1 : z ≠ 1 := fun h => hndvd ((e3_eq_one_iff m ξ).mp h)
    have hz_re_lt : z.re < 1 := by
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
        rw [hz_norm, one_pow, Complex.normSq_apply] at h1
        linarith
      have hle : z.re ≤ 1 := by nlinarith
      by_contra hnot
      have hre1 : z.re = 1 := by linarith
      have him0 : z.im = 0 := by nlinarith
      exact hz_ne1 (Complex.ext hre1 him0)
    have hpair_lt : ‖(p : ℂ) * e3 m (ξ * y1.val) + (q : ℂ) * e3 m (ξ * y2.val)‖ < p + q := by
      have hfac :
          (p : ℂ) * e3 m (ξ * y1.val) + (q : ℂ) * e3 m (ξ * y2.val) =
            z * ((p : ℂ) + (q : ℂ) * z) := by
        have h1 : e3 m (ξ * y1.val) = z := by dsimp [y1, z]; rw [mul_one]
        have h2 : e3 m (ξ * y2.val) = z * z := by
          dsimp [y2, z]; rw [show ξ * 2 = ξ + ξ by ring, e3_add]
        rw [h1, h2]; ring
      rw [hfac, norm_mul, hz_norm, one_mul]
      have hsq_lt : ‖(p : ℂ) + (q : ℂ) * z‖ ^ 2 < (p + q) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : ((p : ℂ) + (q : ℂ) * z).re = p + q * z.re := by simp
        have him : ((p : ℂ) + (q : ℂ) * z).im = q * z.im := by simp
        have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
          rw [hz_norm, one_pow, Complex.normSq_apply] at h1
          linarith
        rw [hre, him]
        have hcalc :
            (p + q * z.re) * (p + q * z.re) + q * z.im * (q * z.im) =
              p ^ 2 + q ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * p * q * z.re := by ring
        rw [hcalc, hzsq, mul_one]
        have hpq_pos : 0 < 2 * p * q := by positivity
        nlinarith
      nlinarith [norm_nonneg ((p : ℂ) + (q : ℂ) * z)]
    set rest : Finset (Fin (3 ^ m)) := (Finset.univ.erase y1).erase y2
    have hsplit_C :
        fourierMu m ξ =
          ((p : ℂ) * e3 m (ξ * y1.val) + (q : ℂ) * e3 m (ξ * y2.val)) +
            ∑ y ∈ rest, (taoMu m y : ℂ) * e3 m (ξ * y.val) := by
      unfold fourierMu
      have hmem1 : y1 ∈ (Finset.univ : Finset (Fin (3 ^ m))) := Finset.mem_univ _
      have hmem2 : y2 ∈ (Finset.univ : Finset (Fin (3 ^ m))).erase y1 :=
        Finset.mem_erase.mpr ⟨hy12_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
      dsimp [rest, p, q]
      ring
    have hsplit_R :
        p + q + ∑ y ∈ rest, (taoMu m y : ℝ) = 1 := by
      have hmem1 : y1 ∈ (Finset.univ : Finset (Fin (3 ^ m))) := Finset.mem_univ _
      have hmem2 : y2 ∈ (Finset.univ : Finset (Fin (3 ^ m))).erase y1 :=
        Finset.mem_erase.mpr ⟨hy12_ne.symm, Finset.mem_univ _⟩
      have h1 : (∑ y : Fin (3 ^ m), (taoMu m y : ℝ)) = 1 := by
        simpa using congrArg (Rat.cast (K := ℝ)) hsum1
      rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2] at h1
      dsimp [rest, p, q]
      linarith
    have hrest_le :
        ‖∑ y ∈ rest, (taoMu m y : ℂ) * e3 m (ξ * y.val)‖ ≤ ∑ y ∈ rest, (taoMu m y : ℝ) := by
      calc ‖∑ y ∈ rest, (taoMu m y : ℂ) * e3 m (ξ * y.val)‖
          ≤ ∑ y ∈ rest, ‖(taoMu m y : ℂ) * e3 m (ξ * y.val)‖ := norm_sum_le _ _
        _ = ∑ y ∈ rest, (taoMu m y : ℝ) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [norm_mul, norm_e3, mul_one]
            have hrat : (taoMu m y : ℂ) = ((taoMu m y : ℝ) : ℂ) := by norm_cast
            rw [hrat, Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast hnonneg y)]
    calc ‖fourierMu m ξ‖
        = ‖((p : ℂ) * e3 m (ξ * y1.val) + (q : ℂ) * e3 m (ξ * y2.val)) +
            ∑ y ∈ rest, (taoMu m y : ℂ) * e3 m (ξ * y.val)‖ := by rw [hsplit_C]
      _ ≤ ‖(p : ℂ) * e3 m (ξ * y1.val) + (q : ℂ) * e3 m (ξ * y2.val)‖ +
            ‖∑ y ∈ rest, (taoMu m y : ℂ) * e3 m (ξ * y.val)‖ := norm_add_le _ _
      _ < (p + q) + ∑ y ∈ rest, (taoMu m y : ℝ) := add_lt_add_of_lt_of_le hpair_lt hrest_le
      _ = 1 := hsplit_R

end Pillar2ThreeAdicFourier

/-!
===============================================================================
PILLAR 3: EXACT `5n + 1` ANALOGUE ON `ℤ₅` (ARCHIMEDEAN DRIFT CALIBRATION)
===============================================================================
-/

section Pillar3FiveAdicAnalogue

/-- Exact multiplicative order of `2` modulo `5 ^ m`: `ord5 m = 4 * 5 ^ (m - 1)` (`m ≥ 1`). -/
def ord5 (m : ℕ) : ℕ := 4 * 5 ^ (m - 1)

private theorem ord5_pos (m : ℕ) : 0 < ord5 m := by
  unfold ord5; positivity

private theorem ord5_ge_four (m : ℕ) : 4 ≤ ord5 m := by
  unfold ord5
  have h1 : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem ord5_succ {m : ℕ} (hm : 1 ≤ m) : ord5 (m + 1) = ord5 m * 5 := by
  unfold ord5
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

private theorem denom_ord5_pos (m : ℕ) : (0 : ℚ) < (2 : ℚ) ^ ord5 m - 1 := by
  have hge : 4 ≤ ord5 m := ord5_ge_four m
  have h2 : (16 : ℚ) ≤ (2 : ℚ) ^ ord5 m := by
    calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
      _ ≤ (2 : ℚ) ^ ord5 m := by exact_mod_cast Nat.pow_le_pow_right (by decide) hge
  linarith

private theorem two_pow_ord5_modEq {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ord5 m ≡ 1 [MOD 5 ^ m] := by
  have hmod : ∀ k : ℕ, 2 ^ (4 * 5 ^ k) ≡ 1 [MOD 5 ^ (k + 1)] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hge1 : 1 ≤ 2 ^ (4 * 5 ^ k) := Nat.one_le_pow _ _ (by decide)
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hge1).mp ih.symm
      have heq : 2 ^ (4 * 5 ^ k) = 1 + 5 ^ (k + 1) * q := by omega
      have hpow : 2 ^ (4 * 5 ^ (k + 1)) = (2 ^ (4 * 5 ^ k)) ^ 5 := by
        rw [← pow_mul, show 4 * 5 ^ k * 5 = 4 * 5 ^ (k + 1) by ring]
      set B := 5 ^ (k + 1)
      have hB_eq : 5 ^ (k + 2) = 5 * B := by dsimp [B]; rw [pow_succ']
      have h5B : 5 ∣ B := dvd_pow_self 5 (by omega)
      obtain ⟨B0, hB0⟩ := h5B
      have hexp :
          (1 + B * q) ^ 5 =
            1 + (5 * B) * (q + 2 * B * q ^ 2 + 2 * B ^ 2 * q ^ 3 + B ^ 3 * q ^ 4 + B0 * B ^ 3 * q ^ 5) := by
        have hB5 : B ^ 5 = (5 * B) * (B0 * B ^ 3) := by
          calc B ^ 5 = B * B ^ 4 := by ring
            _ = (5 * B0) * B ^ 4 := by rw [hB0]
            _ = (5 * B) * (B0 * B ^ 3) := by ring
        linear_combination q ^ 5 * hB5
      rw [hpow, heq, hexp, ← hB_eq]
      have h0 : 5 ^ (k + 2) * (q + 2 * B * q ^ 2 + 2 * B ^ 2 * q ^ 3 + B ^ 3 * q ^ 4 + B0 * B ^ 3 * q ^ 5) ≡
          0 [MOD 5 ^ (k + 2)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have h1 := h0.add_left 1
      rw [Nat.add_zero] at h1
      exact h1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa [ord5] using hmod k

/-- Exact finite-sum `5n + 1` Syracuse Markov transition probability on `Fin (5 ^ m)`. -/
def syr5TransProb (m : ℕ) (x y : Fin (5 ^ m)) : ℚ :=
  (∑ a ∈ Finset.Icc 1 (ord5 m),
    if (2 ^ a * y.val) % 5 ^ m = (5 * x.val + 1) % 5 ^ m then
      (2 : ℚ) ^ (ord5 m - a)
    else 0) / ((2 : ℚ) ^ ord5 m - 1)

/-- One step of the `5n + 1` Syracuse Markov operator on `Fin (5 ^ m)`. -/
def syr5MarkovStep (m : ℕ) (ν : Fin (5 ^ m) → ℚ) (y : Fin (5 ^ m)) : ℚ :=
  ∑ x : Fin (5 ^ m), ν x * syr5TransProb m x y

/-- `k`-fold iteration of `syr5MarkovStep m`. -/
def syr5MarkovIter (m : ℕ) : ℕ → (Fin (5 ^ m) → ℚ) → (Fin (5 ^ m) → ℚ)
  | 0, ν => ν
  | k + 1, ν => syr5MarkovIter m k (syr5MarkovStep m ν)

/-- Exact `5`-adic stationary measure `taoMu5 m` on `ℤ / 5 ^ m ℤ` for the `5n + 1` map. -/
def taoMu5 (m : ℕ) : Fin (5 ^ m) → ℚ :=
  syr5MarkovIter m m (fun x => if x.val = 1 % 5 ^ m then 1 else 0)

private def proj5 (m : ℕ) (ν : Fin (5 ^ (m + 1)) → ℚ) (r : Fin (5 ^ m)) : ℚ :=
  ∑ q : Fin 5, ν ⟨r.val + q.val * 5 ^ m, by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩

private def stepMap5 (m a : ℕ) (x : Fin (5 ^ m)) : Fin (5 ^ m) :=
  ⟨(2 ^ (ord5 m - a) * (5 * x.val + 1)) % 5 ^ m, Nat.mod_lt _ (by positivity)⟩

private def stepW5 (m a : ℕ) : ℚ :=
  (2 : ℚ) ^ (ord5 m - a) / ((2 : ℚ) ^ ord5 m - 1)

private def pullbackPre5 (m a : ℕ) (y : Fin (5 ^ (m + 1))) : Fin (5 ^ m) :=
  ⟨((2 ^ a * y.val % 5 ^ (m + 1)) - 1) / 5, mod_sub_one_div_lt 5 m (2 ^ a * y.val) (by decide)⟩

private def pullbackImg5 (m a : ℕ) (x : Fin (5 ^ m)) : Fin (5 ^ (m + 1)) :=
  ⟨(2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) % 5 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩

private def liftMap5 (m : ℕ) (μ : Fin (5 ^ m) → ℚ) (y : Fin (5 ^ (m + 1))) : ℚ :=
  (∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
    if (2 ^ a * y.val) % 5 = 1 then
      (2 : ℚ) ^ (ord5 (m + 1) - a) * μ (pullbackPre5 m a y)
    else 0) / ((2 : ℚ) ^ ord5 (m + 1) - 1)

private theorem syr5MarkovIter_succ_right (m k : ℕ) (ν : Fin (5 ^ m) → ℚ) :
    syr5MarkovIter m (k + 1) ν = syr5MarkovStep m (syr5MarkovIter m k ν) := by
  induction k generalizing ν with
  | zero => rfl
  | succ k ih => exact ih (syr5MarkovStep m ν)

private theorem syr5_cond_iff_stepMap5 {m a : ℕ} (hm : 1 ≤ m)
    (ha : a ∈ Finset.Icc 1 (ord5 m)) (x y : Fin (5 ^ m)) :
    (2 ^ a * y.val) % 5 ^ m = (5 * x.val + 1) % 5 ^ m ↔ y = stepMap5 m a x := by
  simp only [Finset.mem_Icc] at ha
  have hord := two_pow_ord5_modEq hm
  have hadd : a + (ord5 m - a) = ord5 m := by omega
  constructor
  · intro h
    apply Fin.ext
    change y.val = (2 ^ (ord5 m - a) * (5 * x.val + 1)) % 5 ^ m
    have hm1 : 2 ^ a * y.val ≡ 5 * x.val + 1 [MOD 5 ^ m] := h
    have hm2 : 2 ^ (ord5 m - a) * (2 ^ a * y.val) ≡
        2 ^ (ord5 m - a) * (5 * x.val + 1) [MOD 5 ^ m] := hm1.mul_left _
    have hpow : 2 ^ (ord5 m - a) * (2 ^ a * y.val) = 2 ^ ord5 m * y.val := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha.2]
    rw [hpow] at hm2
    have h1 : 2 ^ ord5 m * y.val ≡ 1 * y.val [MOD 5 ^ m] := hord.mul_right y.val
    rw [one_mul] at h1
    have hfin := h1.symm.trans hm2
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] at hfin
    exact hfin
  · rintro rfl
    change (2 ^ a * ((2 ^ (ord5 m - a) * (5 * x.val + 1)) % 5 ^ m)) % 5 ^ m =
      (5 * x.val + 1) % 5 ^ m
    have hm1 : 2 ^ a * ((2 ^ (ord5 m - a) * (5 * x.val + 1)) % 5 ^ m) ≡
        2 ^ a * (2 ^ (ord5 m - a) * (5 * x.val + 1)) [MOD 5 ^ m] :=
      (Nat.mod_modEq _ _).mul_left _
    have hpow : 2 ^ a * (2 ^ (ord5 m - a) * (5 * x.val + 1)) =
        2 ^ ord5 m * (5 * x.val + 1) := by
      rw [← mul_assoc, ← pow_add, hadd]
    rw [hpow] at hm1
    have h2 : 2 ^ ord5 m * (5 * x.val + 1) ≡ 1 * (5 * x.val + 1) [MOD 5 ^ m] :=
      hord.mul_right _
    rw [one_mul] at h2
    exact hm1.trans h2

private theorem syr5TransProb_eq_sum_stepW5 {m : ℕ} (hm : 1 ≤ m) (x y : Fin (5 ^ m)) :
    syr5TransProb m x y =
      ∑ a ∈ Finset.Icc 1 (ord5 m), if y = stepMap5 m a x then stepW5 m a else 0 := by
  unfold syr5TransProb stepW5
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hy : y = stepMap5 m a x
  · have hcond := (syr5_cond_iff_stepMap5 hm ha x y).mpr hy
    simp only [hcond, ↓reduceIte]
    simp only [hy, ↓reduceIte]
  · have hcond : (2 ^ a * y.val) % 5 ^ m ≠ (5 * x.val + 1) % 5 ^ m :=
      fun h => hy ((syr5_cond_iff_stepMap5 hm ha x y).mp h)
    simp [hcond, hy]

private theorem sum_proj5 (m : ℕ) (ν : Fin (5 ^ (m + 1)) → ℚ) :
    ∑ r : Fin (5 ^ m), proj5 m ν r = ∑ x : Fin (5 ^ (m + 1)), ν x := by
  rw [sum_fin_pow_succ 5 m (by decide) ν]
  rfl

private theorem syr5MarkovStep_eq_liftMap5 (m : ℕ) (ν : Fin (5 ^ (m + 1)) → ℚ) :
    syr5MarkovStep (m + 1) ν = liftMap5 m (proj5 m ν) := by
  funext y
  unfold syr5MarkovStep syr5TransProb liftMap5
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  set z := (2 ^ a * y.val) % 5 ^ (m + 1)
  have hz_mod5 : z % 5 = (2 ^ a * y.val) % 5 := by
    dsimp [z]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))
  rw [sum_fin_pow_succ 5 m (by decide)]
  have hinner :
      ∀ r : Fin (5 ^ m),
        (∑ q : Fin 5,
          ν ⟨r.val + q.val * 5 ^ m, by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ *
            if z = (5 * (r.val + q.val * 5 ^ m) + 1) % 5 ^ (m + 1) then
              (2 : ℚ) ^ (ord5 (m + 1) - a)
            else 0) =
          if z = 5 * r.val + 1 then (2 : ℚ) ^ (ord5 (m + 1) - a) * proj5 m ν r else 0 := by
    intro r
    have hr5 : 5 * r.val + 1 < 5 ^ (m + 1) := by have := r.isLt; rw [pow_succ]; omega
    have hqmod : ∀ q : Fin 5,
        (5 * (r.val + q.val * 5 ^ m) + 1) % 5 ^ (m + 1) = 5 * r.val + 1 := by
      intro q
      have hrewrite : 5 * (r.val + q.val * 5 ^ m) + 1 = (5 * r.val + 1) + q.val * 5 ^ (m + 1) := by
        rw [pow_succ]; ring
      rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr5]
    simp_rw [hqmod]
    by_cases hzr : z = 5 * r.val + 1
    · simp only [hzr, ↓reduceIte]
      unfold proj5
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => mul_comm _ _
    · simp [hzr]
  simp_rw [hinner]
  by_cases hmod : (2 ^ a * y.val) % 5 = 1
  · simp only [hmod, ↓reduceIte]
    have hz1 : z % 5 = 1 := hz_mod5.trans hmod
    set r0 : Fin (5 ^ m) := pullbackPre5 m a y
    have hr0_eq : 5 * r0.val + 1 = z := by dsimp [r0, pullbackPre5, z]; omega
    rw [Finset.sum_eq_single r0]
    · simp [hr0_eq]
    · intro r _ hne
      have hne' : z ≠ 5 * r.val + 1 := by
        intro h; apply hne; apply Fin.ext; dsimp [r0, pullbackPre5, z]; omega
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ r0) h
  · simp only [hmod, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : z ≠ 5 * r.val + 1 := by
      intro h; have : z % 5 = 1 := by rw [h]; omega
      exact hmod (hz_mod5.symm.trans this)
    simp [hne]

private theorem proj5_syr5MarkovStep {m : ℕ} (hm : 1 ≤ m) (ν : Fin (5 ^ (m + 1)) → ℚ) :
    proj5 m (syr5MarkovStep (m + 1) ν) = syr5MarkovStep m (proj5 m ν) := by
  funext r
  have hm1 : 1 ≤ m + 1 := by omega
  have hord : ord5 (m + 1) = ord5 m * 5 := ord5_succ hm
  have hlhs :
      proj5 m (syr5MarkovStep (m + 1) ν) r =
        ∑ x : Fin (5 ^ (m + 1)), ν x *
          ∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
            if (stepMap5 (m + 1) a x).val % 5 ^ m = r.val then stepW5 (m + 1) a else 0 := by
    unfold proj5 syr5MarkovStep
    simp_rw [syr5TransProb_eq_sum_stepW5 hm1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    set y := stepMap5 (m + 1) a x
    have hy_lt : y.val < 5 ^ m * 5 := by simpa [pow_succ] using y.isLt
    have hq_lt : y.val / 5 ^ m < 5 := Nat.div_lt_of_lt_mul (by nlinarith)
    by_cases hmod : y.val % 5 ^ m = r.val
    · simp only [hmod, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨y.val / 5 ^ m, hq_lt⟩]
      · have hy_eq : (⟨r.val + y.val / 5 ^ m * 5 ^ m,
            by have := r.isLt; have hpow : 5 ^ (m + 1) = 5 ^ m * 5 := pow_succ 5 m; nlinarith⟩ :
            Fin (5 ^ (m + 1))) = y := by
          apply Fin.ext; dsimp; have := Nat.mod_add_div y.val (5 ^ m); nlinarith
        simp [hy_eq]
      · intro q _ hne
        have hneq : (⟨r.val + q.val * 5 ^ m,
            by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ : Fin (5 ^ (m + 1))) ≠ y := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          apply hne
          apply Fin.ext
          dsimp
          rw [← hv, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt r.isLt, zero_add]
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hmod, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hneq : (⟨r.val + q.val * 5 ^ m,
          by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ : Fin (5 ^ (m + 1))) ≠ y := by
        intro h
        apply hmod
        rw [← h]; dsimp
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      simp [hneq]
  rw [hlhs]
  have hinner :
      ∀ x : Fin (5 ^ (m + 1)),
        (∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
          if (stepMap5 (m + 1) a x).val % 5 ^ m = r.val then stepW5 (m + 1) a else 0) =
        syr5TransProb m ⟨x.val % 5 ^ m, Nat.mod_lt _ (by positivity)⟩ r := by
    intro x
    rw [syr5TransProb_eq_sum_stepW5 hm, hord, sum_Icc_mul (ord5 m) 5 (ord5_pos m), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hstep_mod : ∀ t : Fin 5,
        (stepMap5 (m + 1) (j + t.val * ord5 m) x).val % 5 ^ m =
          (stepMap5 m j ⟨x.val % 5 ^ m, Nat.mod_lt _ (by positivity)⟩).val := by
      intro t
      dsimp [stepMap5]
      rw [Nat.mod_mod_of_dvd _ ⟨5, pow_succ 5 m⟩]
      have hsub : ord5 (m + 1) - (j + t.val * ord5 m) =
          (ord5 m - j) + ord5 m * (4 - t.val) := by
        have ht := t.isLt
        rw [hord]
        have h1 : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 := by omega
        rcases h1 with h | h | h | h | h <;> (rw [h]; omega)
      rw [hsub, pow_add, pow_mul]
      have h1 : (2 ^ ord5 m) ^ (4 - t.val) ≡ 1 ^ (4 - t.val) [MOD 5 ^ m] :=
        (two_pow_ord5_modEq hm).pow _
      rw [one_pow] at h1
      have h2 : 5 * x.val + 1 ≡ 5 * (x.val % 5 ^ m) + 1 [MOD 5 ^ m] :=
        (((Nat.mod_modEq x.val (5 ^ m)).symm.mul_left 5).add_right 1)
      have h3 : 2 ^ (ord5 m - j) * (2 ^ ord5 m) ^ (4 - t.val) * (5 * x.val + 1) ≡
          2 ^ (ord5 m - j) * 1 * (5 * (x.val % 5 ^ m) + 1) [MOD 5 ^ m] :=
        (h1.mul_left _).mul h2
      rw [mul_one] at h3
      exact h3
    simp_rw [hstep_mod]
    have hiff :
        (stepMap5 m j ⟨x.val % 5 ^ m, Nat.mod_lt _ (by positivity)⟩).val = r.val ↔
          r = stepMap5 m j ⟨x.val % 5 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
      constructor
      · intro h; exact Fin.ext h.symm
      · intro h; exact congrArg Fin.val h.symm
    by_cases hr : r = stepMap5 m j ⟨x.val % 5 ^ m, Nat.mod_lt _ (by positivity)⟩
    · have hval := hiff.mpr hr
      simp only [hval, hr, ↓reduceIte]
      unfold stepW5
      rw [← Finset.sum_div, hord]
      have hpow_eq : ∀ t : Fin 5,
          (2 : ℚ) ^ (ord5 m * 5 - (j + t.val * ord5 m)) =
            (2 : ℚ) ^ (ord5 m - j) * (2 : ℚ) ^ (ord5 m * (5 - 1 - t.val)) := by
        intro t
        have ht := t.isLt
        rw [← pow_add]
        congr 1
        have h1 : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 := by omega
        rcases h1 with h | h | h | h | h <;> (rw [h]; omega)
      simp_rw [hpow_eq, ← Finset.mul_sum]
      rw [sum_step_collapse_factor (ord5 m) 5 (ord5_pos m)]
      have hden1 : (2 : ℚ) ^ (ord5 m * 5) - 1 ≠ 0 := by
        rw [← hord]; exact ne_of_gt (denom_ord5_pos (m + 1))
      have hden0 : (2 : ℚ) ^ ord5 m - 1 ≠ 0 := ne_of_gt (denom_ord5_pos m)
      field_simp [hden1, hden0]
    · have hval : (stepMap5 m j ⟨x.val % 5 ^ m, Nat.mod_lt _ (by positivity)⟩).val ≠ r.val :=
        fun h => hr (hiff.mp h)
      simp [hval, hr]
  simp_rw [hinner]
  rw [sum_fin_pow_succ 5 m (by decide)]
  unfold syr5MarkovStep proj5
  refine Finset.sum_congr rfl fun x0 _ => ?_
  have hmod_x0 : ∀ q : Fin 5,
      (⟨(x0.val + q.val * 5 ^ m) % 5 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (5 ^ m)) = x0 := by
    intro q; apply Fin.ext; dsimp
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x0.isLt]
  simp_rw [hmod_x0, ← Finset.sum_mul]

private theorem proj5_syr5MarkovIter {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ν : Fin (5 ^ (m + 1)) → ℚ) :
    proj5 m (syr5MarkovIter (m + 1) k ν) = syr5MarkovIter m k (proj5 m ν) := by
  induction k generalizing ν with
  | zero => rfl
  | succ k ih =>
    change proj5 m (syr5MarkovIter (m + 1) k (syr5MarkovStep (m + 1) ν)) =
      syr5MarkovIter m k (syr5MarkovStep m (proj5 m ν))
    rw [ih, proj5_syr5MarkovStep hm]

private def base5Val (r : ℕ) : ℚ :=
  if r = 0 then 0 else if r = 1 then 1 / 15 else if r = 2 then 2 / 15
  else if r = 3 then 8 / 15 else 4 / 15

private theorem syr5MarkovStep_one_eq (ν : Fin (5 ^ 1) → ℚ) (hsum : ∑ x : Fin (5 ^ 1), ν x = 1) :
    syr5MarkovStep 1 ν = fun y => base5Val y.val := by
  funext y
  unfold syr5MarkovStep syr5TransProb
  have hord1 : ord5 1 = 4 := by decide
  have htrans : ∀ x : Fin (5 ^ 1),
      (∑ a ∈ Finset.Icc 1 (ord5 1),
        if (2 ^ a * y.val) % 5 ^ 1 = (5 * x.val + 1) % 5 ^ 1 then
          (2 : ℚ) ^ (ord5 1 - a)
        else 0) / ((2 : ℚ) ^ ord5 1 - 1) = base5Val y.val := by
    intro x
    rw [hord1]
    have hx : (5 * x.val + 1) % 5 ^ 1 = 1 := by omega
    rw [hx]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    have hsum4 : ∀ f : ℕ → ℚ, ∑ a ∈ ({1, 2, 3, 4} : Finset ℕ), f a = f 1 + f 2 + f 3 + f 4 := by
      intro f; simp [add_assoc]
    rw [hsum4]
    have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 := by have := y.isLt; omega
    rcases hy with h | h | h | h | h <;> simp [h, base5Val] <;> norm_num
  simp_rw [htrans, ← Finset.sum_mul, hsum, one_mul]

private theorem delta5_one_sum (m : ℕ) :
    ∑ x : Fin (5 ^ m), (if x.val = 1 % 5 ^ m then (1 : ℚ) else 0) = 1 := by
  have h1 : 1 % 5 ^ m < 5 ^ m := Nat.mod_lt 1 (by positivity)
  rw [Finset.sum_eq_single ⟨1 % 5 ^ m, h1⟩]
  · simp
  · intro x _ hne
    have : x.val ≠ 1 % 5 ^ m := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem taoMu5_mixing {m : ℕ} (hm : 1 ≤ m) :
    (∀ ν : Fin (5 ^ m) → ℚ, ∑ x : Fin (5 ^ m), ν x = 1 → syr5MarkovIter m m ν = taoMu5 m) ∧
    syr5MarkovStep m (taoMu5 m) = taoMu5 m := by
  have hmix : ∀ k : ℕ, 1 ≤ k →
      ∀ ν : Fin (5 ^ k) → ℚ, ∑ x : Fin (5 ^ k), ν x = 1 → syr5MarkovIter k k ν = taoMu5 k := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    induction n with
    | zero =>
      intro ν hν
      unfold taoMu5
      change syr5MarkovStep 1 ν = syr5MarkovStep 1 (fun x => if x.val = 1 % 5 ^ 1 then 1 else 0)
      rw [syr5MarkovStep_one_eq ν hν, syr5MarkovStep_one_eq _ (delta5_one_sum 1)]
    | succ n ih =>
      intro ν hν
      have hn1 : 1 ≤ n + 1 := by omega
      have hproj_sum : ∑ r : Fin (5 ^ (n + 1)), proj5 (n + 1) ν r = 1 := by
        rw [sum_proj5, hν]
      have hdelta_sum : ∑ r : Fin (5 ^ (n + 1)),
          proj5 (n + 1) (fun x => if x.val = 1 % 5 ^ (n + 2) then 1 else 0) r = 1 := by
        rw [sum_proj5, delta5_one_sum]
      calc syr5MarkovIter (n + 2) (n + 2) ν
          = syr5MarkovStep (n + 2) (syr5MarkovIter (n + 2) (n + 1) ν) :=
            syr5MarkovIter_succ_right (n + 2) (n + 1) ν
        _ = liftMap5 (n + 1) (proj5 (n + 1) (syr5MarkovIter (n + 2) (n + 1) ν)) :=
            syr5MarkovStep_eq_liftMap5 (n + 1) _
        _ = liftMap5 (n + 1) (syr5MarkovIter (n + 1) (n + 1) (proj5 (n + 1) ν)) := by
            rw [proj5_syr5MarkovIter hn1]
        _ = liftMap5 (n + 1) (taoMu5 (n + 1)) := by
            rw [ih hn1 _ hproj_sum]
        _ = liftMap5 (n + 1) (syr5MarkovIter (n + 1) (n + 1)
              (proj5 (n + 1) (fun x => if x.val = 1 % 5 ^ (n + 2) then 1 else 0))) := by
            rw [ih hn1 _ hdelta_sum]
        _ = liftMap5 (n + 1) (proj5 (n + 1) (syr5MarkovIter (n + 2) (n + 1)
              (fun x => if x.val = 1 % 5 ^ (n + 2) then 1 else 0))) := by
            rw [proj5_syr5MarkovIter hn1]
        _ = syr5MarkovStep (n + 2) (syr5MarkovIter (n + 2) (n + 1)
              (fun x => if x.val = 1 % 5 ^ (n + 2) then 1 else 0)) :=
            (syr5MarkovStep_eq_liftMap5 (n + 1) _).symm
        _ = taoMu5 (n + 2) := (syr5MarkovIter_succ_right (n + 2) (n + 1) _).symm
  refine ⟨hmix m hm, ?_⟩
  have hstat : syr5MarkovStep m (taoMu5 m) =
      syr5MarkovIter m m (syr5MarkovStep m (fun x => if x.val = 1 % 5 ^ m then 1 else 0)) := by
    unfold taoMu5
    rw [← syr5MarkovIter_succ_right]
    rfl
  rw [hstat]
  apply hmix m hm
  unfold syr5MarkovStep
  rw [Finset.sum_comm]
  have hrow : ∀ x : Fin (5 ^ m), ∑ y : Fin (5 ^ m), syr5TransProb m x y = 1 := by
    intro x
    simp_rw [syr5TransProb_eq_sum_stepW5 hm]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ Finset.Icc 1 (ord5 m),
        (∑ y : Fin (5 ^ m), if y = stepMap5 m a x then stepW5 m a else 0) = stepW5 m a := by
      intro a _
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    unfold stepW5
    rw [← Finset.sum_div, sum_pow_two_Icc, div_self (ne_of_gt (denom_ord5_pos m))]
  simp_rw [← Finset.mul_sum, hrow, mul_one]
  exact delta5_one_sum m

private theorem taoMu5_pullback {m : ℕ} (hm : 1 ≤ m) :
    taoMu5 (m + 1) = liftMap5 m (taoMu5 m) := by
  have hsum : ∑ r : Fin (5 ^ m),
      proj5 m (fun x => if x.val = 1 % 5 ^ (m + 1) then 1 else 0) r = 1 := by
    rw [sum_proj5, delta5_one_sum]
  calc taoMu5 (m + 1)
      = syr5MarkovStep (m + 1) (syr5MarkovIter (m + 1) m
          (fun x => if x.val = 1 % 5 ^ (m + 1) then 1 else 0)) :=
        syr5MarkovIter_succ_right (m + 1) m _
    _ = liftMap5 m (proj5 m (syr5MarkovIter (m + 1) m
          (fun x => if x.val = 1 % 5 ^ (m + 1) then 1 else 0))) :=
        syr5MarkovStep_eq_liftMap5 m _
    _ = liftMap5 m (syr5MarkovIter m m (proj5 m
          (fun x => if x.val = 1 % 5 ^ (m + 1) then 1 else 0))) := by
        rw [proj5_syr5MarkovIter hm]
    _ = liftMap5 m (taoMu5 m) := by
        rw [(taoMu5_mixing hm).1 _ hsum]

private theorem two_pow_mod_five (a : ℕ) :
    (2 ^ a) % 5 =
      if a % 4 = 0 then 1 else if a % 4 = 1 then 2 else if a % 4 = 2 then 4 else 3 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases ha with h | h | h | h
    · have : (a + 1) % 4 = 1 := by omega
      simp [h, this]
    · have : (a + 1) % 4 = 2 := by omega
      simp [h, this]
    · have : (a + 1) % 4 = 3 := by omega
      simp [h, this]
    · have : (a + 1) % 4 = 0 := by omega
      simp [h, this]

private theorem two_pow_mul_mod_five_eq_one_iff (a y : ℕ) :
    (2 ^ a * y) % 5 = 1 ↔
      (y % 5 = 1 ∧ a % 4 = 0) ∨ (y % 5 = 2 ∧ a % 4 = 3) ∨
      (y % 5 = 3 ∧ a % 4 = 1) ∨ (y % 5 = 4 ∧ a % 4 = 2) := by
  rw [Nat.mul_mod, two_pow_mod_five]
  have hy : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hy with hy' | hy' | hy' | hy' | hy' <;>
    rcases ha with ha' | ha' | ha' | ha' <;>
    simp [hy', ha']

private theorem sum_stepW5_mod4 (m r : ℕ) (hr : r < 4) :
    ∑ a ∈ (Finset.Icc 1 (ord5 (m + 1))).filter (fun a => a % 4 = r),
      stepW5 (m + 1) a =
      if r = 0 then 1 / 15 else if r = 1 then 8 / 15 else if r = 2 then 4 / 15 else 2 / 15 := by
  unfold stepW5
  rw [← Finset.sum_div]
  have hord : ord5 (m + 1) = 4 * 5 ^ m := rfl
  rw [hord, sum_pow_two_residue_mod 4 (5 ^ m) r (by decide) hr]
  have hden : (2 : ℚ) ^ (4 * 5 ^ m) - 1 ≠ 0 := ne_of_gt (denom_ord5_pos (m + 1))
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, one_mul]; field_simp [hden]; norm_num
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; field_simp [hden]; norm_num
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; field_simp [hden]; norm_num
  · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    field_simp [hden]; norm_num

private theorem pullback_bijection5 {m a : ℕ} (ha : a ∈ Finset.Icc 1 (ord5 (m + 1)))
    {R : Type*} [AddCommMonoid R] (g : Fin (5 ^ (m + 1)) → R) :
    (∑ y : Fin (5 ^ (m + 1)), if (2 ^ a * y.val) % 5 = 1 then g y else 0) =
      ∑ x : Fin (5 ^ m), g (pullbackImg5 m a x) := by
  simp only [Finset.mem_Icc] at ha
  have hm1 : 1 ≤ m + 1 := by omega
  have hord := two_pow_ord5_modEq hm1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ => pullbackPre5 m a y) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    have hval := congrArg Fin.val heq
    dsimp [pullbackPre5] at hval
    have hm_z1 : (2 ^ a * y₁.val % 5 ^ (m + 1)) % 5 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))]; exact hy₁
    have hm_z2 : (2 ^ a * y₂.val % 5 ^ (m + 1)) % 5 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))]; exact hy₂
    have hmod_eq : 2 ^ a * y₁.val ≡ 2 ^ a * y₂.val [MOD 5 ^ (m + 1)] := by
      change 2 ^ a * y₁.val % 5 ^ (m + 1) = 2 ^ a * y₂.val % 5 ^ (m + 1)
      omega
    have hcop : Nat.Coprime (2 ^ a) (5 ^ (m + 1)) := (by decide : Nat.Coprime 2 5).pow _ _
    have hy_mod := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod_eq
    rw [Nat.ModEq, Nat.mod_eq_of_lt y₁.isLt, Nat.mod_eq_of_lt y₂.isLt] at hy_mod
    exact Fin.ext hy_mod
  · intro x _
    refine ⟨pullbackImg5 m a x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmul : 2 ^ a * (pullbackImg5 m a x).val ≡ 5 * x.val + 1 [MOD 5 ^ (m + 1)] := by
        dsimp [pullbackImg5]
        have h1 : 2 ^ a * ((2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) % 5 ^ (m + 1)) ≡
            2 ^ a * (2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) [MOD 5 ^ (m + 1)] :=
          (Nat.mod_modEq _ _).mul_left _
        have hpow : 2 ^ a * (2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) =
            2 ^ ord5 (m + 1) * (5 * x.val + 1) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
        rw [hpow] at h1
        exact h1.trans (by simpa [one_mul] using hord.mul_right (5 * x.val + 1))
      have hmod5 : 2 ^ a * (pullbackImg5 m a x).val ≡ 5 * x.val + 1 [MOD 5] :=
        hmul.of_dvd (dvd_pow_self 5 (by omega))
      rw [Nat.ModEq] at hmod5
      omega
    · apply Fin.ext
      dsimp [pullbackPre5, pullbackImg5]
      have hmul : 2 ^ a * ((2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) % 5 ^ (m + 1)) ≡
          5 * x.val + 1 [MOD 5 ^ (m + 1)] := by
        have h1 : 2 ^ a * ((2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) % 5 ^ (m + 1)) ≡
            2 ^ a * (2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) [MOD 5 ^ (m + 1)] :=
          (Nat.mod_modEq _ _).mul_left _
        have hpow : 2 ^ a * (2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) =
            2 ^ ord5 (m + 1) * (5 * x.val + 1) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
        rw [hpow] at h1
        exact h1.trans (by simpa [one_mul] using hord.mul_right (5 * x.val + 1))
      have hx5 : 5 * x.val + 1 < 5 ^ (m + 1) := by have := x.isLt; rw [pow_succ]; omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx5] at hmul
      rw [hmul]; omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    congr 1
    apply Fin.ext
    dsimp [pullbackImg5, pullbackPre5]
    have hm_z : (2 ^ a * y.val % 5 ^ (m + 1)) % 5 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))]; exact hy
    have hz_eq : 5 * ((2 ^ a * y.val % 5 ^ (m + 1) - 1) / 5) + 1 =
        2 ^ a * y.val % 5 ^ (m + 1) := by omega
    rw [hz_eq]
    have h1 : 2 ^ (ord5 (m + 1) - a) * (2 ^ a * y.val % 5 ^ (m + 1)) ≡
        2 ^ (ord5 (m + 1) - a) * (2 ^ a * y.val) [MOD 5 ^ (m + 1)] :=
      (Nat.mod_modEq _ _).mul_left _
    have hpow : 2 ^ (ord5 (m + 1) - a) * (2 ^ a * y.val) = 2 ^ ord5 (m + 1) * y.val := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha.2]
    rw [hpow] at h1
    have h2 : 2 ^ ord5 (m + 1) * y.val ≡ y.val [MOD 5 ^ (m + 1)] := by
      simpa [one_mul] using hord.mul_right y.val
    have hfin := h1.trans h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] at hfin
    exact hfin.symm

private theorem pullbackPre5_pullbackImg5 {m a : ℕ} (ha : a ∈ Finset.Icc 1 (ord5 (m + 1)))
    (x : Fin (5 ^ m)) :
    pullbackPre5 m a (pullbackImg5 m a x) = x := by
  simp only [Finset.mem_Icc] at ha
  have hm1 : 1 ≤ m + 1 := by omega
  have hord := two_pow_ord5_modEq hm1
  apply Fin.ext
  dsimp [pullbackPre5, pullbackImg5]
  have h1 : 2 ^ a * ((2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) % 5 ^ (m + 1)) ≡
      2 ^ a * (2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) [MOD 5 ^ (m + 1)] :=
    (Nat.mod_modEq _ _).mul_left _
  have hpow : 2 ^ a * (2 ^ (ord5 (m + 1) - a) * (5 * x.val + 1)) =
      2 ^ ord5 (m + 1) * (5 * x.val + 1) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
  rw [hpow] at h1
  have hmul := h1.trans (by simpa [one_mul] using hord.mul_right (5 * x.val + 1))
  have hx5 : 5 * x.val + 1 < 5 ^ (m + 1) := by have := x.isLt; rw [pow_succ]; omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx5] at hmul
  rw [hmul]; omega

/-- **Pillar 3.1 — Exact `5n + 1` Projective Measure on `ℤ₅`, `L^∞ ≤ (8/15)^m`, and `L^2 ≤ (17/45)^m`:**
For every `m ≥ 1`:
1. Projective consistency: `∑ q : Fin 5, taoMu5 (m + 1) ⟨r + q * 5^m⟩ = taoMu5 m r`,
2. Probability distribution: `0 ≤ taoMu5 m y` and `∑ y, taoMu5 m y = 1`,
3. Exponential `L^∞` decay: `taoMu5 m y ≤ (8 / 15 : ℚ) ^ m`,
4. Exponential `L^2` decay: `∑ y, (taoMu5 m y) ^ 2 ≤ (17 / 45 : ℚ) ^ m`. -/
theorem tao_mu5_projective_and_exp_decay {m : ℕ} (hm : 1 ≤ m) :
    (∀ r : Fin (5 ^ m),
      ∑ q : Fin 5,
        taoMu5 (m + 1) ⟨r.val + q.val * 5 ^ m, by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩ =
        taoMu5 m r) ∧
    ((∀ y : Fin (5 ^ m), 0 ≤ taoMu5 m y) ∧ ∑ y : Fin (5 ^ m), taoMu5 m y = 1) ∧
    (∀ y : Fin (5 ^ m), taoMu5 m y ≤ (8 / 15 : ℚ) ^ m) ∧
    (∑ y : Fin (5 ^ m), (taoMu5 m y) ^ 2 ≤ (17 / 45 : ℚ) ^ m) := by
  have hproj_all : ∀ k : ℕ, 1 ≤ k → proj5 k (taoMu5 (k + 1)) = taoMu5 k := by
    intro k hk
    have hsum : ∑ x : Fin (5 ^ k),
        proj5 k (fun z => if z.val = 1 % 5 ^ (k + 1) then 1 else 0) x = 1 := by
      rw [sum_proj5, delta5_one_sum]
    calc proj5 k (taoMu5 (k + 1))
        = syr5MarkovIter k (k + 1) (proj5 k
            (fun z => if z.val = 1 % 5 ^ (k + 1) then 1 else 0)) :=
          proj5_syr5MarkovIter hk (k + 1) _
      _ = syr5MarkovStep k (syr5MarkovIter k k (proj5 k
            (fun z => if z.val = 1 % 5 ^ (k + 1) then 1 else 0))) :=
          syr5MarkovIter_succ_right k k _
      _ = syr5MarkovStep k (taoMu5 k) := by
          rw [(taoMu5_mixing hk).1 _ hsum]
      _ = taoMu5 k := (taoMu5_mixing hk).2
  have hprob_all : ∀ k : ℕ, 1 ≤ k →
      (∀ y : Fin (5 ^ k), 0 ≤ taoMu5 k y) ∧ ∑ y : Fin (5 ^ k), taoMu5 k y = 1 := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    induction n with
    | zero =>
      have h1 : taoMu5 1 = fun y => base5Val y.val := by
        unfold taoMu5; exact syr5MarkovStep_one_eq _ (delta5_one_sum 1)
      rw [h1]
      constructor
      · intro y; dsimp; unfold base5Val; split_ifs <;> norm_num
      · change ∑ y : Fin 5, base5Val y.val = 1
        rw [Fin.sum_univ_five]; unfold base5Val; norm_num
    | succ n ih =>
      have hn1 : 1 ≤ n + 1 := by omega
      obtain ⟨hnn, hs⟩ := ih hn1
      constructor
      · intro y
        rw [taoMu5_pullback hn1]
        unfold liftMap5
        apply div_nonneg _ (denom_ord5_pos (n + 2)).le
        refine Finset.sum_nonneg fun a _ => ?_
        split_ifs
        · exact mul_nonneg (by positivity) (hnn _)
        · exact le_rfl
      · rw [← sum_proj5 (n + 1), hproj_all (n + 1) hn1]
        exact hs
  have hsum_w5 : ∀ k : ℕ, ∀ y : Fin (5 ^ (k + 1)),
      ∑ a ∈ (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => (2 ^ a * y.val) % 5 = 1),
        stepW5 (k + 1) a = base5Val (y.val % 5) := by
    intro k y
    have hy : y.val % 5 = 0 ∨ y.val % 5 = 1 ∨ y.val % 5 = 2 ∨ y.val % 5 = 3 ∨ y.val % 5 = 4 := by
      omega
    rcases hy with h0 | h1 | h2 | h3 | h4
    · have hemp :
          (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => (2 ^ a * y.val) % 5 = 1) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; rw [two_pow_mul_mod_five_eq_one_iff, h0]; simp
      rw [hemp, Finset.sum_empty, h0]; rfl
    · have hfilt :
          (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => (2 ^ a * y.val) % 5 = 1) =
            (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => a % 4 = 0) := by
        ext a; simp only [Finset.mem_filter, two_pow_mul_mod_five_eq_one_iff, h1]; simp
      rw [hfilt, sum_stepW5_mod4 k 0 (by decide), h1]; rfl
    · have hfilt :
          (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => (2 ^ a * y.val) % 5 = 1) =
            (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => a % 4 = 3) := by
        ext a; simp only [Finset.mem_filter, two_pow_mul_mod_five_eq_one_iff, h2]; simp
      rw [hfilt, sum_stepW5_mod4 k 3 (by decide), h2]; rfl
    · have hfilt :
          (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => (2 ^ a * y.val) % 5 = 1) =
            (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => a % 4 = 1) := by
        ext a; simp only [Finset.mem_filter, two_pow_mul_mod_five_eq_one_iff, h3]; simp
      rw [hfilt, sum_stepW5_mod4 k 1 (by decide), h3]; rfl
    · have hfilt :
          (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => (2 ^ a * y.val) % 5 = 1) =
            (Finset.Icc 1 (ord5 (k + 1))).filter (fun a => a % 4 = 2) := by
        ext a; simp only [Finset.mem_filter, two_pow_mul_mod_five_eq_one_iff, h4]; simp
      rw [hfilt, sum_stepW5_mod4 k 2 (by decide), h4]; rfl
  have hlinf_all : ∀ k : ℕ, 1 ≤ k → ∀ y : Fin (5 ^ k), taoMu5 k y ≤ (8 / 15 : ℚ) ^ k := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    induction n with
    | zero =>
      intro y
      have h1 : taoMu5 1 = fun z => base5Val z.val := by
        unfold taoMu5; exact syr5MarkovStep_one_eq _ (delta5_one_sum 1)
      rw [h1]; dsimp
      unfold base5Val; split_ifs <;> norm_num
    | succ n ih =>
      intro y
      have hn1 : 1 ≤ n + 1 := by omega
      rw [taoMu5_pullback hn1]
      have hy_eq : liftMap5 (n + 1) (taoMu5 (n + 1)) y =
          ∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => (2 ^ a * y.val) % 5 = 1),
            stepW5 (n + 2) a * taoMu5 (n + 1) (pullbackPre5 (n + 1) a y) := by
        unfold liftMap5 stepW5
        rw [Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · rw [mul_div_right_comm]
        · simp
      rw [hy_eq]
      calc ∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => (2 ^ a * y.val) % 5 = 1),
              stepW5 (n + 2) a * taoMu5 (n + 1) (pullbackPre5 (n + 1) a y)
          ≤ ∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => (2 ^ a * y.val) % 5 = 1),
              stepW5 (n + 2) a * (8 / 15 : ℚ) ^ (n + 1) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (ih hn1 _)
                (div_nonneg (by positivity) (denom_ord5_pos (n + 2)).le)
        _ = base5Val (y.val % 5) * (8 / 15 : ℚ) ^ (n + 1) := by
            rw [← Finset.sum_mul, hsum_w5]
        _ ≤ (8 / 15 : ℚ) * (8 / 15 : ℚ) ^ (n + 1) := by
            have hble : base5Val (y.val % 5) ≤ 8 / 15 := by
              unfold base5Val; split_ifs <;> norm_num
            exact mul_le_mul_of_nonneg_right hble (by positivity)
        _ = (8 / 15 : ℚ) ^ (n + 2) := by ring
  have hl2_all : ∀ k : ℕ, 1 ≤ k →
      ∑ y : Fin (5 ^ k), (taoMu5 k y) ^ 2 ≤ (17 / 45 : ℚ) ^ k := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    induction n with
    | zero =>
      have h1 : taoMu5 1 = fun z => base5Val z.val := by
        unfold taoMu5; exact syr5MarkovStep_one_eq _ (delta5_one_sum 1)
      rw [h1]
      change ∑ y : Fin 5, (base5Val y.val) ^ 2 ≤ (17 / 45 : ℚ) ^ 1
      rw [Fin.sum_univ_five]
      unfold base5Val
      norm_num
    | succ n ih =>
      have hn1 : 1 ≤ n + 1 := by omega
      have hstep :
          ∑ y : Fin (5 ^ (n + 2)), (taoMu5 (n + 2) y) ^ 2 ≤
            (17 / 45 : ℚ) * ∑ x : Fin (5 ^ (n + 1)), (taoMu5 (n + 1) x) ^ 2 := by
        have hpt : ∀ y : Fin (5 ^ (n + 2)),
            (taoMu5 (n + 2) y) ^ 2 ≤
              base5Val (y.val % 5) *
                ∑ a ∈ Finset.Icc 1 (ord5 (n + 2)),
                  if (2 ^ a * y.val) % 5 = 1 then
                    stepW5 (n + 2) a * (taoMu5 (n + 1) (pullbackPre5 (n + 1) a y)) ^ 2
                  else 0 := by
          intro y
          have hy_eq : taoMu5 (n + 2) y =
              ∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => (2 ^ a * y.val) % 5 = 1),
                stepW5 (n + 2) a * taoMu5 (n + 1) (pullbackPre5 (n + 1) a y) := by
            rw [taoMu5_pullback hn1]
            unfold liftMap5 stepW5
            rw [Finset.sum_div, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs
            · rw [mul_div_right_comm]
            · simp
          have hcs := weighted_sq_le
            ((Finset.Icc 1 (ord5 (n + 2))).filter (fun a => (2 ^ a * y.val) % 5 = 1))
            (fun a => stepW5 (n + 2) a)
            (fun a => taoMu5 (n + 1) (pullbackPre5 (n + 1) a y))
            (fun a _ => div_nonneg (by positivity) (denom_ord5_pos (n + 2)).le)
          rw [hy_eq, ← hsum_w5, ← Finset.sum_filter]
          exact hcs
        let wA : ℕ → ℚ := fun a =>
          if a % 4 = 0 then 1 / 15 else if a % 4 = 1 then 8 / 15
          else if a % 4 = 2 then 4 / 15 else 2 / 15
        calc ∑ y : Fin (5 ^ (n + 2)), (taoMu5 (n + 2) y) ^ 2
            ≤ ∑ y : Fin (5 ^ (n + 2)),
                base5Val (y.val % 5) *
                  ∑ a ∈ Finset.Icc 1 (ord5 (n + 2)),
                    if (2 ^ a * y.val) % 5 = 1 then
                      stepW5 (n + 2) a * (taoMu5 (n + 1) (pullbackPre5 (n + 1) a y)) ^ 2
                    else 0 := Finset.sum_le_sum fun y _ => hpt y
          _ = ∑ a ∈ Finset.Icc 1 (ord5 (n + 2)),
                wA a * stepW5 (n + 2) a *
                  (∑ y : Fin (5 ^ (n + 2)),
                    if (2 ^ a * y.val) % 5 = 1 then
                      (taoMu5 (n + 1) (pullbackPre5 (n + 1) a y)) ^ 2
                    else 0) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hcond : (2 ^ a * y.val) % 5 = 1
              · simp only [hcond, ↓reduceIte]
                have hpair := (two_pow_mul_mod_five_eq_one_iff a y.val).mp hcond
                rcases hpair with ⟨hy1, ha0⟩ | ⟨hy2, ha3⟩ | ⟨hy3, ha1⟩ | ⟨hy4, ha2⟩
                · simp [base5Val, wA, hy1, ha0, mul_assoc]
                · simp [base5Val, wA, hy2, ha3, mul_assoc]
                · simp [base5Val, wA, hy3, ha1, mul_assoc]
                · simp [base5Val, wA, hy4, ha2, mul_assoc]
              · simp [hcond]
          _ = ∑ a ∈ Finset.Icc 1 (ord5 (n + 2)),
                wA a * stepW5 (n + 2) a *
                  (∑ x : Fin (5 ^ (n + 1)), (taoMu5 (n + 1) x) ^ 2) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              congr 1
              rw [pullback_bijection5 ha (fun y => (taoMu5 (n + 1) (pullbackPre5 (n + 1) a y)) ^ 2)]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [pullbackPre5_pullbackImg5 ha]
          _ = (∑ a ∈ Finset.Icc 1 (ord5 (n + 2)), wA a * stepW5 (n + 2) a) *
                (∑ x : Fin (5 ^ (n + 1)), (taoMu5 (n + 1) x) ^ 2) := (Finset.sum_mul _ _ _).symm
          _ = (17 / 45 : ℚ) * ∑ x : Fin (5 ^ (n + 1)), (taoMu5 (n + 1) x) ^ 2 := by
              congr 1
              have hsplit :
                  ∑ a ∈ Finset.Icc 1 (ord5 (n + 2)), wA a * stepW5 (n + 2) a =
                    (1 / 15 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => a % 4 = 0), stepW5 (n + 2) a) +
                    (8 / 15 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => a % 4 = 1), stepW5 (n + 2) a) +
                    (4 / 15 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => a % 4 = 2), stepW5 (n + 2) a) +
                    (2 / 15 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord5 (n + 2))).filter (fun a => a % 4 = 3), stepW5 (n + 2) a) := by
                simp_rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ => ?_
                have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
                rcases ha with h | h | h | h <;> simp [wA, h]
              rw [hsplit, sum_stepW5_mod4 (n + 1) 0 (by decide),
                  sum_stepW5_mod4 (n + 1) 1 (by decide),
                  sum_stepW5_mod4 (n + 1) 2 (by decide),
                  sum_stepW5_mod4 (n + 1) 3 (by decide)]
              norm_num
      calc ∑ y : Fin (5 ^ (n + 2)), (taoMu5 (n + 2) y) ^ 2
          ≤ (17 / 45 : ℚ) * ∑ x : Fin (5 ^ (n + 1)), (taoMu5 (n + 1) x) ^ 2 := hstep
        _ ≤ (17 / 45 : ℚ) * (17 / 45 : ℚ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (ih hn1) (by norm_num)
        _ = (17 / 45 : ℚ) ^ (n + 2) := by ring
  exact ⟨fun r => congrFun (hproj_all m hm) r, hprob_all m hm, hlinf_all m hm, hl2_all m hm⟩

/-- **Pillar 3.2 — Calibration Theorem (`3n + 1` vs. `5n + 1` `p`-Adic Fourier Parity):**
BOTH `3n + 1` on `ℤ₃` (`L^∞ ≤ (2/3)^m`, `L^2 ≤ (5/9)^m`, Parseval spectral sum `≤ (5/3)^m`)
and `5n + 1` on `ℤ₅` (`L^∞ ≤ (8/15)^m`, `L^2 ≤ (17/45)^m`) enjoy exponential `p`-adic decay —
in fact `5n + 1` decays strictly faster (`8/15 < 2/3` and `17/45 < 5/9`). Consequently,
`p`-adic `L^2`/Fourier decay alone cannot distinguish `3n + 1` from `5n + 1` and must be paired
with the opposite Archimedean drift sign (`3 < 2 ^ 2 < 5`, i.e., `log₂ 3 < 2 < log₂ 5`). -/
theorem three_vs_five_adic_fourier_parity :
    (∀ {m : ℕ}, 1 ≤ m →
      (∀ y : Fin (3 ^ m), taoMu m y ≤ (2 / 3 : ℚ) ^ m) ∧
      (∑ y : Fin (3 ^ m), (taoMu m y) ^ 2 ≤ (5 / 9 : ℚ) ^ m) ∧
      (∑ ξ ∈ Finset.range (3 ^ m), ‖fourierMu m ξ‖ ^ 2 ≤ (5 / 3 : ℝ) ^ m)) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      (∀ y : Fin (5 ^ m), taoMu5 m y ≤ (8 / 15 : ℚ) ^ m) ∧
      (∑ y : Fin (5 ^ m), (taoMu5 m y) ^ 2 ≤ (17 / 45 : ℚ) ^ m)) ∧
    ((8 / 15 : ℚ) < 2 / 3 ∧ (17 / 45 : ℚ) < 5 / 9) ∧
    (3 < 2 ^ 2 ∧ 2 ^ 2 < 5) := by
  refine ⟨fun hm => ⟨fun y => (tao_mu_linf_exp_decay hm y).2.2,
      tao_mu_l2_exp_decay hm, (tao_fourier_parseval_and_exp_decay hm).2⟩,
    fun hm => ⟨(tao_mu5_projective_and_exp_decay hm).2.2.1,
      (tao_mu5_projective_and_exp_decay hm).2.2.2⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by decide, by decide⟩⟩

end Pillar3FiveAdicAnalogue

end Collatz.Wave20.TaoThreeAdicMeasureAndFourier

/-!
===============================================================================
MANDATORY EOF AXIOM AUDIT (ALL PUBLIC THEOREMS)
===============================================================================
-/
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.two_pow_ord3_modEq
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_syracuse_markov_m_step_mixing
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_exact_pullback_identity
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_projective_consistency
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_prob_dist
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_linf_exp_decay
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_nonatomic
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_l2_step_contraction
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_l2_exp_decay
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_fourier_projection_compatibility
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_fourier_recursion
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_fourier_parseval_and_exp_decay
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_fourier_large_set_exp_small
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_fourier_mod_3_exact_and_spectral_gap
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu5_projective_and_exp_decay
#print axioms Collatz.Wave20.TaoThreeAdicMeasureAndFourier.three_vs_five_adic_fourier_parity
