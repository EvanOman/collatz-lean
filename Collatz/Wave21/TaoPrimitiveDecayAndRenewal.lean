import Collatz.Wave20.SyracusePushforwardAndSpectralGap
import Collatz.Wave19.TaoSyracuseMarkovAndLogDensity

/-!
# Wave 21C — Exact Cube-Root-of-Unity Fiber-Folding on Tao Eq. (6.1), Strict Level Contraction, `m ≥ 4` Primitive Drop (`≤ 1 / 31`), Finite Fourier/TV Discrepancy & Two-Stage `3`-Adic Log-Density Pooling Bridge

This module builds directly on Wave 20D (`Collatz.Wave20.SyracusePushforwardAndSpectralGap`) and
Wave 19E (`Collatz.Wave19.TaoSyracuseMarkovAndLogDensity`), with strictly targeted imports, zero
`sorry` / `admit` / `native_decide` / custom `axiom`, and zero warnings:

## Pillar 1 — Exact Cube-Root-of-Unity Fiber-Folding, Strict Level Contraction, `m ≥ 4` (`≤ 1/31`) & Finite Fourier / TV Discrepancy
- **`two_pow_ord3_lte_lift`:** Exact Lifting-the-Exponent identity
  `2 ^ ord3 m ≡ 1 + 3 ^ m [MOD 3 ^ (m + 1)]` for every `m ≥ 1`, its modular inverse
  `inv2 (m + 1) (ord3 m) ≡ 1 + 2 * 3 ^ m [MOD 3 ^ (m + 1)]`, and exact congruence behavior of
  `inv2 (m + 1) (a + j * ord3 m)` modulo `3 ^ m` and `3 ^ (m + 1)`.
- **`tao_fourier_triple_fiber_fold`:** Exact algebraic folding of the three indices
  `{a, a + L_m, a + 2 * L_m}` (`L_m = ord3 m`) in Tao (2022) Eq. (6.1), yielding the exact
  cube-root-of-unity factor `fiberFoldFactor m ω = 2^(2 L_m) + 2^{L_m} ω + ω^2` with exact squared
  norm `(2^(2 L_m) + 2^{L_m} + 1) * (2^{L_m} - 1)^2` and fiber-folded triangle inequality with
  explicit contraction factor `√(gammaSq m) < 1`.
- **`tao_fourier_strict_level_contraction`:** Universal STRICT level-by-level contraction on
  primitive frequencies `3 ∤ ξ` for EVERY `m ≥ 1`, with explicit `gammaSq m < 1` (and immediate
  one-line recovery of `1 / 7 = (3 / 7) * (1 / 3)` at `m = 1 → 2`).
- **`tao_fourier_m4_strict_primitive_drop`:** Purely algebraic `cos(3θ) = 4 cos³θ - 3 cos θ`
  certification of **`fourierSqNorm m ξ ≤ 1 / 31`** (and `‖fourierMu m ξ‖ ≤ 1 / √31`) for ALL
  `m ≥ 4` and ALL primitive `3 ∤ ξ` (cutting Wave 20D's `1 / 15` bound by more than `2×`).
- **`tao_mu_total_variation_and_l1_fourier_bound`:** Exact finite Plancherel / Parseval identity,
  `L^1` and `L^2` Fourier discrepancy inequalities, and total-variation bound on `Fin (3 ^ m)`,
  instantiated on `taoMu m` and linked directly to Wave 20D's `syrPushforwardDensity K M`.

## Pillar 2 — Exact Two-Stage `3`-Adic Pooling & Logarithmic-Density Contraction Bridge
- **`syr_log_weight_pushforward_identity`:** Exact pointwise logarithmic-weight pushforward identity
  `1 / n_t - (3^K / 2^S) * (1 / y_t) = syrCarry r_pat K / (2^S * n_t * y_t) ≥ 0` on every
  `2^(S+1)` Syracuse cylinder, exact carry ceiling `syrCarry r_pat K ≤ 3^K * 2^S`, finite-`t`
  ratio convergence to `1`, and clean `C * 2^S ≤ n` transfer bound `(1 + 1/C) * (3^K / 2^S) / y`.
- **`tao_pushforward_log_weight_transfer_theorem`:** Flagship two-stage `3`-adic pooling theorem
  directly on frozen `Collatz.iter`, showing exact cancellation of `2^S` into `3^K * syrPushforwardDensity K M r ≤ 3^K * taoMu K r`,
  paired with `L^∞` (`2^K`), `L^2` Cauchy-Schwarz (`(√5)^K`), and exact `L^1` Fourier-discrepancy
  (leading constant `1`) transfer bounds, plus `HasLogDensityZero` transfer for arbitrary Stage-2
  predicates and Korec exceptional sets.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave21.TaoPrimitiveDecayAndRenewal

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes
open Collatz.Wave20.SyracusePushforwardAndSpectralGap

local notation "harmonic" => Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.harmonic
local notation "logWeight" => Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.logWeight
local notation "HasLogDensityZero" => Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.HasLogDensityZero

/-!
===============================================================================
SECTION 0: SHARED ELEMENTARY HELPERS (REUSING WAVE 20D DEFINITIONS)
===============================================================================
-/

section SharedHelpers

private theorem ord3_pos_21c (m : ℕ) : 0 < ord3 m := by
  unfold ord3; positivity

private theorem ord3_ge_two_21c (m : ℕ) : 2 ≤ ord3 m := by
  unfold ord3
  have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem ord3_succ_21c {m : ℕ} (hm : 1 ≤ m) : ord3 (m + 1) = ord3 m * 3 := by
  unfold ord3
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

private theorem sum_Icc_mul_21c {R : Type*} [AddCommMonoid R] (L p : ℕ) (hL : 0 < L)
    (g : ℕ → R) :
    ∑ a ∈ Finset.Icc 1 (L * p), g a =
      ∑ t : Fin p, ∑ j ∈ Finset.Icc 1 L, g (j + t.val * L) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun a ha => (⟨(a - 1) / L, by
        simp only [Finset.mem_Icc] at ha; exact Nat.div_lt_of_lt_mul (by omega)⟩,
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
    have h1 := Nat.div_add_mod (a₁ - 1) L
    have h2 := Nat.div_add_mod (a₂ - 1) L
    have hq : (a₁ - 1) / L = (a₂ - 1) / L := heq.1
    have hr : (a₁ - 1) % L = (a₂ - 1) % L := by omega
    rw [hq, hr] at h1; omega
  · intro ⟨t, j⟩ htj
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at htj
    have ht := t.isLt
    refine ⟨j + t.val * L, ?_, ?_⟩
    · simp only [Finset.mem_Icc]; exact ⟨by omega, by nlinarith⟩
    · apply Prod.ext
      · apply Fin.ext; dsimp
        have hsub : j + t.val * L - 1 = (j - 1) + t.val * L := by omega
        rw [hsub, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
      · dsimp
        have hsub : j + t.val * L - 1 = (j - 1) + t.val * L := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha; dsimp
    have h := Nat.mod_add_div (a - 1) L
    have hmul : (a - 1) / L * L = L * ((a - 1) / L) := Nat.mul_comm _ _
    congr 1; omega

private theorem sum_pow_two_Icc_21c (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) = (2 : ℝ) ^ L - 1 := by
  have hbij :
      ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) = ∑ j ∈ Finset.range L, (2 : ℝ) ^ j := by
    refine Finset.sum_bij (fun a _ => L - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
    · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨L - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) L
  linarith

private theorem e3_zero_21c (m : ℕ) : e3 m 0 = 1 := by unfold e3; simp

private theorem e3_add_21c (m a b : ℕ) : e3 m (a + b) = e3 m a * e3 m b := by
  unfold e3; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem e3_mul_pow_21c (m a b : ℕ) : e3 m (a * b) = (e3 m b) ^ a := by
  induction a with
  | zero => simp [e3_zero_21c]
  | succ a ih =>
    rw [Nat.succ_mul, e3_add_21c, ih, pow_succ]

private theorem e3_pow_period_21c (m k : ℕ) : e3 m (k * 3 ^ m) = 1 := by
  unfold e3
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have harg : 2 * Real.pi * Complex.I * ((k * 3 ^ m : ℕ) : ℂ) / (3 ^ m : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [h3ne]
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem e3_modEq_21c {m a b : ℕ} (h : a ≡ b [MOD 3 ^ m]) : e3 m a = e3 m b := by
  have hmod : ∀ n : ℕ, e3 m n = e3 m (n % 3 ^ m) := by
    intro n
    have hdiv := Nat.mod_add_div n (3 ^ m)
    conv_lhs => rw [← hdiv, mul_comm (3 ^ m) (n / 3 ^ m)]
    rw [e3_add_21c, e3_pow_period_21c, mul_one]
  rw [hmod a, hmod b, h]

private theorem e3_succ_three_mul_21c (m k : ℕ) : e3 (m + 1) (3 * k) = e3 m k := by
  unfold e3; congr 1
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast; rw [pow_succ]; field_simp [h3ne]

private theorem e3_succ_pow_mul_21c (m k : ℕ) : e3 (m + 1) (k * 3 ^ m) = e3 1 k := by
  unfold e3; congr 1
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast; rw [pow_succ, pow_one]; field_simp [h3ne]

private theorem norm_e3_21c (m k : ℕ) : ‖e3 m k‖ = 1 := by
  unfold e3
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem e3_re_im_21c (m k : ℕ) :
    (e3 m k).re = Real.cos (2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ)) ∧
    (e3 m k).im = Real.sin (2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ)) := by
  unfold e3
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private theorem conj_e3_21c (m k : ℕ) :
    starRingEnd ℂ (e3 m k) = e3 m (3 ^ m - k % 3 ^ m) := by
  have hlt : k % 3 ^ m < 3 ^ m := Nat.mod_lt k (by positivity)
  have h1 : e3 m k = e3 m (k % 3 ^ m) := e3_modEq_21c (Nat.mod_modEq k (3 ^ m)).symm
  rw [h1]
  have hmul : e3 m (k % 3 ^ m) * e3 m (3 ^ m - k % 3 ^ m) = 1 := by
    rw [← e3_add_21c, Nat.add_sub_of_le (le_of_lt hlt)]
    simpa using e3_pow_period_21c m 1
  have hconj_mul : e3 m (k % 3 ^ m) * starRingEnd ℂ (e3 m (k % 3 ^ m)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e3_21c]; norm_num
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hconj_mul.trans hmul.symm)

private theorem inv2_mul_two_modEq_21c (m a : ℕ) : 2 ^ a * inv2 m a ≡ 1 [MOD 3 ^ m] := by
  unfold inv2; rw [← mul_pow]
  have hodd : 3 ^ m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hbase : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  rw [hbase]
  simpa [one_pow] using (by simp [Nat.ModEq] : 3 ^ m + 1 ≡ 1 [MOD 3 ^ m]).pow a

private theorem not_dvd_three_inv2_mul_21c {m a ξ : ℕ} (hm : 1 ≤ m) (hξ : ¬ (3 ∣ ξ)) :
    ¬ (3 ∣ inv2 m a * ξ) := by
  intro hdvd
  have hmul : 2 ^ a * inv2 m a ≡ 1 [MOD 3] :=
    (inv2_mul_two_modEq_21c m a).of_dvd (dvd_pow_self 3 (by omega))
  have hdvd3 : 3 ∣ 2 ^ a * inv2 m a * ξ := by
    rw [mul_assoc]; exact dvd_mul_of_dvd_right hdvd _
  have hmod0 : (2 ^ a * inv2 m a * ξ) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd3
  have hmodξ : 2 ^ a * inv2 m a * ξ ≡ ξ [MOD 3] := by simpa [one_mul] using hmul.mul_right ξ
  rw [Nat.ModEq, hmod0] at hmodξ
  exact hξ (Nat.dvd_of_mod_eq_zero hmodξ.symm)

private theorem taoMu_prob_dist_21c (m : ℕ) :
    (∀ y : Fin (3 ^ m), 0 ≤ taoMu m y) ∧ ∑ y : Fin (3 ^ m), taoMu m y = 1 := by
  cases m with
  | zero =>
    constructor
    · intro y; simp [taoMu]
    · simp [taoMu]
  | succ k =>
    have hK : 1 ≤ k + 1 := by omega
    have hM := syr_pushforward_exact_multiplicity.2.1 (K := k + 1) (M := k + 1) hK le_rfl
    constructor
    · intro y
      have h1 := (hM y).1
      have h2 : 0 ≤ syrPushforwardDensity (k + 1) (k + 1) y := by
        unfold syrPushforwardDensity syrPushforwardDensityQ; push_cast; positivity
      have hR : (0 : ℝ) ≤ (taoMu (k + 1) y : ℝ) := by linarith
      exact_mod_cast hR
    · have hsumC : (∑ r : Fin (3 ^ (k + 1)), (taoMu (k + 1) r : ℂ)) = 1 := by
        have h0 := (tao_fourier_projection_and_recursion hK 0).2.1
        unfold fourierMu at h0
        simpa [zero_mul, e3_zero_21c] using h0
      have hre := congrArg Complex.re hsumC
      simp only [Complex.re_sum, Complex.one_re] at hre
      have hsumR : ∑ r : Fin (3 ^ (k + 1)), (taoMu (k + 1) r : ℝ) = 1 := by
        have hre_eq : ∀ r : Fin (3 ^ (k + 1)), ((taoMu (k + 1) r : ℂ)).re = (taoMu (k + 1) r : ℝ) := by
          intro r
          have hr : (taoMu (k + 1) r : ℂ) = ((taoMu (k + 1) r : ℝ) : ℂ) := by norm_cast
          rw [hr, Complex.ofReal_re]
        simp_rw [← hre_eq]; exact hre
      exact_mod_cast hsumR

private theorem taoMu_linf_exp_decay_21c :
    ∀ m : ℕ, ∀ y : Fin (3 ^ m), taoMu m y ≤ (2 / 3 : ℚ) ^ m := by
  intro m
  induction m with
  | zero => intro y; simp [taoMu]
  | succ m ih =>
    intro y
    change liftMap3 m (taoMu m) y ≤ (2 / 3 : ℚ) ^ (m + 1)
    unfold liftMap3
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ ord3 (m + 1) - 1 := by
      have h2 : (4 : ℚ) ≤ (2 : ℚ) ^ ord3 (m + 1) := by
        calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
          _ ≤ (2 : ℚ) ^ ord3 (m + 1) := by
              exact_mod_cast Nat.pow_le_pow_right (by decide) (ord3_ge_two_21c (m + 1))
      linarith
    have h2pow_mod3 : ∀ a : ℕ, 2 ^ a % 3 = if a % 2 = 0 then 1 else 2 := by
      intro a
      induction a with
      | zero => decide
      | succ a ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
    have hcond_iff : ∀ a : ℕ, (2 ^ a * y.val) % 3 = 1 ↔
        (y.val % 3 = 1 ∧ a % 2 = 0) ∨ (y.val % 3 = 2 ∧ a % 2 = 1) := by
      intro a
      rw [Nat.mul_mod, h2pow_mod3 a]
      have hy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases hy with hy | hy | hy <;> simp [ha, hy]
    have hstep1 :
        (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (2 ^ a * y.val) % 3 = 1 then
            (2 : ℚ) ^ (ord3 (m + 1) - a) * taoMu m (pullbackPre3 m a y)
          else 0) / ((2 : ℚ) ^ ord3 (m + 1) - 1) ≤
        ((∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (ord3 (m + 1) - a) else 0) /
          ((2 : ℚ) ^ ord3 (m + 1) - 1)) * (2 / 3 : ℚ) ^ m := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
      · simp
    -- Bound the active geometric sum by `(2 / 3) * (2 ^ (2 * T) - 1)` where `T = 3 ^ m`
    set T := 3 ^ m
    have hord : ord3 (m + 1) = 2 * T := rfl
    have hsum_even : ∑ k ∈ Finset.range T, (4 : ℚ) ^ k = ((2 : ℚ) ^ (2 * T) - 1) / 3 := by
      have hg := geom_sum_eq (by norm_num : (4 : ℚ) ≠ 1) T
      rw [hg, show (4 : ℚ) ^ T = (2 : ℚ) ^ (2 * T) by rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]]
      ring
    have hactive_le :
        (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (ord3 (m + 1) - a) else 0) ≤
        (2 / 3 : ℚ) * ((2 : ℚ) ^ ord3 (m + 1) - 1) := by
      rw [hord]
      have hy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      rcases hy with hy0 | hy1 | hy2
      · have hzero : ∀ a ∈ Finset.Icc 1 (2 * T),
            (if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (2 * T - a) else 0) = 0 := by
          intro a _
          have : (2 ^ a * y.val) % 3 = 0 := by rw [Nat.mul_mod, hy0]; simp
          simp [this]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
        have : (0 : ℚ) < (2 : ℚ) ^ (2 * T) - 1 := by simpa [hord] using hden_pos
        linarith
      · have hfilt : ∑ a ∈ Finset.Icc 1 (2 * T),
            (if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (2 * T - a) else 0) =
            ∑ k ∈ Finset.range T, (4 : ℚ) ^ k := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun a _ => T - a / 2) ?_ ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy1] at ha
            simp only [Finset.mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ heq
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy1] at ha₁ ha₂
            omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨2 * (T - k), ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy1]
            exact ⟨⟨by omega, by omega⟩, Or.inl ⟨trivial, by omega⟩⟩
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy1] at ha
            have hexp : 2 * T - a = 2 * (T - a / 2) := by omega
            rw [hexp, pow_mul]; norm_num
        rw [hfilt, hsum_even]
        have : (0 : ℚ) < (2 : ℚ) ^ (2 * T) - 1 := by simpa [hord] using hden_pos
        linarith
      · have hfilt : ∑ a ∈ Finset.Icc 1 (2 * T),
            (if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (2 * T - a) else 0) =
            2 * ∑ k ∈ Finset.range T, (4 : ℚ) ^ k := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun a _ => T - 1 - a / 2) ?_ ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy2] at ha
            simp only [Finset.mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ heq
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy2] at ha₁ ha₂
            omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨2 * (T - 1 - k) + 1, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy2]
            exact ⟨⟨by omega, by omega⟩, Or.inr ⟨trivial, by omega⟩⟩
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_Icc, hcond_iff, hy2] at ha
            have hexp : 2 * T - a = 1 + 2 * (T - 1 - a / 2) := by omega
            rw [hexp, pow_add, pow_one, pow_mul]; norm_num
        rw [hfilt, hsum_even]; ring_nf; exact le_rfl
    have hdiv_le :
        (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (ord3 (m + 1) - a) else 0) /
          ((2 : ℚ) ^ ord3 (m + 1) - 1) ≤ 2 / 3 := by
      rw [div_le_iff₀ hden_pos]; exact hactive_le
    calc liftMap3 m (taoMu m) y
        ≤ ((∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
            if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (ord3 (m + 1) - a) else 0) /
            ((2 : ℚ) ^ ord3 (m + 1) - 1)) * (2 / 3 : ℚ) ^ m := hstep1
      _ ≤ (2 / 3 : ℚ) * (2 / 3 : ℚ) ^ m :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (2 / 3 : ℚ) ^ (m + 1) := by rw [pow_succ']

private theorem taoMu_l2_exp_decay_21c {m : ℕ} (hm : 1 ≤ m) :
    ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2 ≤ (5 / 9 : ℝ) ^ m := by
  -- Use `syr_pushforward_exact_multiplicity` convergence + `L^2` bound `≤ (5/9)^m`!
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2) - (5 / 9 : ℝ) ^ m
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hchoose : ∃ M : ℕ, m ≤ M ∧ (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ M < δ / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ m * 3 / (δ / 2))
    refine ⟨max m (n + 1), le_max_left _ _, ?_⟩
    set M := max m (n + 1)
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have : 1 ≤ M := le_trans hm (le_max_left _ _)
      exact_mod_cast this
    have hbern : 1 + (M : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ M := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) M
      rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at h
      linarith
    have hinv : (3 / 4 : ℝ) ^ M ≤ 3 / (M : ℝ) := by
      have hprod : (3 / 4 : ℝ) ^ M * (4 / 3 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
      rw [le_div_iff₀ hMpos]
      have h34_nn : 0 ≤ (3 / 4 : ℝ) ^ M := by positivity
      nlinarith
    have hMnR : (n : ℝ) < (M : ℝ) := by
      have : n < M := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
      exact_mod_cast this
    calc (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ M
        ≤ (2 : ℝ) ^ m * (3 / (M : ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((2 : ℝ) ^ m * 3) / (M : ℝ) := by ring
      _ < δ / 2 := by
          rw [div_lt_iff₀ hMpos]
          have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp hn
          nlinarith
  obtain ⟨M, hKM, hsmall⟩ := hchoose
  have hsand := syr_pushforward_exact_multiplicity.2.1 hm hKM
  have hl2 := syr_pushforward_exact_multiplicity.2.2.2 hm hKM
  -- Compare `∑ (taoMu)^2 - ∑ (push)^2 = ∑ (taoMu - push) * (taoMu + push) ≤ 2 * ∑ (taoMu - push)`
  have hdiff : (∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2) -
      (∑ y : Fin (3 ^ m), (syrPushforwardDensity m M y) ^ 2) ≤
      2 * (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ M := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ y : Fin (3 ^ m), (((taoMu m y : ℝ)) ^ 2 - (syrPushforwardDensity m M y) ^ 2)
        = ∑ y : Fin (3 ^ m),
            ((taoMu m y : ℝ) - syrPushforwardDensity m M y) *
              ((taoMu m y : ℝ) + syrPushforwardDensity m M y) := by
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ) - syrPushforwardDensity m M y) * 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hnn := (hsand y).1
          have hmu_le1 : (taoMu m y : ℝ) ≤ 1 := by
            have h1 : taoMu m y ≤ (2 / 3 : ℚ) ^ m := taoMu_linf_exp_decay_21c m y
            have h2 : (2 / 3 : ℚ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            exact_mod_cast h1.trans h2
          have hpush_le1 : syrPushforwardDensity m M y ≤ 1 := by linarith
          exact mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = 2 * ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ) - syrPushforwardDensity m M y) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * ((2 : ℝ) ^ m * (3 / 4 : ℝ) ^ M) := by
          have h0 : Fin (3 ^ m) := ⟨0, by positivity⟩
          have heq := (hsand h0).2.2.1
          have hbd := (hsand h0).2.2.2
          rw [heq]; linarith
      _ = 2 * (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ M := by ring
  linarith

end SharedHelpers

/-!
===============================================================================
SECTION 1: PILLAR 1 — EXACT LTE LIFT, CUBE-ROOT-OF-UNITY FIBER-FOLDING ON
TAO EQ. (6.1), STRICT LEVEL CONTRACTION, `m ≥ 4` (`≤ 1 / 31`) & FOURIER/TV
===============================================================================
-/

section Pillar1FiberFoldingAndM4

/-- **Pillar 1.1a — Exact LTE Lift of `2 ^ ord3 m` and `inv2 (m + 1)` Modulo `3 ^ (m + 1)`:**
For EVERY `m ≥ 1`:
1. `2 ^ ord3 m ≡ 1 + 3 ^ m [MOD 3 ^ (m + 1)]` (exact constant `c_m = 1` for ALL `m ≥ 1`!),
2. `inv2 (m + 1) (ord3 m) ≡ 1 + 2 * 3 ^ m [MOD 3 ^ (m + 1)]`,
3. For every `a j : ℕ`:
   - `inv2 (m + 1) (a + j * ord3 m) ≡ inv2 m a [MOD 3 ^ m]` (independent of `j`!), AND
   - `inv2 (m + 1) (a + j * ord3 m) ≡ inv2 (m + 1) a * (1 + 2 * j * 3 ^ m) [MOD 3 ^ (m + 1)]`. -/
theorem two_pow_ord3_lte_lift {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ord3 m ≡ 1 + 3 ^ m [MOD 3 ^ (m + 1)] ∧
    inv2 (m + 1) (ord3 m) ≡ 1 + 2 * 3 ^ m [MOD 3 ^ (m + 1)] ∧
    (∀ a j : ℕ, inv2 (m + 1) (a + j * ord3 m) ≡ inv2 m a [MOD 3 ^ m]) ∧
    (∀ a j : ℕ, inv2 (m + 1) (a + j * ord3 m) ≡
      inv2 (m + 1) a * (1 + 2 * j * 3 ^ m) [MOD 3 ^ (m + 1)]) := by
  have hlte : ∀ k : ℕ, 2 ^ (2 * 3 ^ k) ≡ 1 + 3 ^ (k + 1) [MOD 3 ^ (k + 2)] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hge : 1 + 3 ^ (k + 1) ≤ 2 ^ (2 * 3 ^ k) := by
        have h1 : 3 ^ (k + 1) + 1 ≤ 2 ^ (2 * 3 ^ k) := by
          have hpow : 3 ^ (k + 1) < 2 ^ (2 * 3 ^ k) := by
            have : ∀ n : ℕ, 3 ^ (n + 1) < 2 ^ (2 * 3 ^ n) := by
              intro n
              induction n with
              | zero => decide
              | succ n ihn =>
                have h3 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by rw [pow_succ']
                have h2 : 2 ^ (2 * 3 ^ (n + 1)) = (2 ^ (2 * 3 ^ n)) ^ 3 := by
                  rw [← pow_mul, show 2 * 3 ^ n * 3 = 2 * 3 ^ (n + 1) by ring]
                have hge4 : 4 ≤ 2 ^ (2 * 3 ^ n) := by
                  have : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
                  calc 4 = 2 ^ 2 := by norm_num
                    _ ≤ 2 ^ (2 * 3 ^ n) := Nat.pow_le_pow_right (by decide) (by omega)
                rw [h3, h2]
                set a := 2 ^ (2 * 3 ^ n)
                have ha2 : 4 * a ≤ a * a := Nat.mul_le_mul_right a hge4
                have ha3 : 16 * a ≤ a ^ 3 := by
                  calc 16 * a = 4 * (4 * a) := by ring
                    _ ≤ a * (a * a) := Nat.mul_le_mul hge4 ha2
                    _ = a ^ 3 := by ring
                omega
            exact this k
          omega
        omega
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hge).mp ih.symm
      have heq : 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * (1 + 3 * q) := by
        have h3 : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := pow_succ 3 (k + 1)
        rw [h3] at hq
        have hdist : 1 + 3 ^ (k + 1) + 3 ^ (k + 1) * 3 * q = 1 + 3 ^ (k + 1) * (1 + 3 * q) := by ring
        omega
      have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul, show 2 * 3 ^ k * 3 = 2 * 3 ^ (k + 1) by ring]
      set r := 1 + 3 * q
      have hexp :
          (1 + 3 ^ (k + 1) * r) ^ 3 =
            1 + 3 ^ (k + 2) +
              3 ^ (k + 3) * (q + 3 ^ k * r ^ 2 + 3 ^ (2 * k) * r ^ 3) := by
        have h3a : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
        have h3b : 3 * 3 ^ (k + 2) = 3 ^ (k + 3) := (pow_succ' 3 (k + 2)).symm
        have h3c : 3 ^ (k + 3) * 3 ^ k = 3 * (3 ^ (k + 1)) ^ 2 := by
          rw [← pow_add, show k + 3 + k = 2 * k + 3 by omega]
          have : (3 ^ (k + 1)) ^ 2 = 3 ^ (2 * k + 2) := by
            rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
          rw [this, show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ']
        have h3d : 3 ^ (k + 3) * 3 ^ (2 * k) = (3 ^ (k + 1)) ^ 3 := by
          rw [← pow_add, ← pow_mul, show k + 3 + 2 * k = (k + 1) * 3 by omega]
        calc (1 + 3 ^ (k + 1) * r) ^ 3
            = 1 + (3 * 3 ^ (k + 1)) * r + (3 * (3 ^ (k + 1)) ^ 2) * r ^ 2 +
                ((3 ^ (k + 1)) ^ 3) * r ^ 3 := by ring
          _ = 1 + 3 ^ (k + 2) * (1 + 3 * q) + (3 ^ (k + 3) * 3 ^ k) * r ^ 2 +
                (3 ^ (k + 3) * 3 ^ (2 * k)) * r ^ 3 := by rw [← h3a, ← h3c, ← h3d]
          _ = 1 + 3 ^ (k + 2) + (3 * 3 ^ (k + 2)) * q +
                (3 ^ (k + 3) * 3 ^ k) * r ^ 2 + (3 ^ (k + 3) * 3 ^ (2 * k)) * r ^ 3 := by ring
          _ = 1 + 3 ^ (k + 2) + 3 ^ (k + 3) * q +
                (3 ^ (k + 3) * 3 ^ k) * r ^ 2 + (3 ^ (k + 3) * 3 ^ (2 * k)) * r ^ 3 := by
              rw [h3b]
          _ = 1 + 3 ^ (k + 2) + 3 ^ (k + 3) * (q + 3 ^ k * r ^ 2 + 3 ^ (2 * k) * r ^ 3) := by ring
      rw [hpow, heq, hexp]
      have h0 : 3 ^ (k + 3) * (q + 3 ^ k * r ^ 2 + 3 ^ (2 * k) * r ^ 3) ≡ 0 [MOD 3 ^ (k + 3)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hfin := h0.add_left (1 + 3 ^ (k + 2))
      rw [Nat.add_zero] at hfin; exact hfin
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 ^ ord3 (k + 1) ≡ 1 + 3 ^ (k + 1) [MOD 3 ^ (k + 2)] := by
    simpa [ord3] using hlte k
  have h2 : inv2 (k + 2) (ord3 (k + 1)) ≡ 1 + 2 * 3 ^ (k + 1) [MOD 3 ^ (k + 2)] := by
    have hmul1 : 2 ^ ord3 (k + 1) * inv2 (k + 2) (ord3 (k + 1)) ≡ 1 [MOD 3 ^ (k + 2)] :=
      inv2_mul_two_modEq_21c (k + 2) (ord3 (k + 1))
    have hmul2 : (1 + 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1)) ≡ 1 [MOD 3 ^ (k + 2)] := by
      have hexp : (1 + 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1)) =
          1 + 3 ^ (k + 2) * (1 + 2 * 3 ^ k) := by
        have h3a : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
        have h3b : 3 ^ (k + 2) * 3 ^ k = (3 ^ (k + 1)) ^ 2 := by
          rw [← pow_add, ← pow_mul, show k + 2 + k = (k + 1) * 2 by omega]
        calc (1 + 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1))
            = 1 + (3 * 3 ^ (k + 1)) + 2 * (3 ^ (k + 1)) ^ 2 := by ring
          _ = 1 + 3 ^ (k + 2) + 2 * (3 ^ (k + 2) * 3 ^ k) := by rw [← h3a, ← h3b]
          _ = 1 + 3 ^ (k + 2) * (1 + 2 * 3 ^ k) := by ring
      rw [hexp]
      have h0 : 3 ^ (k + 2) * (1 + 2 * 3 ^ k) ≡ 0 [MOD 3 ^ (k + 2)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hfin := h0.add_left 1
      rw [Nat.add_zero] at hfin; exact hfin
    have hmul3 : 2 ^ ord3 (k + 1) * (1 + 2 * 3 ^ (k + 1)) ≡ 1 [MOD 3 ^ (k + 2)] :=
      (h1.mul_right _).trans hmul2
    have hcop : Nat.Coprime (2 ^ ord3 (k + 1)) (3 ^ (k + 2)) :=
      (by decide : Nat.Coprime 2 3).pow _ _
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm (hmul1.trans hmul3.symm)
  have hpow_j : ∀ j : ℕ, (1 + 2 * 3 ^ (k + 1)) ^ j ≡ 1 + 2 * j * 3 ^ (k + 1) [MOD 3 ^ (k + 2)] := by
    intro j
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [pow_succ]
      have hstep := ih.mul_right (1 + 2 * 3 ^ (k + 1))
      have hexp : (1 + 2 * j * 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1)) =
          (1 + 2 * (j + 1) * 3 ^ (k + 1)) + 3 ^ (k + 2) * (4 * j * 3 ^ k) := by
        have h3b : 3 ^ (k + 2) * 3 ^ k = (3 ^ (k + 1)) ^ 2 := by
          rw [← pow_add, ← pow_mul, show k + 2 + k = (k + 1) * 2 by omega]
        calc (1 + 2 * j * 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1))
            = (1 + 2 * (j + 1) * 3 ^ (k + 1)) + 4 * j * (3 ^ (k + 1)) ^ 2 := by ring
          _ = (1 + 2 * (j + 1) * 3 ^ (k + 1)) + 4 * j * (3 ^ (k + 2) * 3 ^ k) := by rw [← h3b]
          _ = (1 + 2 * (j + 1) * 3 ^ (k + 1)) + 3 ^ (k + 2) * (4 * j * 3 ^ k) := by ring
      have hmod_step : (1 + 2 * j * 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1)) ≡
          1 + 2 * (j + 1) * 3 ^ (k + 1) [MOD 3 ^ (k + 2)] := by
        rw [hexp]
        have h0 : 3 ^ (k + 2) * (4 * j * 3 ^ k) ≡ 0 [MOD 3 ^ (k + 2)] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
        have hfin := h0.add_left (1 + 2 * (j + 1) * 3 ^ (k + 1))
        rw [Nat.add_zero] at hfin; exact hfin
      exact hstep.trans hmod_step
  have h4 : ∀ a j : ℕ, inv2 (k + 2) (a + j * ord3 (k + 1)) ≡
      inv2 (k + 2) a * (1 + 2 * j * 3 ^ (k + 1)) [MOD 3 ^ (k + 2)] := by
    intro a j
    have hsplit : inv2 (k + 2) (a + j * ord3 (k + 1)) =
        inv2 (k + 2) a * (inv2 (k + 2) (ord3 (k + 1))) ^ j := by
      unfold inv2; rw [pow_add, mul_comm j _, pow_mul]
    rw [hsplit]
    exact ((h2.pow j).trans (hpow_j j)).mul_left _
  have h3 : ∀ a j : ℕ, inv2 (k + 2) (a + j * ord3 (k + 1)) ≡ inv2 (k + 1) a [MOD 3 ^ (k + 1)] := by
    intro a j
    have ha_mod : inv2 (k + 2) a ≡ inv2 (k + 1) a [MOD 3 ^ (k + 1)] := by
      have hm1 : 2 ^ a * inv2 (k + 2) a ≡ 1 [MOD 3 ^ (k + 1)] :=
        (inv2_mul_two_modEq_21c (k + 2) a).of_dvd ⟨3, pow_succ 3 (k + 1)⟩
      have hm2 : 2 ^ a * inv2 (k + 1) a ≡ 1 [MOD 3 ^ (k + 1)] :=
        inv2_mul_two_modEq_21c (k + 1) a
      have hcop : Nat.Coprime (2 ^ a) (3 ^ (k + 1)) := (by decide : Nat.Coprime 2 3).pow _ _
      exact Nat.ModEq.cancel_left_of_coprime hcop.symm (hm1.trans hm2.symm)
    have hj_mod : 1 + 2 * j * 3 ^ (k + 1) ≡ 1 [MOD 3 ^ (k + 1)] := by
      have h0 : 2 * j * 3 ^ (k + 1) ≡ 0 [MOD 3 ^ (k + 1)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      have hfin := h0.add_left 1
      rw [Nat.add_zero] at hfin; exact hfin
    have hdown := (h4 a j).of_dvd ⟨3, pow_succ 3 (k + 1)⟩
    exact hdown.trans (by simpa [mul_one] using ha_mod.mul hj_mod)
  exact ⟨h1, h2, h3, h4⟩

/-- Exact algebraic cube-root-of-unity fiber-folding polynomial `2^(2 L_m) + 2^{L_m} ω + ω^2`. -/
def fiberFoldFactor (m : ℕ) (ω : ℂ) : ℂ :=
  ((2 : ℂ) ^ ord3 m) ^ 2 + (2 : ℂ) ^ ord3 m * ω + ω ^ 2

/-- Exact squared contraction factor `γ_m^2 = (2^{L_m} - 1)^2 / (2^(2 L_m) + 2^{L_m} + 1) < 1`. -/
noncomputable def gammaSq (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ ord3 m - 1) ^ 2 / (((2 : ℝ) ^ ord3 m) ^ 2 + (2 : ℝ) ^ ord3 m + 1)

private theorem e3_one_primitive_props {d : ℕ} (hd : d % 3 = 1 ∨ d % 3 = 2) :
    (e3 1 d).re = -(1 / 2) ∧ (e3 1 d).im ^ 2 = 3 / 4 ∧
    (e3 1 d) ^ 2 + e3 1 d + 1 = 0 := by
  have hmod : e3 1 d = e3 1 (d % 3) := e3_modEq_21c (by simpa using (Nat.mod_modEq d 3).symm)
  rw [hmod]
  have he1 : (e3 1 1).re = -(1 / 2) ∧ (e3 1 1).im = Real.sqrt 3 / 2 := by
    have ⟨hre, him⟩ := e3_re_im_21c 1 1
    simp only [Nat.cast_one, mul_one, pow_one] at hre him
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    exact ⟨hre.trans hcos, him.trans hsin⟩
  have he2 : (e3 1 2).re = -(1 / 2) ∧ (e3 1 2).im = -(Real.sqrt 3 / 2) := by
    have ⟨hre, him⟩ := e3_re_im_21c 1 2
    simp only [Nat.cast_ofNat, pow_one] at hre him
    have hcos : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi * 2 / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
    exact ⟨hre.trans hcos, him.trans hsin⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases hd with h1 | h2
  · rw [h1]
    refine ⟨he1.1, ?_, ?_⟩
    · rw [he1.2]; nlinarith
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, sq, Complex.mul_re, he1.1, he1.2]
        nlinarith
      · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, sq, Complex.mul_im, he1.1, he1.2]
        ring
  · rw [h2]
    refine ⟨he2.1, ?_, ?_⟩
    · rw [he2.2]; nlinarith
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, sq, Complex.mul_re, he2.1, he2.2]
        nlinarith
      · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, sq, Complex.mul_im, he2.1, he2.2]
        ring

/-- **Pillar 1.1b Flagship — Exact Cube-Root-of-Unity Fiber-Folding on Tao (2022) Eq. (6.1):**
For EVERY `m ≥ 1` (`L_m = ord3 m`, `L_{m+1} = 3 * L_m`):
1. Exact folded identity for EVERY `ξ : ℕ`:
   `fourierMu (m + 1) ξ = (1 / (2 ^ (3 * L_m) - 1)) * ∑ a ∈ Icc 1 L_m, 2 ^ (L_m - a) * fiberFoldFactor m (e3 1 (2 * inv2 (m + 1) a * ξ)) * e3 (m + 1) (inv2 (m + 1) a * ξ) * fourierMu m (inv2 m a * ξ)`.
2. Exact primitive fiber-fold squared norm: for any `d` with `d % 3 = 1 ∨ d % 3 = 2`,
   `‖fiberFoldFactor m (e3 1 d)‖ ^ 2 = ((2 ^ L_m)^2 + 2 ^ L_m + 1) * (2 ^ L_m - 1)^2` and
   `‖fiberFoldFactor m (e3 1 d)‖ / ((2 ^ L_m)^2 + 2 ^ L_m + 1) = Real.sqrt (gammaSq m)`.
3. Exact algebraic formula & strict contraction bounds:
   `gammaSq m = 1 - 3 * 2 ^ L_m / ((2 ^ L_m)^2 + 2 ^ L_m + 1)`, `0 < gammaSq m`, `gammaSq m < 1`,
   and `Real.sqrt (gammaSq m) < 1`.
4. Exact fiber-folded triangle inequality for EVERY primitive `ξ` (`¬ (3 ∣ ξ)`):
   `‖fourierMu (m + 1) ξ‖ ≤ Real.sqrt (gammaSq m) * ((1 / (2 ^ L_m - 1)) * ∑ a ∈ Icc 1 L_m, 2 ^ (L_m - a) * ‖fourierMu m (inv2 m a * ξ)‖)`. -/
theorem tao_fourier_triple_fiber_fold {m : ℕ} (hm : 1 ≤ m) :
    (∀ ξ : ℕ,
      fourierMu (m + 1) ξ =
        (1 / ((2 : ℂ) ^ (3 * ord3 m) - 1)) *
          ∑ a ∈ Finset.Icc 1 (ord3 m),
            (2 : ℂ) ^ (ord3 m - a) *
              fiberFoldFactor m (e3 1 (2 * inv2 (m + 1) a * ξ)) *
              e3 (m + 1) (inv2 (m + 1) a * ξ) *
              fourierMu m (inv2 m a * ξ)) ∧
    (∀ d : ℕ, d % 3 = 1 ∨ d % 3 = 2 →
      ‖fiberFoldFactor m (e3 1 d)‖ ^ 2 =
        (((2 : ℝ) ^ ord3 m) ^ 2 + (2 : ℝ) ^ ord3 m + 1) * ((2 : ℝ) ^ ord3 m - 1) ^ 2 ∧
      ‖fiberFoldFactor m (e3 1 d)‖ / (((2 : ℝ) ^ ord3 m) ^ 2 + (2 : ℝ) ^ ord3 m + 1) =
        Real.sqrt (gammaSq m)) ∧
    (gammaSq m = 1 - 3 * (2 : ℝ) ^ ord3 m / (((2 : ℝ) ^ ord3 m) ^ 2 + (2 : ℝ) ^ ord3 m + 1) ∧
      0 < gammaSq m ∧ gammaSq m < 1 ∧ Real.sqrt (gammaSq m) < 1) ∧
    (∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖fourierMu (m + 1) ξ‖ ≤
        Real.sqrt (gammaSq m) *
          ((1 / ((2 : ℝ) ^ ord3 m - 1)) *
            ∑ a ∈ Finset.Icc 1 (ord3 m),
              (2 : ℝ) ^ (ord3 m - a) * ‖fourierMu m (inv2 m a * ξ)‖)) := by
  set L := ord3 m
  have hL_pos : 0 < L := ord3_pos_21c m
  have hL_ge2 : 2 ≤ L := ord3_ge_two_21c m
  have hord : ord3 (m + 1) = L * 3 := ord3_succ_21c hm
  have hord' : ord3 (m + 1) = 3 * L := by rw [hord]; ring
  have hlte := two_pow_ord3_lte_lift hm
  -- Part 1: exact algebraic fiber-folding
  have hfold_eq : ∀ ξ : ℕ,
      fourierMu (m + 1) ξ =
        (1 / ((2 : ℂ) ^ (3 * L) - 1)) *
          ∑ a ∈ Finset.Icc 1 L,
            (2 : ℂ) ^ (L - a) *
              fiberFoldFactor m (e3 1 (2 * inv2 (m + 1) a * ξ)) *
              e3 (m + 1) (inv2 (m + 1) a * ξ) *
              fourierMu m (inv2 m a * ξ) := by
    intro ξ
    rw [(tao_fourier_projection_and_recursion hm ξ).2.2, hord,
      sum_Icc_mul_21c L 3 hL_pos, Finset.sum_comm, show L * 3 = 3 * L by ring]
    refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
    have ha_le : a ≤ L := (Finset.mem_Icc.mp ha).2
    have hterm : ∀ t : Fin 3,
        (2 : ℂ) ^ (3 * L - (a + t.val * L)) *
          e3 (m + 1) (inv2 (m + 1) (a + t.val * L) * ξ) *
          fourierMu m (inv2 (m + 1) (a + t.val * L) * ξ) =
        ((2 : ℂ) ^ L) ^ (2 - t.val) * (e3 1 (2 * inv2 (m + 1) a * ξ)) ^ t.val *
          ((2 : ℂ) ^ (L - a) * e3 (m + 1) (inv2 (m + 1) a * ξ) * fourierMu m (inv2 m a * ξ)) := by
      intro t
      have ht := t.isLt
      have hpow : (2 : ℂ) ^ (3 * L - (a + t.val * L)) =
          ((2 : ℂ) ^ L) ^ (2 - t.val) * (2 : ℂ) ^ (L - a) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
        rcases hcases with h | h | h <;> (rw [h]; omega)
      have hf_eq : fourierMu m (inv2 (m + 1) (a + t.val * L) * ξ) =
          fourierMu m (inv2 m a * ξ) := by
        rw [(tao_fourier_sq_norm_eq m _).2.2.1.1, (tao_fourier_sq_norm_eq m (inv2 m a * ξ)).2.2.1.1]
        have hmod := (hlte.2.2.1 a t.val).mul_right ξ
        exact congrArg (fourierMu m) hmod
      have he_eq : e3 (m + 1) (inv2 (m + 1) (a + t.val * L) * ξ) =
          e3 (m + 1) (inv2 (m + 1) a * ξ) * (e3 1 (2 * inv2 (m + 1) a * ξ)) ^ t.val := by
        have hmod : inv2 (m + 1) (a + t.val * L) * ξ ≡
            inv2 (m + 1) a * ξ + (t.val * (2 * inv2 (m + 1) a * ξ)) * 3 ^ m [MOD 3 ^ (m + 1)] := by
          have h1 := (hlte.2.2.2 a t.val).mul_right ξ
          have h2 : inv2 (m + 1) a * (1 + 2 * t.val * 3 ^ m) * ξ =
              inv2 (m + 1) a * ξ + (t.val * (2 * inv2 (m + 1) a * ξ)) * 3 ^ m := by ring
          rwa [h2] at h1
        rw [e3_modEq_21c hmod, e3_add_21c, e3_succ_pow_mul_21c]
        congr 1; exact e3_mul_pow_21c 1 t.val _
      rw [hpow, hf_eq, he_eq]; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, pow_zero, mul_one,
      pow_one, show 2 - 1 = 1 by decide, Nat.sub_self, one_mul]
    unfold fiberFoldFactor
    ring
  -- Part 2 & Part 3: exact norm of `fiberFoldFactor` and `gammaSq` properties
  set X : ℝ := (2 : ℝ) ^ L
  have hX_ge4 : 4 ≤ X := by
    dsimp only [X]
    have hnat : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_ge2
    have hR : ((2 ^ 2 : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hQ_pos : 0 < X ^ 2 + X + 1 := by nlinarith
  have hXm1_pos : 0 < X - 1 := by linarith
  have hgamma_props :
      gammaSq m = 1 - 3 * X / (X ^ 2 + X + 1) ∧ 0 < gammaSq m ∧ gammaSq m < 1 ∧
        Real.sqrt (gammaSq m) < 1 := by
    have heq : gammaSq m = 1 - 3 * X / (X ^ 2 + X + 1) := by
      unfold gammaSq; dsimp only [X, L]; field_simp [ne_of_gt hQ_pos]; ring
    have hpos : 0 < gammaSq m := by
      unfold gammaSq
      change 0 < (X - 1) ^ 2 / (X ^ 2 + X + 1)
      positivity
    have hlt1 : gammaSq m < 1 := by
      rw [heq]; have : 0 < 3 * X / (X ^ 2 + X + 1) := by positivity
      linarith
    have hsqrt_lt1 : Real.sqrt (gammaSq m) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hpos.le hlt1
    exact ⟨heq, hpos, hlt1, hsqrt_lt1⟩
  have hnorm_fold : ∀ d : ℕ, d % 3 = 1 ∨ d % 3 = 2 →
      ‖fiberFoldFactor m (e3 1 d)‖ ^ 2 = (X ^ 2 + X + 1) * (X - 1) ^ 2 ∧
      ‖fiberFoldFactor m (e3 1 d)‖ / (X ^ 2 + X + 1) = Real.sqrt (gammaSq m) := by
    intro d hd
    obtain ⟨hre, him_sq, hcub⟩ := e3_one_primitive_props hd
    set ω := e3 1 d
    have hω2_re : (ω ^ 2).re = -(1 / 2) := by
      have : ω ^ 2 = -(ω + 1) := by linear_combination hcub
      rw [this, Complex.neg_re, Complex.add_re, Complex.one_re, hre]; norm_num
    have hω2_im : (ω ^ 2).im = -ω.im := by
      have : ω ^ 2 = -(ω + 1) := by linear_combination hcub
      rw [this, Complex.neg_im, Complex.add_im, Complex.one_im, add_zero]
    have hF_re : (fiberFoldFactor m ω).re = X ^ 2 - (X + 1) / 2 := by
      unfold fiberFoldFactor
      have hXC : ((2 : ℂ) ^ L) = (X : ℂ) := by dsimp [X]; push_cast; rfl
      have hX2C : ((2 : ℂ) ^ L) ^ 2 = ((X ^ 2 : ℝ) : ℂ) := by dsimp [X]; push_cast; rfl
      rw [Complex.add_re, Complex.add_re, hX2C, hXC, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre, hω2_re]
      ring
    have hF_im : (fiberFoldFactor m ω).im = (X - 1) * ω.im := by
      unfold fiberFoldFactor
      have hXC : ((2 : ℂ) ^ L) = (X : ℂ) := by dsimp [X]; push_cast; rfl
      have hX2C : ((2 : ℂ) ^ L) ^ 2 = ((X ^ 2 : ℝ) : ℂ) := by dsimp [X]; push_cast; rfl
      rw [Complex.add_im, Complex.add_im, hX2C, hXC, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hω2_im]
      ring
    have hsq : ‖fiberFoldFactor m ω‖ ^ 2 = (X ^ 2 + X + 1) * (X - 1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hF_re, hF_im]
      have h1 : (X - 1) * ω.im * ((X - 1) * ω.im) = (X - 1) ^ 2 * ω.im ^ 2 := by ring
      rw [h1, him_sq]; ring
    have hratio : ‖fiberFoldFactor m ω‖ / (X ^ 2 + X + 1) = Real.sqrt (gammaSq m) := by
      have hnn1 : 0 ≤ ‖fiberFoldFactor m ω‖ / (X ^ 2 + X + 1) := by positivity
      have hnn2 : 0 ≤ Real.sqrt (gammaSq m) := Real.sqrt_nonneg _
      have hsq_eq : (‖fiberFoldFactor m ω‖ / (X ^ 2 + X + 1)) ^ 2 = (Real.sqrt (gammaSq m)) ^ 2 := by
        rw [div_pow, hsq, Real.sq_sqrt hgamma_props.2.1.le]
        unfold gammaSq; change ((X ^ 2 + X + 1) * (X - 1) ^ 2) / (X ^ 2 + X + 1) ^ 2 =
          (X - 1) ^ 2 / (X ^ 2 + X + 1)
        field_simp [ne_of_gt hQ_pos]
      nlinarith only [hsq_eq, hnn1, hnn2]
    exact ⟨hsq, hratio⟩
  -- Part 4: fiber-folded triangle inequality
  have htri : ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖fourierMu (m + 1) ξ‖ ≤
        Real.sqrt (gammaSq m) *
          ((1 / (X - 1)) * ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) * ‖fourierMu m (inv2 m a * ξ)‖) := by
    intro ξ hξ
    rw [hfold_eq ξ]
    have hden_eq : ((2 : ℝ) ^ (3 * L) - 1) = (X - 1) * (X ^ 2 + X + 1) := by
      dsimp [X]; rw [mul_comm 3 L, pow_mul]; ring
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * L) - 1 := by rw [hden_eq]; positivity
    have hden_norm : ‖(1 / ((2 : ℂ) ^ (3 * L) - 1))‖ = 1 / ((2 : ℝ) ^ (3 * L) - 1) := by
      have hreal : ((2 : ℂ) ^ (3 * L) - 1) = (((2 : ℝ) ^ (3 * L) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [one_div, norm_inv, hreal, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, one_div]
    calc ‖(1 / ((2 : ℂ) ^ (3 * L) - 1)) *
            ∑ a ∈ Finset.Icc 1 L,
              (2 : ℂ) ^ (L - a) * fiberFoldFactor m (e3 1 (2 * inv2 (m + 1) a * ξ)) *
                e3 (m + 1) (inv2 (m + 1) a * ξ) * fourierMu m (inv2 m a * ξ)‖
        = (1 / ((2 : ℝ) ^ (3 * L) - 1)) *
            ‖∑ a ∈ Finset.Icc 1 L,
              (2 : ℂ) ^ (L - a) * fiberFoldFactor m (e3 1 (2 * inv2 (m + 1) a * ξ)) *
                e3 (m + 1) (inv2 (m + 1) a * ξ) * fourierMu m (inv2 m a * ξ)‖ := by
          rw [norm_mul, hden_norm]
      _ ≤ (1 / ((2 : ℝ) ^ (3 * L) - 1)) *
            ∑ a ∈ Finset.Icc 1 L,
              ‖(2 : ℂ) ^ (L - a) * fiberFoldFactor m (e3 1 (2 * inv2 (m + 1) a * ξ)) *
                e3 (m + 1) (inv2 (m + 1) a * ξ) * fourierMu m (inv2 m a * ξ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (1 / ((2 : ℝ) ^ (3 * L) - 1)) *
            ∑ a ∈ Finset.Icc 1 L,
              ((X ^ 2 + X + 1) * Real.sqrt (gammaSq m)) *
                ((2 : ℝ) ^ (L - a) * ‖fourierMu m (inv2 m a * ξ)‖) := by
          refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
          have hndvd : ¬ (3 ∣ 2 * inv2 (m + 1) a * ξ) := by
            have h1 := not_dvd_three_inv2_mul_21c (m := m + 1) (a := a) (by omega) hξ
            intro hd
            have h3p : Nat.Prime 3 := by decide
            rw [mul_assoc] at hd
            rcases h3p.dvd_mul.mp hd with h2 | hrest
            · exact absurd h2 (by decide)
            · exact h1 hrest
          have hd12 : (2 * inv2 (m + 1) a * ξ) % 3 = 1 ∨ (2 * inv2 (m + 1) a * ξ) % 3 = 2 := by
            have hlt := Nat.mod_lt (2 * inv2 (m + 1) a * ξ) (by decide : 0 < 3)
            have hne : (2 * inv2 (m + 1) a * ξ) % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
            omega
          have hfold_norm : ‖fiberFoldFactor m (e3 1 (2 * inv2 (m + 1) a * ξ))‖ =
              (X ^ 2 + X + 1) * Real.sqrt (gammaSq m) := by
            have hr := (hnorm_fold _ hd12).2
            rw [← hr]; field_simp [ne_of_gt hQ_pos]
          rw [norm_mul, norm_mul, norm_mul, norm_e3_21c, mul_one, hfold_norm, norm_pow]
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]; ring
      _ = Real.sqrt (gammaSq m) *
            ((1 / (X - 1)) * ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) * ‖fourierMu m (inv2 m a * ξ)‖) := by
          rw [← Finset.mul_sum, hden_eq]
          field_simp [ne_of_gt hXm1_pos, ne_of_gt hQ_pos]
  exact ⟨hfold_eq, hnorm_fold, hgamma_props, htri⟩

/-- **Pillar 1.1c Flagship — Universal Strict Level-by-Level Primitive Contraction:**
For EVERY `m ≥ 1` and EVERY uniform primitive upper bound `B ≥ 0` at level `m`:
1. `‖fourierMu (m + 1) ξ‖ ≤ Real.sqrt (gammaSq m) * B` for ALL `3 ∤ ξ`, with `Real.sqrt (gammaSq m) < 1`,
2. `fourierSqNorm (m + 1) ξ ≤ gammaSq m * B ^ 2` for ALL `3 ∤ ξ`, with `gammaSq m < 1`,
3. Instant `m = 1 → 2` specialization: `gammaSq 1 = 3 / 7` and `gammaSq 1 * (1 / 3) = 1 / 7`,
   recovering `fourierSqNorm 2 ξ ≤ 1 / 7` in one purely algebraic step without trigonometry! -/
theorem tao_fourier_strict_level_contraction :
    (∀ {m : ℕ}, 1 ≤ m → ∀ {B : ℝ}, 0 ≤ B →
      (∀ η : ℕ, ¬ (3 ∣ η) → ‖fourierMu m η‖ ≤ B) →
      (Real.sqrt (gammaSq m) < 1 ∧ gammaSq m < 1 ∧
        ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
          ‖fourierMu (m + 1) ξ‖ ≤ Real.sqrt (gammaSq m) * B ∧
          fourierSqNorm (m + 1) ξ ≤ gammaSq m * B ^ 2)) ∧
    (gammaSq 1 = 3 / 7 ∧ ∀ ξ : ℕ, ¬ (3 ∣ ξ) → fourierSqNorm 2 ξ ≤ 1 / 7) := by
  have hmain : ∀ {m : ℕ}, 1 ≤ m → ∀ {B : ℝ}, 0 ≤ B →
      (∀ η : ℕ, ¬ (3 ∣ η) → ‖fourierMu m η‖ ≤ B) →
      (Real.sqrt (gammaSq m) < 1 ∧ gammaSq m < 1 ∧
        ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
          ‖fourierMu (m + 1) ξ‖ ≤ Real.sqrt (gammaSq m) * B ∧
          fourierSqNorm (m + 1) ξ ≤ gammaSq m * B ^ 2) := by
    intro m hm B hB hbd
    have hff := tao_fourier_triple_fiber_fold hm
    refine ⟨hff.2.2.1.2.2.2, hff.2.2.1.2.2.1, fun ξ hξ => ?_⟩
    set L := ord3 m
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.pow_le_pow_right (by decide) (ord3_ge_two_21c m)
      linarith
    have hnorm : ‖fourierMu (m + 1) ξ‖ ≤ Real.sqrt (gammaSq m) * B := by
      calc ‖fourierMu (m + 1) ξ‖
          ≤ Real.sqrt (gammaSq m) *
              ((1 / ((2 : ℝ) ^ L - 1)) *
                ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) * ‖fourierMu m (inv2 m a * ξ)‖) :=
            hff.2.2.2 ξ hξ
        _ ≤ Real.sqrt (gammaSq m) *
              ((1 / ((2 : ℝ) ^ L - 1)) * ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) * B) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (Real.sqrt_nonneg _)
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (hbd _ (not_dvd_three_inv2_mul_21c hm hξ)) (by positivity)
        _ = Real.sqrt (gammaSq m) * B := by
            rw [← Finset.sum_mul, sum_pow_two_Icc_21c L]
            field_simp [ne_of_gt hden_pos]
    have hsq : fourierSqNorm (m + 1) ξ ≤ gammaSq m * B ^ 2 := by
      rw [← (tao_fourier_sq_norm_eq (m + 1) ξ).2.1]
      calc ‖fourierMu (m + 1) ξ‖ ^ 2
          ≤ (Real.sqrt (gammaSq m) * B) ^ 2 := by
            nlinarith [norm_nonneg (fourierMu (m + 1) ξ), Real.sqrt_nonneg (gammaSq m)]
        _ = gammaSq m * B ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hff.2.2.1.2.1.le]
    exact ⟨hnorm, hsq⟩
  have hg1 : gammaSq 1 = 3 / 7 := by
    unfold gammaSq
    have : ord3 1 = 2 := by decide
    rw [this]; norm_num
  refine ⟨hmain, hg1, fun ξ hξ => ?_⟩
  have h1 := hmain (m := 1) le_rfl (B := 1 / Real.sqrt 3) (by positivity)
    (fun η hη => (tao_fourier_uniform_one_over_sqrt_three.1 le_rfl η (by simpa using hη)).2)
  have h2 := (h1.2.2 ξ hξ).2
  rw [hg1, one_div, inv_pow, Real.sq_sqrt (by norm_num)] at h2
  linarith

/-! ### Pillar 1.2 — Exact `m = 4` (`mod 81`) Algebraic Certificate (`≤ 1 / 31` for ALL `m ≥ 4`) -/

private theorem cubic_strict_mono_half_21c {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    (hlt : 4 * x ^ 3 - 3 * x < 4 * y ^ 3 - 3 * y) : x < y := by
  by_contra hnot
  have hge : y ≤ x := not_lt.mp hnot
  have hfac : (4 * x ^ 3 - 3 * x) - (4 * y ^ 3 - 3 * y) =
      (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - 3) := by ring
  have hquad : 0 ≤ 4 * (x ^ 2 + x * y + y ^ 2) - 3 := by nlinarith
  have hnn : 0 ≤ (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - 3) := mul_nonneg (by linarith) hquad
  linarith

private theorem cos_pi_div_81_bounds :
    (99924795 / 100000000 : ℝ) < Real.cos (Real.pi / 81) ∧
    Real.cos (Real.pi / 81) < (99924796 / 100000000 : ℝ) := by
  have hc_half : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 3 → (1 / 2 : ℝ) < Real.cos θ := by
    intro θ h0 h3
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos
      ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h3
  -- Level 1: cos(pi / 9)
  set c9 := Real.cos (Real.pi / 9)
  have hc9_half : (1 / 2 : ℝ) < c9 := hc_half _ (by positivity) (by linarith [Real.pi_pos])
  have hc9_cub : 4 * c9 ^ 3 - 3 * c9 = 1 / 2 := by
    have htri := Real.cos_three_mul (Real.pi / 9)
    rw [show (3 : ℝ) * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at htri
    exact htri.symm
  have hc9_lo : (93969262 / 100000000 : ℝ) < c9 :=
    cubic_strict_mono_half_21c (by norm_num) hc9_half.le (by rw [hc9_cub]; norm_num)
  have hc9_hi : c9 < (93969263 / 100000000 : ℝ) :=
    cubic_strict_mono_half_21c hc9_half.le (by norm_num) (by rw [hc9_cub]; norm_num)
  -- Level 2: cos(pi / 27)
  set c27 := Real.cos (Real.pi / 27)
  have hc27_half : (1 / 2 : ℝ) < c27 := hc_half _ (by positivity) (by linarith [Real.pi_pos])
  have hc27_cub : 4 * c27 ^ 3 - 3 * c27 = c9 := by
    have htri := Real.cos_three_mul (Real.pi / 27)
    rw [show (3 : ℝ) * (Real.pi / 27) = Real.pi / 9 by ring] at htri
    exact htri.symm
  have hc27_lo : (99323835 / 100000000 : ℝ) < c27 :=
    cubic_strict_mono_half_21c (by norm_num) hc27_half.le (by rw [hc27_cub]; linarith)
  have hc27_hi : c27 < (99323836 / 100000000 : ℝ) :=
    cubic_strict_mono_half_21c hc27_half.le (by norm_num) (by rw [hc27_cub]; linarith)
  -- Level 3: cos(pi / 81)
  set c81 := Real.cos (Real.pi / 81)
  have hc81_half : (1 / 2 : ℝ) < c81 := hc_half _ (by positivity) (by linarith [Real.pi_pos])
  have hc81_cub : 4 * c81 ^ 3 - 3 * c81 = c27 := by
    have htri := Real.cos_three_mul (Real.pi / 81)
    rw [show (3 : ℝ) * (Real.pi / 81) = Real.pi / 27 by ring] at htri
    exact htri.symm
  exact ⟨
    cubic_strict_mono_half_21c (by norm_num) hc81_half.le (by rw [hc81_cub]; linarith),
    cubic_strict_mono_half_21c hc81_half.le (by norm_num) (by rw [hc81_cub]; linarith)⟩

private def mu2NumNat21 (x : ℕ) : ℕ :=
  match x with
  | 1 => 8 | 2 => 16 | 4 => 11 | 5 => 4 | 7 => 2 | 8 => 22 | _ => 0

private def mu3NumNat21 (y : ℕ) : ℕ :=
  match y with
  | 1 => 9632 | 2 => 19264 | 4 => 5240 | 5 => 8632 | 7 => 2408 | 8 => 10480
  | 10 => 17264 | 11 => 12784 | 13 => 23285 | 14 => 4816 | 16 => 4316 | 17 => 34492
  | 19 => 6392 | 20 => 34528 | 22 => 17246 | 23 => 3196 | 25 => 1598 | 26 => 46570
  | _ => 0

private def mu2PullSum21 (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    mu2PullSum21 y k +
      if (2 ^ (k + 1) * y) % 3 = 1 then
        2 ^ (6 - (k + 1)) *
          (let pre := ((2 ^ (k + 1) * y % 9) - 1) / 3
           if pre = 0 then 0 else if pre = 1 then 1 else 2)
      else 0

private def mu3PullSum21 (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    mu3PullSum21 y k +
      if (2 ^ (k + 1) * y) % 3 = 1 then
        2 ^ (18 - (k + 1)) * mu2NumNat21 (((2 ^ (k + 1) * y % 27) - 1) / 3)
      else 0

private def checkMu2All21 : ℕ → Bool
  | 0 => true
  | k + 1 => (mu2PullSum21 k 6 == 3 * mu2NumNat21 k) && checkMu2All21 k

private def checkMu3All21 : ℕ → Bool
  | 0 => true
  | k + 1 => (mu3PullSum21 k 18 == 63 * mu3NumNat21 k) && checkMu3All21 k

private theorem checkMu2All21_9 : checkMu2All21 9 = true := by decide
private theorem checkMu3All21_27 : checkMu3All21 27 = true := by decide

private theorem taoMu_three_explicit_21c (y : Fin 27) :
    taoMu 3 y = (mu3NumNat21 y.val : ℚ) / 262143 := by
  have h1_expl : ∀ z : Fin 3,
      taoMu 1 z = if z.val = 0 then 0 else if z.val = 1 then 1 / 3 else 2 / 3 := by
    intro z
    unfold taoMu liftMap3
    have hord : ord3 1 = 2 := by decide
    rw [hord, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hz : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 := by have := z.isLt; omega
    rcases hz with h | h | h <;> simp [h, taoMu] <;> norm_num
  have h2_expl : ∀ z : Fin 9, taoMu 2 z = (mu2NumNat21 z.val : ℚ) / 63 := by
    intro z
    have hsum_eq : ∀ n : ℕ,
        (∑ a ∈ Finset.Icc 1 n,
          if (2 ^ a * z.val) % 3 = 1 then
            2 ^ (6 - a) *
              (let pre := ((2 ^ a * z.val % 9) - 1) / 3
               if pre = 0 then 0 else if pre = 1 then 1 else 2)
          else 0) = mu2PullSum21 z.val n := by
      intro n; induction n with
      | zero => simp [mu2PullSum21]
      | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, mu2PullSum21, Nat.add_comm]
    have hcheck : ∀ n : ℕ, checkMu2All21 n = true → ∀ k < n, mu2PullSum21 k 6 = 3 * mu2NumNat21 k := by
      intro n; induction n with
      | zero => intro _ k hk; omega
      | succ n ih =>
        intro h k hk
        simp only [checkMu2All21, Bool.and_eq_true, beq_iff_eq] at h
        by_cases hkn : k = n
        · rw [hkn]; exact h.1
        · exact ih h.2 k (by omega)
    change liftMap3 1 (taoMu 1) z = _
    unfold liftMap3
    have hord : ord3 2 = 6 := by decide
    rw [hord]
    have hterm : ∀ a ∈ Finset.Icc 1 6,
        (if (2 ^ a * z.val) % 3 = 1 then
          (2 : ℚ) ^ (6 - a) * taoMu 1 (pullbackPre3 1 a z)
        else 0) =
        ((if (2 ^ a * z.val) % 3 = 1 then
          2 ^ (6 - a) *
            (let pre := ((2 ^ a * z.val % 9) - 1) / 3
             if pre = 0 then 0 else if pre = 1 then 1 else 2)
        else 0 : ℕ) : ℚ) / 3 := by
      intro a _
      split_ifs with h1
      · rw [h1_expl]; dsimp only [pullbackPre3]
        change (2 : ℚ) ^ (6 - a) * (if ((2 ^ a * z.val % 9) - 1) / 3 = 0 then 0
          else if ((2 ^ a * z.val % 9) - 1) / 3 = 1 then 1 / 3 else 2 / 3) = _
        split_ifs <;> (push_cast; ring)
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hsum_eq 6,
      hcheck 9 checkMu2All21_9 z.val z.isLt]
    push_cast
    have hden : (2 : ℚ) ^ 6 - 1 = 63 := by norm_num
    rw [hden]; ring
  have hsum3 : ∀ n : ℕ,
      (∑ a ∈ Finset.Icc 1 n,
        if (2 ^ a * y.val) % 3 = 1 then
          2 ^ (18 - a) * mu2NumNat21 (((2 ^ a * y.val % 27) - 1) / 3)
        else 0) = mu3PullSum21 y.val n := by
    intro n; induction n with
    | zero => simp [mu3PullSum21]
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih, mu3PullSum21, Nat.add_comm]
  have hcheck3 : ∀ n : ℕ, checkMu3All21 n = true → ∀ k < n, mu3PullSum21 k 18 = 63 * mu3NumNat21 k := by
    intro n; induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro h k hk
      simp only [checkMu3All21, Bool.and_eq_true, beq_iff_eq] at h
      by_cases hkn : k = n
      · rw [hkn]; exact h.1
      · exact ih h.2 k (by omega)
  change liftMap3 2 (taoMu 2) y = _
  unfold liftMap3
  have hord : ord3 3 = 18 := by decide
  rw [hord]
  have hterm : ∀ a ∈ Finset.Icc 1 18,
      (if (2 ^ a * y.val) % 3 = 1 then
        (2 : ℚ) ^ (18 - a) * taoMu 2 (pullbackPre3 2 a y)
      else 0) =
      ((if (2 ^ a * y.val) % 3 = 1 then
        2 ^ (18 - a) * mu2NumNat21 (((2 ^ a * y.val % 27) - 1) / 3)
      else 0 : ℕ) : ℚ) / 63 := by
    intro a _
    split_ifs
    · rw [h2_expl]; dsimp only [pullbackPre3]; push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hsum3 18,
    hcheck3 27 checkMu3All21_27 y.val y.isLt]
  push_cast
  have hden : (2 : ℚ) ^ 18 - 1 = 262143 := by norm_num
  rw [hden]; ring

private def z81Half (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (1000000, 0) | 1 => (996992, 77492) | 2 => (987989, 154519) | 3 => (973044, 230616)
  | 4 => (952247, 305326) | 5 => (925723, 378200) | 6 => (893632, 448799) | 7 => (856167, 516699)
  | 8 => (813552, 581492) | 9 => (766044, 642788) | 10 => (713930, 700217) | 11 => (657521, 753436)
  | 12 => (597159, 802122) | 13 => (533204, 845986) | 14 => (466044, 884761) | 15 => (396080, 918216)
  | 16 => (323734, 946148) | 17 => (249441, 968389) | 18 => (173648, 984807) | 19 => (96811, 995302)
  | 20 => (19391, 999811) | 21 => (-58145, 998308) | 22 => (-135331, 990800) | 23 => (-211704, 977333)
  | 24 => (-286803, 957989) | 25 => (-360178, 932883) | 26 => (-431386, 902167) | 27 => (-500000, 866025)
  | 28 => (-565607, 824674) | 29 => (-627812, 778365) | 30 => (-686242, 727373) | 31 => (-740543, 672008)
  | 32 => (-790392, 612601) | 33 => (-835487, 549509) | 34 => (-875558, 483113) | 35 => (-910362, 413811)
  | 36 => (-939692, 342020) | 37 => (-963370, 268173) | 38 => (-981255, 192712) | 39 => (-993238, 116093)
  | _ => (-999247, 38775)

private def z81 (k : ℕ) : ℤ × ℤ :=
  if k % 81 ≤ 40 then z81Half (k % 81)
  else let p := z81Half (81 - k % 81); (p.1, -p.2)

private noncomputable def z81C (k : ℕ) : ℂ :=
  ⟨((z81 k).1 : ℝ) / 1000000, ((z81 k).2 : ℝ) / 1000000⟩

private def checkZ81Norm : ℕ → Bool
  | 0 => true
  | k + 1 => decide ((z81Half k).1 ^ 2 + (z81Half k).2 ^ 2 ≤ 1000000 ^ 2) && checkZ81Norm k

private theorem checkZ81Norm_41 : checkZ81Norm 41 = true := by decide

private def checkZ81Step : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide (500000 ^ 2 *
        ((99699294 * (z81Half k).1 - 7749243 * (z81Half k).2 - 100000000 * (z81Half (k + 1)).1) ^ 2 +
          (99699294 * (z81Half k).2 + 7749243 * (z81Half k).1 - 100000000 * (z81Half (k + 1)).2) ^ 2) ≤
      (100000000 * 1000000) ^ 2) && checkZ81Step k

private theorem checkZ81Step_40 : checkZ81Step 40 = true := by decide

private def f3Half (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (1000000, 0) | 1 => (14938, -155424) | 2 => (87084, -260) | 3 => (190660, 114006)
  | 4 => (90102, -96630) | 5 => (104124, -90093) | 6 => (-3402, -214262) | 7 => (-174749, 2781)
  | 8 => (120796, -221431) | 9 => (-500000, -288675) | 10 => (-135734, -66008) | 11 => (87666, 3041)
  | 12 => (-187258, -328269) | _ => (-194226, 6537)

private def f3Tab (k : ℕ) : ℤ × ℤ :=
  if k % 27 ≤ 13 then f3Half (k % 27)
  else let p := f3Half (27 - k % 27); (p.1, -p.2)

private noncomputable def f3TabC (k : ℕ) : ℂ :=
  ⟨((f3Tab k).1 : ℝ) / 1000000, ((f3Tab k).2 : ℝ) / 1000000⟩

private def f3RawReAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => f3RawReAux k n + (mu3NumNat21 n : ℤ) * (z81 (3 * k * n)).1

private def f3RawImAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => f3RawImAux k n + (mu3NumNat21 n : ℤ) * (z81 (3 * k * n)).2

private def checkF3Half : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide ((f3RawReAux k 27 - 262143 * (f3Half k).1) ^ 2 +
        (f3RawImAux k 27 - 262143 * (f3Half k).2) ^ 2 ≤ 262143 ^ 2) && checkF3Half k

private theorem checkF3Half_14 : checkF3Half 14 = true := by decide

private def inv4Mod81 (a : ℕ) : ℕ :=
  match a with
  | 1 => 41 | 2 => 61 | 3 => 71 | 4 => 76 | 5 => 38 | 6 => 19
  | 7 => 50 | 8 => 25 | 9 => 53 | 10 => 67 | 11 => 74 | 12 => 37
  | 13 => 59 | 14 => 70 | 15 => 35 | 16 => 58 | 17 => 29 | _ => 55

private def checkInv4Mod81 : ℕ → Bool
  | 0 => true
  | a + 1 => decide ((2 ^ (a + 1) * inv4Mod81 (a + 1)) % 81 = 1) && checkInv4Mod81 a

private theorem checkInv4Mod81_18 : checkInv4Mod81 18 = true := by decide

private def approx4ReAux (ξ : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    let a := k + 1
    let w : ℤ := (2 ^ (18 - a) : ℕ)
    let z := z81 (inv4Mod81 a * ξ)
    let f := f3Tab (inv4Mod81 a * ξ)
    approx4ReAux ξ k + w * (z.1 * f.1 - z.2 * f.2)

private def approx4ImAux (ξ : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    let a := k + 1
    let w : ℤ := (2 ^ (18 - a) : ℕ)
    let z := z81 (inv4Mod81 a * ξ)
    let f := f3Tab (inv4Mod81 a * ξ)
    approx4ImAux ξ k + w * (z.1 * f.2 + z.2 * f.1)

private def primReps81 : List ℕ :=
  [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40]

private theorem approx4_prim_bound_aux :
    primReps81.all (fun ξ =>
      decide (1000 ^ 2 * ((approx4ReAux ξ 18) ^ 2 + (approx4ImAux ξ 18) ^ 2) ≤
        179 ^ 2 * (262143 * 1000000 * 1000000) ^ 2)) = true := by
  decide

private theorem z81C_approx_err :
    (∀ k : ℕ, ‖e3 4 k - z81C k‖ ≤ 24 / 100000) ∧ (∀ k : ℕ, ‖z81C k‖ ≤ 1) := by
  set u := Real.cos (Real.pi / 81)
  set v := Real.sin (Real.pi / 81)
  obtain ⟨hulo, huhi⟩ := cos_pi_div_81_bounds
  have hv_nn : 0 ≤ v := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 81); linarith
  have hvlo : (387740 / 10000000 : ℝ) < v := by nlinarith only [hulo, huhi, hv_nn, huv_sq]
  have hvhi : v < (387765 / 10000000 : ℝ) := by nlinarith only [hulo, huhi, hv_nn, huv_sq]
  set z0 : ℂ := ⟨(99699294 / 100000000 : ℝ), (7749243 / 100000000 : ℝ)⟩
  have he1_re : (e3 4 1).re = 2 * u ^ 2 - 1 := by
    rw [(e3_re_im_21c 4 1).1,
      show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 4 : ℝ) = 2 * (Real.pi / 81) by push_cast; ring,
      Real.cos_two_mul]
  have he1_im : (e3 4 1).im = 2 * u * v := by
    rw [(e3_re_im_21c 4 1).2,
      show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 4 : ℝ) = 2 * (Real.pi / 81) by push_cast; ring,
      Real.sin_two_mul]; ring
  have hz0_err : ‖e3 4 1 - z0‖ ≤ 4 / 1000000 := by
    have hx_lo : -(1 / 1000000 : ℝ) ≤ (2 * u ^ 2 - 1) - 99699294 / 100000000 := by
      nlinarith only [hulo, huhi]
    have hx_hi : (2 * u ^ 2 - 1) - 99699294 / 100000000 ≤ 1 / 1000000 := by
      nlinarith only [hulo, huhi]
    have hy_lo : -(3 / 1000000 : ℝ) ≤ 2 * u * v - 7749243 / 100000000 := by
      nlinarith only [hulo, huhi, hvlo, hvhi]
    have hy_hi : 2 * u * v - 7749243 / 100000000 ≤ 3 / 1000000 := by
      nlinarith only [hulo, huhi, hvlo, hvhi]
    have hsq : ‖e3 4 1 - z0‖ ^ 2 ≤ (4 / 1000000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, he1_re, he1_im, z0]
      nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
    nlinarith only [hsq, norm_nonneg (e3 4 1 - z0)]
  have hz_norm_half : ∀ j < 41, (z81Half j).1 ^ 2 + (z81Half j).2 ^ 2 ≤ 1000000 ^ 2 := by
    have hgen : ∀ n, checkZ81Norm n = true → ∀ j < n, (z81Half j).1 ^ 2 + (z81Half j).2 ^ 2 ≤ 1000000 ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkZ81Norm, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 41 checkZ81Norm_41
  have hz_step_half : ∀ j < 40,
      500000 ^ 2 *
        ((99699294 * (z81Half j).1 - 7749243 * (z81Half j).2 - 100000000 * (z81Half (j + 1)).1) ^ 2 +
          (99699294 * (z81Half j).2 + 7749243 * (z81Half j).1 - 100000000 * (z81Half (j + 1)).2) ^ 2) ≤
      (100000000 * 1000000) ^ 2 := by
    have hgen : ∀ n, checkZ81Step n = true → ∀ j < n,
        500000 ^ 2 *
          ((99699294 * (z81Half j).1 - 7749243 * (z81Half j).2 - 100000000 * (z81Half (j + 1)).1) ^ 2 +
            (99699294 * (z81Half j).2 + 7749243 * (z81Half j).1 - 100000000 * (z81Half (j + 1)).2) ^ 2) ≤
        (100000000 * 1000000) ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkZ81Step, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 40 checkZ81Step_40
  have herr_half : ∀ k : ℕ, k ≤ 40 → ‖e3 4 k - z81C k‖ ≤ (k : ℝ) * (6 / 1000000) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : z81C 0 = 1 := by apply Complex.ext <;> simp [z81C, z81, z81Half]
      rw [e3_zero_21c, h0, sub_self, norm_zero]; norm_num
    | succ k ih =>
      have hk40 : k < 40 := by omega
      have hih := ih (by omega)
      have hz_norm : ‖z81C k‖ ≤ 1 := by
        have hsq : ‖z81C k‖ ^ 2 ≤ 1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [z81C, z81, Nat.mod_eq_of_lt (by omega : k < 81), show k ≤ 40 by omega, ↓reduceIte]
          have hZ : (((z81Half k).1 : ℝ)) ^ 2 + (((z81Half k).2 : ℝ)) ^ 2 ≤ (1000000 : ℝ) ^ 2 := by
            exact_mod_cast hz_norm_half k (by omega)
          linarith only [hZ]
        nlinarith only [hsq, norm_nonneg (z81C k)]
      have hstep_z : ‖z0 * z81C k - z81C (k + 1)‖ ≤ 2 / 1000000 := by
        have hsq : ‖z0 * z81C k - z81C (k + 1)‖ ^ 2 ≤ (2 / 1000000 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, z0, z81C, z81,
            Nat.mod_eq_of_lt (by omega : k < 81), Nat.mod_eq_of_lt (by omega : k + 1 < 81),
            show k ≤ 40 by omega, show k + 1 ≤ 40 by omega, ↓reduceIte]
          have hZ : (500000 : ℝ) ^ 2 *
              ((99699294 * ((z81Half k).1 : ℝ) - 7749243 * ((z81Half k).2 : ℝ) -
                  100000000 * ((z81Half (k + 1)).1 : ℝ)) ^ 2 +
                (99699294 * ((z81Half k).2 : ℝ) + 7749243 * ((z81Half k).1 : ℝ) -
                  100000000 * ((z81Half (k + 1)).2 : ℝ)) ^ 2) ≤ (100000000 * 1000000 : ℝ) ^ 2 := by
            exact_mod_cast hz_step_half k hk40
          have hid :
              (99699294 / 100000000 * (((z81Half k).1 : ℝ) / 1000000) -
                  7749243 / 100000000 * (((z81Half k).2 : ℝ) / 1000000) -
                  ((z81Half (k + 1)).1 : ℝ) / 1000000) *
              (99699294 / 100000000 * (((z81Half k).1 : ℝ) / 1000000) -
                  7749243 / 100000000 * (((z81Half k).2 : ℝ) / 1000000) -
                  ((z81Half (k + 1)).1 : ℝ) / 1000000) +
              (99699294 / 100000000 * (((z81Half k).2 : ℝ) / 1000000) +
                  7749243 / 100000000 * (((z81Half k).1 : ℝ) / 1000000) -
                  ((z81Half (k + 1)).2 : ℝ) / 1000000) *
              (99699294 / 100000000 * (((z81Half k).2 : ℝ) / 1000000) +
                  7749243 / 100000000 * (((z81Half k).1 : ℝ) / 1000000) -
                  ((z81Half (k + 1)).2 : ℝ) / 1000000) =
              ((99699294 * ((z81Half k).1 : ℝ) - 7749243 * ((z81Half k).2 : ℝ) -
                  100000000 * ((z81Half (k + 1)).1 : ℝ)) ^ 2 +
                (99699294 * ((z81Half k).2 : ℝ) + 7749243 * ((z81Half k).1 : ℝ) -
                  100000000 * ((z81Half (k + 1)).2 : ℝ)) ^ 2) / (100000000 * 1000000 : ℝ) ^ 2 := by
            ring
          rw [hid]; linarith only [hZ]
        nlinarith only [hsq, norm_nonneg (z0 * z81C k - z81C (k + 1))]
      have hdecomp : e3 4 (k + 1) - z81C (k + 1) =
          e3 4 1 * (e3 4 k - z81C k) + (e3 4 1 - z0) * z81C k + (z0 * z81C k - z81C (k + 1)) := by
        have hadd : e3 4 (k + 1) = e3 4 1 * e3 4 k := by
          rw [show k + 1 = 1 + k by omega, e3_add_21c]
        rw [hadd]; ring
      rw [hdecomp]
      calc ‖e3 4 1 * (e3 4 k - z81C k) + (e3 4 1 - z0) * z81C k + (z0 * z81C k - z81C (k + 1))‖
          ≤ ‖e3 4 1 * (e3 4 k - z81C k) + (e3 4 1 - z0) * z81C k‖ + ‖z0 * z81C k - z81C (k + 1)‖ :=
            norm_add_le _ _
        _ ≤ ‖e3 4 1 * (e3 4 k - z81C k)‖ + ‖(e3 4 1 - z0) * z81C k‖ + ‖z0 * z81C k - z81C (k + 1)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖e3 4 k - z81C k‖ + ‖e3 4 1 - z0‖ * ‖z81C k‖ + ‖z0 * z81C k - z81C (k + 1)‖ := by
            rw [norm_mul, norm_e3_21c, one_mul, norm_mul]
        _ ≤ (k : ℝ) * (6 / 1000000) + (4 / 1000000) * 1 + 2 / 1000000 := by
            have hmul : ‖e3 4 1 - z0‖ * ‖z81C k‖ ≤ (4 / 1000000) * 1 :=
              mul_le_mul hz0_err hz_norm (norm_nonneg _) (by norm_num)
            linarith only [hih, hmul, hstep_z]
        _ = ((k + 1 : ℕ) : ℝ) * (6 / 1000000) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · intro k
    have hmod_e : e3 4 k = e3 4 (k % 81) := e3_modEq_21c (Nat.mod_modEq k 81).symm
    have hmod_z : z81C k = z81C (k % 81) := by simp [z81C, z81]
    rw [hmod_e, hmod_z]
    set r := k % 81
    have hr_lt : r < 81 := Nat.mod_lt k (by decide)
    by_cases hr40 : r ≤ 40
    · have h1 := herr_half r hr40
      have hrR : (r : ℝ) ≤ 40 := by exact_mod_cast hr40
      linarith only [h1, hrR]
    · set j := 81 - r
      have hj40 : j ≤ 40 := by omega
      have hconj_e : e3 4 r = starRingEnd ℂ (e3 4 j) := by
        have h1 := conj_e3_21c 4 j
        have hsub : 3 ^ 4 - j % 3 ^ 4 = r := by
          have : j % 81 = j := Nat.mod_eq_of_lt (by omega)
          change 81 - j % 81 = r; omega
        rw [hsub] at h1; exact h1.symm
      have hconj_z : z81C r = starRingEnd ℂ (z81C j) := by
        apply Complex.ext
        · simp [z81C, z81, Nat.mod_eq_of_lt hr_lt, hr40, Nat.mod_eq_of_lt (by omega : j < 81), hj40, j]
        · simp [z81C, z81, Nat.mod_eq_of_lt hr_lt, hr40, Nat.mod_eq_of_lt (by omega : j < 81), hj40, j, neg_div]
      rw [hconj_e, hconj_z, ← map_sub, Complex.norm_conj]
      have h1 := herr_half j hj40
      have hjR : (j : ℝ) ≤ 40 := by exact_mod_cast hj40
      linarith only [h1, hjR]
  · intro k
    have hsq : ‖z81C k‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      unfold z81C z81
      split_ifs with h40
      · have hZ : (((z81Half (k % 81)).1 : ℝ)) ^ 2 + (((z81Half (k % 81)).2 : ℝ)) ^ 2 ≤ (1000000 : ℝ) ^ 2 := by
          exact_mod_cast hz_norm_half (k % 81) (by omega)
        simp only []; linarith only [hZ]
      · have hlt : 81 - k % 81 < 41 := by have := Nat.mod_lt k (by decide : 0 < 81); omega
        have hZ : (((z81Half (81 - k % 81)).1 : ℝ)) ^ 2 + (((z81Half (81 - k % 81)).2 : ℝ)) ^ 2 ≤ (1000000 : ℝ) ^ 2 := by
          exact_mod_cast hz_norm_half (81 - k % 81) hlt
        simp only [Int.cast_neg, neg_div]; linarith only [hZ]
    nlinarith only [hsq, norm_nonneg (z81C k)]

private theorem f3TabC_approx_err (k : ℕ) : ‖fourierMu 3 k - f3TabC k‖ ≤ 25 / 100000 := by
  have herr_all := z81C_approx_err.1
  have hf3_check : ∀ j < 14,
      (f3RawReAux j 27 - 262143 * (f3Half j).1) ^ 2 +
        (f3RawImAux j 27 - 262143 * (f3Half j).2) ^ 2 ≤ 262143 ^ 2 := by
    have hgen : ∀ n, checkF3Half n = true → ∀ j < n,
        (f3RawReAux j 27 - 262143 * (f3Half j).1) ^ 2 +
          (f3RawImAux j 27 - 262143 * (f3Half j).2) ^ 2 ≤ 262143 ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkF3Half, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 14 checkF3Half_14
  have hf3_err_half : ∀ k : ℕ, k ≤ 13 → ‖fourierMu 3 k - f3TabC k‖ ≤ 25 / 100000 := by
    intro k hk
    let raw3 : ℂ := ∑ y : Fin 27, (taoMu 3 y : ℂ) * z81C (3 * k * y.val)
    have hdiff1 : ‖fourierMu 3 k - raw3‖ ≤ 24 / 100000 := by
      have hsub : fourierMu 3 k - raw3 =
          ∑ y : Fin 27, (taoMu 3 y : ℂ) * (e3 4 (3 * k * y.val) - z81C (3 * k * y.val)) := by
        unfold fourierMu; dsimp [raw3]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show 3 * k * y.val = 3 * (k * y.val) by ring, e3_succ_three_mul_21c]; ring
      rw [hsub]
      calc ‖∑ y : Fin 27, (taoMu 3 y : ℂ) * (e3 4 (3 * k * y.val) - z81C (3 * k * y.val))‖
          ≤ ∑ y : Fin 27, ‖(taoMu 3 y : ℂ) * (e3 4 (3 * k * y.val) - z81C (3 * k * y.val))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ y : Fin 27, (taoMu 3 y : ℝ) * (24 / 100000) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul]
            have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
            have hnn : 0 ≤ (taoMu 3 y : ℝ) := by exact_mod_cast (taoMu_prob_dist_21c 3).1 y
            rw [hrat, Complex.norm_real, Real.norm_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (herr_all _) hnn
        _ = (∑ y : Fin 27, (taoMu 3 y : ℝ)) * (24 / 100000) := (Finset.sum_mul _ _ _).symm
        _ = 24 / 100000 := by
            have h1 : ∑ y : Fin 27, (taoMu 3 y : ℝ) = 1 := by exact_mod_cast (taoMu_prob_dist_21c 3).2
            rw [h1, one_mul]
    have hraw_re : raw3.re = (f3RawReAux k 27 : ℝ) / (262143 * 1000000) := by
      have haux : ∀ n : ℕ, (∑ y ∈ Finset.range n, (mu3NumNat21 y : ℤ) * (z81 (3 * k * y)).1) = f3RawReAux k n := by
        intro n; induction n with
        | zero => simp [f3RawReAux]
        | succ n ih => rw [Finset.sum_range_succ, ih, f3RawReAux]
      dsimp [raw3]; rw [Complex.re_sum, ← haux 27, ← Fin.sum_univ_eq_sum_range]
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
      rw [hrat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        taoMu_three_explicit_21c y]
      simp only [z81C, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring
    have hraw_im : raw3.im = (f3RawImAux k 27 : ℝ) / (262143 * 1000000) := by
      have haux : ∀ n : ℕ, (∑ y ∈ Finset.range n, (mu3NumNat21 y : ℤ) * (z81 (3 * k * y)).2) = f3RawImAux k n := by
        intro n; induction n with
        | zero => simp [f3RawImAux]
        | succ n ih => rw [Finset.sum_range_succ, ih, f3RawImAux]
      dsimp [raw3]; rw [Complex.im_sum, ← haux 27, ← Fin.sum_univ_eq_sum_range]
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
      rw [hrat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        taoMu_three_explicit_21c y]
      simp only [z81C, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring
    have hdiff2 : ‖raw3 - f3TabC k‖ ≤ 1 / 100000 := by
      have hsq : ‖raw3 - f3TabC k‖ ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hraw_re, hraw_im, f3TabC, f3Tab,
          Nat.mod_eq_of_lt (by omega : k < 27), hk, ↓reduceIte]
        have hZ : ((f3RawReAux k 27 : ℝ) - 262143 * ((f3Half k).1 : ℝ)) ^ 2 +
            ((f3RawImAux k 27 : ℝ) - 262143 * ((f3Half k).2 : ℝ)) ^ 2 ≤ (262143 : ℝ) ^ 2 := by
          exact_mod_cast hf3_check k (by omega)
        have hid :
            ((f3RawReAux k 27 : ℝ) / (262143 * 1000000) - ((f3Half k).1 : ℝ) / 1000000) *
            ((f3RawReAux k 27 : ℝ) / (262143 * 1000000) - ((f3Half k).1 : ℝ) / 1000000) +
            ((f3RawImAux k 27 : ℝ) / (262143 * 1000000) - ((f3Half k).2 : ℝ) / 1000000) *
            ((f3RawImAux k 27 : ℝ) / (262143 * 1000000) - ((f3Half k).2 : ℝ) / 1000000) =
            (((f3RawReAux k 27 : ℝ) - 262143 * ((f3Half k).1 : ℝ)) ^ 2 +
              ((f3RawImAux k 27 : ℝ) - 262143 * ((f3Half k).2 : ℝ)) ^ 2) / (262143 * 1000000 : ℝ) ^ 2 := by
          ring
        rw [hid]; linarith only [hZ]
      have h1e6 : ‖raw3 - f3TabC k‖ ≤ 1 / 1000000 := by
        nlinarith only [hsq, norm_nonneg (raw3 - f3TabC k)]
      linarith only [h1e6]
    have htri : ‖fourierMu 3 k - f3TabC k‖ ≤ ‖fourierMu 3 k - raw3‖ + ‖raw3 - f3TabC k‖ := by
      calc ‖fourierMu 3 k - f3TabC k‖ = ‖(fourierMu 3 k - raw3) + (raw3 - f3TabC k)‖ := by ring_nf
        _ ≤ ‖fourierMu 3 k - raw3‖ + ‖raw3 - f3TabC k‖ := norm_add_le _ _
    linarith only [htri, hdiff1, hdiff2]
  have hmod_f : fourierMu 3 k = fourierMu 3 (k % 27) := (tao_fourier_sq_norm_eq 3 k).2.2.1.1
  have hmod_t : f3TabC k = f3TabC (k % 27) := by simp [f3TabC, f3Tab]
  rw [hmod_f, hmod_t]
  set r := k % 27
  have hr_lt : r < 27 := Nat.mod_lt k (by decide)
  by_cases hr13 : r ≤ 13
  · exact hf3_err_half r hr13
  · set j := 27 - r
    have hj13 : j ≤ 13 := by omega
    have hconj_f : fourierMu 3 r = starRingEnd ℂ (fourierMu 3 j) := by
      unfold fourierMu; rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul]
      have hrat : starRingEnd ℂ (taoMu 3 y : ℂ) = (taoMu 3 y : ℂ) := by
        have h : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
        rw [h, Complex.conj_ofReal]
      rw [hrat, conj_e3_21c]
      refine congrArg _ (e3_modEq_21c ?_)
      have hsum1 : r * y.val + j * y.val ≡ 0 [MOD 3 ^ 3] := by
        rw [← Nat.add_mul, show r + j = 27 by omega]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 27 y.val)
      have hsum2 : (3 ^ 3 - (j * y.val) % 3 ^ 3) + j * y.val ≡ 0 [MOD 3 ^ 3] := by
        have hlt2 : (j * y.val) % 27 < 27 := Nat.mod_lt _ (by decide)
        have h1 : j * y.val ≡ (j * y.val) % 27 [MOD 27] := (Nat.mod_modEq _ _).symm
        have h2 := h1.add_left (27 - (j * y.val) % 27)
        rw [Nat.sub_add_cancel (le_of_lt hlt2)] at h2
        exact h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      exact Nat.ModEq.add_right_cancel' (j * y.val) (hsum1.trans hsum2.symm)
    have hconj_t : f3TabC r = starRingEnd ℂ (f3TabC j) := by
      apply Complex.ext
      · simp [f3TabC, f3Tab, Nat.mod_eq_of_lt hr_lt, hr13, Nat.mod_eq_of_lt (by omega : j < 27), hj13, j]
      · simp [f3TabC, f3Tab, Nat.mod_eq_of_lt hr_lt, hr13, Nat.mod_eq_of_lt (by omega : j < 27), hj13, j, neg_div]
    rw [hconj_f, hconj_t, ← map_sub, Complex.norm_conj]
    exact hf3_err_half j hj13

private theorem fourierSqNorm_four_primitive {ξ : ℕ} (hξ : ¬ (3 ∣ ξ)) :
    fourierSqNorm 4 ξ ≤ 1 / 31 := by
  have herr_all := z81C_approx_err.1
  have hz81C_norm_le_one := z81C_approx_err.2
  have hf3_err_all := f3TabC_approx_err
  -- Step 4: verify `inv4Mod81 a ≡ inv2 4 a [MOD 81]` and `inv4Mod81 a ≡ inv2 3 a [MOD 27]`
  have hinv4_mod : ∀ a ∈ Finset.Icc 1 18,
      inv4Mod81 a ≡ inv2 4 a [MOD 81] ∧ inv4Mod81 a ≡ inv2 3 a [MOD 27] := by
    have hcheck : ∀ n, checkInv4Mod81 n = true → ∀ a, 1 ≤ a → a ≤ n → (2 ^ a * inv4Mod81 a) % 81 = 1 := by
      intro n; induction n with
      | zero => intro _ a ha1 ha0; omega
      | succ n ih =>
        intro h a ha1 han
        simp only [checkInv4Mod81, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases han' : a = n + 1
        · rw [han']; exact h.1
        · exact ih h.2 a ha1 (by omega)
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have h1 : 2 ^ a * inv4Mod81 a ≡ 1 [MOD 81] := hcheck 18 checkInv4Mod81_18 a ha.1 ha.2
    have h2 : 2 ^ a * inv2 4 a ≡ 1 [MOD 81] := inv2_mul_two_modEq_21c 4 a
    have hcop81 : Nat.Coprime (2 ^ a) 81 := (by decide : Nat.Coprime 2 81).pow_left a
    have hm81 : inv4Mod81 a ≡ inv2 4 a [MOD 81] :=
      Nat.ModEq.cancel_left_of_coprime hcop81.symm (h1.trans h2.symm)
    have h3 : 2 ^ a * inv2 3 a ≡ 1 [MOD 27] := inv2_mul_two_modEq_21c 3 a
    have hcop27 : Nat.Coprime (2 ^ a) 27 := (by decide : Nat.Coprime 2 27).pow_left a
    have hm27 : inv4Mod81 a ≡ inv2 3 a [MOD 27] :=
      Nat.ModEq.cancel_left_of_coprime hcop27.symm ((h1.of_dvd (by decide : 27 ∣ 81)).trans h3.symm)
    exact ⟨hm81, hm27⟩
  -- Step 5: bound `fourierSqNorm 4 k ≤ 1 / 31` for all 27 primitive reps in `primReps81`
  have hrep_bound : ∀ k ∈ primReps81, fourierSqNorm 4 k ≤ 1 / 31 := by
    intro k hk
    let approx4 : ℂ :=
      (1 / ((2 : ℂ) ^ 18 - 1)) *
        ∑ a ∈ Finset.Icc 1 18,
          (2 : ℂ) ^ (18 - a) * z81C (inv4Mod81 a * k) * f3TabC (inv4Mod81 a * k)
    have hdiff4 : ‖fourierMu 4 k - approx4‖ ≤ 50 / 100000 := by
      have hff := (tao_fourier_triple_fiber_fold (m := 3) (by decide)).1 k
      have hord3 : ord3 3 = 18 := by decide
      rw [hord3] at hff
      set X : ℂ := (2 : ℂ) ^ 18
      set Q : ℂ := X ^ 2 + X + 1
      have hQ_ne : Q ≠ 0 := by
        have : Q = ((262144 ^ 2 + 262144 + 1 : ℝ) : ℂ) := by dsimp [Q, X]; norm_num
        rw [this]; exact_mod_cast (by norm_num : (262144 ^ 2 + 262144 + 1 : ℝ) ≠ 0)
      have hden_split : (2 : ℂ) ^ (3 * 18) - 1 = ((2 : ℂ) ^ 18 - 1) * Q := by
        dsimp only [Q, X]; norm_num
      have hsub : fourierMu 4 k - approx4 =
          (1 / ((2 : ℂ) ^ 18 - 1)) *
            ∑ a ∈ Finset.Icc 1 18,
              (2 : ℂ) ^ (18 - a) *
                ((fiberFoldFactor 3 (e3 1 (2 * inv2 4 a * k)) / Q) *
                    e3 4 (inv2 4 a * k) * fourierMu 3 (inv2 3 a * k) -
                  z81C (inv4Mod81 a * k) * f3TabC (inv4Mod81 a * k)) := by
        have h1 : (1 / (((2 : ℂ) ^ 18 - 1) * Q)) *
            (∑ a ∈ Finset.Icc 1 18,
              (2 : ℂ) ^ (18 - a) * fiberFoldFactor 3 (e3 1 (2 * inv2 4 a * k)) *
                e3 4 (inv2 4 a * k) * fourierMu 3 (inv2 3 a * k)) =
            (1 / ((2 : ℂ) ^ 18 - 1)) *
              ∑ a ∈ Finset.Icc 1 18,
                (2 : ℂ) ^ (18 - a) *
                  ((fiberFoldFactor 3 (e3 1 (2 * inv2 4 a * k)) / Q) *
                    e3 4 (inv2 4 a * k) * fourierMu 3 (inv2 3 a * k)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by field_simp [hQ_ne]
        rw [hff, hden_split, h1]
        dsimp only [approx4]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
      have hterm_err : ∀ a ∈ Finset.Icc 1 18,
          ‖(fiberFoldFactor 3 (e3 1 (2 * inv2 4 a * k)) / Q) *
              e3 4 (inv2 4 a * k) * fourierMu 3 (inv2 3 a * k) -
            z81C (inv4Mod81 a * k) * f3TabC (inv4Mod81 a * k)‖ ≤ 50 / 100000 := by
        intro a ha
        obtain ⟨hm81, hm27⟩ := hinv4_mod a ha
        have he_eq : e3 4 (inv2 4 a * k) = e3 4 (inv4Mod81 a * k) :=
          e3_modEq_21c (hm81.symm.mul_right k)
        have hf_eq : fourierMu 3 (inv2 3 a * k) = fourierMu 3 (inv4Mod81 a * k) := by
          rw [(tao_fourier_sq_norm_eq 3 _).2.2.1.1, (tao_fourier_sq_norm_eq 3 (inv4Mod81 a * k)).2.2.1.1]
          exact congrArg (fourierMu 3) (hm27.symm.mul_right k)
        rw [he_eq, hf_eq]
        set ω := e3 1 (2 * inv2 4 a * k)
        set eA := e3 4 (inv4Mod81 a * k)
        set zA := z81C (inv4Mod81 a * k)
        set fA := fourierMu 3 (inv4Mod81 a * k)
        set tA := f3TabC (inv4Mod81 a * k)
        have hfA_le1 : ‖fA‖ ≤ 1 := by
          dsimp [fA]; unfold fourierMu
          calc ‖∑ y : Fin 27, (taoMu 3 y : ℂ) * e3 3 (inv4Mod81 a * k * y.val)‖
              ≤ ∑ y : Fin 27, ‖(taoMu 3 y : ℂ) * e3 3 (inv4Mod81 a * k * y.val)‖ := norm_sum_le _ _
            _ = ∑ y : Fin 27, (taoMu 3 y : ℝ) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [norm_mul, norm_e3_21c, mul_one]
                have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
                have hnn : 0 ≤ (taoMu 3 y : ℝ) := by exact_mod_cast (taoMu_prob_dist_21c 3).1 y
                rw [hrat, Complex.norm_real, Real.norm_of_nonneg hnn]
            _ = 1 := by exact_mod_cast (taoMu_prob_dist_21c 3).2
        have hfold_err : ‖fiberFoldFactor 3 ω / Q - 1‖ ≤ 1 / 100000 := by
          have hnum : fiberFoldFactor 3 ω / Q - 1 = (X * (ω - 1) + (ω ^ 2 - 1)) / Q := by
            unfold fiberFoldFactor; rw [hord3]; field_simp [hQ_ne]; dsimp [Q, X]; ring
          rw [hnum, norm_div]
          have hω1 : ‖ω - 1‖ ≤ 2 := by
            calc ‖ω - 1‖ ≤ ‖ω‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_e3_21c, norm_one]; norm_num
          have hω2 : ‖ω ^ 2 - 1‖ ≤ 2 := by
            calc ‖ω ^ 2 - 1‖ ≤ ‖ω ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_pow, norm_e3_21c, one_pow, norm_one]; norm_num
          have hXnorm : ‖X‖ = 262144 := by dsimp [X]; rw [norm_pow]; norm_num
          have hQnorm : ‖Q‖ = 262144 ^ 2 + 262144 + 1 := by
            have : Q = ((262144 ^ 2 + 262144 + 1 : ℝ) : ℂ) := by dsimp [Q, X]; norm_num
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          have htop : ‖X * (ω - 1) + (ω ^ 2 - 1)‖ ≤ 262144 * 2 + 2 := by
            calc ‖X * (ω - 1) + (ω ^ 2 - 1)‖
                ≤ ‖X * (ω - 1)‖ + ‖ω ^ 2 - 1‖ := norm_add_le _ _
              _ = ‖X‖ * ‖ω - 1‖ + ‖ω ^ 2 - 1‖ := by rw [norm_mul]
              _ ≤ 262144 * 2 + 2 := by rw [hXnorm]; linarith
          rw [hQnorm, div_le_iff₀ (by norm_num)]
          have hnum_le : (262144 : ℝ) * 2 + 2 ≤ 1 / 100000 * (262144 ^ 2 + 262144 + 1) := by norm_num
          exact htop.trans hnum_le
        have hdecomp : (fiberFoldFactor 3 ω / Q) * eA * fA - zA * tA =
            (fiberFoldFactor 3 ω / Q - 1) * (eA * fA) + (eA - zA) * fA + zA * (fA - tA) := by ring
        rw [hdecomp]
        calc ‖(fiberFoldFactor 3 ω / Q - 1) * (eA * fA) + (eA - zA) * fA + zA * (fA - tA)‖
            ≤ ‖(fiberFoldFactor 3 ω / Q - 1) * (eA * fA) + (eA - zA) * fA‖ + ‖zA * (fA - tA)‖ :=
              norm_add_le _ _
          _ ≤ ‖(fiberFoldFactor 3 ω / Q - 1) * (eA * fA)‖ + ‖(eA - zA) * fA‖ + ‖zA * (fA - tA)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = ‖fiberFoldFactor 3 ω / Q - 1‖ * (‖eA‖ * ‖fA‖) + ‖eA - zA‖ * ‖fA‖ + ‖zA‖ * ‖fA - tA‖ := by
              rw [norm_mul, norm_mul, norm_mul, norm_mul]
          _ ≤ (1 / 100000) * (1 * 1) + (24 / 100000) * 1 + 1 * (25 / 100000) := by
              have he1 : ‖eA‖ = 1 := norm_e3_21c _ _
              have h1 : ‖fiberFoldFactor 3 ω / Q - 1‖ * (‖eA‖ * ‖fA‖) ≤ (1 / 100000) * (1 * 1) := by
                rw [he1, one_mul, one_mul]
                exact mul_le_mul hfold_err hfA_le1 (norm_nonneg _) (by norm_num)
              have h2 : ‖eA - zA‖ * ‖fA‖ ≤ (24 / 100000) * 1 :=
                mul_le_mul (herr_all _) hfA_le1 (norm_nonneg _) (by norm_num)
              have h3 : ‖zA‖ * ‖fA - tA‖ ≤ 1 * (25 / 100000) :=
                mul_le_mul (hz81C_norm_le_one _) (hf3_err_all _) (norm_nonneg _) (by norm_num)
              linarith
          _ = 50 / 100000 := by norm_num
      rw [hsub, norm_mul]
      have hden_norm : ‖(1 / ((2 : ℂ) ^ 18 - 1))‖ = 1 / ((2 : ℝ) ^ 18 - 1) := by
        have hreal : ((2 : ℂ) ^ 18 - 1) = (((2 : ℝ) ^ 18 - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [one_div, norm_inv, hreal, Complex.norm_real, Real.norm_of_nonneg (by norm_num), one_div]
      rw [hden_norm]
      calc (1 / ((2 : ℝ) ^ 18 - 1)) * ‖∑ a ∈ Finset.Icc 1 18, _‖
          ≤ (1 / ((2 : ℝ) ^ 18 - 1)) *
              ∑ a ∈ Finset.Icc 1 18,
                (2 : ℝ) ^ (18 - a) * (50 / 100000) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)) (by norm_num)
            rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact mul_le_mul_of_nonneg_left (hterm_err a ha) (by positivity)
        _ = 50 / 100000 := by
            rw [← Finset.sum_mul, sum_pow_two_Icc_21c 18]; norm_num
    -- Evaluate `approx4` in terms of `approx4ReAux k 18` and `approx4ImAux k 18`
    have happrox4_norm : ‖approx4‖ ≤ 179 / 1000 := by
      have hre_aux : ∀ n : ℕ,
          (∑ a ∈ Finset.Icc 1 n,
            ((2 ^ (18 - a) : ℕ) : ℤ) *
              ((z81 (inv4Mod81 a * k)).1 * (f3Tab (inv4Mod81 a * k)).1 -
                (z81 (inv4Mod81 a * k)).2 * (f3Tab (inv4Mod81 a * k)).2)) = approx4ReAux k n := by
        intro n; induction n with
        | zero => simp [approx4ReAux]
        | succ n ih =>
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, approx4ReAux, add_comm]
      have him_aux : ∀ n : ℕ,
          (∑ a ∈ Finset.Icc 1 n,
            ((2 ^ (18 - a) : ℕ) : ℤ) *
              ((z81 (inv4Mod81 a * k)).1 * (f3Tab (inv4Mod81 a * k)).2 +
                (z81 (inv4Mod81 a * k)).2 * (f3Tab (inv4Mod81 a * k)).1)) = approx4ImAux k n := by
        intro n; induction n with
        | zero => simp [approx4ImAux]
        | succ n ih =>
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, approx4ImAux, add_comm]
      have hpre_c : (1 / ((2 : ℂ) ^ 18 - 1)) = ((1 / (262143 : ℝ) : ℝ) : ℂ) := by norm_num
      have hre : approx4.re = (approx4ReAux k 18 : ℝ) / (262143 * 1000000 * 1000000) := by
        dsimp [approx4]; rw [hpre_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum, ← hre_aux 18]
        push_cast; rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h2c : (2 : ℂ) ^ (18 - a) = (((2 : ℝ) ^ (18 - a) : ℝ) : ℂ) := by push_cast; rfl
        rw [mul_assoc, h2c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_re]
        simp only [z81C, f3TabC]; ring
      have him : approx4.im = (approx4ImAux k 18 : ℝ) / (262143 * 1000000 * 1000000) := by
        dsimp [approx4]; rw [hpre_c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.im_sum, ← him_aux 18]
        push_cast; rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h2c : (2 : ℂ) ^ (18 - a) = (((2 : ℝ) ^ (18 - a) : ℝ) : ℂ) := by push_cast; rfl
        rw [mul_assoc, h2c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.mul_im]
        simp only [z81C, f3TabC]; ring
      have hsq : ‖approx4‖ ^ 2 ≤ (179 / 1000 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hZint := of_decide_eq_true (List.all_eq_true.mp approx4_prim_bound_aux k hk)
        have hZ : (1000 : ℝ) ^ 2 * ((approx4ReAux k 18 : ℝ) ^ 2 + (approx4ImAux k 18 : ℝ) ^ 2) ≤
            179 ^ 2 * (262143 * 1000000 * 1000000 : ℝ) ^ 2 := by exact_mod_cast hZint
        have hid :
            ((approx4ReAux k 18 : ℝ) / (262143 * 1000000 * 1000000)) *
              ((approx4ReAux k 18 : ℝ) / (262143 * 1000000 * 1000000)) +
            ((approx4ImAux k 18 : ℝ) / (262143 * 1000000 * 1000000)) *
              ((approx4ImAux k 18 : ℝ) / (262143 * 1000000 * 1000000)) =
            ((approx4ReAux k 18 : ℝ) ^ 2 + (approx4ImAux k 18 : ℝ) ^ 2) /
              (262143 * 1000000 * 1000000 : ℝ) ^ 2 := by ring
        rw [hid]; linarith only [hZ]
      nlinarith only [hsq, norm_nonneg approx4]
    have htot : ‖fourierMu 4 k‖ ≤ 1795 / 10000 := by
      have htri : ‖fourierMu 4 k‖ ≤ ‖fourierMu 4 k - approx4‖ + ‖approx4‖ := by
        calc ‖fourierMu 4 k‖ = ‖(fourierMu 4 k - approx4) + approx4‖ := by ring_nf
          _ ≤ ‖fourierMu 4 k - approx4‖ + ‖approx4‖ := norm_add_le _ _
      linarith only [htri, hdiff4, happrox4_norm]
    rw [← (tao_fourier_sq_norm_eq 4 k).2.1]
    nlinarith only [htot, norm_nonneg (fourierMu 4 k)]
  -- Step 6: reduce arbitrary `3 ∤ ξ` via mod 81 and conjugate symmetry
  rw [(tao_fourier_sq_norm_eq 4 ξ).2.2.1.2]
  set r := ξ % 81
  change fourierSqNorm 4 r ≤ 1 / 31
  have hr_lt : r < 81 := Nat.mod_lt ξ (by decide)
  have hr3 : r % 3 ≠ 0 := by
    dsimp [r]; rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]
    exact fun h => hξ (Nat.dvd_of_mod_eq_zero h)
  by_cases hr40 : r ≤ 40
  · apply hrep_bound r
    unfold primReps81
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have hconj : fourierSqNorm 4 r = fourierSqNorm 4 (81 - r) := by
      have h1 := (tao_fourier_sq_norm_eq 4 (81 - r)).2.2.2
      have hsub : 3 ^ 4 - (81 - r) % 3 ^ 4 = r := by
        have : (81 - r) % 81 = 81 - r := Nat.mod_eq_of_lt (by omega)
        change 81 - (81 - r) % 81 = r; omega
      rw [hsub] at h1; exact h1
    rw [hconj]
    apply hrep_bound (81 - r)
    unfold primReps81
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **Pillar 1.2 Flagship — Strict Primitive Spectral Drop `≤ 1 / 31` for ALL `m ≥ 4`:**
Cutting Wave 20D's `1 / 15` primitive bound by more than `2×` for ALL `m ≥ 4` up to `∞`:
1. `(1 / 31 : ℝ) < 1 / 15`,
2. For EVERY `m ≥ 4` and EVERY primitive frequency `ξ` (`¬ (3 ∣ ξ)`):
   **`fourierSqNorm m ξ ≤ 1 / 31`** AND **`‖fourierMu m ξ‖ ≤ 1 / Real.sqrt 31`**. -/
theorem tao_fourier_m4_strict_primitive_drop :
    (1 / 31 : ℝ) < 1 / 15 ∧
    ∀ {m : ℕ}, 4 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      fourierSqNorm m ξ ≤ 1 / 31 ∧ ‖fourierMu m ξ‖ ≤ 1 / Real.sqrt 31 := by
  refine ⟨by norm_num, fun {m} hm ξ hξ => ?_⟩
  have hsq : fourierSqNorm m ξ ≤ 1 / 31 :=
    tao_fourier_primitive_monotone_decay.2.2 (m₀ := 4) (by decide) (by norm_num)
      (fun η hη => fourierSqNorm_four_primitive hη) hm ξ hξ
  refine ⟨hsq, ?_⟩
  have hsqrt31_pos : (0 : ℝ) < Real.sqrt 31 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sq : (1 / Real.sqrt 31) ^ 2 = 1 / 31 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hnorm_sq : ‖fourierMu m ξ‖ ^ 2 ≤ (1 / Real.sqrt 31) ^ 2 := by
    rw [(tao_fourier_sq_norm_eq m ξ).2.1, hinv_sq]; exact hsq
  nlinarith [norm_nonneg (fourierMu m ξ), div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hsqrt31_pos.le]

/-! ### Pillar 1.3 — Exact Finite Fourier-Inversion, Parseval, `L^1`/`L^2` Discrepancy & TV Bound -/

/-- General finite Fourier transform on `ℤ / 3 ^ m ℤ` for any real function `g : Fin (3 ^ m) → ℝ`. -/
noncomputable def finFourier (m : ℕ) (g : Fin (3 ^ m) → ℝ) (ξ : ℕ) : ℂ :=
  ∑ x : Fin (3 ^ m), (g x : ℂ) * e3 m (ξ * x.val)

private theorem e3_orthogonality_sum (m d : ℕ) :
    ∑ ξ : Fin (3 ^ m), e3 m (ξ.val * d) = if 3 ^ m ∣ d then (3 ^ m : ℂ) else 0 := by
  by_cases hd : 3 ^ m ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hd
    have hterm : ∀ ξ : Fin (3 ^ m), e3 m (ξ.val * (3 ^ m * q)) = 1 := by
      intro ξ
      rw [show ξ.val * (3 ^ m * q) = (ξ.val * q) * 3 ^ m by ring, e3_pow_period_21c]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · simp only [hd, ↓reduceIte]
    have hne1 : e3 m d ≠ 1 := by
      intro h1
      have hmod : e3 m d = e3 m (d % 3 ^ m) := e3_modEq_21c (Nat.mod_modEq d (3 ^ m)).symm
      rw [hmod] at h1
      set r := d % 3 ^ m
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
      have hr_lt : r < 3 ^ m := Nat.mod_lt d (by positivity)
      have hre := congrArg Complex.re h1
      rw [(e3_re_im_21c m r).1, Complex.one_re] at hre
      set θ : ℝ := 2 * Real.pi * (r : ℝ) / (3 ^ m : ℝ)
      have hθ_pos : 0 < θ := by
        dsimp [θ]
        have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        positivity
      have hθ_lt : θ < 2 * Real.pi := by
        dsimp [θ]
        have hrR : (r : ℝ) < (3 ^ m : ℝ) := by exact_mod_cast hr_lt
        have h3pos : (0 : ℝ) < (3 ^ m : ℝ) := by positivity
        rw [div_lt_iff₀ h3pos]
        nlinarith [Real.pi_pos]
      -- `cos θ = 1` with `0 < θ < 2π` is impossible via `cos θ < 1` on `(0, π]` and symmetry on `(π, 2π)`
      by_cases hpi : θ ≤ Real.pi
      · have hlt : Real.cos θ < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hpi⟩ hθ_pos
        rw [Real.cos_zero] at hlt; linarith
      · push Not at hpi
        have hlt : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
        rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt; linarith
    have hgeom : ∑ ξ : Fin (3 ^ m), e3 m (ξ.val * d) =
        ∑ k ∈ Finset.range (3 ^ m), (e3 m d) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => e3 m (k * d))]
      exact Finset.sum_congr rfl fun k _ => e3_mul_pow_21c m k d
    rw [hgeom, geom_sum_eq hne1 (3 ^ m), ← e3_mul_pow_21c, mul_comm (3 ^ m) d, e3_pow_period_21c]
    simp

private theorem cauchy_schwarz_real_21c {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnn : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have hterm : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (b j) ^ 2 + (b i) ^ 2 * (a j) ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem sum_fin_three_pow_split {R : Type*} [AddCommMonoid R] (m : ℕ) (g : ℕ → R) :
    ∑ ξ : Fin (3 ^ m), g ξ.val = g 0 + ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), g ξ := by
  rw [Fin.sum_univ_eq_sum_range]
  have h3pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
  have hunion : Finset.range (3 ^ m) = insert 0 (Finset.Icc 1 (3 ^ m - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hunion, Finset.sum_insert (by simp)]

/-- **Pillar 1.3 Flagship — Exact Finite Plancherel, `L^1`/`L^2` Fourier Discrepancy, Total-Variation
Bound & Instantiation on `taoMu m` and `syrPushforwardDensity K M`:**
1. Exact Plancherel & Parseval on `Fin (3 ^ m)` for any `ν f : Fin (3 ^ m) → ℝ`:
   `∑ x, (ν x : ℂ) * (f x : ℂ) = (1 / 3^m) * ∑ ξ : Fin (3^m), finFourier m ν ξ * conj (finFourier m f ξ)`
   and `∑ ξ : Fin (3^m), ‖finFourier m f ξ‖^2 = 3^m * ∑ x, (f x)^2`.
2. Exact `L^1` and `L^2` Fourier discrepancy bounds for any `ν f : Fin (3^m) → ℝ` with `∑ x, ν x = 1`:
   `|∑ x, ν x * f x - (1 / 3^m) * ∑ x, f x| ≤ (1 / 3^m) * ∑_{ξ=1}^{3^m-1} ‖ν̂(ξ)‖ * ‖f̂(ξ)‖`
   `≤ (∑_{ξ=1}^{3^m-1} ‖ν̂(ξ)‖^2)^(1/2) * ((1 / 3^m) * ∑ x, f(x)^2)^(1/2)`.
3. Total-Variation bound for any `ν : Fin (3^m) → ℝ` with `∑ x, ν x = 1`:
   `(1/2) * ∑ x, |ν x - 1/3^m| ≤ (1/2) * √(∑_{ξ=1}^{3^m-1} ‖ν̂(ξ)‖^2)`.
4. Exact instantiation on `taoMu m` (`m ≥ 1`): `finFourier m (fun y => (taoMu m y : ℝ)) ξ = fourierMu m ξ`,
   `∑_{ξ=1}^{3^m-1} ‖fourierMu m ξ‖^2 ≤ (5/3)^m - 1`, and for EVERY `1 ≤ K ≤ M` and EVERY test set
   `E : Finset (Fin (3^K))` (with indicator `indE r := if r ∈ E then 1 else 0`):
   `|∑_{r ∈ E} syrPushforwardDensity K M r - |E| / 3^K| ≤ (1 / 3^K) * ∑_{ξ=1}^{3^K-1} ‖fourierMu K ξ‖ * ‖finFourier K indE ξ‖ + 2^K * (3/4)^M`. -/
theorem tao_mu_total_variation_and_l1_fourier_bound :
    (∀ (m : ℕ) (ν f : Fin (3 ^ m) → ℝ),
      (∑ x : Fin (3 ^ m), (ν x : ℂ) * (f x : ℂ)) =
        (1 / (3 ^ m : ℂ)) *
          ∑ ξ : Fin (3 ^ m), finFourier m ν ξ.val * starRingEnd ℂ (finFourier m f ξ.val) ∧
      ∑ ξ : Fin (3 ^ m), ‖finFourier m f ξ.val‖ ^ 2 = (3 ^ m : ℝ) * ∑ x : Fin (3 ^ m), (f x) ^ 2) ∧
    (∀ (m : ℕ) (ν f : Fin (3 ^ m) → ℝ), ∑ x : Fin (3 ^ m), ν x = 1 →
      |∑ x : Fin (3 ^ m), ν x * f x - (1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), f x| ≤
        (1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖ ∧
      (1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖ ≤
        Real.sqrt (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
          Real.sqrt ((1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2)) ∧
    (∀ (m : ℕ) (ν : Fin (3 ^ m) → ℝ), ∑ x : Fin (3 ^ m), ν x = 1 →
      (1 / 2 : ℝ) * ∑ x : Fin (3 ^ m), |ν x - 1 / (3 ^ m : ℝ)| ≤
        (1 / 2 : ℝ) * Real.sqrt (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2)) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      (∀ ξ : ℕ, finFourier m (fun y => (taoMu m y : ℝ)) ξ = fourierMu m ξ) ∧
      ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖fourierMu m ξ‖ ^ 2 ≤ (5 / 3 : ℝ) ^ m - 1) ∧
    (∀ {K M : ℕ}, 1 ≤ K → K ≤ M → ∀ E : Finset (Fin (3 ^ K)),
      |∑ r ∈ E, syrPushforwardDensity K M r - (E.card : ℝ) / (3 ^ K : ℝ)| ≤
        (1 / (3 ^ K : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ K - 1),
            ‖fourierMu K ξ‖ * ‖finFourier K (fun r => if r ∈ E then (1 : ℝ) else 0) ξ‖ +
        (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M) := by
  -- Part 1: Plancherel & Parseval
  have hplanch : ∀ (m : ℕ) (ν f : Fin (3 ^ m) → ℝ),
      (∑ x : Fin (3 ^ m), (ν x : ℂ) * (f x : ℂ)) =
        (1 / (3 ^ m : ℂ)) *
          ∑ ξ : Fin (3 ^ m), finFourier m ν ξ.val * starRingEnd ℂ (finFourier m f ξ.val) := by
    intro m ν f
    have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hrhs :
        ∑ ξ : Fin (3 ^ m), finFourier m ν ξ.val * starRingEnd ℂ (finFourier m f ξ.val) =
          (3 ^ m : ℂ) * ∑ x : Fin (3 ^ m), (ν x : ℂ) * (f x : ℂ) := by
      have hexp : ∀ ξ : Fin (3 ^ m),
          finFourier m ν ξ.val * starRingEnd ℂ (finFourier m f ξ.val) =
            ∑ x : Fin (3 ^ m), ∑ y : Fin (3 ^ m),
              (ν x : ℂ) * (f y : ℂ) * e3 m (ξ.val * (x.val + (3 ^ m - y.val))) := by
        intro ξ
        unfold finFourier
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, conj_e3_21c]
        have hmul_e : e3 m (ξ.val * x.val) * e3 m (3 ^ m - (ξ.val * y.val) % 3 ^ m) =
            e3 m (ξ.val * (x.val + (3 ^ m - y.val))) := by
          rw [← e3_add_21c]
          apply e3_modEq_21c
          have h1 : (3 ^ m - (ξ.val * y.val) % 3 ^ m) + ξ.val * y.val ≡ 0 [MOD 3 ^ m] := by
            have hlt : (ξ.val * y.val) % 3 ^ m < 3 ^ m := Nat.mod_lt _ (by positivity)
            have hm := (Nat.mod_modEq (ξ.val * y.val) (3 ^ m)).symm.add_left (3 ^ m - (ξ.val * y.val) % 3 ^ m)
            rw [Nat.sub_add_cancel (le_of_lt hlt)] at hm
            exact hm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
          have h2 : ξ.val * (3 ^ m - y.val) + ξ.val * y.val ≡ 0 [MOD 3 ^ m] := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt y.isLt)]
            exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
          have h3 : 3 ^ m - (ξ.val * y.val) % 3 ^ m ≡ ξ.val * (3 ^ m - y.val) [MOD 3 ^ m] :=
            Nat.ModEq.add_right_cancel' (ξ.val * y.val) (h1.trans h2.symm)
          simpa [Nat.mul_add] using h3.add_left (ξ.val * x.val)
        rw [← hmul_e]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ y : Fin (3 ^ m),
          (∑ ξ : Fin (3 ^ m), (ν x : ℂ) * (f y : ℂ) * e3 m (ξ.val * (x.val + (3 ^ m - y.val)))) =
            if y = x then (3 ^ m : ℂ) * ((ν x : ℂ) * (f x : ℂ)) else 0 := by
        intro y
        rw [← Finset.mul_sum, e3_orthogonality_sum]
        have hdvd_iff : 3 ^ m ∣ x.val + (3 ^ m - y.val) ↔ y = x := by
          have hx := x.isLt; have hy := y.isLt
          constructor
          · rintro ⟨q, hq⟩
            have hq1 : q = 1 := by
              have hlt1 : 0 < x.val + (3 ^ m - y.val) := by omega
              have hlt2 : x.val + (3 ^ m - y.val) < 2 * 3 ^ m := by omega
              nlinarith
            subst hq1; apply Fin.ext; omega
          · rintro rfl
            have : y.val + (3 ^ m - y.val) = 3 ^ m := by omega
            rw [this]
        by_cases hyx : y = x
        · subst hyx; simp only [hdvd_iff, ↓reduceIte]; ring
        · simp only [hyx, ↓reduceIte, hdvd_iff, mul_zero]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrhs]; field_simp [h3ne]
  have hparseval : ∀ (m : ℕ) (f : Fin (3 ^ m) → ℝ),
      ∑ ξ : Fin (3 ^ m), ‖finFourier m f ξ.val‖ ^ 2 = (3 ^ m : ℝ) * ∑ x : Fin (3 ^ m), (f x) ^ 2 := by
    intro m f
    have hp := hplanch m f f
    have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hmul : ∑ ξ : Fin (3 ^ m), finFourier m f ξ.val * starRingEnd ℂ (finFourier m f ξ.val) =
        (3 ^ m : ℂ) * ∑ x : Fin (3 ^ m), (f x : ℂ) * (f x : ℂ) := by
      rw [hp]; field_simp [h3ne]
    have hre := congrArg Complex.re hmul
    have hlhs : (∑ ξ : Fin (3 ^ m), finFourier m f ξ.val * starRingEnd ℂ (finFourier m f ξ.val)).re =
        ∑ ξ : Fin (3 ^ m), ‖finFourier m f ξ.val‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hrhs : ((3 ^ m : ℂ) * ∑ x : Fin (3 ^ m), (f x : ℂ) * (f x : ℂ)).re =
        (3 ^ m : ℝ) * ∑ x : Fin (3 ^ m), (f x) ^ 2 := by
      have h3C : (3 ^ m : ℂ) = ((3 ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [h3C, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    linarith
  -- Part 2: `L^1` and `L^2` discrepancy
  have hdisc : ∀ (m : ℕ) (ν f : Fin (3 ^ m) → ℝ), ∑ x : Fin (3 ^ m), ν x = 1 →
      |∑ x : Fin (3 ^ m), ν x * f x - (1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), f x| ≤
        (1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖ ∧
      (1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖ ≤
        Real.sqrt (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
          Real.sqrt ((1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2) := by
    intro m ν f hν1
    have h0ν : finFourier m ν 0 = 1 := by
      unfold finFourier; simp_rw [zero_mul, e3_zero_21c, mul_one]; exact_mod_cast hν1
    have h0f : finFourier m f 0 = ((∑ x : Fin (3 ^ m), f x : ℝ) : ℂ) := by
      unfold finFourier; simp_rw [zero_mul, e3_zero_21c, mul_one]; push_cast; rfl
    have hdiffC :
        (((∑ x : Fin (3 ^ m), ν x * f x - (1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), f x : ℝ)) : ℂ) =
          (1 / (3 ^ m : ℂ)) *
            ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), finFourier m ν ξ * starRingEnd ℂ (finFourier m f ξ) := by
      have hp := hplanch m ν f
      rw [sum_fin_three_pow_split m (fun ξ => finFourier m ν ξ * starRingEnd ℂ (finFourier m f ξ)),
        h0ν, one_mul, h0f, Complex.conj_ofReal, mul_add] at hp
      have hcast : ((∑ x : Fin (3 ^ m), ν x * f x : ℝ) : ℂ) =
          ∑ x : Fin (3 ^ m), (ν x : ℂ) * (f x : ℂ) := by push_cast; rfl
      rw [Complex.ofReal_sub, hcast, hp]
      push_cast; ring
    have hl1 : |∑ x : Fin (3 ^ m), ν x * f x - (1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), f x| ≤
        (1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖ := by
      have hnorm_eq := congrArg norm hdiffC
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hnorm_eq
      have h13 : ‖(1 / (3 ^ m : ℂ))‖ = 1 / (3 ^ m : ℝ) := by
        have h3C : (3 ^ m : ℂ) = ((3 ^ m : ℝ) : ℂ) := by push_cast; rfl
        rw [one_div, norm_inv, h3C, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
      rw [hnorm_eq, h13]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)) (by positivity)
      rw [norm_mul, Complex.norm_conj]
    have hl2 : (1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖ ≤
        Real.sqrt (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
          Real.sqrt ((1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2) := by
      have hcs := cauchy_schwarz_real_21c (Finset.Icc 1 (3 ^ m - 1))
        (fun ξ => ‖finFourier m ν ξ‖) (fun ξ => ‖finFourier m f ξ‖)
      have hf_sum_le : ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m f ξ‖ ^ 2 ≤
          (3 ^ m : ℝ) * ∑ x : Fin (3 ^ m), (f x) ^ 2 := by
        have hp := hparseval m f
        rw [sum_fin_three_pow_split m (fun ξ => ‖finFourier m f ξ‖ ^ 2)] at hp
        have h0nn : 0 ≤ ‖finFourier m f 0‖ ^ 2 := sq_nonneg _
        linarith
      have hA_nn : 0 ≤ ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB_nn : 0 ≤ (1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hlhs_nn : 0 ≤ (1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖ :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsq : ((1 / (3 ^ m : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖) ^ 2 ≤
          (Real.sqrt (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
            Real.sqrt ((1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
        have h3pos : (0 : ℝ) < (3 ^ m : ℝ) := by positivity
        calc (1 / (3 ^ m : ℝ)) ^ 2 *
              (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ * ‖finFourier m f ξ‖) ^ 2
            ≤ (1 / (3 ^ m : ℝ)) ^ 2 *
                ((∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
                  (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m f ξ‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ (1 / (3 ^ m : ℝ)) ^ 2 *
                ((∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
                  ((3 ^ m : ℝ) * ∑ x : Fin (3 ^ m), (f x) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_sum_le hA_nn) (by positivity)
          _ = (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
                ((1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2) := by
              field_simp [ne_of_gt h3pos]
      have hrhs_nn : 0 ≤ Real.sqrt (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) *
          Real.sqrt ((1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hsq, hlhs_nn, hrhs_nn]
    exact ⟨hl1, hl2⟩
  -- Part 3: Total-Variation bound via `f x = if 1 / 3^m ≤ ν x then 1 else -1`
  have htv : ∀ (m : ℕ) (ν : Fin (3 ^ m) → ℝ), ∑ x : Fin (3 ^ m), ν x = 1 →
      (1 / 2 : ℝ) * ∑ x : Fin (3 ^ m), |ν x - 1 / (3 ^ m : ℝ)| ≤
        (1 / 2 : ℝ) * Real.sqrt (∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖finFourier m ν ξ‖ ^ 2) := by
    intro m ν hν1
    let f : Fin (3 ^ m) → ℝ := fun x => if 1 / (3 ^ m : ℝ) ≤ ν x then 1 else -1
    have hf_sq : (1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), (f x) ^ 2 = 1 := by
      have hterm : ∀ x : Fin (3 ^ m), (f x) ^ 2 = 1 := by
        intro x; dsimp [f]; split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h3ne : (3 ^ m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h3ne]
    have hsum_abs : ∑ x : Fin (3 ^ m), |ν x - 1 / (3 ^ m : ℝ)| =
        ∑ x : Fin (3 ^ m), ν x * f x - (1 / (3 ^ m : ℝ)) * ∑ x : Fin (3 ^ m), f x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [f]; split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have hbd := (hdisc m ν f hν1).1.trans (hdisc m ν f hν1).2
    rw [hf_sq, Real.sqrt_one, mul_one, ← hsum_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hbd
    linarith
  -- Part 4: Instantiation on `taoMu m`
  have htao : ∀ {m : ℕ}, 1 ≤ m →
      (∀ ξ : ℕ, finFourier m (fun y => (taoMu m y : ℝ)) ξ = fourierMu m ξ) ∧
      ∑ ξ ∈ Finset.Icc 1 (3 ^ m - 1), ‖fourierMu m ξ‖ ^ 2 ≤ (5 / 3 : ℝ) ^ m - 1 := by
    intro m hm
    have heq : ∀ ξ : ℕ, finFourier m (fun y => (taoMu m y : ℝ)) ξ = fourierMu m ξ := by
      intro ξ; unfold finFourier fourierMu
      refine Finset.sum_congr rfl fun y _ => by norm_cast
    refine ⟨heq, ?_⟩
    have hp := hparseval m (fun y => (taoMu m y : ℝ))
    rw [sum_fin_three_pow_split m (fun ξ => ‖finFourier m (fun y => (taoMu m y : ℝ)) ξ‖ ^ 2)] at hp
    simp_rw [heq] at hp
    have h0 : fourierMu m 0 = 1 := (tao_fourier_projection_and_recursion hm 0).2.1
    rw [h0, norm_one, one_pow] at hp
    have hl2 := taoMu_l2_exp_decay_21c hm
    have hmul : (3 ^ m : ℝ) * ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2 ≤ (5 / 3 : ℝ) ^ m := by
      calc (3 ^ m : ℝ) * ∑ y : Fin (3 ^ m), ((taoMu m y : ℝ)) ^ 2
          ≤ (3 ^ m : ℝ) * (5 / 9 : ℝ) ^ m := mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = (5 / 3 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    linarith
  -- Part 5: Connection to `syrPushforwardDensity K M`
  have hpush : ∀ {K M : ℕ}, 1 ≤ K → K ≤ M → ∀ E : Finset (Fin (3 ^ K)),
      |∑ r ∈ E, syrPushforwardDensity K M r - (E.card : ℝ) / (3 ^ K : ℝ)| ≤
        (1 / (3 ^ K : ℝ)) *
          ∑ ξ ∈ Finset.Icc 1 (3 ^ K - 1),
            ‖fourierMu K ξ‖ * ‖finFourier K (fun r => if r ∈ E then (1 : ℝ) else 0) ξ‖ +
        (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M := by
    intro K M hK hKM E
    let indE : Fin (3 ^ K) → ℝ := fun r => if r ∈ E then 1 else 0
    have hmu_sum : ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) = 1 := by
      exact_mod_cast (taoMu_prob_dist_21c K).2
    have h1 := (hdisc K (fun r => (taoMu K r : ℝ)) indE hmu_sum).1
    simp_rw [(htao hK).1] at h1
    have hind_mu : ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * indE r = ∑ r ∈ E, (taoMu K r : ℝ) := by
      dsimp [indE]
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp
    have hind_unif : (1 / (3 ^ K : ℝ)) * ∑ r : Fin (3 ^ K), indE r = (E.card : ℝ) / (3 ^ K : ℝ) := by
      dsimp [indE]; rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter (fun r : Fin (3 ^ K) => r ∈ E)) = E := by ext r; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    rw [hind_mu, hind_unif] at h1
    have hsand := syr_pushforward_exact_multiplicity.2.1 hK hKM
    have hdiff_E : |∑ r ∈ E, (taoMu K r : ℝ) - ∑ r ∈ E, syrPushforwardDensity K M r| ≤
        (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M := by
      rw [← Finset.sum_sub_distrib, abs_of_nonneg (Finset.sum_nonneg fun r _ => (hsand r).1)]
      calc ∑ r ∈ E, ((taoMu K r : ℝ) - syrPushforwardDensity K M r)
          ≤ ∑ r : Fin (3 ^ K), ((taoMu K r : ℝ) - syrPushforwardDensity K M r) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun r _ _ => (hsand r).1)
        _ ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M := by
            have h0 : Fin (3 ^ K) := ⟨0, by positivity⟩
            rw [(hsand h0).2.2.1]; exact (hsand h0).2.2.2
    have htri : |∑ r ∈ E, syrPushforwardDensity K M r - (E.card : ℝ) / (3 ^ K : ℝ)| ≤
        |∑ r ∈ E, (taoMu K r : ℝ) - (E.card : ℝ) / (3 ^ K : ℝ)| +
        |∑ r ∈ E, (taoMu K r : ℝ) - ∑ r ∈ E, syrPushforwardDensity K M r| := by
      have heq : (∑ r ∈ E, syrPushforwardDensity K M r - (E.card : ℝ) / (3 ^ K : ℝ)) =
          (∑ r ∈ E, (taoMu K r : ℝ) - (E.card : ℝ) / (3 ^ K : ℝ)) -
          (∑ r ∈ E, (taoMu K r : ℝ) - ∑ r ∈ E, syrPushforwardDensity K M r) := by ring
      rw [heq]; exact abs_sub _ _
    linarith
  exact ⟨fun m ν f => ⟨hplanch m ν f, hparseval m f⟩, hdisc, htv, htao, hpush⟩

end Pillar1FiberFoldingAndM4

/-!
===============================================================================
SECTION 2: PILLAR 2 — EXACT TWO-STAGE `3`-ADIC POOLING & LOGARITHMIC-DENSITY
CONTRACTION BRIDGE ON FROZEN `Collatz.iter`
===============================================================================
-/

section Pillar2LogWeightPoolingBridge

private theorem syrValSum_eq_vec_sum_21c (x K : ℕ) : syrValSum x K = (syrValVec x K).sum := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrValSum, syrCValSum, syrValVec, syrCValVec, ih]

private theorem syrValVec_length_21c (x K : ℕ) : (syrValVec x K).length = K := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrValVec, syrCValVec, ih]

private theorem syrValVec_pos_21c {x : ℕ} (hx : x % 2 = 1) (K : ℕ) :
    ∀ a ∈ syrValVec x K, 1 ≤ a := by
  induction K generalizing x with
  | zero => intro a ha; cases ha
  | succ k ih =>
    intro a ha
    simp only [syrValVec, syrCValVec, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact (syracuse_val_mod_four_iff hx).1
    · exact ih (syracuse_val_mod_four_iff hx).2.2.1 a ha'

private theorem syrValSum_mono_21c (x : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    syrValSum x k₁ ≤ syrValSum x k₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∀ a b y, syrValSum y (a + b) = syrValSum y a + syrValSum (syrIter a y) b := by
      intro a b y
      induction a generalizing y with
      | zero => simp [syrValSum, syrCValSum, syrIter, syrCIter]
      | succ a iha =>
        rw [Nat.succ_add]
        simp only [syrValSum, syrCValSum, syrIter, syrCIter, iha (syr y), Nat.add_assoc]
    rw [← Nat.add_assoc, hstep (k₁ + d) 1 x]; omega

private theorem syrCarry_le_three_pow_mul_two_pow_21c (x K : ℕ) :
    syrCarry x K ≤ 3 ^ K * 2 ^ syrValSum x K := by
  induction K with
  | zero => simp [syrCarry]
  | succ k ih =>
    unfold syrCarry
    have hmono : 2 ^ syrValSum x k ≤ 2 ^ syrValSum x (k + 1) :=
      Nat.pow_le_pow_right (by decide) (syrValSum_mono_21c x (Nat.le_succ k))
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
    have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
    -- Sharper induction: `syrCarry x K + 2 ^ syrValSum x K ≤ 3 ^ K * 2 ^ syrValSum x K`? No, check `K=0`: `0 + 1 ≤ 1`!
    -- Even better: prove `syrCarry x K ≤ (3 ^ K - 1) * 2 ^ syrValSum x K` directly!
    have hsharp : ∀ j : ℕ, syrCarry x j ≤ (3 ^ j - 1) * 2 ^ syrValSum x j := by
      intro j
      induction j with
      | zero => simp [syrCarry]
      | succ j ihj =>
        unfold syrCarry
        have hm : 2 ^ syrValSum x j ≤ 2 ^ syrValSum x (j + 1) :=
          Nat.pow_le_pow_right (by decide) (syrValSum_mono_21c x (Nat.le_succ j))
        have hp : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
        have hstep : 3 * ((3 ^ j - 1) * 2 ^ syrValSum x j) + 2 ^ syrValSum x j ≤
            (3 ^ (j + 1) - 1) * 2 ^ syrValSum x j := by
          have hpow : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
          have h1 : 3 * (3 ^ j - 1) + 1 ≤ 3 ^ (j + 1) - 1 := by omega
          calc 3 * ((3 ^ j - 1) * 2 ^ syrValSum x j) + 2 ^ syrValSum x j
              = (3 * (3 ^ j - 1) + 1) * 2 ^ syrValSum x j := by ring
            _ ≤ (3 ^ (j + 1) - 1) * 2 ^ syrValSum x j := Nat.mul_le_mul_right _ h1
        calc 3 * syrCarry x j + 2 ^ syrValSum x j
            ≤ 3 * ((3 ^ j - 1) * 2 ^ syrValSum x j) + 2 ^ syrValSum x j :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 3 ihj) _
          _ ≤ (3 ^ (j + 1) - 1) * 2 ^ syrValSum x j := hstep
          _ ≤ (3 ^ (j + 1) - 1) * 2 ^ syrValSum x (j + 1) := Nat.mul_le_mul_left _ hm
    exact (hsharp (k + 1)).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- **Pillar 2.1 Flagship — Exact Logarithmic-Weight Pushforward Identity on a `2^(S+1)` Cylinder:**
For EVERY positive valuation pattern `pat : List ℕ` (`∀ a ∈ pat, 1 ≤ a`, `K = pat.length`,
`S = pat.sum`), with unique odd residue `r_pat < 2 ^ (S + 1)` and `y_pat = syrIter K r_pat`:
1. Exact carry ceiling: `syrCarry r_pat K ≤ 3 ^ K * 2 ^ S`.
2. For EVERY `t : ℕ`, writing `n_t = r_pat + 2 ^ (S + 1) * t` and `y_t = syrIter K n_t`:
   - Exact pointwise identity:
     `1 / n_t - (3^K / 2^S) * (1 / y_t) = syrCarry r_pat K / (2^S * n_t * y_t) ≥ 0`,
   - Exact ratio identity & explicit finite-`t` error:
     `(3^K / 2^S) * (n_t / y_t) = 1 - syrCarry r_pat K / (2^S * y_t)` with
     `0 ≤ 1 - (3^K / 2^S) * (n_t / y_t) ≤ 3^K / y_t` (and `≤ 1 / (2 * t)` for every `t ≥ 1`!).
3. For EVERY `C ≥ 1` and EVERY odd `n` realizing `pat` (`syrValVec n K = pat`) with `C * 2^S ≤ n`:
   `1 / n ≤ (1 + 1 / C) * ((3^K / 2^S) * (1 / syrIter K n))`. -/
theorem syr_log_weight_pushforward_identity (pat : List ℕ) (hpos : ∀ a ∈ pat, 1 ≤ a) :
    ∃ r_pat : ℕ, r_pat < 2 ^ (pat.sum + 1) ∧ r_pat % 2 = 1 ∧
      syrValVec r_pat pat.length = pat ∧
      syrCarry r_pat pat.length ≤ 3 ^ pat.length * 2 ^ pat.sum ∧
      (∀ t : ℕ,
        let n_t := r_pat + 2 ^ (pat.sum + 1) * t
        let y_t := syrIter pat.length n_t
        y_t = syrIter pat.length r_pat + 2 * 3 ^ pat.length * t ∧
        (1 : ℝ) / (n_t : ℝ) - ((3 : ℝ) ^ pat.length / (2 : ℝ) ^ pat.sum) * ((1 : ℝ) / (y_t : ℝ)) =
          (syrCarry r_pat pat.length : ℝ) / ((2 : ℝ) ^ pat.sum * (n_t : ℝ) * (y_t : ℝ)) ∧
        ((3 : ℝ) ^ pat.length / (2 : ℝ) ^ pat.sum) * ((n_t : ℝ) / (y_t : ℝ)) =
          1 - (syrCarry r_pat pat.length : ℝ) / ((2 : ℝ) ^ pat.sum * (y_t : ℝ)) ∧
        0 ≤ 1 - ((3 : ℝ) ^ pat.length / (2 : ℝ) ^ pat.sum) * ((n_t : ℝ) / (y_t : ℝ)) ∧
        1 - ((3 : ℝ) ^ pat.length / (2 : ℝ) ^ pat.sum) * ((n_t : ℝ) / (y_t : ℝ)) ≤
          (3 : ℝ) ^ pat.length / (y_t : ℝ) ∧
        (1 ≤ t → 1 - ((3 : ℝ) ^ pat.length / (2 : ℝ) ^ pat.sum) * ((n_t : ℝ) / (y_t : ℝ)) ≤
          (1 : ℝ) / (2 * (t : ℝ)))) ∧
      (∀ {C n : ℕ}, 1 ≤ C → n % 2 = 1 → syrValVec n pat.length = pat → C * 2 ^ pat.sum ≤ n →
        (1 : ℝ) / (n : ℝ) ≤
          (1 + 1 / (C : ℝ)) * (((3 : ℝ) ^ pat.length / (2 : ℝ) ^ pat.sum) *
            ((1 : ℝ) / (syrIter pat.length n : ℝ)))) := by
  obtain ⟨r_pat, ⟨hr_lt, hr_odd, hr_vec, hpush⟩, _⟩ := syr_cylinder_ap_bijection pat hpos
  set K := pat.length
  set S := pat.sum
  have hr_sum : syrValSum r_pat K = S := by rw [syrValSum_eq_vec_sum_21c, hr_vec]
  have hcar : syrCarry r_pat K ≤ 3 ^ K * 2 ^ S := by
    rw [← hr_sum]; exact syrCarry_le_three_pow_mul_two_pow_21c r_pat K
  refine ⟨r_pat, hr_lt, hr_odd, hr_vec, hcar, ?_, ?_⟩
  · intro t
    dsimp only
    set n_t := r_pat + 2 ^ (S + 1) * t
    set y_t := syrIter K n_t
    have hp := hpush t
    have hn_odd : n_t % 2 = 1 := by
      have h2 : (2 ^ (S + 1) * t) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      omega
    have hn_pos : (0 : ℝ) < (n_t : ℝ) := by exact_mod_cast (by omega : 0 < n_t)
    have haff_nat : 2 ^ S * y_t = 3 ^ K * n_t + syrCarry r_pat K := by
      have ha := (syracuse_affine_identity hn_odd K).1
      rw [hp.2.1, hp.2.2.1] at ha; exact ha
    have hy_pos_nat : 0 < y_t := by
      have hn_pos_nat : 0 < n_t := by omega
      have : 0 < 2 ^ S * y_t := by rw [haff_nat]; positivity
      exact Nat.pos_of_mul_pos_left this
    have hy_pos : (0 : ℝ) < (y_t : ℝ) := by exact_mod_cast hy_pos_nat
    have haff : (2 : ℝ) ^ S * (y_t : ℝ) = (3 : ℝ) ^ K * (n_t : ℝ) + (syrCarry r_pat K : ℝ) := by
      exact_mod_cast haff_nat
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hid1 : (1 : ℝ) / (n_t : ℝ) - ((3 : ℝ) ^ K / (2 : ℝ) ^ S) * ((1 : ℝ) / (y_t : ℝ)) =
        (syrCarry r_pat K : ℝ) / ((2 : ℝ) ^ S * (n_t : ℝ) * (y_t : ℝ)) := by
      have hne2 : (2 : ℝ) ^ S ≠ 0 := ne_of_gt h2S_pos
      have hnen : (n_t : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hney : (y_t : ℝ) ≠ 0 := ne_of_gt hy_pos
      field_simp [hne2, hnen, hney]; linarith
    have hid2 : ((3 : ℝ) ^ K / (2 : ℝ) ^ S) * ((n_t : ℝ) / (y_t : ℝ)) =
        1 - (syrCarry r_pat K : ℝ) / ((2 : ℝ) ^ S * (y_t : ℝ)) := by
      have hne2 : (2 : ℝ) ^ S ≠ 0 := ne_of_gt h2S_pos
      have hney : (y_t : ℝ) ≠ 0 := ne_of_gt hy_pos
      field_simp [hne2, hney]; linarith
    have hdiff_eq : 1 - ((3 : ℝ) ^ K / (2 : ℝ) ^ S) * ((n_t : ℝ) / (y_t : ℝ)) =
        (syrCarry r_pat K : ℝ) / ((2 : ℝ) ^ S * (y_t : ℝ)) := by linarith
    have hle_y : (syrCarry r_pat K : ℝ) / ((2 : ℝ) ^ S * (y_t : ℝ)) ≤ (3 : ℝ) ^ K / (y_t : ℝ) := by
      have hcarR : (syrCarry r_pat K : ℝ) ≤ (3 : ℝ) ^ K * (2 : ℝ) ^ S := by exact_mod_cast hcar
      rw [div_le_div_iff₀ (by positivity) hy_pos]
      nlinarith
    refine ⟨hp.2.2.2.1, hid1, hid2, ?_, ?_, ?_⟩
    · rw [hdiff_eq]; positivity
    · rw [hdiff_eq]; exact hle_y
    · intro ht
      rw [hdiff_eq]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hy_ge : 2 * (3 : ℝ) ^ K * (t : ℝ) ≤ (y_t : ℝ) := by
        have hyt_eq : y_t = syrIter K r_pat + 2 * 3 ^ K * t := hp.2.2.2.1
        have : 2 * 3 ^ K * t ≤ y_t := by rw [hyt_eq]; omega
        exact_mod_cast this
      calc (syrCarry r_pat K : ℝ) / ((2 : ℝ) ^ S * (y_t : ℝ))
          ≤ (3 : ℝ) ^ K / (y_t : ℝ) := hle_y
        _ ≤ (3 : ℝ) ^ K / (2 * (3 : ℝ) ^ K * (t : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hy_ge
        _ = 1 / (2 * (t : ℝ)) := by
            have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
            field_simp [h3ne, ne_of_gt ht_pos]
  · intro C n hC hn_odd hn_vec hn_ge
    have hn_sum : syrValSum n K = S := by rw [syrValSum_eq_vec_sum_21c, hn_vec]
    have haff_nat : 2 ^ S * syrIter K n = 3 ^ K * n + syrCarry n K := by
      have ha := (syracuse_affine_identity hn_odd K).1
      rw [hn_sum] at ha; exact ha
    have hcar_n : syrCarry n K ≤ 3 ^ K * 2 ^ S := by
      rw [← hn_sum]; exact syrCarry_le_three_pow_mul_two_pow_21c n K
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by have : 1 ≤ C * 2 ^ S := Nat.mul_pos (by omega) (by positivity); omega
      exact_mod_cast this
    have hy_pos : (0 : ℝ) < (syrIter K n : ℝ) := by
      have : 0 < 2 ^ S * syrIter K n := by
        rw [haff_nat]
        have : 0 < n := by have : 1 ≤ C * 2 ^ S := Nat.mul_pos (by omega) (by positivity); omega
        positivity
      exact_mod_cast Nat.pos_of_mul_pos_left this
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have haffR : (2 : ℝ) ^ S * (syrIter K n : ℝ) = (3 : ℝ) ^ K * (n : ℝ) + (syrCarry n K : ℝ) := by
      exact_mod_cast haff_nat
    have hcarR : (syrCarry n K : ℝ) ≤ (3 : ℝ) ^ K * (2 : ℝ) ^ S := by exact_mod_cast hcar_n
    have hngeR : (C : ℝ) * (2 : ℝ) ^ S ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h2Sy_le : (2 : ℝ) ^ S * (syrIter K n : ℝ) ≤ (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * (n : ℝ) := by
      have hdiv : (2 : ℝ) ^ S ≤ (n : ℝ) / (C : ℝ) := (le_div_iff₀ hC_pos).mpr (by linarith)
      have hstep : (3 : ℝ) ^ K * (2 : ℝ) ^ S ≤ (1 / (C : ℝ)) * (3 : ℝ) ^ K * (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ K)
        have h2 : (3 : ℝ) ^ K * ((n : ℝ) / (C : ℝ)) = (1 / (C : ℝ)) * (3 : ℝ) ^ K * (n : ℝ) := by ring
        linarith
      linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ S * (n : ℝ) * (syrIter K n : ℝ) := by positivity
    have hgoal_mul : (2 : ℝ) ^ S * (syrIter K n : ℝ) ≤
        (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * (n : ℝ) := h2Sy_le
    have hneC : (C : ℝ) ≠ 0 := ne_of_gt hC_pos
    have hne2 : (2 : ℝ) ^ S ≠ 0 := ne_of_gt h2S_pos
    have hnen : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hney : (syrIter K n : ℝ) ≠ 0 := ne_of_gt hy_pos
    have hrewrite : (1 + 1 / (C : ℝ)) * (((3 : ℝ) ^ K / (2 : ℝ) ^ S) * ((1 : ℝ) / (syrIter K n : ℝ))) -
        (1 : ℝ) / (n : ℝ) =
        ((1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * (n : ℝ) - (2 : ℝ) ^ S * (syrIter K n : ℝ)) /
          ((2 : ℝ) ^ S * (n : ℝ) * (syrIter K n : ℝ)) := by
      field_simp [hneC, hne2, hnen, hney]
    have hnn : 0 ≤ ((1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * (n : ℝ) - (2 : ℝ) ^ S * (syrIter K n : ℝ)) /
        ((2 : ℝ) ^ S * (n : ℝ) * (syrIter K n : ℝ)) :=
      div_nonneg (by linarith) hden_pos.le
    linarith

/-- Residue-resolved Stage-2 logarithmic weight of predicate `Q` on `Icc 1 (3 ^ K * N)` at class `r mod 3 ^ K`. -/
noncomputable def resLogWeight (K N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (r : Fin (3 ^ K)) : ℝ :=
  ∑ y ∈ (Finset.Icc 1 (3 ^ K * N)).filter (fun y => y % 3 ^ K = r.val ∧ Q y), (1 : ℝ) / (y : ℝ)

/-- Stage-1 bulk logarithmic weight of odd integers `n ∈ Icc (C * 2 ^ M) N` with `syrValSum n K ≤ M`
whose `K`-th Syracuse iterate falls in the Stage-2 target set `Q`. -/
noncomputable def stage1BulkLogWeight (K M C N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : ℝ :=
  ∑ n ∈ (Finset.Icc (C * 2 ^ M) N).filter
    (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n)), (1 : ℝ) / (n : ℝ)

private theorem sum_resLogWeight_eq_logWeight (K N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ r : Fin (3 ^ K), resLogWeight K N Q r = logWeight Q (3 ^ K * N) := by
  unfold resLogWeight Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.logWeight
  set Sset := (Finset.Icc 1 (3 ^ K * N)).filter Q
  have hmaps : ∀ y ∈ Sset, (⟨y % 3 ^ K, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ K)) ∈ Finset.univ :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [Sset, Finset.mem_filter, Fin.ext_iff]
  tauto

private theorem syrCarry_eq_of_valVec_eq_21c {x y K : ℕ} (h : syrValVec x K = syrValVec y K) :
    syrCarry x K = syrCarry y K := by
  have hpre : ∀ j ≤ K, syrValVec x j = syrValVec y j := by
    induction K generalizing x y with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact h
    | succ k ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [syrValVec, syrCValVec, List.cons.injEq] at h ⊢
        exact ⟨h.1, ih h.2 j (by omega)⟩
  have hgen : ∀ j ≤ K, syrCarry x j = syrCarry y j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold syrCarry
      rw [ih (by omega), syrValSum_eq_vec_sum_21c, syrValSum_eq_vec_sum_21c, hpre j (by omega)]
  exact hgen K le_rfl

private theorem stage1BulkLogWeight_le_pushforward {K M C N : ℕ}
    (hK : 1 ≤ K) (_hKM : K ≤ M) (hC : 1 ≤ C) (_hN : 1 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] :
    stage1BulkLogWeight K M C N Q ≤
      (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K *
        ∑ r : Fin (3 ^ K), syrPushforwardDensity K M r * resLogWeight K N Q r := by
  unfold stage1BulkLogWeight
  set B := (Finset.Icc (C * 2 ^ M) N).filter
    (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n))
  set P := ((Finset.range (2 ^ M)).filter (fun j => syrValSum (2 * j + 1) K ≤ M)).image
    (fun j => syrValVec (2 * j + 1) K)
  have hB_maps : ∀ n ∈ B, syrValVec n K ∈ P := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hn_odd, hn_sum, _⟩
    set pat := syrValVec n K
    have hpat_pos : ∀ a ∈ pat, 1 ≤ a := syrValVec_pos_21c hn_odd K
    have hpat_sum : pat.sum ≤ M := by rw [← syrValSum_eq_vec_sum_21c]; exact hn_sum
    have hcard := (syracuse_prefix_residue_count (c := 3) (by decide) pat hpat_pos).2.2 M hpat_sum
    have hne : ((Finset.range (2 ^ M)).filter
        (fun j => syrValVec (2 * j + 1) pat.length = pat)).Nonempty := by
      rw [← Finset.card_pos, hcard]; positivity
    obtain ⟨j, hj⟩ := hne
    rcases Finset.mem_filter.mp hj with ⟨hj_lt, hj_vec⟩
    rw [syrValVec_length_21c] at hj_vec
    refine Finset.mem_image.mpr ⟨j, ?_, hj_vec⟩
    refine Finset.mem_filter.mpr ⟨hj_lt, ?_⟩
    rw [syrValSum_eq_vec_sum_21c, hj_vec]; exact hpat_sum
  rw [← Finset.sum_fiberwise_of_maps_to hB_maps]
  let patMod : List ℕ → Fin (3 ^ K) := fun pat =>
    if h : (∃ j < 2 ^ M, syrValVec (2 * j + 1) K = pat) then
      ⟨syrIter K (2 * Classical.choose h + 1) % 3 ^ K, Nat.mod_lt _ (by positivity)⟩
    else ⟨0, by positivity⟩
  have hpat_props : ∀ pat ∈ P,
      pat.length = K ∧ pat.sum ≤ M ∧ (∀ a ∈ pat, 1 ≤ a) ∧
      ∀ n : ℕ, n % 2 = 1 → syrValVec n K = pat → syrIter K n % 3 ^ K = (patMod pat).val := by
    intro pat hpat
    obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hpat
    rcases Finset.mem_filter.mp hj0 with ⟨hj0_lt, hj0_sum⟩
    have hlen : (syrValVec (2 * j0 + 1) K).length = K := syrValVec_length_21c _ K
    have hsum : (syrValVec (2 * j0 + 1) K).sum ≤ M := by
      rw [← syrValSum_eq_vec_sum_21c]; exact hj0_sum
    have hpos : ∀ a ∈ syrValVec (2 * j0 + 1) K, 1 ≤ a := syrValVec_pos_21c (by omega) K
    refine ⟨hlen, hsum, hpos, fun n hn_odd hn_vec => ?_⟩
    have hex : ∃ j < 2 ^ M, syrValVec (2 * j + 1) K = syrValVec (2 * j0 + 1) K :=
      ⟨j0, Finset.mem_range.mp hj0_lt, rfl⟩
    have hchoose := Classical.choose_spec hex
    have hmod_eq : syrIter K n ≡ syrIter K (2 * Classical.choose hex + 1) [MOD 3 ^ K] :=
      (Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.syr_mod_three_pow_forgetful hK le_rfl).2.2
        n (2 * Classical.choose hex + 1) hn_odd (by omega) (hn_vec.trans hchoose.2.symm)
    dsimp only [patMod]
    simp only [hex, ↓reduceDIte]
    exact hmod_eq
  have hfib_le : ∀ pat ∈ P,
      ∑ n ∈ B.filter (fun n => syrValVec n K = pat), (1 : ℝ) / (n : ℝ) ≤
        (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
          resLogWeight K N Q (patMod pat) := by
    intro pat hpat
    obtain ⟨hlen, hsum, hpos, hmod_all⟩ := hpat_props pat hpat
    have hS_pos : 1 ≤ pat.sum := by
      cases pat with
      | nil => simp at hlen; omega
      | cons a tl =>
        have ha : 1 ≤ a := hpos a (by simp)
        simp only [List.sum_cons]; omega
    have hpt_le : ∀ n ∈ B.filter (fun n => syrValVec n K = pat),
        (1 : ℝ) / (n : ℝ) ≤
          (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
            ((1 : ℝ) / (syrIter K n : ℝ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnB, hn_vec⟩
      rcases Finset.mem_filter.mp hnB with ⟨hn_icc, hn_odd, _, _⟩
      simp only [Finset.mem_Icc] at hn_icc
      have hn_ge : C * 2 ^ pat.sum ≤ n := by
        have : 2 ^ pat.sum ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hsum
        exact le_trans (Nat.mul_le_mul_left C this) hn_icc.1
      obtain ⟨_, _, _, _, _, _, hbd⟩ := syr_log_weight_pushforward_identity pat hpos
      have h1 := hbd hC hn_odd (by rwa [hlen]) hn_ge
      rw [hlen] at h1
      calc (1 : ℝ) / (n : ℝ)
          ≤ (1 + 1 / (C : ℝ)) * (((3 : ℝ) ^ K / (2 : ℝ) ^ pat.sum) * ((1 : ℝ) / (syrIter K n : ℝ))) := h1
        _ = (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
              ((1 : ℝ) / (syrIter K n : ℝ)) := by ring
    have hinj : Set.InjOn (syrIter K) (B.filter (fun n => syrValVec n K = pat) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      have h1_odd : n₁ % 2 = 1 := (Finset.mem_filter.mp hn₁.1).2.1
      have h2_odd : n₂ % 2 = 1 := (Finset.mem_filter.mp hn₂.1).2.1
      have haff1 := (syracuse_affine_identity h1_odd K).1
      have haff2 := (syracuse_affine_identity h2_odd K).1
      have hs1 : syrValSum n₁ K = pat.sum := by rw [syrValSum_eq_vec_sum_21c, hn₁.2]
      have hs2 : syrValSum n₂ K = pat.sum := by rw [syrValSum_eq_vec_sum_21c, hn₂.2]
      have hc : syrCarry n₁ K = syrCarry n₂ K := syrCarry_eq_of_valVec_eq_21c (hn₁.2.trans hn₂.2.symm)
      rw [hs1, heq, hc] at haff1
      rw [hs2] at haff2
      have h3eq : 3 ^ K * n₁ = 3 ^ K * n₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ K) h3eq
    have hsub : (B.filter (fun n => syrValVec n K = pat)).image (syrIter K) ⊆
        (Finset.Icc 1 (3 ^ K * N)).filter (fun y => y % 3 ^ K = (patMod pat).val ∧ Q y) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnB, hn_vec⟩
      rcases Finset.mem_filter.mp hnB with ⟨hn_icc, hn_odd, _, hnQ⟩
      simp only [Finset.mem_Icc] at hn_icc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmod_all n hn_odd hn_vec, hnQ⟩
      · have haff := (syracuse_affine_identity hn_odd K).1
        have h1 : 1 ≤ n := by
          have : 1 ≤ C * 2 ^ M := Nat.mul_pos (by omega) (by positivity)
          omega
        have hpos_lhs : 0 < 2 ^ syrValSum n K * syrIter K n := by rw [haff]; positivity
        exact Nat.pos_of_mul_pos_left hpos_lhs
      · have haff := (syracuse_affine_identity hn_odd K).1
        have hsn : syrValSum n K = pat.sum := by rw [syrValSum_eq_vec_sum_21c, hn_vec]
        have hcar := syrCarry_le_three_pow_mul_two_pow_21c n K
        rw [hsn] at haff hcar
        have h2S_le_n : 2 ^ pat.sum ≤ n := by
          have h1 : 2 ^ pat.sum ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hsum
          have h2 : 2 ^ M ≤ C * 2 ^ M := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have h2_le_2S : 2 ≤ 2 ^ pat.sum := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ pat.sum := Nat.pow_le_pow_right (by decide) hS_pos
        have hmul : 2 ^ pat.sum * syrIter K n ≤ 2 ^ pat.sum * (3 ^ K * N) := by
          calc 2 ^ pat.sum * syrIter K n
              = 3 ^ K * n + syrCarry n K := haff
            _ ≤ 3 ^ K * n + 3 ^ K * 2 ^ pat.sum := Nat.add_le_add_left hcar _
            _ ≤ 3 ^ K * n + 3 ^ K * n := Nat.add_le_add_left (Nat.mul_le_mul_left _ h2S_le_n) _
            _ = 2 * (3 ^ K * n) := by ring
            _ ≤ 2 ^ pat.sum * (3 ^ K * n) := Nat.mul_le_mul_right _ h2_le_2S
            _ ≤ 2 ^ pat.sum * (3 ^ K * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn_icc.2)
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc ∑ n ∈ B.filter (fun n => syrValVec n K = pat), (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ B.filter (fun n => syrValVec n K = pat),
            (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
              ((1 : ℝ) / (syrIter K n : ℝ)) := Finset.sum_le_sum hpt_le
      _ = (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
            ∑ n ∈ B.filter (fun n => syrValVec n K = pat), (1 : ℝ) / (syrIter K n : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
            ∑ y ∈ (B.filter (fun n => syrValVec n K = pat)).image (syrIter K), (1 : ℝ) / (y : ℝ) := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
            resLogWeight K N Q (patMod pat) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold resLogWeight
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hcount_pat : ∀ r : Fin (3 ^ K),
      ∑ pat ∈ P.filter (fun pat => patMod pat = r), (1 : ℝ) / (2 : ℝ) ^ pat.sum =
        syrPushforwardDensity K M r := by
    intro r
    unfold syrPushforwardDensity syrPushforwardDensityQ syrPushforwardCount
    push_cast
    set S_r := (Finset.range (2 ^ M)).filter
      (fun j => syrValSum (2 * j + 1) K ≤ M ∧ syrIter K (2 * j + 1) % 3 ^ K = r.val)
    have hSr_maps : ∀ j ∈ S_r, syrValVec (2 * j + 1) K ∈ P.filter (fun pat => patMod pat = r) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj_lt, hj_sum, hj_mod⟩
      have hmemP : syrValVec (2 * j + 1) K ∈ P :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_lt, hj_sum⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨hmemP, ?_⟩
      apply Fin.ext
      have hma := (hpat_props _ hmemP).2.2.2 (2 * j + 1) (by omega) rfl
      exact hma.symm.trans hj_mod
    rw [Finset.card_eq_sum_card_fiberwise hSr_maps, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun pat hpat => ?_
    have hmemP : pat ∈ P := (Finset.mem_filter.mp hpat).1
    have hpat_r : patMod pat = r := (Finset.mem_filter.mp hpat).2
    obtain ⟨hlen, hsum, hpos, hmod_all⟩ := hpat_props pat hmemP
    have hfib_eq : S_r.filter (fun j => syrValVec (2 * j + 1) K = pat) =
        (Finset.range (2 ^ M)).filter (fun j => syrValVec (2 * j + 1) pat.length = pat) := by
      ext j
      simp only [S_r, Finset.mem_filter, Finset.mem_range, hlen]
      constructor
      · rintro ⟨⟨hj_lt, _, _⟩, hvec⟩; exact ⟨hj_lt, hvec⟩
      · rintro ⟨hj_lt, hvec⟩
        refine ⟨⟨hj_lt, ?_, ?_⟩, hvec⟩
        · rw [syrValSum_eq_vec_sum_21c, hvec]; exact hsum
        · rw [hmod_all (2 * j + 1) (by omega) hvec, hpat_r]
    rw [hfib_eq, (syracuse_prefix_residue_count (c := 3) (by decide) pat hpos).2.2 M hsum]
    push_cast
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - pat.sum) * (2 : ℝ) ^ pat.sum := by
      rw [← pow_add, Nat.sub_add_cancel hsum]
    rw [hpow]
    have hne1 : (2 : ℝ) ^ (M - pat.sum) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ pat.sum ≠ 0 := by positivity
    field_simp [hne1, hne2]
  calc ∑ pat ∈ P, ∑ n ∈ B.filter (fun n => syrValVec n K = pat), (1 : ℝ) / (n : ℝ)
      ≤ ∑ pat ∈ P,
          (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K * ((1 : ℝ) / (2 : ℝ) ^ pat.sum) *
            resLogWeight K N Q (patMod pat) := Finset.sum_le_sum hfib_le
    _ = (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K *
          ∑ pat ∈ P, ((1 : ℝ) / (2 : ℝ) ^ pat.sum) * resLogWeight K N Q (patMod pat) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K *
          ∑ r : Fin (3 ^ K),
            ∑ pat ∈ P.filter (fun pat => patMod pat = r),
              ((1 : ℝ) / (2 : ℝ) ^ pat.sum) * resLogWeight K N Q (patMod pat) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := patMod) (t := (Finset.univ : Finset (Fin (3 ^ K))))
          (fun _ _ => Finset.mem_univ _)]
    _ = (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K *
          ∑ r : Fin (3 ^ K), syrPushforwardDensity K M r * resLogWeight K N Q r := by
        refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
        have hrep : ∑ pat ∈ P.filter (fun pat => patMod pat = r),
              ((1 : ℝ) / (2 : ℝ) ^ pat.sum) * resLogWeight K N Q (patMod pat) =
            (∑ pat ∈ P.filter (fun pat => patMod pat = r), (1 : ℝ) / (2 : ℝ) ^ pat.sum) *
              resLogWeight K N Q r := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun pat hpat => by
            rw [(Finset.mem_filter.mp hpat).2]
        rw [hrep, hcount_pat r]

private theorem tao_mu_pooling_transfers {K N : ℕ} (hK : 1 ≤ K)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
      (2 : ℝ) ^ K * logWeight Q (3 ^ K * N) ∧
    (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
      (Real.sqrt 5) ^ K * Real.sqrt (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2) ∧
    (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
      logWeight Q (3 ^ K * N) +
        ∑ ξ ∈ Finset.Icc 1 (3 ^ K - 1),
          ‖fourierMu K ξ‖ * ‖finFourier K (resLogWeight K N Q) ξ‖ := by
  have hw_nn : ∀ r : Fin (3 ^ K), 0 ≤ resLogWeight K N Q r := fun r => by
    unfold resLogWeight; exact Finset.sum_nonneg fun _ _ => by positivity
  have hlinf : (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
      (2 : ℝ) ^ K * logWeight Q (3 ^ K * N) := by
    calc (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r
        ≤ (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (2 / 3 : ℝ) ^ K * resLogWeight K N Q r := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
          have hle : (taoMu K r : ℝ) ≤ (2 / 3 : ℝ) ^ K := by
            have hq := taoMu_linf_exp_decay_21c K r
            simpa using (Rat.cast_le (K := ℝ)).mpr hq
          exact mul_le_mul_of_nonneg_right hle (hw_nn r)
      _ = ((3 : ℝ) * (2 / 3 : ℝ)) ^ K * ∑ r : Fin (3 ^ K), resLogWeight K N Q r := by
          rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow]
      _ = (2 : ℝ) ^ K * logWeight Q (3 ^ K * N) := by
          rw [sum_resLogWeight_eq_logWeight]; norm_num
  have hl2 : (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
      (Real.sqrt 5) ^ K * Real.sqrt (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2) := by
    have hcs := cauchy_schwarz_real_21c Finset.univ
      (fun r : Fin (3 ^ K) => (taoMu K r : ℝ)) (fun r => resLogWeight K N Q r)
    have hmu_l2 := taoMu_l2_exp_decay_21c hK
    have hsum_nn : 0 ≤ ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (by exact_mod_cast (taoMu_prob_dist_21c K).1 r) (hw_nn r)
    have hw2_nn : 0 ≤ ∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : ((3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r) ^ 2 ≤
        ((Real.sqrt 5) ^ K * Real.sqrt (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2)) ^ 2 := by
      have hsqrt5 : ((Real.sqrt 5) ^ K) ^ 2 = (5 : ℝ) ^ K := by
        rw [← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      rw [mul_pow, mul_pow, Real.sq_sqrt hw2_nn, hsqrt5]
      calc ((3 : ℝ) ^ K) ^ 2 * (∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r) ^ 2
          ≤ ((3 : ℝ) ^ K) ^ 2 *
              ((∑ r : Fin (3 ^ K), ((taoMu K r : ℝ)) ^ 2) *
                (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ ((3 : ℝ) ^ K) ^ 2 *
              ((5 / 9 : ℝ) ^ K * (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmu_l2 hw2_nn) (by positivity)
        _ = (5 : ℝ) ^ K * (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2) := by
            rw [← mul_assoc, ← pow_mul, mul_comm K 2, pow_mul, ← mul_pow]; norm_num
    have hlhs_nn : 0 ≤ (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r :=
      mul_nonneg (by positivity) hsum_nn
    have hrhs_nn : 0 ≤ (Real.sqrt 5) ^ K * Real.sqrt (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2) :=
      mul_nonneg (pow_nonneg (Real.sqrt_nonneg 5) K) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hlhs_nn, hrhs_nn]
  have hf1 : (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
      logWeight Q (3 ^ K * N) +
        ∑ ξ ∈ Finset.Icc 1 (3 ^ K - 1),
          ‖fourierMu K ξ‖ * ‖finFourier K (resLogWeight K N Q) ξ‖ := by
    have hmu_sum : ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) = 1 := by
      exact_mod_cast (taoMu_prob_dist_21c K).2
    have hdisc := (tao_mu_total_variation_and_l1_fourier_bound.2.1 K
      (fun r => (taoMu K r : ℝ)) (resLogWeight K N Q) hmu_sum).1
    simp_rw [(tao_mu_total_variation_and_l1_fourier_bound.2.2.2.1 hK).1] at hdisc
    have hdiff_le := le_of_abs_le hdisc
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ K)
    have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
    rw [mul_sub, ← mul_assoc, mul_one_div_cancel h3ne, one_mul,
      ← mul_assoc, mul_one_div_cancel h3ne, one_mul, sum_resLogWeight_eq_logWeight] at hmul
    linarith
  exact ⟨hlinf, hl2, hf1⟩

private theorem stage1_hasLogDensityZero_of_stage2 {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : HasLogDensityZero Q) :
    HasLogDensityZero (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n)) := by
  intro ε hε
  set B0 := 2 ^ M
  have hB0_pos : 1 ≤ B0 := Nat.one_le_pow _ _ (by decide)
  have hH_shift := Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.harmonic_growth_bounds.2.2.2
  have hH_div := Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.harmonic_growth_bounds.2.1
  set factor : ℝ := 2 * (2 : ℝ) ^ K
  have hfac_pos : 0 < factor := by positivity
  obtain ⟨N₁, hN₁⟩ := hQ (ε / (4 * factor)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hH_div ((harmonic B0 + 1) / (ε / 2))
  obtain ⟨N₃, hN₃⟩ := hH_div (harmonic (3 ^ K) + 1)
  refine ⟨max N₁ (max N₂ (max N₃ 1)), fun N hN => ?_⟩
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge2 : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge3 : N₃ ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN_pos : 1 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hsplit :
      logWeight (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n)) N ≤
        harmonic B0 + stage1BulkLogWeight K M 1 N Q := by
    unfold Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.logWeight stage1BulkLogWeight
      Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.harmonic
    set S1 : Finset ℕ := Finset.Icc 1 (B0 - 1)
    set S2 : Finset ℕ := (Finset.Icc (1 * 2 ^ M) N).filter
      (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n))
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [S1, S2, Finset.mem_Icc, Finset.mem_filter] at hn1 hn2
      dsimp only [B0] at hn1 hB0_pos; omega
    have hsub_union :
        (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n)) ⊆
        S1 ∪ S2 := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_icc, hnP⟩
      simp only [Finset.mem_Icc] at hn_icc
      by_cases hle : n ≤ B0 - 1
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn_icc.1, hle⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [B0] at hle hB0_pos; omega, hn_icc.2⟩, hnP⟩)
    have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n)), (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ S1 ∪ S2, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => by positivity)
    have h2 : ∑ n ∈ S1 ∪ S2, (1 : ℝ) / (n : ℝ) =
        (∑ n ∈ S1, (1 : ℝ) / (n : ℝ)) + ∑ n ∈ S2, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_union hdisj
    have h3 : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ (Finset.Icc 1 B0 : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le B0 1))
        (fun _ _ _ => by positivity)
    exact h1.trans (h2.trans_le (add_le_add h3 le_rfl))
  have hbulk : stage1BulkLogWeight K M 1 N Q ≤ factor * logWeight Q (3 ^ K * N) := by
    have h1 := stage1BulkLogWeight_le_pushforward hK hKM (C := 1) le_rfl hN_pos Q
    have hle_mu : ∑ r : Fin (3 ^ K), syrPushforwardDensity K M r * resLogWeight K N Q r ≤
        ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hle : syrPushforwardDensity K M r ≤ (taoMu K r : ℝ) :=
        sub_nonneg.mp (syr_pushforward_exact_multiplicity.2.1 hK hKM r).1
      have hw_nn : 0 ≤ resLogWeight K N Q r := by
        unfold resLogWeight; exact Finset.sum_nonneg fun _ _ => by positivity
      exact mul_le_mul_of_nonneg_right hle hw_nn
    have h1' : stage1BulkLogWeight K M 1 N Q ≤
        2 * ((3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r) := by
      have hc1 : (1 + 1 / ((1 : ℕ) : ℝ)) = 2 := by norm_num
      rw [hc1, mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_mu (by positivity)) (by norm_num))
    have h2 := (tao_mu_pooling_transfers hK Q (N := N)).1
    have h3 : 2 * ((3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r) ≤
        2 * ((2 : ℝ) ^ K * logWeight Q (3 ^ K * N)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h4 : 2 * ((2 : ℝ) ^ K * logWeight Q (3 ^ K * N)) = factor * logWeight Q (3 ^ K * N) := by
      dsimp only [factor]; ring
    exact h1'.trans (h3.trans_eq h4)
  have h3KN_ge : N₁ ≤ 3 ^ K * N :=
    le_trans hN_ge1 (Nat.le_mul_of_pos_left N (by positivity))
  have hQ_lt : logWeight Q (3 ^ K * N) < (ε / (4 * factor)) * harmonic (3 ^ K * N) :=
    hN₁ (3 ^ K * N) h3KN_ge
  have hH3K : harmonic (3 ^ K * N) ≤ harmonic N + harmonic (3 ^ K) := by
    have hsh := hH_shift (3 ^ K) N (Nat.one_le_pow _ _ (by decide))
    linarith only [hsh]
  have hH_N3 : harmonic (3 ^ K) + 1 ≤ harmonic N := hN₃ N hN_ge3
  have hH3K_2 : harmonic (3 ^ K * N) ≤ 2 * harmonic N := by linarith only [hH3K, hH_N3]
  have hbulk_lt : stage1BulkLogWeight K M 1 N Q < (ε / 2) * harmonic N := by
    have hmul : factor * logWeight Q (3 ^ K * N) < factor * ((ε / (4 * factor)) * harmonic (3 ^ K * N)) :=
      mul_lt_mul_of_pos_left hQ_lt hfac_pos
    have hsimp : factor * ((ε / (4 * factor)) * harmonic (3 ^ K * N)) = (ε / 4) * harmonic (3 ^ K * N) := by
      field_simp [ne_of_gt hfac_pos]
    rw [hsimp] at hmul
    have hstep : (ε / 4) * harmonic (3 ^ K * N) ≤ (ε / 2) * harmonic N := by
      have hsc := mul_le_mul_of_nonneg_left hH3K_2 (by positivity : (0 : ℝ) ≤ ε / 4)
      linarith only [hsc]
    exact lt_of_le_of_lt hbulk (lt_of_lt_of_le hmul hstep)
  have hhead_lt : harmonic B0 < (ε / 2) * harmonic N := by
    have h1 := hN₂ N hN_ge2
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp h1
    linarith only [h2]
  exact lt_of_le_of_lt hsplit (by linarith only [hhead_lt, hbulk_lt])

/-- **Pillar 2.2 Flagship — Exact Two-Stage `3`-Adic Pooling & Logarithmic-Density Transfer Theorem
on Frozen `Collatz.iter`:**
Connects `syr_log_weight_pushforward_identity`, Wave 20D's `syrPushforwardDensity`, Pillar 1.3's
Fourier discrepancy, and Wave 19E's `logWeight` / `HasLogDensityZero` directly on `syrIter K`:
1. **Exact `syrPushforwardDensity` Pooling Bound** (`2^S` cancels completely into `syrPushforwardDensity K M r`!):
   For EVERY `1 ≤ K ≤ M`, `1 ≤ C`, `1 ≤ N`, and ANY `Q : ℕ → Prop` `[DecidablePred Q]`:
   `stage1BulkLogWeight K M C N Q ≤ (1 + 1 / C) * 3^K * ∑ r : Fin (3^K), syrPushforwardDensity K M r * resLogWeight K N Q r`.
2. **Exact `taoMu K` Pooling Bound:**
   `stage1BulkLogWeight K M C N Q ≤ (1 + 1 / C) * 3^K * ∑ r : Fin (3^K), (taoMu K r : ℝ) * resLogWeight K N Q r`.
3. **Three Quantitative Transfer Regimes (`L^∞`, `L^2` Cauchy-Schwarz & Exact `L^1` Fourier Cancellation):**
   - `L^∞`: `3^K * ∑ r, taoMu K r * resLogWeight K N Q r ≤ 2^K * logWeight Q (3^K * N)`,
   - `L^2`: `3^K * ∑ r, taoMu K r * resLogWeight K N Q r ≤ (Real.sqrt 5)^K * Real.sqrt (∑ r, (resLogWeight K N Q r)^2)`,
   - `L^1` Fourier (leading constant **`1`**!):
     `3^K * ∑ r, taoMu K r * resLogWeight K N Q r ≤ logWeight Q (3^K * N) + ∑ ξ ∈ Icc 1 (3^K - 1), ‖fourierMu K ξ‖ * ‖finFourier K (resLogWeight K N Q) ξ‖`.
4. **Full Stage-2 → Stage-1 `HasLogDensityZero` Transfer (Including Korec Exceptional Sets):**
   For EVERY `1 ≤ K ≤ M` and ANY `Q : ℕ → Prop` `[DecidablePred Q]`:
   `HasLogDensityZero Q → HasLogDensityZero (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n))`,
   and in particular for every `p q` with `0 < q` and `3^q < 2^(2*p)`:
   `HasLogDensityZero (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ ¬ DropsBelowPower p q (syrIter K n))`! -/
theorem tao_pushforward_log_weight_transfer_theorem :
    (∀ {K M C N : ℕ}, 1 ≤ K → K ≤ M → 1 ≤ C → 1 ≤ N →
      ∀ (Q : ℕ → Prop) [DecidablePred Q],
        stage1BulkLogWeight K M C N Q ≤
          (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K *
            ∑ r : Fin (3 ^ K), syrPushforwardDensity K M r * resLogWeight K N Q r) ∧
    (∀ {K M C N : ℕ}, 1 ≤ K → K ≤ M → 1 ≤ C → 1 ≤ N →
      ∀ (Q : ℕ → Prop) [DecidablePred Q],
        stage1BulkLogWeight K M C N Q ≤
          (1 + 1 / (C : ℝ)) * (3 : ℝ) ^ K *
            ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r) ∧
    (∀ {K N : ℕ}, 1 ≤ K → ∀ (Q : ℕ → Prop) [DecidablePred Q],
      (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
        (2 : ℝ) ^ K * logWeight Q (3 ^ K * N) ∧
      (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
        (Real.sqrt 5) ^ K * Real.sqrt (∑ r : Fin (3 ^ K), (resLogWeight K N Q r) ^ 2) ∧
      (3 : ℝ) ^ K * ∑ r : Fin (3 ^ K), (taoMu K r : ℝ) * resLogWeight K N Q r ≤
        logWeight Q (3 ^ K * N) +
          ∑ ξ ∈ Finset.Icc 1 (3 ^ K - 1),
            ‖fourierMu K ξ‖ * ‖finFourier K (resLogWeight K N Q) ξ‖) ∧
    (∀ {K M : ℕ}, 1 ≤ K → K ≤ M → ∀ (Q : ℕ → Prop) [DecidablePred Q],
      HasLogDensityZero Q →
        HasLogDensityZero (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ Q (syrIter K n))) ∧
    (∀ {K M p q : ℕ}, 1 ≤ K → K ≤ M → 0 < q → 3 ^ q < 2 ^ (2 * p) →
      ∀ [DecidablePred (fun n => ¬ DropsBelowPower p q n)],
        HasLogDensityZero (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M ∧ ¬ DropsBelowPower p q (syrIter K n))) := by
  refine ⟨
    fun {_ _ _ _} hK hKM hC hN Q _ => stage1BulkLogWeight_le_pushforward hK hKM hC hN Q,
    fun {K M C N} hK hKM hC hN Q _ => by
      refine (stage1BulkLogWeight_le_pushforward hK hKM hC hN Q).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity))
      have hle : syrPushforwardDensity K M r ≤ (taoMu K r : ℝ) :=
        sub_nonneg.mp (syr_pushforward_exact_multiplicity.2.1 hK hKM r).1
      have hw_nn : 0 ≤ resLogWeight K N Q r := by
        unfold resLogWeight; exact Finset.sum_nonneg fun _ _ => by positivity
      exact mul_le_mul_of_nonneg_right hle hw_nn,
    fun {_ _} hK Q _ => tao_mu_pooling_transfers hK Q,
    fun {_ _} hK hKM Q _ hQ => stage1_hasLogDensityZero_of_stage2 hK hKM Q hQ,
    fun {_ _ p q} hK hKM hq hpq _ => stage1_hasLogDensityZero_of_stage2 hK hKM (fun n => ¬ DropsBelowPower p q n)
      (Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.terras_and_korec_log_density_zero.2 p q hq hpq)⟩

end Pillar2LogWeightPoolingBridge

end Collatz.Wave21.TaoPrimitiveDecayAndRenewal

/-! ### Exhaustive Axiom Audit for Every Public Theorem in Wave 21C -/

#print axioms Collatz.Wave21.TaoPrimitiveDecayAndRenewal.two_pow_ord3_lte_lift
#print axioms Collatz.Wave21.TaoPrimitiveDecayAndRenewal.tao_fourier_triple_fiber_fold
#print axioms Collatz.Wave21.TaoPrimitiveDecayAndRenewal.tao_fourier_strict_level_contraction
#print axioms Collatz.Wave21.TaoPrimitiveDecayAndRenewal.tao_fourier_m4_strict_primitive_drop
#print axioms Collatz.Wave21.TaoPrimitiveDecayAndRenewal.tao_mu_total_variation_and_l1_fourier_bound
#print axioms Collatz.Wave21.TaoPrimitiveDecayAndRenewal.syr_log_weight_pushforward_identity
#print axioms Collatz.Wave21.TaoPrimitiveDecayAndRenewal.tao_pushforward_log_weight_transfer_theorem
