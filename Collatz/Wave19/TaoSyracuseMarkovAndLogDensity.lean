import Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes

/-!
# Wave 19E — Tao (2022)'s Exact `3`-Adic Syracuse Markov Chain (`m`-Step Nilpotent Mixing & Stationary Measure `μ_m` on `ℤ / 3^m ℤ`) + Exact Logarithmic-Density Calculus & Scaling Invariance

This module delivers two completely orthogonal, 100% kernel-verified pillars on top of
Wave 18D (`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`) and Wave 19A
(`Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes`), using zero measure theory,
pure finite sums over exact rationals and reals, strictly targeted imports (no monolithic
`import Mathlib`), and zero external axioms (`sorry` / `admit` / `native_decide` / custom `axiom`):

## Pillar 1 — Tao (2022)'s Exact `3`-Adic Syracuse Markov Chain on `ℤ / 3^m ℤ`
- **`syr_mod_three_pow_forgetful`:** Exact `3`-adic forgetfulness: for every `m ≥ 1`, `K ≥ m`,
  and odd `n`, `2 ^ (syrValSum n K) * syrIter K n ≡ syrCarry n K [MOD 3 ^ m]`, `¬ (3 ∣ syrIter K n)`,
  and any two odd integers sharing `syrValVec n₁ K = syrValVec n₂ K` satisfy
  `syrIter K n₁ ≡ syrIter K n₂ [MOD 3 ^ m]` independently of `n₁, n₂` mod `3 ^ m`.
- **`two_pow_ord3_modEq` & `syr_markov_stochastic`:** Exact period `ord3 m = 2 * 3 ^ (m - 1)`
  with `2 ^ ord3 m ≡ 1 [MOD 3 ^ m]`, exact finite-sum rational Markov transition kernel
  `syrTransProb m x y : ℚ` on `Fin (3 ^ m)`, stochasticity (`≥ 0`, row sums `= 1`), and zero
  transition mass onto multiples of `3`.
- **`tao_syracuse_markov_m_step_mixing`:** Exact `m`-step nilpotent mixing: for EVERY `m ≥ 1`
  and EVERY distribution `ν : Fin (3 ^ m) → ℚ` with `∑ x, ν x = 1`, `syrMarkovIter m m ν = taoMu m`
  (and `syrMarkovIter m K ν = taoMu m` for all `K ≥ m`), establishing `taoMu m` as the UNIQUE
  stationary distribution of the Syracuse Markov operator `P_m`.
- **`tao_stationary_measure_mod_3_and_9_explicit`:** Exact closed-form certification of
  `taoMu 1 = (0, 1/3, 2/3)` (1-step mixing, exact `2 : 1` bias) and
  `taoMu 2 = (0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)` on `ℤ / 9 ℤ`, with an explicit
  proof that `taoMu 2` is strictly non-uniform on `(ℤ / 9 ℤ)^×` (`11 : 1` ratio between `8` and `7`).
- **`syracuse_odd_density_converges_to_tao_mu` & `syracuse_one_step_two_thirds_mod_three`:**
  Finite-`N` convergence of the empirical odd-integer distribution of `syrIter m n % 3 ^ m` to
  `(taoMu m r : ℝ)` for every `m ≥ 1` and `r : Fin (3 ^ m)`, specializing at `m = 1` to exact
  odd natural densities `0, 1/3, 2/3` for `syr n % 3 ∈ {0, 1, 2}`.
- **`five_n_plus_one_stationary_measure_mod_5`:** Exact `5n + 1` comparison mod `5`: 1-step
  forgetfulness to `(0, 1/15, 2/15, 8/15, 4/15)` (exact `8 : 4 : 2 : 1` geometric bias) and
  finite-`N` odd natural density convergence.

## Pillar 2 — Exact Logarithmic-Density Calculus, Tao Scaling Invariance & Lifting Terras–Korec
- **`harmonic_growth_bounds`:** Purely elementary dyadic lower bound `1 + k / 2 ≤ harmonic (2 ^ k)`,
  explicit divergence `harmonic N → ∞`, and multiplicative shift bounds
  `harmonic (2 * N) - harmonic N ≤ 1` and `harmonic (c * N) - harmonic N ≤ harmonic c` (`c ≥ 1`).
- **`abel_partial_summation_logWeight` & `natural_density_zero_implies_log_density_zero`:**
  Exact finite Abel summation identity and proof that `HasNatDensityZero P → HasLogDensityZero P`.
- **`terras_and_korec_log_density_zero`:** Immediate lift of Wave 19A's Terras (`HasFiniteStoppingTime`)
  and full Korec (`DropsBelowPower p q` for `3 ^ q < 2 ^ (2 * p)`) exceptional sets to
  `HasLogDensityZero` directly on frozen `Collatz.iter`.
- **`log_density_multiplicative_scaling_invariance`, `log_density_zero_even_preimage`, &
  `log_density_zero_collatz_step_preimage`:** Exact multiplicative dilation identity
  `logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) = (1 / c) * logWeight P N`, bidirectional
  dilation invariance `HasLogDensityZero P ↔ HasLogDensityZero (fun m => c ∣ m ∧ P (m / c))`,
  and exact `Collatz.step` / `Collatz.iter` backward stability:
  `HasLogDensityZero P → ∀ k, HasLogDensityZero (fun n => P (Collatz.iter k n))`.
-/

set_option maxRecDepth 65536

namespace Collatz.Wave19.TaoSyracuseMarkovAndLogDensity

open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes

/-!
===============================================================================
PILLAR 1: TAO (2022)'s EXACT 3-ADIC SYRACUSE MARKOV CHAIN ON `ℤ / 3^m ℤ`
===============================================================================
-/

section Pillar1SyracuseMarkov

/-! ### 1.1 Exact Syracuse carry & 3-adic forgetfulness -/

private theorem twoVal_spec_19e {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · set m := n / 2
      have hm_pos : 0 < m := by omega
      have hn_eq : n = 2 * m := by omega
      have htv : twoVal n = twoVal m + 1 := by
        obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [hk]
        conv_lhs => unfold twoVal
        have h1 : (k + 1) % 2 = 0 := by omega
        have h2 : (k + 1) / 2 = m := by omega
        simp [h1, h2]
      have ⟨h1, h2⟩ := ih m (by omega) hm_pos
      have hdiv : n / 2 ^ twoVal n = m / 2 ^ twoVal m := by
        rw [htv, pow_succ', hn_eq, Nat.mul_div_mul_left _ _ (by decide)]
      refine ⟨?_, ?_⟩
      · rw [hdiv, htv, pow_succ', mul_assoc, h1, hn_eq]
      · rwa [hdiv]
    · have htv0 : twoVal n = 0 := by
        cases n with
        | zero => omega
        | succ k =>
          unfold twoVal
          have hne : (k + 1) % 2 ≠ 0 := by omega
          simp [hne]
      rw [htv0, pow_zero, one_mul, Nat.div_one]
      exact ⟨rfl, hodd⟩

private theorem syrC_spec_19e (c x : ℕ) :
    2 ^ syrCVal c x * syrC c x = c * x + 1 ∧ syrC c x % 2 = 1 :=
  twoVal_spec_19e (Nat.succ_pos _)

private theorem syrCIter_add_19e (c k₁ k₂ x : ℕ) :
    syrCIter c (k₁ + k₂) x = syrCIter c k₂ (syrCIter c k₁ x) := by
  induction k₁ generalizing x with
  | zero => simp [syrCIter]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (syrC c x)

private theorem syrCValSum_eq_vec_sum_19e (c x K : ℕ) :
    syrCValSum c x K = (syrCValVec c x K).sum := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValSum, syrCValVec, ih]

private theorem syrCValVec_take_19e (c x k K : ℕ) (hk : k ≤ K) :
    (syrCValVec c x K).take k = syrCValVec c x k := by
  induction k generalizing x K with
  | zero => simp [syrCValVec]
  | succ k ih =>
    cases K with
    | zero => omega
    | succ K =>
      simp only [syrCValVec, List.take_succ_cons]
      congr 1
      exact ih (syrC c x) K (by omega)

private theorem syrCarry_eq_of_valVec_eq_19e {n₁ n₂ K : ℕ}
    (hvec : syrValVec n₁ K = syrValVec n₂ K) :
    syrCarry n₁ K = syrCarry n₂ K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    have hprev : syrValVec n₁ k = syrValVec n₂ k := by
      have h1 := syrCValVec_take_19e 3 n₁ k (k + 1) (Nat.le_succ k)
      have h2 := syrCValVec_take_19e 3 n₂ k (k + 1) (Nat.le_succ k)
      change (syrValVec n₁ (k + 1)).take k = syrValVec n₁ k at h1
      change (syrValVec n₂ (k + 1)).take k = syrValVec n₂ k at h2
      rw [← h1, ← h2, hvec]
    have hsum : syrValSum n₁ k = syrValSum n₂ k := by
      simpa [syrValSum, syrValVec] using
        (syrCValSum_eq_vec_sum_19e 3 n₁ k).trans
          ((congrArg List.sum hprev).trans (syrCValSum_eq_vec_sum_19e 3 n₂ k).symm)
    simp only [syrCarry, ih hprev, hsum]

private theorem not_dvd_three_syr_19e (x : ℕ) : ¬ (3 ∣ syr x) := by
  intro hdvd
  have hspec := (syrC_spec_19e 3 x).1
  have h3 : 3 ∣ 2 ^ syrVal x * syr x := dvd_mul_of_dvd_right hdvd _
  rw [show 2 ^ syrVal x * syr x = 3 * x + 1 from hspec] at h3
  omega

/-- **Pillar 1.1 — Exact `3`-Adic Forgetfulness of the Syracuse Map:**
For EVERY `m ≥ 1`, EVERY `K ≥ m`, and EVERY odd `n : ℕ`:
1. `2 ^ (syrValSum n K) * syrIter K n ≡ syrCarry n K [MOD 3 ^ m]`,
2. `¬ (3 ∣ syrIter K n)` (in fact valid for all `K ≥ 1`), and
3. Any two odd integers `n₁, n₂` with identical first `K` Syracuse valuations
   (`syrValVec n₁ K = syrValVec n₂ K`) satisfy `syrIter K n₁ ≡ syrIter K n₂ [MOD 3 ^ m]`,
   100% independent of `n₁, n₂` mod `3 ^ m`. -/
theorem syr_mod_three_pow_forgetful {m K : ℕ} (hm : 1 ≤ m) (hKm : m ≤ K) :
    (∀ n : ℕ, n % 2 = 1 →
      2 ^ syrValSum n K * syrIter K n ≡ syrCarry n K [MOD 3 ^ m]) ∧
    (∀ n : ℕ, ¬ (3 ∣ syrIter K n)) ∧
    (∀ n₁ n₂ : ℕ, n₁ % 2 = 1 → n₂ % 2 = 1 →
      syrValVec n₁ K = syrValVec n₂ K →
      syrIter K n₁ ≡ syrIter K n₂ [MOD 3 ^ m]) := by
  have h1 : ∀ n : ℕ, n % 2 = 1 →
      2 ^ syrValSum n K * syrIter K n ≡ syrCarry n K [MOD 3 ^ m] := by
    intro n hn
    have haff := (syracuse_affine_identity hn K).1
    rw [haff]
    have hdvd : 3 ^ m ∣ 3 ^ K * n :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hKm) n
    have h0 : 3 ^ K * n ≡ 0 [MOD 3 ^ m] := Nat.modEq_zero_iff_dvd.mpr hdvd
    simpa [Nat.zero_add] using h0.add_right (syrCarry n K)
  have h2 : ∀ n : ℕ, ¬ (3 ∣ syrIter K n) := by
    intro n
    have hKpos : 1 ≤ K := le_trans hm hKm
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have hstep : syrIter (k + 1) n = syr (syrIter k n) := by
      simpa [syrIter, syr, syrCIter] using syrCIter_add_19e 3 k 1 n
    rw [hstep]
    exact not_dvd_three_syr_19e (syrIter k n)
  have h3 : ∀ n₁ n₂ : ℕ, n₁ % 2 = 1 → n₂ % 2 = 1 →
      syrValVec n₁ K = syrValVec n₂ K →
      syrIter K n₁ ≡ syrIter K n₂ [MOD 3 ^ m] := by
    intro n₁ n₂ hn₁ hn₂ hvec
    have hsum : syrValSum n₁ K = syrValSum n₂ K := by
      simpa [syrValSum, syrValVec] using
        (syrCValSum_eq_vec_sum_19e 3 n₁ K).trans
          ((congrArg List.sum hvec).trans (syrCValSum_eq_vec_sum_19e 3 n₂ K).symm)
    have hcarry : syrCarry n₁ K = syrCarry n₂ K := syrCarry_eq_of_valVec_eq_19e hvec
    have hm₁ := h1 n₁ hn₁
    have hm₂ := h1 n₂ hn₂
    rw [hsum, hcarry] at hm₁
    have hmul : 2 ^ syrValSum n₂ K * syrIter K n₁ ≡
        2 ^ syrValSum n₂ K * syrIter K n₂ [MOD 3 ^ m] := hm₁.trans hm₂.symm
    have hcop : Nat.Coprime (2 ^ syrValSum n₂ K) (3 ^ m) :=
      (by decide : Nat.Coprime 2 3).pow _ _
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
  exact ⟨h1, h2, h3⟩

/-! ### 1.2 Multiplicative period `ord3 m` and exact finite-sum Syracuse Markov operator `P_m` -/

/-- Exact multiplicative order of `2` modulo `3 ^ m`: `ord3 m = 2 * 3 ^ (m - 1)` (`m ≥ 1`). -/
def ord3 (m : ℕ) : ℕ := 2 * 3 ^ (m - 1)

private theorem ord3_pos (m : ℕ) : 0 < ord3 m := by
  unfold ord3; positivity

private theorem ord3_ge_two (m : ℕ) : 2 ≤ ord3 m := by
  unfold ord3
  have h1 : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- **Pillar 1.2a — Exact Periodicity of `2 ^ a` Modulo `3 ^ m`:**
For EVERY `m ≥ 1`, `2 ^ (2 * 3 ^ (m - 1)) ≡ 1 [MOD 3 ^ m]` and
`2 ^ (ord3 m) % 3 ^ m = 1`. -/
theorem two_pow_ord3_modEq {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ord3 m ≡ 1 [MOD 3 ^ m] ∧ 2 ^ ord3 m % 3 ^ m = 1 := by
  have hmod : ∀ k : ℕ, 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hge1 : 1 ≤ 2 ^ (2 * 3 ^ k) := Nat.one_le_pow _ _ (by decide)
      have hdvd : 3 ^ (k + 1) ∣ 2 ^ (2 * 3 ^ k) - 1 :=
        (Nat.modEq_iff_dvd' hge1).mp ih.symm
      obtain ⟨q, hq⟩ := hdvd
      have heq : 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * q := by omega
      have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul, show 2 * 3 ^ k * 3 = 2 * 3 ^ (k + 1) by ring]
      have hexp :
          (1 + 3 ^ (k + 1) * q) ^ 3 =
            1 + 3 ^ (k + 2) * (q + 3 ^ (k + 1) * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) := by
        have h3a : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
        have h3b : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by
          rw [h3a]; ring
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
  have h1 : 2 ^ ord3 (k + 1) ≡ 1 [MOD 3 ^ (k + 1)] := by
    simpa [ord3] using hmod k
  have hgt : 1 < 3 ^ (k + 1) := by
    have : 3 ≤ 3 ^ (k + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨h1, ?_⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt hgt] at h1
  exact h1

/-- Exact finite-sum Syracuse Markov transition probability `P_m(x, y)` on `Fin (3 ^ m)`,
collapsing the geometric series `∑_{a ≥ 1 : 2^a y ≡ 3x + 1 (mod 3^m)} 2^{-a}` over
one multiplicative period `L = ord3 m = 2 * 3 ^ (m - 1)`. -/
def syrTransProb (m : ℕ) (x y : Fin (3 ^ m)) : ℚ :=
  (∑ a ∈ Finset.Icc 1 (ord3 m),
    if (2 ^ a * y.val) % 3 ^ m = (3 * x.val + 1) % 3 ^ m then
      (2 : ℚ) ^ (ord3 m - a)
    else 0) / ((2 : ℚ) ^ ord3 m - 1)

/-- One step of the Syracuse Markov operator `P_m` acting on a measure `ν : Fin (3 ^ m) → ℚ`. -/
def syrMarkovStep (m : ℕ) (ν : Fin (3 ^ m) → ℚ) (y : Fin (3 ^ m)) : ℚ :=
  ∑ x : Fin (3 ^ m), ν x * syrTransProb m x y

/-- `k`-fold iteration of `syrMarkovStep m`. -/
def syrMarkovIter (m : ℕ) : ℕ → (Fin (3 ^ m) → ℚ) → (Fin (3 ^ m) → ℚ)
  | 0, ν => ν
  | k + 1, ν => syrMarkovIter m k (syrMarkovStep m ν)

/-- Tao's stationary measure `μ_m` on `ℤ / 3 ^ m ℤ`, obtained by `m` steps of the
Syracuse Markov operator from the point mass at `1 mod 3 ^ m`. -/
def taoMu (m : ℕ) : Fin (3 ^ m) → ℚ :=
  syrMarkovIter m m (fun x => if x.val = 1 % 3 ^ m then 1 else 0)

/-! ### Helper mechanics: exact step map `stepMap`, weights `stepW`, and linearity -/

private def stepMap (m a : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ m) :=
  ⟨(2 ^ (ord3 m - a) * (3 * x.val + 1)) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩

private def stepW (m a : ℕ) : ℚ :=
  (2 : ℚ) ^ (ord3 m - a) / ((2 : ℚ) ^ ord3 m - 1)

private def delta (m : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ m) → ℚ :=
  fun y => if x = y then 1 else 0

private theorem denom_ord3_pos (m : ℕ) : (0 : ℚ) < (2 : ℚ) ^ ord3 m - 1 := by
  have hge : 2 ≤ ord3 m := ord3_ge_two m
  have h2 : (4 : ℚ) ≤ (2 : ℚ) ^ ord3 m := by
    calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      _ ≤ (2 : ℚ) ^ ord3 m := by exact_mod_cast Nat.pow_le_pow_right (by decide) hge
  linarith

private theorem sum_pow_two_Icc_19e (L : ℕ) :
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

private theorem sum_stepW_eq_one_19e (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 (ord3 m), stepW m a = 1 := by
  unfold stepW
  rw [← Finset.sum_div, sum_pow_two_Icc_19e]
  have hpos := denom_ord3_pos m
  exact div_self (ne_of_gt hpos)

private theorem syr_cond_iff_stepMap_19e {m a : ℕ} (hm : 1 ≤ m)
    (ha : a ∈ Finset.Icc 1 (ord3 m)) (x y : Fin (3 ^ m)) :
    (2 ^ a * y.val) % 3 ^ m = (3 * x.val + 1) % 3 ^ m ↔ y = stepMap m a x := by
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

private theorem syrTransProb_eq_sum_stepW_19e {m : ℕ} (hm : 1 ≤ m) (x y : Fin (3 ^ m)) :
    syrTransProb m x y =
      ∑ a ∈ Finset.Icc 1 (ord3 m), if y = stepMap m a x then stepW m a else 0 := by
  unfold syrTransProb stepW
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hy : y = stepMap m a x
  · have hcond : (2 ^ a * y.val) % 3 ^ m = (3 * x.val + 1) % 3 ^ m :=
      (syr_cond_iff_stepMap_19e hm ha x y).mpr hy
    simp only [hcond, ↓reduceIte]
    simp only [hy, ↓reduceIte]
  · have hcond : (2 ^ a * y.val) % 3 ^ m ≠ (3 * x.val + 1) % 3 ^ m :=
      fun h => hy ((syr_cond_iff_stepMap_19e hm ha x y).mp h)
    simp only [hcond, ↓reduceIte, zero_div]
    simp only [hy, ↓reduceIte]

/-- **Pillar 1.2b — Stochasticity & `3`-Divisibility Support of `P_m`:**
For EVERY `m ≥ 1` and EVERY `x : Fin (3 ^ m)`:
1. `0 ≤ syrTransProb m x y` for all `y`,
2. `∑ y : Fin (3 ^ m), syrTransProb m x y = 1`, and
3. `syrTransProb m x y = 0` whenever `3 ∣ y.val`. -/
theorem syr_markov_stochastic {m : ℕ} (hm : 1 ≤ m) (x : Fin (3 ^ m)) :
    (∀ y : Fin (3 ^ m), 0 ≤ syrTransProb m x y) ∧
    (∑ y : Fin (3 ^ m), syrTransProb m x y = 1) ∧
    (∀ y : Fin (3 ^ m), 3 ∣ y.val → syrTransProb m x y = 0) := by
  have hden := denom_ord3_pos m
  have hnonneg : ∀ y : Fin (3 ^ m), 0 ≤ syrTransProb m x y := by
    intro y
    unfold syrTransProb
    apply div_nonneg _ hden.le
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs <;> positivity
  have hsum : ∑ y : Fin (3 ^ m), syrTransProb m x y = 1 := by
    calc ∑ y : Fin (3 ^ m), syrTransProb m x y
        = ∑ y : Fin (3 ^ m), ∑ a ∈ Finset.Icc 1 (ord3 m),
            if y = stepMap m a x then stepW m a else 0 := by
              refine Finset.sum_congr rfl fun y _ => syrTransProb_eq_sum_stepW_19e hm x y
      _ = ∑ a ∈ Finset.Icc 1 (ord3 m), ∑ y : Fin (3 ^ m),
            if y = stepMap m a x then stepW m a else 0 := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 (ord3 m), stepW m a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp
      _ = 1 := sum_stepW_eq_one_19e m
  have hzero : ∀ y : Fin (3 ^ m), 3 ∣ y.val → syrTransProb m x y = 0 := by
    intro y hy
    unfold syrTransProb
    have hnum : (∑ a ∈ Finset.Icc 1 (ord3 m),
        if (2 ^ a * y.val) % 3 ^ m = (3 * x.val + 1) % 3 ^ m then
          (2 : ℚ) ^ (ord3 m - a)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : (2 ^ a * y.val) % 3 ^ m ≠ (3 * x.val + 1) % 3 ^ m := by
        intro heq
        have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
        have hmod3 : (2 ^ a * y.val) % 3 = (3 * x.val + 1) % 3 := by
          have := congrArg (· % 3) heq
          simpa [Nat.mod_mod_of_dvd _ h3m] using this
        have h3l : (2 ^ a * y.val) % 3 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hy _)
        omega
      simp [hne]
    rw [hnum, zero_div]
  exact ⟨hnonneg, hsum, hzero⟩

/-! ### 1.3 Linearity of `syrMarkovStep` / `syrMarkovIter` & Exact `m`-Step Nilpotent Mixing -/

private theorem syrMarkovStep_sum_eq_19e {m : ℕ} (hm : 1 ≤ m) (ν : Fin (3 ^ m) → ℚ) :
    ∑ y : Fin (3 ^ m), syrMarkovStep m ν y = ∑ x : Fin (3 ^ m), ν x := by
  unfold syrMarkovStep
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, (syr_markov_stochastic hm x).2.1, mul_one]

private theorem syrMarkovIter_sum_eq_19e {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ν : Fin (3 ^ m) → ℚ) :
    ∑ y : Fin (3 ^ m), syrMarkovIter m k ν y = ∑ x : Fin (3 ^ m), ν x := by
  induction k generalizing ν with
  | zero => rfl
  | succ k ih =>
    simp only [syrMarkovIter]
    rw [ih, syrMarkovStep_sum_eq_19e hm]

private theorem syrMarkovStep_linear_19e {m : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℚ) (f : ι → Fin (3 ^ m) → ℚ) (y : Fin (3 ^ m)) :
    syrMarkovStep m (fun x => ∑ i ∈ s, c i * f i x) y =
      ∑ i ∈ s, c i * syrMarkovStep m (f i) y := by
  unfold syrMarkovStep
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]

private theorem syrMarkovIter_linear_19e {m : ℕ} {ι : Type*} (s : Finset ι)
    (k : ℕ) (c : ι → ℚ) (f : ι → Fin (3 ^ m) → ℚ) (y : Fin (3 ^ m)) :
    syrMarkovIter m k (fun x => ∑ i ∈ s, c i * f i x) y =
      ∑ i ∈ s, c i * syrMarkovIter m k (f i) y := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [syrMarkovIter]
    have hstep : syrMarkovStep m (fun x => ∑ i ∈ s, c i * f i x) =
        fun z => ∑ i ∈ s, c i * syrMarkovStep m (f i) z := by
      funext z; exact syrMarkovStep_linear_19e s c f z
    rw [hstep]
    exact ih (fun i => syrMarkovStep m (f i))

private theorem syrMarkovStep_delta_19e {m : ℕ} (hm : 1 ≤ m) (x y : Fin (3 ^ m)) :
    syrMarkovStep m (delta m x) y =
      ∑ a ∈ Finset.Icc 1 (ord3 m), stepW m a * delta m (stepMap m a x) y := by
  unfold syrMarkovStep delta
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [syrTransProb_eq_sum_stepW_19e hm x y]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : y = stepMap m a x
  · subst h; simp
  · have h' : stepMap m a x ≠ y := Ne.symm h
    simp [h, h']

private theorem syrMarkovIter_nonneg_19e {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (ν : Fin (3 ^ m) → ℚ) (hν : ∀ x, 0 ≤ ν x) :
    ∀ y, 0 ≤ syrMarkovIter m k ν y := by
  induction k generalizing ν with
  | zero => exact hν
  | succ k ih =>
    refine ih (syrMarkovStep m ν) fun y => ?_
    unfold syrMarkovStep
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hν x) ((syr_markov_stochastic hm x).1 y)

private theorem syrMarkovStep_zero_of_dvd_three_19e {m : ℕ} (hm : 1 ≤ m)
    (ν : Fin (3 ^ m) → ℚ) (y : Fin (3 ^ m)) (hy : 3 ∣ y.val) :
    syrMarkovStep m ν y = 0 := by
  unfold syrMarkovStep
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [(syr_markov_stochastic hm x).2.2 y hy, mul_zero]

private theorem syrMarkovIter_add_19e (m k₁ k₂ : ℕ) (ν : Fin (3 ^ m) → ℚ) :
    syrMarkovIter m (k₁ + k₂) ν = syrMarkovIter m k₂ (syrMarkovIter m k₁ ν) := by
  induction k₁ generalizing ν with
  | zero => simp [syrMarkovIter]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (syrMarkovStep m ν)

private theorem stepMap_modEq_lift_19e {m a j : ℕ} {x₁ x₂ : Fin (3 ^ m)}
    (hmod : x₁.val ≡ x₂.val [MOD 3 ^ j]) :
    (stepMap m a x₁).val ≡ (stepMap m a x₂).val [MOD 3 ^ (min m (j + 1))] := by
  have h3 : 3 * x₁.val + 1 ≡ 3 * x₂.val + 1 [MOD 3 ^ (j + 1)] := by
    have hmul : 3 * x₁.val ≡ 3 * x₂.val [MOD 3 * 3 ^ j] := hmod.mul_left' 3
    rw [← pow_succ'] at hmul
    exact hmul.add_right 1
  have h2 : 2 ^ (ord3 m - a) * (3 * x₁.val + 1) ≡
      2 ^ (ord3 m - a) * (3 * x₂.val + 1) [MOD 3 ^ (j + 1)] := h3.mul_left _
  have hdvd_j : 3 ^ min m (j + 1) ∣ 3 ^ (j + 1) := Nat.pow_dvd_pow 3 (min_le_right _ _)
  have hdvd_m : 3 ^ min m (j + 1) ∣ 3 ^ m := Nat.pow_dvd_pow 3 (min_le_left _ _)
  have h2' := h2.of_dvd hdvd_j
  have hl : (stepMap m a x₁).val ≡ 2 ^ (ord3 m - a) * (3 * x₁.val + 1) [MOD 3 ^ min m (j + 1)] :=
    (Nat.mod_modEq _ _).of_dvd hdvd_m
  have hr : (stepMap m a x₂).val ≡ 2 ^ (ord3 m - a) * (3 * x₂.val + 1) [MOD 3 ^ min m (j + 1)] :=
    (Nat.mod_modEq _ _).of_dvd hdvd_m
  exact hl.trans (h2'.trans hr.symm)

private theorem syrMarkovIter_delta_eq_of_modEq_19e {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∀ {x₁ x₂ : Fin (3 ^ m)}, x₁.val ≡ x₂.val [MOD 3 ^ (m - k)] →
      syrMarkovIter m k (delta m x₁) = syrMarkovIter m k (delta m x₂) := by
  induction k with
  | zero =>
    intro x₁ x₂ hmod
    have heq : x₁ = x₂ := by
      apply Fin.ext
      rw [Nat.sub_zero, Nat.ModEq, Nat.mod_eq_of_lt x₁.isLt, Nat.mod_eq_of_lt x₂.isLt] at hmod
      exact hmod
    rw [heq]
  | succ k ih =>
    intro x₁ x₂ hmod
    funext y
    have hstep₁ : syrMarkovStep m (delta m x₁) =
        fun z => ∑ a ∈ Finset.Icc 1 (ord3 m), stepW m a * delta m (stepMap m a x₁) z := by
      funext z; exact syrMarkovStep_delta_19e hm x₁ z
    have hstep₂ : syrMarkovStep m (delta m x₂) =
        fun z => ∑ a ∈ Finset.Icc 1 (ord3 m), stepW m a * delta m (stepMap m a x₂) z := by
      funext z; exact syrMarkovStep_delta_19e hm x₂ z
    simp only [syrMarkovIter, hstep₁, hstep₂]
    rw [syrMarkovIter_linear_19e, syrMarkovIter_linear_19e]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hlift : (stepMap m a x₁).val ≡ (stepMap m a x₂).val [MOD 3 ^ (m - k)] := by
      have hle : m - k ≤ min m (m - (k + 1) + 1) := by omega
      exact (stepMap_modEq_lift_19e (a := a) hmod).of_dvd (Nat.pow_dvd_pow 3 hle)
    rw [ih hlift]

private theorem syrMarkovIter_m_delta_indep_19e {m : ℕ} (hm : 1 ≤ m) (x₁ x₂ : Fin (3 ^ m)) :
    syrMarkovIter m m (delta m x₁) = syrMarkovIter m m (delta m x₂) := by
  apply syrMarkovIter_delta_eq_of_modEq_19e hm m
  rw [Nat.sub_self, pow_zero]
  exact Nat.modEq_one

private def oneFin (m : ℕ) : Fin (3 ^ m) :=
  ⟨1 % 3 ^ m, Nat.mod_lt _ (by positivity)⟩

private theorem taoMu_eq_iter_delta_19e (m : ℕ) :
    taoMu m = syrMarkovIter m m (delta m (oneFin m)) := by
  unfold taoMu delta oneFin
  congr 1
  funext x
  by_cases h : x.val = 1 % 3 ^ m
  · have hx : (⟨1 % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ m)) = x := Fin.ext h.symm
    simp [h, hx]
  · have hx : (⟨1 % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ m)) ≠ x := by
      intro heq; exact h (congrArg Fin.val heq).symm
    simp [h, hx]

/-- **Pillar 1.3 Flagship — Tao (2022) Exact `m`-Step Nilpotent Mixing & Unique Stationary
Distribution `μ_m` on `ℤ / 3 ^ m ℤ`:**
For EVERY `m ≥ 1`:
1. `taoMu m` is a probability distribution supported off multiples of `3` (`≥ 0`, sum `= 1`,
   `taoMu m y = 0` whenever `3 ∣ y.val`),
2. **Exact `m`-step collapse:** for EVERY `ν : Fin (3 ^ m) → ℚ` with `∑ x, ν x = 1`,
   `syrMarkovIter m m ν = taoMu m`,
3. **Stationarity:** `syrMarkovStep m (taoMu m) = taoMu m`,
4. **Uniqueness:** any distribution `ν` with `∑ x, ν x = 1` and `syrMarkovStep m ν = ν`
   equals `taoMu m`, and
5. **All-horizon collapse:** for EVERY `ν` with `∑ x, ν x = 1` and EVERY `K ≥ m`,
   `syrMarkovIter m K ν = taoMu m`. -/
theorem tao_syracuse_markov_m_step_mixing {m : ℕ} (hm : 1 ≤ m) :
    ((∀ y : Fin (3 ^ m), 0 ≤ taoMu m y) ∧
     (∑ y : Fin (3 ^ m), taoMu m y = 1) ∧
     (∀ y : Fin (3 ^ m), 3 ∣ y.val → taoMu m y = 0)) ∧
    (∀ ν : Fin (3 ^ m) → ℚ, (∑ x : Fin (3 ^ m), ν x = 1) →
      syrMarkovIter m m ν = taoMu m) ∧
    (syrMarkovStep m (taoMu m) = taoMu m) ∧
    (∀ ν : Fin (3 ^ m) → ℚ, (∑ x : Fin (3 ^ m), ν x = 1) →
      syrMarkovStep m ν = ν → ν = taoMu m) ∧
    (∀ ν : Fin (3 ^ m) → ℚ, (∑ x : Fin (3 ^ m), ν x = 1) →
      ∀ K : ℕ, m ≤ K → syrMarkovIter m K ν = taoMu m) := by
  have hcollapse : ∀ ν : Fin (3 ^ m) → ℚ, (∑ x : Fin (3 ^ m), ν x = 1) →
      syrMarkovIter m m ν = taoMu m := by
    intro ν hν
    funext y
    have hdecomp : ν = fun z => ∑ x : Fin (3 ^ m), ν x * delta m x z := by
      funext z
      unfold delta
      simp
    rw [hdecomp, syrMarkovIter_linear_19e, taoMu_eq_iter_delta_19e]
    calc ∑ x : Fin (3 ^ m), ν x * syrMarkovIter m m (delta m x) y
        = ∑ x : Fin (3 ^ m), ν x * syrMarkovIter m m (delta m (oneFin m)) y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [syrMarkovIter_m_delta_indep_19e hm x (oneFin m)]
      _ = (∑ x : Fin (3 ^ m), ν x) * syrMarkovIter m m (delta m (oneFin m)) y := by
          rw [Finset.sum_mul]
      _ = syrMarkovIter m m (delta m (oneFin m)) y := by rw [hν, one_mul]
  have hdelta_sum : ∑ x : Fin (3 ^ m), delta m (oneFin m) x = 1 := by
    unfold delta; simp
  have hstat : syrMarkovStep m (taoMu m) = taoMu m := by
    have h1 : syrMarkovStep m (taoMu m) = syrMarkovIter m (m + 1) (delta m (oneFin m)) := by
      rw [taoMu_eq_iter_delta_19e, syrMarkovIter_add_19e]
      rfl
    have h2 : syrMarkovIter m (m + 1) (delta m (oneFin m)) =
        syrMarkovIter m m (syrMarkovStep m (delta m (oneFin m))) := rfl
    rw [h1, h2]
    apply hcollapse
    rw [syrMarkovStep_sum_eq_19e hm, hdelta_sum]
  have hnonneg : ∀ y : Fin (3 ^ m), 0 ≤ taoMu m y := by
    rw [taoMu_eq_iter_delta_19e]
    refine syrMarkovIter_nonneg_19e hm m _ fun x => ?_
    unfold delta; split_ifs <;> norm_num
  have hsum : ∑ y : Fin (3 ^ m), taoMu m y = 1 := by
    rw [taoMu_eq_iter_delta_19e, syrMarkovIter_sum_eq_19e hm, hdelta_sum]
  have hzero : ∀ y : Fin (3 ^ m), 3 ∣ y.val → taoMu m y = 0 := by
    intro y hy
    rw [← hstat]
    exact syrMarkovStep_zero_of_dvd_three_19e hm (taoMu m) y hy
  have huniq : ∀ ν : Fin (3 ^ m) → ℚ, (∑ x : Fin (3 ^ m), ν x = 1) →
      syrMarkovStep m ν = ν → ν = taoMu m := by
    intro ν hν hfix
    have hiter_fix : ∀ k : ℕ, syrMarkovIter m k ν = ν := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [syrMarkovIter, hfix, ih]
    rw [← hiter_fix m]
    exact hcollapse ν hν
  have hallK : ∀ ν : Fin (3 ^ m) → ℚ, (∑ x : Fin (3 ^ m), ν x = 1) →
      ∀ K : ℕ, m ≤ K → syrMarkovIter m K ν = taoMu m := by
    intro ν hν K hKm
    rw [show K = (K - m) + m by omega, syrMarkovIter_add_19e]
    apply hcollapse
    rw [syrMarkovIter_sum_eq_19e hm, hν]
  exact ⟨⟨hnonneg, hsum, hzero⟩, hcollapse, hstat, huniq, hallK⟩

/-! ### 1.4 Explicit closed-form `taoMu 1` (mod 3) and `taoMu 2` (mod 9) & non-uniformity -/

private theorem taoMu_one_eval_19e (r : Fin (3 ^ 1)) :
    taoMu 1 r = if r.val = 0 then 0 else if r.val = 1 then 1 / 3 else 2 / 3 := by
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h1 : ∀ z : Fin (3 ^ 1), taoMu 1 z = syrTransProb 1 (oneFin 1) z := by
    intro z
    rw [taoMu_eq_iter_delta_19e]
    simp only [syrMarkovIter, syrMarkovStep, delta, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h1 r]
  fin_cases r <;>
    (simp only [syrTransProb, ord3, oneFin, Nat.pow_one, Nat.sub_self, pow_zero, mul_one, hIcc2,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)];
     norm_num)

private def expectedMu2 (r : Fin (3 ^ 2)) : ℚ :=
  match r.val with
  | 0 => 0
  | 1 => 8 / 63
  | 2 => 16 / 63
  | 3 => 0
  | 4 => 11 / 63
  | 5 => 4 / 63
  | 6 => 0
  | 7 => 2 / 63
  | _ => 22 / 63

private theorem syrTransProb_two_explicit_19e (x y : Fin (3 ^ 2)) :
    syrTransProb 2 x y =
      ∑ a ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
        if (2 ^ a * y.val) % 9 = (3 * x.val + 1) % 9 then
          (2 : ℚ) ^ (6 - a) / 63
        else 0 := by
  have hIcc6 : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  have hord2 : ord3 2 = 6 := by decide
  unfold syrTransProb
  rw [hord2, hIcc6, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if (2 ^ a * y.val) % 9 = (3 * x.val + 1) % 9 then (2 : ℚ) ^ (6 - a) else 0) /
      ((2 : ℚ) ^ 6 - 1) =
    if (2 ^ a * y.val) % 9 = (3 * x.val + 1) % 9 then (2 : ℚ) ^ (6 - a) / 63 else 0
  split_ifs <;> norm_num

private theorem syrMarkovStep_two_expected_19e :
    syrMarkovStep 2 expectedMu2 = expectedMu2 := by
  funext y
  have hstep : ∀ z : Fin (3 ^ 2), syrMarkovStep 2 expectedMu2 z =
      ∑ x : Fin 9, expectedMu2 x *
        (∑ a ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
          if (2 ^ a * z.val) % 9 = (3 * x.val + 1) % 9 then
            (2 : ℚ) ^ (6 - a) / 63
          else 0) := fun z => by
    unfold syrMarkovStep
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [syrTransProb_two_explicit_19e]
  rw [hstep y]
  fin_cases y <;>
    (simp only [expectedMu2, Fin.sum_univ_succ, Fin.sum_univ_zero];
     norm_num)

private theorem taoMu_two_eq_expected_19e : taoMu 2 = expectedMu2 := by
  have hsum : ∑ x : Fin (3 ^ 2), expectedMu2 x = 1 := by
    change ∑ x : Fin 9, expectedMu2 x = 1
    simp only [expectedMu2, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  exact ((tao_syracuse_markov_m_step_mixing (m := 2) (by decide)).2.2.2.1
    expectedMu2 hsum syrMarkovStep_two_expected_19e).symm

/-- **Pillar 1.4 — Exact Closed-Form `μ_1` (mod `3`), `μ_2` (mod `9`), and Strict Non-Uniformity:**
1. **`m = 1` (`mod 3`):** `taoMu 1 0 = 0`, `taoMu 1 1 = 1 / 3`, `taoMu 1 2 = 2 / 3` (`2 : 1` bias).
2. **`m = 2` (`mod 9`):** exact closed-form values on all 9 classes:
   `(0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)`.
3. **Strict non-uniformity on `(ℤ / 9 ℤ)^×`:** explicit units `7, 8 ∈ (ℤ / 9 ℤ)^×` with
   `taoMu 2 7 = 2 / 63 ≠ 22 / 63 = taoMu 2 8` (`11 : 1` ratio!). -/
theorem tao_stationary_measure_mod_3_and_9_explicit :
    (taoMu 1 ⟨0, by decide⟩ = 0 ∧
     taoMu 1 ⟨1, by decide⟩ = 1 / 3 ∧
     taoMu 1 ⟨2, by decide⟩ = 2 / 3) ∧
    (taoMu 2 ⟨0, by decide⟩ = 0 ∧
     taoMu 2 ⟨1, by decide⟩ = 8 / 63 ∧
     taoMu 2 ⟨2, by decide⟩ = 16 / 63 ∧
     taoMu 2 ⟨3, by decide⟩ = 0 ∧
     taoMu 2 ⟨4, by decide⟩ = 11 / 63 ∧
     taoMu 2 ⟨5, by decide⟩ = 4 / 63 ∧
     taoMu 2 ⟨6, by decide⟩ = 0 ∧
     taoMu 2 ⟨7, by decide⟩ = 2 / 63 ∧
     taoMu 2 ⟨8, by decide⟩ = 22 / 63) ∧
    (∃ r₁ r₂ : Fin (3 ^ 2), ¬ (3 ∣ r₁.val) ∧ ¬ (3 ∣ r₂.val) ∧ taoMu 2 r₁ ≠ taoMu 2 r₂) := by
  have h10 : taoMu 1 ⟨0, by decide⟩ = 0 := by rw [taoMu_one_eval_19e]; norm_num
  have h11 : taoMu 1 ⟨1, by decide⟩ = 1 / 3 := by rw [taoMu_one_eval_19e]; norm_num
  have h12 : taoMu 1 ⟨2, by decide⟩ = 2 / 3 := by rw [taoMu_one_eval_19e]; norm_num
  have h2 : taoMu 2 = expectedMu2 := taoMu_two_eq_expected_19e
  refine ⟨⟨h10, h11, h12⟩, ?_, ?_⟩
  · simp [h2, expectedMu2]
  · refine ⟨⟨7, by decide⟩, ⟨8, by decide⟩, by decide, by decide, ?_⟩
    rw [h2]; simp only [expectedMu2]; norm_num

/-! ### 1.5 Finite-`N` Convergence of Actual Odd Integers to `taoMu m` -/

/-- Count of odd integers `n ∈ Finset.Icc 1 N` satisfying `syrIter m n % 3 ^ m = r.val`. -/
def syrOddResidueCount (m : ℕ) (r : Fin (3 ^ m)) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrIter m n % 3 ^ m = r.val)).card

/-- Evaluate `k` modular Syracuse steps from `x` along residue-valuation vector `b : Fin k → Fin (ord3 m)`
(where `b i` represents valuation `a_i = (b i).val + 1 ∈ Icc 1 (ord3 m)`). -/
private def evalVec (m : ℕ) : ∀ {k : ℕ}, (Fin k → Fin (ord3 m)) → Fin (3 ^ m) → Fin (3 ^ m)
  | 0, _, x => x
  | _ + 1, b, x => evalVec m (fun i => b i.succ) (stepMap m ((b 0).val + 1) x)

/-- Product Markov weight of a residue-valuation vector `b : Fin k → Fin (ord3 m)`. -/
private def vecWeight (m : ℕ) {k : ℕ} (b : Fin k → Fin (ord3 m)) : ℚ :=
  ∏ i : Fin k, stepW m ((b i).val + 1)

private theorem syrMarkovIter_delta_eq_sum_vec_19e {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∀ x r : Fin (3 ^ m),
      syrMarkovIter m k (delta m x) r =
        ∑ b : Fin k → Fin (ord3 m), if evalVec m b x = r then vecWeight m b else 0 := by
  induction k with
  | zero =>
    intro x r
    simp only [syrMarkovIter, delta, evalVec, vecWeight, Finset.univ_unique, Finset.sum_singleton,
      Fin.prod_univ_zero]
    rfl
  | succ k ih =>
    intro x r
    have hstep : syrMarkovStep m (delta m x) =
        fun z => ∑ a ∈ Finset.Icc 1 (ord3 m), stepW m a * delta m (stepMap m a x) z := by
      funext z; exact syrMarkovStep_delta_19e hm x z
    simp only [syrMarkovIter, hstep]
    rw [syrMarkovIter_linear_19e]
    have hIcc_fin :
        (∑ a ∈ Finset.Icc 1 (ord3 m),
          stepW m a * syrMarkovIter m k (delta m (stepMap m a x)) r) =
        ∑ a : Fin (ord3 m),
          stepW m (a.val + 1) * syrMarkovIter m k (delta m (stepMap m (a.val + 1) x)) r := by
      refine (Finset.sum_bij (fun (a : Fin (ord3 m)) _ => a.val + 1) ?_ ?_ ?_ ?_).symm
      · intro a _; simp only [Finset.mem_Icc]; omega
      · intro a₁ _ a₂ _ h; apply Fin.ext; omega
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hIcc_fin]
    simp_rw [ih, Finset.mul_sum]
    -- Re-index `(a, b') : Fin (ord3 m) × (Fin k → Fin (ord3 m))` to `b : Fin (k + 1) → Fin (ord3 m)`
    let e : (Fin (ord3 m) × (Fin k → Fin (ord3 m))) ≃ (Fin (k + 1) → Fin (ord3 m)) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) => Fin (ord3 m)))
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e]
    intro ⟨a, b'⟩
    have h0 : e (a, b') 0 = a := by simp [e]
    have hsucc : (fun i : Fin k => e (a, b') i.succ) = b' := by
      funext i; simp [e]
    have hprod : vecWeight m (e (a, b')) = stepW m (a.val + 1) * vecWeight m b' := by
      unfold vecWeight
      rw [Fin.prod_univ_succ, h0]
      rfl
    have heval : evalVec m (e (a, b')) x = evalVec m b' (stepMap m (a.val + 1) x) := by
      simp only [evalVec, h0, hsucc]
    rw [heval, hprod]
    split_ifs
    · rfl
    · exact mul_zero _

private theorem evalVec_m_indep_19e {m : ℕ} (k : ℕ) :
    ∀ (b : Fin k → Fin (ord3 m)) {x₁ x₂ : Fin (3 ^ m)},
      x₁.val ≡ x₂.val [MOD 3 ^ (m - k)] →
      evalVec m b x₁ = evalVec m b x₂ := by
  induction k with
  | zero =>
    intro b x₁ x₂ hmod
    apply Fin.ext
    rw [Nat.sub_zero, Nat.ModEq, Nat.mod_eq_of_lt x₁.isLt, Nat.mod_eq_of_lt x₂.isLt] at hmod
    exact hmod
  | succ k ih =>
    intro b x₁ x₂ hmod
    simp only [evalVec]
    apply ih
    have hle : m - k ≤ min m (m - (k + 1) + 1) := by omega
    exact (stepMap_modEq_lift_19e (a := (b 0).val + 1) hmod).of_dvd (Nat.pow_dvd_pow 3 hle)

private theorem syr_mod_eq_stepMap_19e {m : ℕ} (hm : 1 ≤ m) (x q : ℕ) (b : Fin (ord3 m))
    (hval : syrVal x = q * ord3 m + b.val + 1) :
    (⟨syr x % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ m)) =
      stepMap m (b.val + 1) ⟨x % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
  have hord := (two_pow_ord3_modEq hm).1
  have hba : b.val + 1 ∈ Finset.Icc 1 (ord3 m) := by
    simp only [Finset.mem_Icc]; omega
  rw [← syr_cond_iff_stepMap_19e hm hba]
  have hspec := (syrC_spec_19e 3 x).1
  change 2 ^ syrVal x * syr x = 3 * x + 1 at hspec
  have hpow : 2 ^ syrVal x ≡ 2 ^ (b.val + 1) [MOD 3 ^ m] := by
    rw [hval, add_assoc, pow_add, mul_comm q, pow_mul]
    have hq : (2 ^ ord3 m) ^ q ≡ 1 ^ q [MOD 3 ^ m] := hord.pow q
    rw [one_pow] at hq
    simpa [one_mul] using hq.mul_right (2 ^ (b.val + 1))
  have hm1 : 2 ^ (b.val + 1) * (syr x % 3 ^ m) ≡ 2 ^ syrVal x * syr x [MOD 3 ^ m] :=
    hpow.symm.mul (Nat.mod_modEq (syr x) (3 ^ m))
  rw [hspec] at hm1
  have hm2 : 3 * x + 1 ≡ 3 * (x % 3 ^ m) + 1 [MOD 3 ^ m] :=
    ((Nat.mod_modEq x (3 ^ m)).symm.mul_left 3).add_right 1
  exact hm1.trans hm2

private def boundedPat (m : ℕ) {k T : ℕ}
    (b : Fin k → Fin (ord3 m)) (q : Fin k → Fin T) : List ℕ :=
  List.ofFn (fun i : Fin k => (q i).val * ord3 m + (b i).val + 1)

private theorem syrIter_mod_eq_evalVec_19e {m : ℕ} (hm : 1 ≤ m) {T : ℕ} (k : ℕ) :
    ∀ (b : Fin k → Fin (ord3 m)) (q : Fin k → Fin T) (n : ℕ),
      syrValVec n k = boundedPat m b q →
      (⟨syrIter k n % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ m)) =
        evalVec m b ⟨n % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
  induction k with
  | zero =>
    intro b q n _; rfl
  | succ k ih =>
    intro b q n hvec
    have hpat : boundedPat m b q =
        ((q 0).val * ord3 m + (b 0).val + 1) ::
          boundedPat m (fun i => b i.succ) (fun i => q i.succ) := by
      simp [boundedPat, List.ofFn_succ]
    rw [hpat] at hvec
    change syrVal n :: syrValVec (syr n) k = _ at hvec
    have hhead : syrVal n = (q 0).val * ord3 m + (b 0).val + 1 := (List.cons.inj hvec).1
    have htail : syrValVec (syr n) k = boundedPat m (fun i => b i.succ) (fun i => q i.succ) :=
      (List.cons.inj hvec).2
    change (⟨syrIter k (syr n) % 3 ^ m, _⟩ : Fin (3 ^ m)) =
      evalVec m (fun i => b i.succ) (stepMap m ((b 0).val + 1) ⟨n % 3 ^ m, _⟩)
    rw [ih (fun i => b i.succ) (fun i => q i.succ) (syr n) htail]
    rw [syr_mod_eq_stepMap_19e hm n (q 0).val (b 0) hhead]

private theorem boundedPat_injective_19e {m k T : ℕ}
    {b₁ b₂ : Fin k → Fin (ord3 m)} {q₁ q₂ : Fin k → Fin T}
    (h : boundedPat m b₁ q₁ = boundedPat m b₂ q₂) : b₁ = b₂ ∧ q₁ = q₂ := by
  have hfn := List.ofFn_injective h
  constructor <;> funext i
  · have hi := congrFun hfn i
    apply Fin.ext
    have hb₁ := (b₁ i).isLt
    have hb₂ := (b₂ i).isLt
    have hmod := congrArg (fun t => (t - 1) % ord3 m) hi
    simp only [Nat.add_sub_cancel] at hmod
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
    exact hmod
  · have hi := congrFun hfn i
    apply Fin.ext
    have hb₁ := (b₁ i).isLt
    have hb₂ := (b₂ i).isLt
    have hL : 0 < ord3 m := ord3_pos m
    have hdiv := congrArg (fun t => (t - 1) / ord3 m) hi
    simp only [Nat.add_sub_cancel] at hdiv
    rw [mul_comm (q₁ i).val, mul_comm (q₂ i).val, Nat.mul_add_div hL, Nat.mul_add_div hL,
      Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, add_zero, add_zero] at hdiv
    exact hdiv

private theorem boundedPat_sum_eq_19e {m k T : ℕ}
    (b : Fin k → Fin (ord3 m)) (q : Fin k → Fin T) :
    (boundedPat m b q).sum = ∑ i : Fin k, ((q i).val * ord3 m + (b i).val + 1) := by
  unfold boundedPat
  rw [List.sum_ofFn]

private theorem boundedPat_sum_le_19e {m k T : ℕ}
    (b : Fin k → Fin (ord3 m)) (q : Fin k → Fin T) :
    (boundedPat m b q).sum ≤ k * (T * ord3 m) := by
  rw [boundedPat_sum_eq_19e]
  calc ∑ i : Fin k, ((q i).val * ord3 m + (b i).val + 1)
      ≤ ∑ _i : Fin k, (T * ord3 m) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hq : (q i).val + 1 ≤ T := (q i).isLt
        have hb : (b i).val + 1 ≤ ord3 m := (b i).isLt
        have hmul : ((q i).val + 1) * ord3 m ≤ T * ord3 m := Nat.mul_le_mul_right _ hq
        rw [Nat.add_mul, one_mul] at hmul
        omega
    _ = k * (T * ord3 m) := by simp

private theorem shifted_block_pat_count_19e {c M : ℕ} (hc : c % 2 = 1)
    (pat : List ℕ) (hpos : ∀ a ∈ pat, 1 ≤ a) (hle : pat.sum ≤ M) (q : ℕ) :
    ((Finset.Ico (q * 2 ^ M) ((q + 1) * 2 ^ M)).filter
      (fun j => syrCValVec c (2 * j + 1) pat.length = pat)).card = 2 ^ (M - pat.sum) := by
  have hbase := (syracuse_prefix_residue_count hc pat hpos).2.2 M hle
  obtain ⟨r, ⟨_, _, hr_iff⟩, _⟩ := (syracuse_prefix_residue_count hc pat hpos).1
  have hbij :
      (Finset.Ico (q * 2 ^ M) ((q + 1) * 2 ^ M)).filter
        (fun j => syrCValVec c (2 * j + 1) pat.length = pat) =
      ((Finset.range (2 ^ M)).filter
        (fun j => syrCValVec c (2 * j + 1) pat.length = pat)).image (fun j => q * 2 ^ M + j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpat⟩
      rw [Nat.add_mul, one_mul] at hhi
      refine ⟨j - q * 2 ^ M, ⟨by omega, ?_⟩, by omega⟩
      have hmod : (2 * (j - q * 2 ^ M) + 1) % 2 ^ (pat.sum + 1) = (2 * j + 1) % 2 ^ (pat.sum + 1) := by
        have hdvd : 2 ^ (pat.sum + 1) ∣ 2 * (q * 2 ^ M) := by
          have : 2 * (q * 2 ^ M) = q * 2 ^ (M + 1) := by rw [pow_succ']; ring
          rw [this]
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) q
        have hsum : 2 * j + 1 = (2 * (j - q * 2 ^ M) + 1) + 2 * (q * 2 ^ M) := by omega
        conv_rhs => rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      rw [hr_iff _ (by omega), hmod, ← hr_iff _ (by omega)]
      exact hpat
    · rintro ⟨j', ⟨hj', hpat⟩, rfl⟩
      refine ⟨⟨by omega, by rw [Nat.add_mul, one_mul]; omega⟩, ?_⟩
      have hmod : (2 * (q * 2 ^ M + j') + 1) % 2 ^ (pat.sum + 1) = (2 * j' + 1) % 2 ^ (pat.sum + 1) := by
        have hdvd : 2 ^ (pat.sum + 1) ∣ 2 * (q * 2 ^ M) := by
          have : 2 * (q * 2 ^ M) = q * 2 ^ (M + 1) := by rw [pow_succ']; ring
          rw [this]
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) q
        have hsum : 2 * (q * 2 ^ M + j') + 1 = (2 * j' + 1) + 2 * (q * 2 ^ M) := by ring
        conv_lhs => rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      rw [hr_iff _ (by omega), hmod, ← hr_iff _ (by omega)]
      exact hpat
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by omega), hbase]

private theorem geom_sum_inv_two_pow_19e {L T : ℕ} (hL : 1 ≤ L) (b : Fin L) :
    (∑ qi : Fin T, (1 : ℚ) / (2 : ℚ) ^ (qi.val * L + b.val + 1)) =
      ((2 : ℚ) ^ (L - (b.val + 1)) / ((2 : ℚ) ^ L - 1)) * (1 - 1 / (2 : ℚ) ^ (T * L)) := by
  have h1 :
      (∑ qi : Fin T, (1 : ℚ) / (2 : ℚ) ^ (qi.val * L + b.val + 1)) =
        (1 / (2 : ℚ) ^ (b.val + 1)) * ∑ qi ∈ Finset.range T, ((1 : ℚ) / (2 : ℚ) ^ L) ^ qi := by
    rw [Fin.sum_univ_eq_sum_range (fun q => (1 : ℚ) / (2 : ℚ) ^ (q * L + b.val + 1)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun qi _ => ?_
    rw [one_div_pow, one_div_mul_one_div, ← pow_mul, ← pow_add,
      show b.val + 1 + L * qi = qi * L + b.val + 1 by ring]
  rw [h1]
  have h2L_gt : (1 : ℚ) < (2 : ℚ) ^ L := by
    have : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    exact_mod_cast (by omega : 1 < 2 ^ L)
  have hr_ne : (1 : ℚ) / (2 : ℚ) ^ L ≠ 1 := by
    intro heq
    have : (1 : ℚ) = (2 : ℚ) ^ L := by
      have := (div_eq_one_iff_eq (by positivity)).mp heq
      exact this
    linarith
  rw [geom_sum_eq hr_ne T]
  have hpow_TL : ((1 : ℚ) / (2 : ℚ) ^ L) ^ T = 1 / (2 : ℚ) ^ (T * L) := by
    rw [one_div_pow, ← pow_mul, mul_comm L T]
  rw [hpow_TL]
  have hsplit : (2 : ℚ) ^ L = (2 : ℚ) ^ (b.val + 1) * (2 : ℚ) ^ (L - (b.val + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le b.isLt]
  have hne1 : (2 : ℚ) ^ L ≠ 0 := by positivity
  have hne2 : (2 : ℚ) ^ (b.val + 1) ≠ 0 := by positivity
  have hne3 : (2 : ℚ) ^ L - 1 ≠ 0 := by linarith
  have hden_eq : (1 : ℚ) / (2 : ℚ) ^ L - 1 = -(((2 : ℚ) ^ L - 1) / (2 : ℚ) ^ L) := by
    field_simp [hne1]; ring
  rw [hden_eq]
  field_simp [hne1, hne2, hne3]
  rw [hsplit]
  ring

private theorem sum_bounded_weights_eq_19e {m : ℕ} (hm : 1 ≤ m) (T : ℕ) (r : Fin (3 ^ m)) :
    (∑ b : Fin m → Fin (ord3 m),
      if evalVec m b (oneFin m) = r then
        ∑ q : Fin m → Fin T, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum
      else 0) =
    (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * taoMu m r := by
  have hinner : ∀ b : Fin m → Fin (ord3 m),
      (∑ q : Fin m → Fin T, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum) =
        (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * vecWeight m b := by
    intro b
    have hprod_eq : ∀ q : Fin m → Fin T,
        (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum =
          ∏ i : Fin m, (1 : ℚ) / (2 : ℚ) ^ ((q i).val * ord3 m + (b i).val + 1) := by
      intro q
      rw [boundedPat_sum_eq_19e, Finset.prod_div_distrib, Finset.prod_const_one,
        Finset.prod_pow_eq_pow_sum]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (i : Fin m) (qi : Fin T) =>
      (1 : ℚ) / (2 : ℚ) ^ (qi.val * ord3 m + (b i).val + 1))]
    have hL : 1 ≤ ord3 m := ord3_pos m
    calc ∏ i : Fin m, ∑ qi : Fin T, (1 : ℚ) / (2 : ℚ) ^ (qi.val * ord3 m + (b i).val + 1)
        = ∏ i : Fin m, (stepW m ((b i).val + 1) * (1 - 1 / (2 : ℚ) ^ (T * ord3 m))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simpa [stepW] using geom_sum_inv_two_pow_19e hL (b i)
      _ = (∏ i : Fin m, stepW m ((b i).val + 1)) *
            (∏ _i : Fin m, (1 - 1 / (2 : ℚ) ^ (T * ord3 m))) := Finset.prod_mul_distrib
      _ = (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * vecWeight m b := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, vecWeight]
          ring
  calc ∑ b : Fin m → Fin (ord3 m),
        (if evalVec m b (oneFin m) = r then
          ∑ q : Fin m → Fin T, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum
        else 0)
      = ∑ b : Fin m → Fin (ord3 m),
          (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m *
            (if evalVec m b (oneFin m) = r then vecWeight m b else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [hinner b]
        · ring
    _ = (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m *
          ∑ b : Fin m → Fin (ord3 m),
            (if evalVec m b (oneFin m) = r then vecWeight m b else 0) := by
        rw [← Finset.mul_sum]
    _ = (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * taoMu m r := by
        rw [taoMu_eq_iter_delta_19e, syrMarkovIter_delta_eq_sum_vec_19e hm m (oneFin m) r]

private theorem block_residue_bounds_19e {m : ℕ} (hm : 1 ≤ m) (T : ℕ) (r : Fin (3 ^ m)) (qBlk : ℕ) :
    let M := m * (T * ord3 m)
    let cnt := ((Finset.Ico (qBlk * 2 ^ M) ((qBlk + 1) * 2 ^ M)).filter
      (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card
    let α : ℚ := (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m
    α * taoMu m r * (2 : ℚ) ^ M ≤ (cnt : ℚ) ∧
    (cnt : ℚ) ≤ (α * taoMu m r + (1 - α)) * (2 : ℚ) ^ M := by
  intro M cnt α
  set B := Finset.Ico (qBlk * 2 ^ M) ((qBlk + 1) * 2 ^ M)
  set E := B.filter (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)
  -- Partition bounded patterns by whether `evalVec m b (oneFin m) = r`
  let fiber (p : (Fin m → Fin (ord3 m)) × (Fin m → Fin T)) : Finset ℕ :=
    B.filter (fun j => syrValVec (2 * j + 1) m = boundedPat m p.1 p.2)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ((Fin m → Fin (ord3 m)) × (Fin m → Fin T)))) fiber := by
    intro p₁ _ p₂ _ hne
    change Disjoint (fiber p₁) (fiber p₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [fiber, Finset.mem_filter] at hj₁ hj₂
    have heq := hj₁.2.symm.trans hj₂.2
    obtain ⟨hb, hq⟩ := boundedPat_injective_19e heq
    exact hne (Prod.ext hb hq)
  have hfiber_card : ∀ p : (Fin m → Fin (ord3 m)) × (Fin m → Fin T),
      ((fiber p).card : ℚ) = ((1 : ℚ) / (2 : ℚ) ^ (boundedPat m p.1 p.2).sum) * (2 : ℚ) ^ M := by
    intro p
    have hpos : ∀ a ∈ boundedPat m p.1 p.2, 1 ≤ a := by
      intro a ha
      simp only [boundedPat, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      omega
    have hle : (boundedPat m p.1 p.2).sum ≤ M := boundedPat_sum_le_19e p.1 p.2
    have hlen : (boundedPat m p.1 p.2).length = m := by simp [boundedPat]
    have hc : (fiber p).card = 2 ^ (M - (boundedPat m p.1 p.2).sum) := by
      simpa [fiber, B, hlen, syrValVec] using
        shifted_block_pat_count_19e (c := 3) (M := M) (by decide) (boundedPat m p.1 p.2) hpos hle qBlk
    rw [hc]
    have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ (boundedPat m p.1 p.2).sum * (2 : ℚ) ^ (M - (boundedPat m p.1 p.2).sum) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    have hne : (2 : ℚ) ^ (boundedPat m p.1 p.2).sum ≠ 0 := by positivity
    field_simp [hne]
    push_cast
    ring
  -- Good bounded set `S_good ⊆ E`
  let U_good := (Finset.univ : Finset ((Fin m → Fin (ord3 m)) × (Fin m → Fin T))).filter
    (fun p => evalVec m p.1 (oneFin m) = r)
  let U_other := (Finset.univ : Finset ((Fin m → Fin (ord3 m)) × (Fin m → Fin T))).filter
    (fun p => evalVec m p.1 (oneFin m) ≠ r)
  let S_good := U_good.biUnion fiber
  let S_other := U_other.biUnion fiber
  have hSgood_sub : S_good ⊆ E := by
    intro j hj
    simp only [S_good, U_good, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    obtain ⟨⟨b, q⟩, heval, hjB, hvec⟩ := hj
    simp only [E, Finset.mem_filter]
    refine ⟨hjB, ?_⟩
    have hmod := syrIter_mod_eq_evalVec_19e hm m b q (2 * j + 1) hvec
    have hindep : evalVec m b ⟨(2 * j + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ =
        evalVec m b (oneFin m) := by
      apply evalVec_m_indep_19e m
      rw [Nat.sub_self, pow_zero]
      exact Nat.modEq_one
    rw [hindep, heval] at hmod
    exact congrArg Fin.val hmod
  have hSother_disj : Disjoint E S_other := by
    rw [Finset.disjoint_left]
    intro j hjE hjO
    simp only [E, Finset.mem_filter] at hjE
    simp only [S_other, U_other, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hjO
    obtain ⟨⟨b, q⟩, hne, _, hvec⟩ := hjO
    have hmod := syrIter_mod_eq_evalVec_19e hm m b q (2 * j + 1) hvec
    have hindep : evalVec m b ⟨(2 * j + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ =
        evalVec m b (oneFin m) := by
      apply evalVec_m_indep_19e m
      rw [Nat.sub_self, pow_zero]
      exact Nat.modEq_one
    rw [hindep] at hmod
    have hEq : evalVec m b (oneFin m) = r := by
      apply Fin.ext
      exact (congrArg Fin.val hmod).symm.trans hjE.2
    exact hne hEq
  have hSother_sub : S_other ⊆ B := by
    intro j hj
    simp only [S_other, fiber, Finset.mem_biUnion, Finset.mem_filter] at hj
    obtain ⟨_, _, hjB, _⟩ := hj
    exact hjB
  have hSgood_card : (S_good.card : ℚ) = α * taoMu m r * (2 : ℚ) ^ M := by
    rw [Finset.card_biUnion (hdisj.subset (by intro x _; exact Finset.mem_univ x))]
    push_cast
    simp_rw [hfiber_card]
    rw [← Finset.sum_mul]
    have hU : (∑ p ∈ U_good, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m p.1 p.2).sum) = α * taoMu m r := by
      simp only [U_good, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      calc ∑ b : Fin m → Fin (ord3 m), ∑ q : Fin m → Fin T,
              (if evalVec m b (oneFin m) = r then (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum else 0)
          = ∑ b : Fin m → Fin (ord3 m),
              (if evalVec m b (oneFin m) = r then
                ∑ q : Fin m → Fin T, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum
              else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp
        _ = α * taoMu m r := sum_bounded_weights_eq_19e hm T r
    rw [hU]
  have hStot_card : ((S_good.card + S_other.card : ℕ) : ℚ) = α * (2 : ℚ) ^ M := by
    have hdisjU : Disjoint U_good U_other := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [U_good, U_other, Finset.mem_filter] at hp1 hp2
      exact hp2.2 hp1.2
    have hunionU : U_good ∪ U_other = Finset.univ := by
      ext p; simp only [U_good, U_other, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; exact ⟨fun _ => trivial, fun _ => em _⟩
    have hsum_all :
        (∑ p : (Fin m → Fin (ord3 m)) × (Fin m → Fin T),
          (1 : ℚ) / (2 : ℚ) ^ (boundedPat m p.1 p.2).sum) = α := by
      have hpart : ∀ r' : Fin (3 ^ m),
          (∑ b : Fin m → Fin (ord3 m),
            if evalVec m b (oneFin m) = r' then
              ∑ q : Fin m → Fin T, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum
            else 0) = α * taoMu m r' :=
        fun r' => sum_bounded_weights_eq_19e hm T r'
      calc ∑ p : (Fin m → Fin (ord3 m)) × (Fin m → Fin T),
              (1 : ℚ) / (2 : ℚ) ^ (boundedPat m p.1 p.2).sum
          = ∑ b : Fin m → Fin (ord3 m), ∑ q : Fin m → Fin T,
              (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum := Fintype.sum_prod_type _
        _ = ∑ b : Fin m → Fin (ord3 m), ∑ r' : Fin (3 ^ m),
              (if evalVec m b (oneFin m) = r' then
                ∑ q : Fin m → Fin T, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum
              else 0) := by
            refine Finset.sum_congr rfl fun b _ => by simp
        _ = ∑ r' : Fin (3 ^ m), ∑ b : Fin m → Fin (ord3 m),
              (if evalVec m b (oneFin m) = r' then
                ∑ q : Fin m → Fin T, (1 : ℚ) / (2 : ℚ) ^ (boundedPat m b q).sum
              else 0) := Finset.sum_comm
        _ = ∑ r' : Fin (3 ^ m), α * taoMu m r' := by
            refine Finset.sum_congr rfl fun r' _ => hpart r'
        _ = α * ∑ r' : Fin (3 ^ m), taoMu m r' := by rw [← Finset.mul_sum]
        _ = α := by rw [(tao_syracuse_markov_m_step_mixing hm).1.2.1, mul_one]
    rw [Finset.card_biUnion (hdisj.subset (by intro x _; exact Finset.mem_univ x)),
      Finset.card_biUnion (hdisj.subset (by intro x _; exact Finset.mem_univ x)),
      ← Finset.sum_union hdisjU, hunionU]
    push_cast
    simp_rw [hfiber_card]
    rw [← Finset.sum_mul, hsum_all]
  have hB_card : B.card = 2 ^ M := by
    simp only [B, Nat.card_Ico]
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hlo : S_good.card ≤ E.card := Finset.card_le_card hSgood_sub
  have hhi : E.card + S_other.card ≤ 2 ^ M := by
    rw [← Finset.card_union_of_disjoint hSother_disj, ← hB_card]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hSother_sub)
  have hlo_q : (S_good.card : ℚ) ≤ (cnt : ℚ) := by exact_mod_cast hlo
  have hhi_q : (cnt : ℚ) + (S_other.card : ℚ) ≤ (2 : ℚ) ^ M := by exact_mod_cast hhi
  have hStot_q : (S_good.card : ℚ) + (S_other.card : ℚ) = α * (2 : ℚ) ^ M := by
    simpa [Nat.cast_add] using hStot_card
  constructor
  · linarith
  · linarith

private theorem oddCount_eq_19e (N : ℕ) : oddCount N = (N + 1) / 2 := by
  unfold oddCount
  have hfilt : (Finset.Icc 1 N).filter (fun n => n % 2 = 1) =
      (Finset.range ((N + 1) / 2)).image (fun j => 2 * j + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hodd⟩; exact ⟨n / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private theorem syrOddResidueCount_eq_range_19e (m : ℕ) (r : Fin (3 ^ m)) (N : ℕ) :
    syrOddResidueCount m r N =
      ((Finset.range (oddCount N)).filter (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card := by
  unfold syrOddResidueCount
  rw [oddCount_eq_19e]
  have hfilt :
      (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrIter m n % 3 ^ m = r.val) =
      ((Finset.range ((N + 1) / 2)).filter (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).image
        (fun j => 2 * j + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hodd, hres⟩
      refine ⟨n / 2, ⟨by omega, ?_⟩, by omega⟩
      rwa [show 2 * (n / 2) + 1 = n by omega]
    · rintro ⟨j, ⟨hj, hres⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega, hres⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by omega)]

/-- Generic block-approximation convergence lemma: if every full block of size `B = 2 ^ M`
has count of `P` in `[lo * B, hi * B]` with `0 ≤ lo ≤ target ≤ hi ≤ 1`, `hi - lo ≤ δ`, then
for every `N` with `B / oddCount N < δ`, `|count / oddCount - target| < 2 * δ`. -/
private theorem block_density_approx_19e (P : ℕ → Prop) [DecidablePred P]
    {B : ℕ} (hB : 0 < B) {lo target hi δ : ℝ}
    (hlo_gap : target - lo ≤ δ) (hhi_gap : hi - target ≤ δ)
    (hblk : ∀ q : ℕ,
      lo * (B : ℝ) ≤ (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ) ∧
      (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ) ≤ hi * (B : ℝ))
    (K : ℕ) (hK_pos : 0 < K) (hK_big : (B : ℝ) < δ * (K : ℝ)) :
    |(((Finset.range K).filter P).card : ℝ) / (K : ℝ) - target| < 2 * δ := by
  set Q := K / B
  set R := K % B
  have hK_eq : K = Q * B + R := (Nat.div_add_mod K B).symm.trans (by rw [mul_comm])
  have hR_lt : R < B := Nat.mod_lt K hB
  -- Partition `range K` into `Q` blocks `Ico (q * B) ((q + 1) * B)` and remainder `Ico (Q * B) K`
  have hsplit_blocks : ∀ t : ℕ,
      (((Finset.range (t * B)).filter P).card : ℝ) =
        ∑ q ∈ Finset.range t, (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hdisj : Disjoint (Finset.range (t * B)) (Finset.Ico (t * B) ((t + 1) * B)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
        omega
      have hunion : Finset.range ((t + 1) * B) =
          Finset.range (t * B) ∪ Finset.Ico (t * B) ((t + 1) * B) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        rw [Nat.add_mul, one_mul]; omega
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Nat.cast_add]
  have hdisj_rem : Disjoint (Finset.range (Q * B)) (Finset.Ico (Q * B) K) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
    omega
  have hunion_rem : Finset.range K = Finset.range (Q * B) ∪ Finset.Ico (Q * B) K := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hcard_total :
      (((Finset.range K).filter P).card : ℝ) =
        (∑ q ∈ Finset.range Q, (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ)) +
        (((Finset.Ico (Q * B) K).filter P).card : ℝ) := by
    rw [hunion_rem, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj_rem.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Nat.cast_add, hsplit_blocks]
  have hsum_lo : (Q : ℝ) * (lo * (B : ℝ)) ≤
      ∑ q ∈ Finset.range Q, (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ) := by
    calc (Q : ℝ) * (lo * (B : ℝ))
        = ∑ _q ∈ Finset.range Q, (lo * (B : ℝ)) := by simp
      _ ≤ ∑ q ∈ Finset.range Q, (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ) :=
          Finset.sum_le_sum fun q _ => (hblk q).1
  have hsum_hi :
      (∑ q ∈ Finset.range Q, (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ)) ≤
        (Q : ℝ) * (hi * (B : ℝ)) := by
    calc ∑ q ∈ Finset.range Q, (((Finset.Ico (q * B) ((q + 1) * B)).filter P).card : ℝ)
        ≤ ∑ _q ∈ Finset.range Q, (hi * (B : ℝ)) :=
          Finset.sum_le_sum fun q _ => (hblk q).2
      _ = (Q : ℝ) * (hi * (B : ℝ)) := by simp
  have hrem_nonneg : (0 : ℝ) ≤ (((Finset.Ico (Q * B) K).filter P).card : ℝ) := Nat.cast_nonneg _
  have hrem_le : (((Finset.Ico (Q * B) K).filter P).card : ℝ) ≤ (R : ℝ) := by
    have hle : ((Finset.Ico (Q * B) K).filter P).card ≤ (Finset.Ico (Q * B) K).card :=
      Finset.card_filter_le _ _
    have hcard : (Finset.Ico (Q * B) K).card = R := by rw [Nat.card_Ico]; omega
    exact_mod_cast hle.trans_eq hcard
  have hK_real : (K : ℝ) = (Q : ℝ) * (B : ℝ) + (R : ℝ) := by exact_mod_cast hK_eq
  have hR_lt_real : (R : ℝ) < (B : ℝ) := by exact_mod_cast hR_lt
  have hR_nonneg : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hlo_le_one : lo ≤ 1 := by
    have h0 := (hblk 0).1
    have hcard0 : (((Finset.Ico (0 * B) ((0 + 1) * B)).filter P).card : ℝ) ≤ (B : ℝ) := by
      have h1 : ((Finset.Ico (0 * B) ((0 + 1) * B)).filter P).card ≤
          (Finset.Ico (0 * B) ((0 + 1) * B)).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ico (0 * B) ((0 + 1) * B)).card = B := by
        rw [Nat.card_Ico, zero_mul, zero_add, one_mul, Nat.sub_zero]
      exact_mod_cast h1.trans_eq h2
    have hB_pos_real : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    nlinarith
  have hhi_nonneg : 0 ≤ hi := by
    have h0 := (hblk 0).2
    have hcard0 : (0 : ℝ) ≤ (((Finset.Ico (0 * B) ((0 + 1) * B)).filter P).card : ℝ) := Nat.cast_nonneg _
    have hB_pos_real : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    nlinarith
  have hcnt_lo : lo * (K : ℝ) - (B : ℝ) < (((Finset.range K).filter P).card : ℝ) := by
    rw [hcard_total, hK_real]
    have h1 : lo * (R : ℝ) ≤ (R : ℝ) := by nlinarith
    nlinarith
  have hcnt_hi : (((Finset.range K).filter P).card : ℝ) < hi * (K : ℝ) + (B : ℝ) := by
    rw [hcard_total, hK_real]
    have h1 : 0 ≤ hi * (R : ℝ) := mul_nonneg hhi_nonneg hR_nonneg
    nlinarith
  rw [abs_lt]
  constructor
  · have hdiv : lo - (B : ℝ) / (K : ℝ) < (((Finset.range K).filter P).card : ℝ) / (K : ℝ) := by
      have hsub : (lo * (K : ℝ) - (B : ℝ)) / (K : ℝ) = lo - (B : ℝ) / (K : ℝ) := by
        field_simp [ne_of_gt hK_pos_real]
      rw [← hsub]
      exact div_lt_div_of_pos_right hcnt_lo hK_pos_real
    have hBK : (B : ℝ) / (K : ℝ) < δ := (div_lt_iff₀ hK_pos_real).mpr hK_big
    linarith
  · have hdiv : (((Finset.range K).filter P).card : ℝ) / (K : ℝ) < hi + (B : ℝ) / (K : ℝ) := by
      have : (hi * (K : ℝ) + (B : ℝ)) / (K : ℝ) = hi + (B : ℝ) / (K : ℝ) := by
        field_simp [ne_of_gt hK_pos_real]
      rw [← this]
      exact div_lt_div_of_pos_right hcnt_hi hK_pos_real
    have hBK : (B : ℝ) / (K : ℝ) < δ := (div_lt_iff₀ hK_pos_real).mpr hK_big
    linarith

private theorem bernoulli_sub_bound_19e {m : ℕ} {x : ℝ} (hx1 : x ≤ 1) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- **Pillar 1.5a Flagship — Finite-`N` Convergence of Odd Syracuse Residues to `taoMu m`:**
For EVERY `m ≥ 1`, EVERY residue `r : Fin (3 ^ m)`, and EVERY `ε > 0`, there exists `N₀`
such that for ALL `N ≥ N₀`, the actual fraction of odd integers `n ∈ Icc 1 N` satisfying
`syrIter m n % 3 ^ m = r.val` is within `ε` of `(taoMu m r : ℝ)`. -/
theorem syracuse_odd_density_converges_to_tao_mu {m : ℕ} (hm : 1 ≤ m) (r : Fin (3 ^ m))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(syrOddResidueCount m r N : ℝ) / (oddCount N : ℝ) - (taoMu m r : ℝ)| < ε := by
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  -- Choose `T ≥ 1` so that `(m : ℝ) / 2 ^ (T * ord3 m) ≤ δ`
  obtain ⟨T, hT_bound⟩ : ∃ T : ℕ, (m : ℝ) / (2 : ℝ) ^ (T * ord3 m) ≤ δ := by
    obtain ⟨t, ht⟩ := exists_nat_gt ((m : ℝ) / δ)
    refine ⟨t, ?_⟩
    have hpow : (t : ℝ) < (2 : ℝ) ^ (t * ord3 m) := by
      have h1 : t < 2 ^ t := Nat.lt_two_pow_self
      have h2 : 2 ^ t ≤ 2 ^ (t * ord3 m) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right t (ord3_pos m))
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (t * ord3 m) := by positivity
    rw [div_le_iff₀ hpos]
    have hm_lt : (m : ℝ) < (t : ℝ) * δ := (div_lt_iff₀ hδ).mp ht
    nlinarith
  set M := m * (T * ord3 m)
  set B := 2 ^ M
  have hB_pos : 0 < B := by positivity
  set α : ℝ := (1 - 1 / (2 : ℝ) ^ (T * ord3 m)) ^ m
  have hx1 : (1 : ℝ) / (2 : ℝ) ^ (T * ord3 m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  have hα_ge : 1 - (m : ℝ) / (2 : ℝ) ^ (T * ord3 m) ≤ α := by
    have hb := bernoulli_sub_bound_19e (m := m) hx1
    rw [mul_one_div] at hb
    exact hb
  have hα_le : α ≤ 1 := by
    have hx0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (T * ord3 m) := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)
  have hgap : 1 - α ≤ δ := by linarith
  have hmu_nonneg : (0 : ℝ) ≤ (taoMu m r : ℝ) := by
    exact_mod_cast (tao_syracuse_markov_m_step_mixing hm).1.1 r
  have hmu_le_one : (taoMu m r : ℝ) ≤ 1 := by
    have hle : taoMu m r ≤ ∑ y : Fin (3 ^ m), taoMu m y :=
      Finset.single_le_sum (fun y _ => (tao_syracuse_markov_m_step_mixing hm).1.1 y) (Finset.mem_univ r)
    rw [(tao_syracuse_markov_m_step_mixing hm).1.2.1] at hle
    exact_mod_cast hle
  -- Choose `K₀` so `B < δ * K₀`, then `N₀ = 2 * K₀ + 1` ensures `oddCount N ≥ K₀`
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((B : ℝ) / δ)
  refine ⟨2 * K₀ + 1, fun N hN => ?_⟩
  have hK_ge : K₀ + 1 ≤ oddCount N := by
    rw [oddCount_eq_19e]; omega
  have hK_pos : 0 < oddCount N := by omega
  have hK_big : (B : ℝ) < δ * (oddCount N : ℝ) := by
    have hK_gt : (K₀ : ℝ) < (oddCount N : ℝ) := by exact_mod_cast (by omega : K₀ < oddCount N)
    have h1 : (B : ℝ) < (K₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hK₀
    nlinarith
  rw [syrOddResidueCount_eq_range_19e]
  have hblk : ∀ q : ℕ,
      (α * (taoMu m r : ℝ)) * (B : ℝ) ≤
        (((Finset.Ico (q * B) ((q + 1) * B)).filter
          (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card : ℝ) ∧
      (((Finset.Ico (q * B) ((q + 1) * B)).filter
        (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card : ℝ) ≤
        (α * (taoMu m r : ℝ) + (1 - α)) * (B : ℝ) := by
    intro q
    have hq := block_residue_bounds_19e hm T r q
    have h1 : ((1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * taoMu m r * (2 : ℚ) ^ M : ℚ) ≤
        ((((Finset.Ico (q * 2 ^ M) ((q + 1) * 2 ^ M)).filter
          (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card : ℕ) : ℚ) := hq.1
    have h2 : ((((Finset.Ico (q * 2 ^ M) ((q + 1) * 2 ^ M)).filter
          (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card : ℕ) : ℚ) ≤
        ((1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * taoMu m r +
          (1 - (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m)) * (2 : ℚ) ^ M := hq.2
    have h1r : (((1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * taoMu m r * (2 : ℚ) ^ M : ℚ) : ℝ) ≤
        (((Finset.Ico (q * B) ((q + 1) * B)).filter
          (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card : ℝ) := by
      exact_mod_cast h1
    have h2r : (((Finset.Ico (q * B) ((q + 1) * B)).filter
          (fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)).card : ℝ) ≤
        ((((1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m * taoMu m r +
          (1 - (1 - 1 / (2 : ℚ) ^ (T * ord3 m)) ^ m)) * (2 : ℚ) ^ M : ℚ) : ℝ) := by
      exact_mod_cast h2
    refine ⟨?_, ?_⟩
    · simpa [α, B, M] using h1r
    · simpa [α, B, M] using h2r
  have hres := block_density_approx_19e
    (P := fun j => syrIter m (2 * j + 1) % 3 ^ m = r.val)
    hB_pos
    (lo := α * (taoMu m r : ℝ))
    (target := (taoMu m r : ℝ))
    (hi := α * (taoMu m r : ℝ) + (1 - α))
    (δ := δ)
    (by nlinarith)
    (by nlinarith)
    hblk
    (oddCount N)
    hK_pos
    hK_big
  have h2δ : 2 * δ = ε := by dsimp [δ]; ring
  rw [h2δ] at hres
  exact hres

/-- **Pillar 1.5b — Exact Concrete `m = 1` Corollary (`2/3` vs. `1/3` vs. `0` Modulo `3`):**
For actual odd integers `n ∈ Finset.Icc 1 N`:
1. `syr n % 3 = 0` NEVER occurs (`syrOddResidueCount 1 0 N = 0` for all `N`),
2. The odd natural density of `{n : syr n % 3 = 1}` equals **`1 / 3`**, and
3. The odd natural density of `{n : syr n % 3 = 2}` equals **`2 / 3`**. -/
theorem syracuse_one_step_two_thirds_mod_three :
    (∀ N : ℕ, syrOddResidueCount 1 ⟨0, by decide⟩ N = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(syrOddResidueCount 1 ⟨1, by decide⟩ N : ℝ) / (oddCount N : ℝ) - (1 / 3 : ℝ)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(syrOddResidueCount 1 ⟨2, by decide⟩ N : ℝ) / (oddCount N : ℝ) - (2 / 3 : ℝ)| < ε) := by
  have h0 : ∀ N : ℕ, syrOddResidueCount 1 ⟨0, by decide⟩ N = 0 := by
    intro N
    unfold syrOddResidueCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n _ ⟨_, hmod⟩
    have hnd := not_dvd_three_syr_19e n
    have : 3 ∣ syr n := Nat.dvd_of_mod_eq_zero (by simpa [syrIter, syrCIter, syr] using hmod)
    exact hnd this
  have h1 : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(syrOddResidueCount 1 ⟨1, by decide⟩ N : ℝ) / (oddCount N : ℝ) - (1 / 3 : ℝ)| < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := syracuse_odd_density_converges_to_tao_mu (m := 1) (by decide) ⟨1, by decide⟩ hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hval : (taoMu 1 ⟨1, by decide⟩ : ℝ) = 1 / 3 := by
      rw [tao_stationary_measure_mod_3_and_9_explicit.1.2.1]; norm_num
    rw [← hval]
    exact hN₀ N hN
  have h2 : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(syrOddResidueCount 1 ⟨2, by decide⟩ N : ℝ) / (oddCount N : ℝ) - (2 / 3 : ℝ)| < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := syracuse_odd_density_converges_to_tao_mu (m := 1) (by decide) ⟨2, by decide⟩ hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hval : (taoMu 1 ⟨2, by decide⟩ : ℝ) = 2 / 3 := by
      rw [tao_stationary_measure_mod_3_and_9_explicit.1.2.2]; norm_num
    rw [← hval]
    exact hN₀ N hN
  exact ⟨h0, h1, h2⟩

/-! ### 1.6 Exact `5n + 1` Comparison Mod `5` (`(0, 1/15, 2/15, 8/15, 4/15)`) -/

/-- Exact 1-step stationary distribution of `syr5 n % 5` on `Fin 5`:
`(0, 1/15, 2/15, 8/15, 4/15)` (`8 : 4 : 2 : 1` geometric bias on `(ℤ / 5 ℤ)^×`). -/
def syr5Mu (r : Fin 5) : ℚ :=
  match r.val with
  | 0 => 0
  | 1 => 1 / 15
  | 2 => 2 / 15
  | 3 => 8 / 15
  | _ => 4 / 15

/-- Count of odd integers `n ∈ Finset.Icc 1 N` satisfying `syr5 n % 5 = r.val`. -/
def syr5OddResidueCount (r : Fin 5) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syr5 n % 5 = r.val)).card

private def syr5Target (b : Fin 4) : Fin 5 :=
  match b.val with
  | 0 => ⟨3, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨2, by decide⟩
  | _ => ⟨1, by decide⟩

private theorem syr5_mod_five_of_val_19e (n q : ℕ) (b : Fin 4)
    (hval : syr5Val n = q * 4 + b.val + 1) :
    syr5 n % 5 = (syr5Target b).val := by
  have hspec := (syrC_spec_19e 5 n).1
  change 2 ^ syr5Val n * syr5 n = 5 * n + 1 at hspec
  have h24 : 2 ^ 4 ≡ 1 [MOD 5] := by decide
  have hpow : 2 ^ syr5Val n ≡ 2 ^ (b.val + 1) [MOD 5] := by
    rw [hval, add_assoc, pow_add, mul_comm q, pow_mul]
    have hq : (2 ^ 4) ^ q ≡ 1 ^ q [MOD 5] := h24.pow q
    rw [one_pow] at hq
    simpa [one_mul] using hq.mul_right (2 ^ (b.val + 1))
  have hm : 2 ^ (b.val + 1) * (syr5 n % 5) ≡ 1 [MOD 5] := by
    have h1 : 2 ^ (b.val + 1) * (syr5 n % 5) ≡ 2 ^ syr5Val n * syr5 n [MOD 5] :=
      hpow.symm.mul (Nat.mod_modEq (syr5 n) 5)
    rw [hspec] at h1
    have h2 : 5 * n + 1 ≡ 1 [MOD 5] := by
      have h0 : 5 * n ≡ 0 [MOD 5] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 5 n)
      have h0' := h0.add_right 1
      rw [Nat.zero_add] at h0'
      exact h0'
    exact h1.trans h2
  have hlt : syr5 n % 5 < 5 := Nat.mod_lt _ (by decide)
  fin_cases b <;> (simp only [syr5Target, Nat.ModEq] at hm ⊢; omega)

private theorem syr5_block_bounds_19e (T : ℕ) (r : Fin 5) (qBlk : ℕ) :
    let M := 4 * T
    let cnt := ((Finset.Ico (qBlk * 2 ^ M) ((qBlk + 1) * 2 ^ M)).filter
      (fun j => syr5 (2 * j + 1) % 5 = r.val)).card
    let α : ℚ := 1 - 1 / (2 : ℚ) ^ (4 * T)
    α * syr5Mu r * (2 : ℚ) ^ M ≤ (cnt : ℚ) ∧
    (cnt : ℚ) ≤ (α * syr5Mu r + (1 - α)) * (2 : ℚ) ^ M := by
  intro M cnt α
  set B := Finset.Ico (qBlk * 2 ^ M) ((qBlk + 1) * 2 ^ M)
  set E := B.filter (fun j => syr5 (2 * j + 1) % 5 = r.val)
  let fiber (p : Fin 4 × Fin T) : Finset ℕ :=
    B.filter (fun j => syr5ValVec (2 * j + 1) 1 = [p.2.val * 4 + p.1.val + 1])
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4 × Fin T))) fiber := by
    intro p₁ _ p₂ _ hne
    change Disjoint (fiber p₁) (fiber p₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [fiber, Finset.mem_filter] at hj₁ hj₂
    have heq := List.singleton_inj.mp (hj₁.2.symm.trans hj₂.2)
    have hb₁ := p₁.1.isLt; have hb₂ := p₂.1.isLt
    have hb : p₁.1 = p₂.1 := Fin.ext (by omega)
    have hq : p₁.2 = p₂.2 := Fin.ext (by omega)
    exact hne (Prod.ext hb hq)
  have hfiber_card : ∀ p : Fin 4 × Fin T,
      ((fiber p).card : ℚ) = ((1 : ℚ) / (2 : ℚ) ^ (p.2.val * 4 + p.1.val + 1)) * (2 : ℚ) ^ M := by
    intro p
    have hle : ([p.2.val * 4 + p.1.val + 1] : List ℕ).sum ≤ M := by
      simp only [List.sum_singleton]
      have hq : p.2.val + 1 ≤ T := p.2.isLt
      have hb : p.1.val + 1 ≤ 4 := p.1.isLt
      omega
    have hc : (fiber p).card = 2 ^ (M - (p.2.val * 4 + p.1.val + 1)) := by
      have hpos : ∀ a ∈ ([p.2.val * 4 + p.1.val + 1] : List ℕ), 1 ≤ a := by
        intro a ha; simp only [List.mem_singleton] at ha; omega
      simpa [fiber, B, syr5ValVec] using
        shifted_block_pat_count_19e (c := 5) (M := M) (by decide)
          [p.2.val * 4 + p.1.val + 1] hpos hle qBlk
    rw [hc]
    have hle' : p.2.val * 4 + p.1.val + 1 ≤ M := by simpa using hle
    have hpow : (2 : ℚ) ^ M =
        (2 : ℚ) ^ (p.2.val * 4 + p.1.val + 1) * (2 : ℚ) ^ (M - (p.2.val * 4 + p.1.val + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hle']
    rw [hpow]
    have hne : (2 : ℚ) ^ (p.2.val * 4 + p.1.val + 1) ≠ 0 := by positivity
    field_simp [hne]
    push_cast
    ring
  let U_good := (Finset.univ : Finset (Fin 4 × Fin T)).filter (fun p => syr5Target p.1 = r)
  let U_other := (Finset.univ : Finset (Fin 4 × Fin T)).filter (fun p => syr5Target p.1 ≠ r)
  let S_good := U_good.biUnion fiber
  let S_other := U_other.biUnion fiber
  have hSgood_sub : S_good ⊆ E := by
    intro j hj
    simp only [S_good, U_good, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    obtain ⟨⟨b, q⟩, heq, hjB, hvec⟩ := hj
    simp only [E, Finset.mem_filter]
    refine ⟨hjB, ?_⟩
    have hval : syr5Val (2 * j + 1) = q.val * 4 + b.val + 1 := by
      simpa [syr5ValVec, syrCValVec] using hvec
    rw [syr5_mod_five_of_val_19e (2 * j + 1) q.val b hval, heq]
  have hSother_disj : Disjoint E S_other := by
    rw [Finset.disjoint_left]
    intro j hjE hjO
    simp only [E, Finset.mem_filter] at hjE
    simp only [S_other, U_other, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hjO
    obtain ⟨⟨b, q⟩, hne, _, hvec⟩ := hjO
    have hval : syr5Val (2 * j + 1) = q.val * 4 + b.val + 1 := by
      simpa [syr5ValVec, syrCValVec] using hvec
    have hm := syr5_mod_five_of_val_19e (2 * j + 1) q.val b hval
    exact hne (Fin.ext (hm.symm.trans hjE.2))
  have hSother_sub : S_other ⊆ B := by
    intro j hj
    simp only [S_other, fiber, Finset.mem_biUnion, Finset.mem_filter] at hj
    obtain ⟨_, _, hjB, _⟩ := hj
    exact hjB
  have hsum_b : ∀ b : Fin 4,
      (∑ q : Fin T, (1 : ℚ) / (2 : ℚ) ^ (q.val * 4 + b.val + 1)) =
        ((2 : ℚ) ^ (4 - (b.val + 1)) / 15) * α := by
    intro b
    have hg := geom_sum_inv_two_pow_19e (L := 4) (T := T) (by decide) b
    rw [mul_comm T 4] at hg
    have h15 : (2 : ℚ) ^ 4 - 1 = 15 := by norm_num
    rw [h15] at hg
    exact hg
  have hmu_eq : (∑ b : Fin 4, if syr5Target b = r then (2 : ℚ) ^ (4 - (b.val + 1)) / 15 else 0) =
      syr5Mu r := by
    fin_cases r <;> (simp only [syr5Target, syr5Mu, Fin.sum_univ_four]; norm_num)
  have hSgood_card : (S_good.card : ℚ) = α * syr5Mu r * (2 : ℚ) ^ M := by
    rw [Finset.card_biUnion (hdisj.subset (by intro x _; exact Finset.mem_univ x))]
    push_cast
    simp_rw [hfiber_card]
    rw [← Finset.sum_mul]
    have hU : (∑ p ∈ U_good, (1 : ℚ) / (2 : ℚ) ^ (p.2.val * 4 + p.1.val + 1)) = α * syr5Mu r := by
      simp only [U_good, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      calc ∑ b : Fin 4, ∑ q : Fin T,
              (if syr5Target b = r then (1 : ℚ) / (2 : ℚ) ^ (q.val * 4 + b.val + 1) else 0)
          = ∑ b : Fin 4,
              (if syr5Target b = r then
                ∑ q : Fin T, (1 : ℚ) / (2 : ℚ) ^ (q.val * 4 + b.val + 1)
              else 0) := by
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
        _ = ∑ b : Fin 4, α * (if syr5Target b = r then (2 : ℚ) ^ (4 - (b.val + 1)) / 15 else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs
            · rw [hsum_b b]; ring
            · ring
        _ = α * syr5Mu r := by rw [← Finset.mul_sum, hmu_eq]
    rw [hU]
  have hStot_card : ((S_good.card + S_other.card : ℕ) : ℚ) = α * (2 : ℚ) ^ M := by
    have hdisjU : Disjoint U_good U_other := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [U_good, U_other, Finset.mem_filter] at hp1 hp2
      exact hp2.2 hp1.2
    have hunionU : U_good ∪ U_other = Finset.univ := by
      ext p; simp only [U_good, U_other, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; exact ⟨fun _ => trivial, fun _ => em _⟩
    have hsum_all :
        (∑ p : Fin 4 × Fin T, (1 : ℚ) / (2 : ℚ) ^ (p.2.val * 4 + p.1.val + 1)) = α := by
      rw [Fintype.sum_prod_type]
      simp_rw [hsum_b]
      rw [← Finset.sum_mul, Fin.sum_univ_four]
      norm_num
    rw [Finset.card_biUnion (hdisj.subset (by intro x _; exact Finset.mem_univ x)),
      Finset.card_biUnion (hdisj.subset (by intro x _; exact Finset.mem_univ x)),
      ← Finset.sum_union hdisjU, hunionU]
    push_cast
    simp_rw [hfiber_card]
    rw [← Finset.sum_mul, hsum_all]
  have hB_card : B.card = 2 ^ M := by
    simp only [B, Nat.card_Ico]
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hlo : S_good.card ≤ E.card := Finset.card_le_card hSgood_sub
  have hhi : E.card + S_other.card ≤ 2 ^ M := by
    rw [← Finset.card_union_of_disjoint hSother_disj, ← hB_card]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hSother_sub)
  have hlo_q : (S_good.card : ℚ) ≤ (cnt : ℚ) := by exact_mod_cast hlo
  have hhi_q : (cnt : ℚ) + (S_other.card : ℚ) ≤ (2 : ℚ) ^ M := by exact_mod_cast hhi
  have hStot_q : (S_good.card : ℚ) + (S_other.card : ℚ) = α * (2 : ℚ) ^ M := by
    simpa [Nat.cast_add] using hStot_card
  exact ⟨by linarith, by linarith⟩

/-- **Pillar 1.6 — Exact `5n + 1` Stationary Distribution Mod `5` (`8 : 4 : 2 : 1` Bias):**
1. After 1 step, `syr5 n % 5` is independent of `n % 5`: `¬ (5 ∣ syr5 n)` and
   `2 ^ (syr5Val n) * syr5 n ≡ 1 [MOD 5]` for EVERY `n : ℕ`.
2. `syr5Mu = (0, 1/15, 2/15, 8/15, 4/15)` sums to `1`, with `syr5OddResidueCount 0 N = 0` for all `N`.
3. For EVERY `r : Fin 5` and EVERY `ε > 0`, the finite-`N` odd natural density of
   `{n : syr5 n % 5 = r.val}` converges to `(syr5Mu r : ℝ)`. -/
theorem five_n_plus_one_stationary_measure_mod_5 :
    (∀ n : ℕ, ¬ (5 ∣ syr5 n) ∧ (2 ^ syr5Val n * syr5 n) % 5 = 1) ∧
    (syr5Mu ⟨0, by decide⟩ = 0 ∧ syr5Mu ⟨1, by decide⟩ = 1 / 15 ∧
     syr5Mu ⟨2, by decide⟩ = 2 / 15 ∧ syr5Mu ⟨3, by decide⟩ = 8 / 15 ∧
     syr5Mu ⟨4, by decide⟩ = 4 / 15 ∧ ∑ r : Fin 5, syr5Mu r = 1) ∧
    (∀ N : ℕ, syr5OddResidueCount ⟨0, by decide⟩ N = 0) ∧
    (∀ r : Fin 5, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(syr5OddResidueCount r N : ℝ) / (oddCount N : ℝ) - (syr5Mu r : ℝ)| < ε) := by
  have h1 : ∀ n : ℕ, ¬ (5 ∣ syr5 n) ∧ (2 ^ syr5Val n * syr5 n) % 5 = 1 := by
    intro n
    have hspec := (syrC_spec_19e 5 n).1
    change 2 ^ syr5Val n * syr5 n = 5 * n + 1 at hspec
    refine ⟨fun hdvd => ?_, by rw [hspec]; omega⟩
    have h5 : 5 ∣ 2 ^ syr5Val n * syr5 n := dvd_mul_of_dvd_right hdvd _
    rw [hspec] at h5
    omega
  have h2 : syr5Mu ⟨0, by decide⟩ = 0 ∧ syr5Mu ⟨1, by decide⟩ = 1 / 15 ∧
      syr5Mu ⟨2, by decide⟩ = 2 / 15 ∧ syr5Mu ⟨3, by decide⟩ = 8 / 15 ∧
      syr5Mu ⟨4, by decide⟩ = 4 / 15 ∧ ∑ r : Fin 5, syr5Mu r = 1 := by
    simp only [syr5Mu, Fin.sum_univ_five]
    norm_num
  have h3 : ∀ N : ℕ, syr5OddResidueCount ⟨0, by decide⟩ N = 0 := by
    intro N
    unfold syr5OddResidueCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n _ ⟨_, hmod⟩
    exact (h1 n).1 (Nat.dvd_of_mod_eq_zero hmod)
  have h4 : ∀ r : Fin 5, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(syr5OddResidueCount r N : ℝ) / (oddCount N : ℝ) - (syr5Mu r : ℝ)| < ε := by
    intro r ε hε
    set δ := ε / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (1 : ℝ) / (2 : ℝ) ^ (4 * T) ≤ δ := by
      obtain ⟨t, ht⟩ := exists_nat_gt ((1 : ℝ) / δ)
      refine ⟨t, ?_⟩
      have hpow : (t : ℝ) < (2 : ℝ) ^ (4 * t) := by
        have h1' : t < 2 ^ t := Nat.lt_two_pow_self
        have h2' : 2 ^ t ≤ 2 ^ (4 * t) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast lt_of_lt_of_le h1' h2'
      rw [div_le_iff₀ (by positivity)]
      have h1' : (1 : ℝ) < (t : ℝ) * δ := (div_lt_iff₀ hδ).mp ht
      nlinarith
    set M := 4 * T
    set B := 2 ^ M
    have hB_pos : 0 < B := by positivity
    set α : ℝ := 1 - 1 / (2 : ℝ) ^ (4 * T)
    have hα_le : α ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (4 * T) := by positivity
      linarith
    have hgap : 1 - α ≤ δ := by
      dsimp only [α]
      linarith
    have hmu_nonneg : (0 : ℝ) ≤ (syr5Mu r : ℝ) := by
      fin_cases r <;> (simp only [syr5Mu]; norm_num)
    have hmu_le_one : (syr5Mu r : ℝ) ≤ 1 := by
      fin_cases r <;> (simp only [syr5Mu]; norm_num)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((B : ℝ) / δ)
    refine ⟨2 * K₀ + 1, fun N hN => ?_⟩
    have hK_ge : K₀ + 1 ≤ oddCount N := by rw [oddCount_eq_19e]; omega
    have hK_pos : 0 < oddCount N := by omega
    have hK_big : (B : ℝ) < δ * (oddCount N : ℝ) := by
      have hK_gt : (K₀ : ℝ) < (oddCount N : ℝ) := by exact_mod_cast (by omega : K₀ < oddCount N)
      have h1' : (B : ℝ) < (K₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hK₀
      nlinarith
    have hcount_eq : syr5OddResidueCount r N =
        ((Finset.range (oddCount N)).filter (fun j => syr5 (2 * j + 1) % 5 = r.val)).card := by
      unfold syr5OddResidueCount
      rw [oddCount_eq_19e]
      have hfilt :
          (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syr5 n % 5 = r.val) =
          ((Finset.range ((N + 1) / 2)).filter (fun j => syr5 (2 * j + 1) % 5 = r.val)).image
            (fun j => 2 * j + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨h1', h2'⟩, hodd, hres⟩
          refine ⟨n / 2, ⟨by omega, ?_⟩, by omega⟩
          rwa [show 2 * (n / 2) + 1 = n by omega]
        · rintro ⟨j, ⟨hj, hres⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega, hres⟩
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    rw [hcount_eq]
    have hblk : ∀ q : ℕ,
        (α * (syr5Mu r : ℝ)) * (B : ℝ) ≤
          (((Finset.Ico (q * B) ((q + 1) * B)).filter
            (fun j => syr5 (2 * j + 1) % 5 = r.val)).card : ℝ) ∧
        (((Finset.Ico (q * B) ((q + 1) * B)).filter
          (fun j => syr5 (2 * j + 1) % 5 = r.val)).card : ℝ) ≤
          (α * (syr5Mu r : ℝ) + (1 - α)) * (B : ℝ) := by
      intro q
      have hq := syr5_block_bounds_19e T r q
      have h1r : (((1 - 1 / (2 : ℚ) ^ (4 * T)) * syr5Mu r * (2 : ℚ) ^ M : ℚ) : ℝ) ≤
          (((Finset.Ico (q * B) ((q + 1) * B)).filter
            (fun j => syr5 (2 * j + 1) % 5 = r.val)).card : ℝ) := by
        exact_mod_cast hq.1
      have h2r : (((Finset.Ico (q * B) ((q + 1) * B)).filter
            (fun j => syr5 (2 * j + 1) % 5 = r.val)).card : ℝ) ≤
          ((((1 - 1 / (2 : ℚ) ^ (4 * T)) * syr5Mu r +
            (1 - (1 - 1 / (2 : ℚ) ^ (4 * T)))) * (2 : ℚ) ^ M : ℚ) : ℝ) := by
        exact_mod_cast hq.2
      exact ⟨by simpa [α, B, M] using h1r, by simpa [α, B, M] using h2r⟩
    have hres := block_density_approx_19e
      (P := fun j => syr5 (2 * j + 1) % 5 = r.val)
      hB_pos
      (lo := α * (syr5Mu r : ℝ))
      (target := (syr5Mu r : ℝ))
      (hi := α * (syr5Mu r : ℝ) + (1 - α))
      (δ := δ)
      (by nlinarith)
      (by nlinarith)
      hblk
      (oddCount N)
      hK_pos
      hK_big
    have h2δ : 2 * δ = ε := by dsimp [δ]; ring
    rw [h2δ] at hres
    exact hres
  exact ⟨h1, h2, h3, h4⟩

end Pillar1SyracuseMarkov

/-!
===============================================================================
PILLAR 2: EXACT LOGARITHMIC-DENSITY CALCULUS, TAO SCALING INVARIANCE &
LIFTING TERRAS–KOREC TO LOGARITHMIC DENSITY
===============================================================================
-/

section Pillar2LogarithmicDensity

/-- Elementary `N`-th harmonic number `H_N = ∑_{n=1}^N 1/n`. -/
noncomputable def harmonic (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)

/-- Harmonic (logarithmic) weight of a predicate `P` up to `N`:
`logWeight P N = ∑_{1 ≤ n ≤ N, P n} 1/n`. -/
noncomputable def logWeight (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter P, (1 : ℝ) / (n : ℝ)

/-- Predicate `P` has natural density zero on `ℕ`. -/
def HasNatDensityZero (P : ℕ → Prop) [DecidablePred P] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.Icc 1 N).filter P).card : ℝ) < ε * (N : ℝ)

/-- Predicate `P` has logarithmic density zero on `ℕ`. -/
def HasLogDensityZero (P : ℕ → Prop) [DecidablePred P] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    logWeight P N < ε * harmonic N

private theorem harmonic_mono_19e {a b : ℕ} (hab : a ≤ b) :
    harmonic a ≤ harmonic b := by
  unfold harmonic
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) ?_
  intro n _ _; positivity

private theorem harmonic_nonneg_19e (N : ℕ) : 0 ≤ harmonic N := by
  unfold harmonic
  exact Finset.sum_nonneg fun n _ => by positivity

private theorem harmonic_ge_one_19e {N : ℕ} (hN : 1 ≤ N) : 1 ≤ harmonic N := by
  have h1 : harmonic 1 = 1 := by simp [harmonic]
  rw [← h1]
  exact harmonic_mono_19e hN

private theorem harmonic_succ_19e (N : ℕ) :
    harmonic (N + 1) = harmonic N + (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  unfold harmonic
  have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

private theorem logWeight_mono_19e (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (hab : a ≤ b) :
    logWeight P a ≤ logWeight P b := by
  unfold logWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right hab)) ?_
  intro n _ _; positivity

private theorem logWeight_succ_19e (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    logWeight P (N + 1) =
      logWeight P N + if P (N + 1) then (1 : ℝ) / ((N + 1 : ℕ) : ℝ) else 0 := by
  unfold logWeight
  have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
  rw [hsplit, Finset.filter_insert]
  split_ifs with hP
  · rw [Finset.sum_insert (fun hm => hnotmem (Finset.mem_filter.mp hm).1), add_comm]
  · ring

private theorem harmonic_block_bound_19e {j N : ℕ} (hj : 1 ≤ j) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc (j * N + 1) ((j + 1) * N), (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
  have hcard : (Finset.Icc (j * N + 1) ((j + 1) * N)).card = N := by
    simp only [Nat.card_Icc]
    rw [Nat.add_mul, one_mul]; omega
  calc ∑ n ∈ Finset.Icc (j * N + 1) ((j + 1) * N), (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ Finset.Icc (j * N + 1) ((j + 1) * N), (1 : ℝ) / ((j * N : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        have hpos : (0 : ℝ) < ((j * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hj hN
        have hle : ((j * N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j * N ≤ n)
        exact one_div_le_one_div_of_le hpos hle
    _ = (N : ℝ) * ((1 : ℝ) / ((j * N : ℕ) : ℝ)) := by simp [hcard]
    _ = (1 : ℝ) / (j : ℝ) := by
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        push_cast
        field_simp [hN_ne, hj_ne]

/-- **Pillar 2.1 — Elementary Harmonic-Number Growth & Multiplicative Shift Bounds:**
1. Dyadic lower bound: `1 + (k : ℝ) / 2 ≤ harmonic (2 ^ k)` for all `k : ℕ`,
2. Explicit divergence: `∀ B : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, B ≤ harmonic N`,
3. Doubling shift bound: `harmonic (2 * N) - harmonic N ≤ 1` for all `N : ℕ`, and
4. General multiplicative shift bound: for all `c ≥ 1` and `N : ℕ`,
   `harmonic (c * N) - harmonic N ≤ harmonic c`. -/
theorem harmonic_growth_bounds :
    (∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ harmonic (2 ^ k)) ∧
    (∀ B : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B ≤ harmonic N) ∧
    (∀ N : ℕ, harmonic (2 * N) - harmonic N ≤ 1) ∧
    (∀ c N : ℕ, 1 ≤ c → harmonic (c * N) - harmonic N ≤ harmonic c) := by
  have hdyadic : ∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ harmonic (2 ^ k) := by
    intro k
    induction k with
    | zero => simp [harmonic]
    | succ k ih =>
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.Icc 1 (2 ^ (k + 1)) =
          Finset.Icc 1 (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ']
        omega
      have hblock : (1 : ℝ) / 2 ≤ ∑ n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ), (1 : ℝ) / (n : ℝ) := by
        have hcard : (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))).card = 2 ^ k := by
          simp only [Nat.card_Icc, pow_succ']; omega
        calc (1 : ℝ) / 2
            = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
              push_cast; rw [pow_succ']; field_simp
          _ = ∑ _n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ), (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
              simp [hcard]
          _ ≤ ∑ n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ), (1 : ℝ) / (n : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              simp only [Finset.mem_Icc] at hn
              have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hle : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2
              exact one_div_le_one_div_of_le hpos hle
      have hsum : harmonic (2 ^ (k + 1)) =
          harmonic (2 ^ k) + ∑ n ∈ (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) : Finset ℕ), (1 : ℝ) / (n : ℝ) := by
        unfold harmonic
        rw [hunion, Finset.sum_union hdisj]
      rw [hsum, Nat.cast_add, Nat.cast_one]
      linarith
  have hdiv : ∀ B : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B ≤ harmonic N := by
    intro B
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * B)
    refine ⟨2 ^ k, fun N hN => ?_⟩
    have h1 := hdyadic k
    have h2 := harmonic_mono_19e hN
    linarith
  have hshift_prev : ∀ c N : ℕ, 1 ≤ c → harmonic (c * N) - harmonic N ≤ harmonic (c - 1) := by
    intro c N hc
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [mul_zero, sub_self]
      exact harmonic_nonneg_19e _
    · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      induction d with
      | zero => simp [harmonic]
      | succ d ih =>
        have hdisj : Disjoint (Finset.Icc 1 ((d + 1) * N))
            (Finset.Icc ((d + 1) * N + 1) ((d + 2) * N)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2
          omega
        have hunion : Finset.Icc 1 ((d + 2) * N) =
            Finset.Icc 1 ((d + 1) * N) ∪ Finset.Icc ((d + 1) * N + 1) ((d + 2) * N) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union]
          have h1 : (d + 1) * N ≤ (d + 2) * N := Nat.mul_le_mul_right N (by omega)
          have h2 : 1 ≤ (d + 1) * N := Nat.mul_pos (by omega) hN
          omega
        have hsplit : harmonic ((d + 2) * N) =
            harmonic ((d + 1) * N) +
              ∑ n ∈ Finset.Icc ((d + 1) * N + 1) ((d + 2) * N), (1 : ℝ) / (n : ℝ) := by
          unfold harmonic
          rw [hunion, Finset.sum_union hdisj]
        have hblk := harmonic_block_bound_19e (j := d + 1) (by omega) hN
        have hih := ih (by omega)
        rw [show d + 1 + 1 = d + 2 by omega] at hblk
        rw [hsplit, harmonic_succ_19e]
        linarith
  have hdouble : ∀ N : ℕ, harmonic (2 * N) - harmonic N ≤ 1 := by
    intro N
    have h := hshift_prev 2 N (by decide)
    simpa [harmonic] using h
  have hshift : ∀ c N : ℕ, 1 ≤ c → harmonic (c * N) - harmonic N ≤ harmonic c := by
    intro c N hc
    exact (hshift_prev c N hc).trans (harmonic_mono_19e (Nat.sub_le c 1))
  exact ⟨hdyadic, hdiv, hdouble, hshift⟩

/-- **Pillar 2.2a — Exact Finite Abel Partial Summation for Logarithmic Weight:**
For EVERY predicate `P` (`[DecidablePred P]`) and EVERY `N ≥ 1`:
`logWeight P N = A(N) / N + ∑_{n=1}^{N-1} A(n) / (n * (n + 1))`,
where `A(n) = ((Finset.Icc 1 n).filter P).card`. -/
theorem abel_partial_summation_logWeight (P : ℕ → Prop) [DecidablePred P] {N : ℕ} (hN : 1 ≤ N) :
    logWeight P N =
      (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) +
      ∑ n ∈ Finset.Icc 1 (N - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  induction k with
  | zero =>
    simp only [zero_add, Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)),
      Finset.sum_empty, add_zero, Nat.cast_one, div_one]
    unfold logWeight
    have hI1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [hI1]
    by_cases h1 : P 1
    · simp [Finset.filter_singleton, h1]
    · simp [Finset.filter_singleton, h1]
  | succ k ih =>
    have hih := ih (by omega)
    simp only [Nat.add_sub_cancel] at hih ⊢
    rw [logWeight_succ_19e, hih]
    have hcard_succ :
        (((Finset.Icc 1 (k + 2)).filter P).card : ℝ) =
          (((Finset.Icc 1 (k + 1)).filter P).card : ℝ) + if P (k + 2) then 1 else 0 := by
      have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
      rw [hsplit, Finset.filter_insert]
      split_ifs with hP
      · rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1),
          Nat.cast_add, Nat.cast_one]
      · simp
    have hsum_succ :
        (∑ n ∈ Finset.Icc 1 (k + 1),
          (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) =
        (∑ n ∈ Finset.Icc 1 k,
          (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) +
        (((Finset.Icc 1 (k + 1)).filter P).card : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      conv_lhs => rw [hsplit, Finset.sum_insert hnotmem, add_comm]
    rw [hcard_succ, hsum_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk12 : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hk12]
    split_ifs <;> field_simp [hk1, hk2] <;> push_cast <;> ring

/-- **Pillar 2.2b Flagship — Natural Density `0` Implies Logarithmic Density `0`:**
Via exact finite Abel partial summation (`abel_partial_summation_logWeight`), every predicate `P`
with `HasNatDensityZero P` automatically satisfies `HasLogDensityZero P`. -/
theorem natural_density_zero_implies_log_density_zero (P : ℕ → Prop) [DecidablePred P]
    (hnat : HasNatDensityZero P) :
    HasLogDensityZero P := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hnat (ε / 2) (by positivity)
  set M₁ := max N₁ 1
  have hM₁_pos : 1 ≤ M₁ := le_max_right _ _
  -- Bound the head `n < M₁` by `harmonic M₁`
  set C : ℝ := ε / 2 + harmonic M₁
  obtain ⟨N₂, hN₂⟩ := harmonic_growth_bounds.2.1 ((C + 1) / (ε / 2))
  refine ⟨max M₁ N₂, fun N hN => ?_⟩
  have hN_ge_M₁ : M₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN_ge_M₁
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 1 ≤ N := le_trans hM₁_pos hN_ge_M₁
  rw [abel_partial_summation_logWeight P hN_pos]
  -- Term 1: `A(N) / N < ε / 2`
  have hterm1 : (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < N))]
    exact hN₁ N hN_ge_N₁
  -- Split `Icc 1 (N - 1)` into `Icc 1 (M₁ - 1)` and `Icc M₁ (N - 1)`
  have hdisj : Disjoint (Finset.Icc 1 (M₁ - 1)) (Finset.Icc M₁ (N - 1)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2
    omega
  have hunion : Finset.Icc 1 (N - 1) = Finset.Icc 1 (M₁ - 1) ∪ Finset.Icc M₁ (N - 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]
  -- Head sum `≤ harmonic M₁`
  have hhead :
      (∑ n ∈ Finset.Icc 1 (M₁ - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) ≤ harmonic M₁ := by
    calc ∑ n ∈ Finset.Icc 1 (M₁ - 1),
            (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
        ≤ ∑ n ∈ Finset.Icc 1 (M₁ - 1), (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hcard : (((Finset.Icc 1 n).filter P).card : ℝ) ≤ (n : ℝ) := by
            have hle : ((Finset.Icc 1 n).filter P).card ≤ (Finset.Icc 1 n).card :=
              Finset.card_filter_le _ _
            have hc : (Finset.Icc 1 n).card = n := by simp
            exact_mod_cast hle.trans_eq hc
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith
      _ = harmonic (M₁ - 1) := rfl
      _ ≤ harmonic M₁ := harmonic_mono_19e (Nat.sub_le M₁ 1)
  -- Tail sum `≤ (ε / 2) * harmonic N`
  have htail :
      (∑ n ∈ Finset.Icc M₁ (N - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) ≤
      (ε / 2) * harmonic N := by
    calc ∑ n ∈ Finset.Icc M₁ (N - 1),
            (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
        ≤ ∑ n ∈ Finset.Icc M₁ (N - 1), (ε / 2) * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn_ge : N₁ ≤ n := le_trans (le_max_left _ _) hn.1
          have hA : (((Finset.Icc 1 n).filter P).card : ℝ) < (ε / 2) * (n : ℝ) := hN₁ n hn_ge
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith
      _ = (ε / 2) * ∑ n ∈ Finset.Icc M₁ (N - 1), (1 : ℝ) / (n : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (ε / 2) * harmonic N := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold harmonic
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro n hn
          simp only [Finset.mem_Icc] at hn ⊢
          omega
  have hH_big : ε / 2 + harmonic M₁ < (ε / 2) * harmonic N := by
    have h1 : (C + 1) / (ε / 2) ≤ harmonic N := hN₂ N hN_ge_N₂
    have h2 : C + 1 ≤ harmonic N * (ε / 2) := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp h1
    dsimp only [C] at h2
    linarith
  linarith

/-- **Pillar 2.3 — Terras (1976) & Full Korec (1994) Exceptional Sets Have Logarithmic Density `0`:**
Directly on frozen `Collatz.iter`, BOTH:
1. The Terras exceptional set `{n : ¬ HasFiniteStoppingTime n}`, and
2. Every Korec exceptional set `{n : ¬ DropsBelowPower p q n}` (`0 < q`, `3 ^ q < 2 ^ (2 * p)`)
satisfy `HasLogDensityZero`! -/
theorem terras_and_korec_log_density_zero :
    (∀ [DecidablePred (fun n => ¬ HasFiniteStoppingTime n)],
      HasLogDensityZero (fun n => ¬ HasFiniteStoppingTime n)) ∧
    (∀ (p q : ℕ), 0 < q → 3 ^ q < 2 ^ (2 * p) →
      ∀ [DecidablePred (fun n => ¬ DropsBelowPower p q n)],
        HasLogDensityZero (fun n => ¬ DropsBelowPower p q n)) := by
  refine ⟨?_, ?_⟩
  · intro inst
    apply natural_density_zero_implies_log_density_zero
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := terras_almost_all_finite_stopping_time hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hEq : ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card =
        terrasBadCount N := by
      unfold terrasBadCount
      congr 1
      ext n
      simp only [Finset.mem_filter]
    rw [hEq]
    exact hN₀ N hN
  · intro p q hq hpq inst
    apply natural_density_zero_implies_log_density_zero
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := korec_almost_all_drop_below_power hq hpq hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hEq : ((Finset.Icc 1 N).filter (fun n => ¬ DropsBelowPower p q n)).card =
        korecBadCount p q N := by
      unfold korecBadCount
      congr 1
      ext n
      simp only [Finset.mem_filter]
    rw [hEq]
    exact hN₀ N hN

/-- **Pillar 2.4 — Exact Multiplicative Dilation Identity & Bidirectional Dilation Invariance:**
For EVERY `c ≥ 1` and EVERY predicate `P` (`[DecidablePred P]`):
1. Exact dilation identity: for EVERY `N : ℕ`,
   `logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) = (1 / (c : ℝ)) * logWeight P N`.
2. Bidirectional dilation invariance (`log_density_dilation_invariance`):
   `HasLogDensityZero P ↔ HasLogDensityZero (fun m => c ∣ m ∧ P (m / c))`. -/
theorem log_density_multiplicative_scaling_invariance {c : ℕ} (hc : 1 ≤ c)
    (P : ℕ → Prop) [DecidablePred P] :
    (∀ N : ℕ,
      logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) = (1 / (c : ℝ)) * logWeight P N) ∧
    (HasLogDensityZero P ↔ HasLogDensityZero (fun m => c ∣ m ∧ P (m / c))) := by
  have hdil : ∀ N : ℕ,
      logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) = (1 / (c : ℝ)) * logWeight P N := by
    intro N
    unfold logWeight
    have hfilt :
        (Finset.Icc 1 (c * N)).filter (fun m => c ∣ m ∧ P (m / c)) =
        ((Finset.Icc 1 N).filter P).image (fun n => c * n) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩, hP⟩
        have hk_div : c * k / c = k := Nat.mul_div_cancel_left k (by omega)
        rw [hk_div] at hP
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hkzero : k = 0 := by omega
          rw [hkzero, mul_zero] at h1
          omega
        have hk2 : k ≤ N := Nat.le_of_mul_le_mul_left h2 (by omega)
        exact ⟨k, ⟨⟨hk1, hk2⟩, hP⟩, rfl⟩
      · rintro ⟨n, ⟨⟨h1, h2⟩, hP⟩, rfl⟩
        refine ⟨⟨?_, Nat.mul_le_mul_left c h2⟩, dvd_mul_right c n, ?_⟩
        · exact Nat.mul_pos (by omega) (by omega)
        · rwa [Nat.mul_div_cancel_left n (by omega)]
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    rw [one_div_mul_one_div]
  have hiff : HasLogDensityZero P ↔ HasLogDensityZero (fun m => c ∣ m ∧ P (m / c)) := by
    constructor
    · intro hP ε hε
      obtain ⟨N₁, hN₁⟩ := hP (ε / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := harmonic_growth_bounds.2.1 2
      refine ⟨max (c * N₁) (max N₂ 1), fun M hM => ?_⟩
      set N := M / c
      have hM_le : M ≤ c * (N + 1) := by
        have hdiv : c * N + M % c = M := Nat.div_add_mod M c
        have hmod : M % c < c := Nat.mod_lt M (by omega : 0 < c)
        rw [Nat.mul_add, mul_one]; omega
      have hN1_ge : N₁ ≤ N + 1 := by
        have hM_ge : c * N₁ ≤ M := le_trans (le_max_left _ _) hM
        have : N₁ ≤ M / c := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
        omega
      have hN1_le : N + 1 ≤ M + 1 := by
        have : M / c ≤ M := Nat.div_le_self M c
        omega
      have hM_pos : 1 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
      have hH_M : 2 ≤ harmonic M := hN₂ M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM))
      have hH_le : harmonic (N + 1) ≤ harmonic M + 1 := by
        calc harmonic (N + 1) ≤ harmonic (M + 1) := harmonic_mono_19e hN1_le
          _ = harmonic M + (1 : ℝ) / ((M + 1 : ℕ) : ℝ) := harmonic_succ_19e M
          _ ≤ harmonic M + 1 := by
              have : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
                rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ M + 1)
              linarith
      have hc_inv : (1 / (c : ℝ)) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < c))]
        exact_mod_cast hc
      have h1 : logWeight (fun m => c ∣ m ∧ P (m / c)) M ≤
          (1 / (c : ℝ)) * logWeight P (N + 1) := by
        rw [← hdil (N + 1)]
        exact logWeight_mono_19e _ hM_le
      have h2 : logWeight P (N + 1) < (ε / 2) * harmonic (N + 1) := hN₁ (N + 1) hN1_ge
      have h3 : (1 / (c : ℝ)) * logWeight P (N + 1) ≤ (ε / 2) * harmonic (N + 1) := by
        have hlw_nonneg : 0 ≤ logWeight P (N + 1) := by
          unfold logWeight; exact Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
      nlinarith
    · intro hQ ε hε
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      obtain ⟨M₁, hM₁⟩ := hQ (ε / (2 * (c : ℝ))) (by positivity)
      obtain ⟨M₂, hM₂⟩ := harmonic_growth_bounds.2.1 (harmonic c + 1)
      refine ⟨max M₁ (max M₂ 1), fun N hN => ?_⟩
      have hN_ge_M₁ : M₁ ≤ N := le_trans (le_max_left _ _) hN
      have hcN_ge : M₁ ≤ c * N := le_trans hN_ge_M₁ (Nat.le_mul_of_pos_left N (by omega))
      have hH_N : harmonic c + 1 ≤ harmonic N :=
        hM₂ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
      have hshift : harmonic (c * N) ≤ harmonic N + harmonic c := by
        have := harmonic_growth_bounds.2.2.2 c N hc
        linarith
      have h1 : logWeight P N = (c : ℝ) * logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) := by
        rw [hdil N]
        field_simp [ne_of_gt hc_pos]
      have h2 : logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) <
          (ε / (2 * (c : ℝ))) * harmonic (c * N) := hM₁ (c * N) hcN_ge
      have h3 : (c : ℝ) * ((ε / (2 * (c : ℝ))) * harmonic (c * N)) =
          (ε / 2) * harmonic (c * N) := by
        field_simp [ne_of_gt hc_pos]
      have h4 : logWeight P N < (ε / 2) * harmonic (c * N) := by
        rw [h1, ← h3]
        exact mul_lt_mul_of_pos_left h2 hc_pos
      nlinarith
  exact ⟨hdil, hiff⟩

/-- **Pillar 2.5a — Even Preimage Stability of Logarithmic Density `0`:**
If `HasLogDensityZero P`, then `HasLogDensityZero (fun m => m % 2 = 0 ∧ P (m / 2))`. -/
theorem log_density_zero_even_preimage (P : ℕ → Prop) [DecidablePred P]
    (hP : HasLogDensityZero P) :
    HasLogDensityZero (fun m => m % 2 = 0 ∧ P (m / 2)) := by
  have h2 := (log_density_multiplicative_scaling_invariance (c := 2) (by decide) P).2.mp hP
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h2 ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have hEq : logWeight (fun m => m % 2 = 0 ∧ P (m / 2)) N =
      logWeight (fun m => 2 ∣ m ∧ P (m / 2)) N := by
    unfold logWeight
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
  rw [hEq]
  exact hN₀ N hN

private theorem logWeight_odd_collatz_preimage_le_19e (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    logWeight (fun n => n % 2 = 1 ∧ P (3 * n + 1)) N ≤ 4 * logWeight P (3 * N + 1) := by
  unfold logWeight
  have hsub :
      ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P (3 * n + 1))).image (fun n : ℕ => 3 * n + 1) ⊆
      (Finset.Icc 1 (3 * N + 1)).filter P := by
    intro m hm
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨n, ⟨⟨h1, h2⟩, _, hP⟩, rfl⟩ := hm
    exact ⟨⟨by omega, by omega⟩, hP⟩
  have hsum_img :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P (3 * n + 1)),
        (1 : ℝ) / ((3 * n + 1 : ℕ) : ℝ)) =
      ∑ m ∈ ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P (3 * n + 1))).image
        (fun n : ℕ => 3 * n + 1), (1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P (3 * n + 1)), (1 : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P (3 * n + 1)),
          4 * ((1 : ℝ) / ((3 * n + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have h3_pos : (0 : ℝ) < ((3 * n + 1 : ℕ) : ℝ) := by positivity
        rw [mul_one_div, div_le_div_iff₀ hn_pos h3_pos]
        have hle : 3 * n + 1 ≤ 4 * n := by omega
        have hle_r : ((3 * n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hle
        linarith
    _ = 4 * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P (3 * n + 1)),
          (1 : ℝ) / ((3 * n + 1 : ℕ) : ℝ) := by rw [← Finset.mul_sum]
    _ = 4 * ∑ m ∈ ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P (3 * n + 1))).image
          (fun n : ℕ => 3 * n + 1), (1 : ℝ) / (m : ℝ) := by rw [hsum_img]
    _ ≤ 4 * ∑ m ∈ (Finset.Icc 1 (3 * N + 1)).filter P, (1 : ℝ) / (m : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private theorem hasLogDensityZero_congr_19e {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ n : ℕ, P n ↔ Q n) (hP : HasLogDensityZero P) : HasLogDensityZero Q := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hP ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have hEq : logWeight Q N = logWeight P N := by
    unfold logWeight
    congr 1
    ext n
    simp only [Finset.mem_filter, hiff]
  rw [hEq]
  exact hN₀ N hN

/-- **Pillar 2.5b Flagship — Exact `Collatz.step` & `Collatz.iter` Stability of Logarithmic Density `0`:**
If `HasLogDensityZero P`, then:
1. `HasLogDensityZero (fun n => P (Collatz.step n))`, and
2. By induction, for EVERY `k : ℕ`, `HasLogDensityZero (fun n => P (Collatz.iter k n))`! -/
theorem log_density_zero_collatz_step_preimage (P : ℕ → Prop) [DecidablePred P]
    (hP : HasLogDensityZero P) :
    HasLogDensityZero (fun n => P (Collatz.step n)) ∧
    (∀ k : ℕ, HasLogDensityZero (fun n => P (Collatz.iter k n))) := by
  have hstep : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      HasLogDensityZero Q → HasLogDensityZero (fun n => Q (Collatz.step n)) := by
    intro Q _ hQ ε hε
    obtain ⟨N_ev, hN_ev⟩ := log_density_zero_even_preimage Q hQ (ε / 2) (by positivity)
    obtain ⟨N_odd, hN_odd⟩ := hQ (ε / 16) (by positivity)
    obtain ⟨N_H, hN_H⟩ := harmonic_growth_bounds.2.1 (harmonic 4 + 1)
    refine ⟨max N_ev (max N_odd (max N_H 1)), fun N hN => ?_⟩
    have hN_ev_le : N_ev ≤ N := le_trans (le_max_left _ _) hN
    have hN_odd_le : N_odd ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have hN_H_le : N_H ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    have hN_pos : 1 ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    -- Split `logWeight (Q ∘ step) N` into even and odd parts
    have hsplit : logWeight (fun n => Q (Collatz.step n)) N =
        logWeight (fun n => n % 2 = 0 ∧ Q (n / 2)) N +
        logWeight (fun n => n % 2 = 1 ∧ Q (3 * n + 1)) N := by
      unfold logWeight
      have hdisj : Disjoint
          ((Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ Q (n / 2)))
          ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ Q (3 * n + 1))) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_filter] at hn1 hn2
        omega
      have hunion :
          (Finset.Icc 1 N).filter (fun n => Q (Collatz.step n)) =
          (Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ Q (n / 2)) ∪
          (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ Q (3 * n + 1)) := by
        ext n
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Collatz.step]
        rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
        · simp [hev]
        · simp [hodd]
      rw [hunion, Finset.sum_union hdisj]
    have hev_lt : logWeight (fun n => n % 2 = 0 ∧ Q (n / 2)) N < (ε / 2) * harmonic N :=
      hN_ev N hN_ev_le
    have h3N1_ge : N_odd ≤ 3 * N + 1 := by omega
    have hodd_lt : logWeight (fun n => n % 2 = 1 ∧ Q (3 * n + 1)) N < (ε / 2) * harmonic N := by
      have h1 := logWeight_odd_collatz_preimage_le_19e Q N
      have h2 := hN_odd (3 * N + 1) h3N1_ge
      have h3 : harmonic (3 * N + 1) ≤ harmonic N + harmonic 4 := by
        have hle : 3 * N + 1 ≤ 4 * N := by omega
        have hm := harmonic_mono_19e hle
        have hs := harmonic_growth_bounds.2.2.2 4 N (by decide)
        linarith
      have h4 : harmonic 4 + 1 ≤ harmonic N := hN_H N hN_H_le
      nlinarith
    rw [hsplit]
    linarith
  refine ⟨hstep P hP, ?_⟩
  intro k
  induction k with
  | zero =>
    exact hasLogDensityZero_congr_19e (fun n => by simp [Collatz.iter]) hP
  | succ k ih =>
    exact hasLogDensityZero_congr_19e (fun n => by simp [Collatz.iter])
      (hstep (fun m => P (Collatz.iter k m)) ih)

end Pillar2LogarithmicDensity

end Collatz.Wave19.TaoSyracuseMarkovAndLogDensity

/-! ### Exhaustive Axiom Audit for Every Public Theorem in Wave 19E -/

#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.syr_mod_three_pow_forgetful
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.two_pow_ord3_modEq
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.syr_markov_stochastic
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.tao_syracuse_markov_m_step_mixing
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.tao_stationary_measure_mod_3_and_9_explicit
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.syracuse_odd_density_converges_to_tao_mu
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.syracuse_one_step_two_thirds_mod_three
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.five_n_plus_one_stationary_measure_mod_5
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.harmonic_growth_bounds
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.abel_partial_summation_logWeight
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.natural_density_zero_implies_log_density_zero
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.terras_and_korec_log_density_zero
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.log_density_multiplicative_scaling_invariance
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.log_density_zero_even_preimage
#print axioms Collatz.Wave19.TaoSyracuseMarkovAndLogDensity.log_density_zero_collatz_step_preimage
