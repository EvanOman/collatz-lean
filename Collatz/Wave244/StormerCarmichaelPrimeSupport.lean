import Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic

/-!
# Wave 244 — Self-Contained Elementary Størmer–Carmichael Prime-Support Theorem for `3x ± 1` Cycles

This standalone module (`Collatz/Wave244/StormerCarmichaelPrimeSupport.lean`) formalizes the
self-contained elementary Størmer–Carmichael prime-support theorem for nontrivial `3x ± 1` cycles
and anchors it directly to frozen `Collatz.Statement` (`Collatz.iter`), with **zero external
hypotheses, zero Baker/Tao/Subspace black boxes, zero custom axioms, and 100% kernel-verified
proofs**.

## Main Kernel-Verified Theorems

1. **`lemma_pell_lucas_primitive_prime_divisor`:**
   For every integer `Z₁ ≥ 2` and every `k ≥ 4` with `¬ 3 ∣ k`, the Pell-type Lucas sequence
   `pellU Z₁ k` (`U₀ = 0`, `U₁ = 1`, `U_{k+2} = 2 Z₁ U_{k+1} - U_k`) has a primitive prime
   divisor `p` (`Nat.Prime p`, `(p : ℤ) ∣ pellU Z₁ k`, `¬ (p : ℤ) ∣ 4 * (Z₁^2 - 1)`, and
   `∀ m, 1 ≤ m → m < k → ¬ (p : ℤ) ∣ pellU Z₁ m`).

2. **`pell_solutions_are_powers`:**
   For every squarefree `D > 1`, there exists a fundamental solution `(Z₁, Y₁)` of
   `Z^2 - D Y^2 = 1` (`Z₁ ≥ 2`, `Y₁ ≥ 1`) such that every positive solution `(Z, Y)` satisfies
   `Z = pellZ Z₁ k` and `Y = Y₁ * pellU Z₁ k` for some `k ≥ 1`.

3. **`theorem_minus_one_forbids_even_Z1`:**
   Exact `d = +1` vs. `d = -1` Pell asymmetry: for `d = -1`, no Pell discriminant `D` divisible
   by `3` with even `Z₁` can ever produce a solution `Z_k ≡ 5 (mod 12)`.

4. **`theorem_stormer_carmichael_cycle_prime_support` & `theorem_pell_F2_rank_bound`:**
   For every nontrivial `3x ± 1` cycle (`K ≥ 2`, pairwise distinct odd `x_0, ..., x_{K-1}`),
   letting `P := (∏ j, x_j).primeFactors` and `ω := P.card`:
   - every `p ∈ P` satisfies `Nat.Prime p ∧ 5 ≤ p`,
   - `K ≤ (ω + 2) * (2 ^ ω - 1)`, and
   - if the `𝔽₂`-span of the squarefree odd-prime discriminant vectors `{e_j + e_{j+1}}` has
     cardinality `≤ 2 ^ R`, then `K ≤ 2 * (ω + 1) * 2 ^ R`.

5. **`theorem_unconditional_frozen_cycle_prime_support_ge_14` (100% Unconditional):**
   Anchored directly to frozen `Collatz.iter` via `unconditional_frozen_cycle_length_ge_492531`
   (`K ≥ 190,537`), every nontrivial periodic orbit of frozen `Collatz.iter` satisfies:
   - `14 ≤ ω` (at least `14` distinct primes `≥ 5` divide its odd elements),
   - `∃ p ≥ 53` prime dividing an odd orbit element, and
   - `5,431,526,412,865,007,455 ≤ rad` (`> 2^62`).

6. **`theorem_barina_cycle_prime_support_ge_32` (`RawFloor 71` / `K ≥ 72,057,431,991`):**
   Under `RawFloor 71` (via `eliahou_hercher_barina_cycle_length_ge_186_billion`), and also in
   abstract `72,057,431,991 ≤ K` form (`theorem_cycle_prime_support_ge_32_of_K_ge`), every
   nontrivial cycle satisfies:
   - `32 ≤ ω`,
   - `∃ p ≥ 139` prime dividing an odd orbit element, and
   - `1,669,107,775,099,865,011,251,538,855,274,990,009,561,055,775,533,405,515 ≤ rad`
     (`≥ 1.669 × 10^54 > 2^180`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave244.StormerCarmichaelPrimeSupport

open Collatz
open Collatz.Theory
open Collatz.Wave15D
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open ArithmeticFunction

/-! ## Section 1: Pell Lucas Sequences `pellZ`, `pellU`, `pellV` & `ℤ[√(Z₁² - 1)]` Algebra -/

/-- Companion Chebyshev-T Pell sequence `Z_k(Z₁)`: `Z₀ = 1`, `Z₁ = Z₁`,
`Z_{k+2} = 2 Z₁ Z_{k+1} - Z_k`. -/
def pellZ (Z₁ : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => Z₁
  | k + 2 => 2 * Z₁ * pellZ Z₁ (k + 1) - pellZ Z₁ k

/-- Pell-type Lucas sequence `U_k(Z₁)`: `U₀ = 0`, `U₁ = 1`,
`U_{k+2} = 2 Z₁ U_{k+1} - U_k`. -/
def pellU (Z₁ : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * Z₁ * pellU Z₁ (k + 1) - pellU Z₁ k

/-- Companion Lucas sequence `V_k(Z₁)`: `V₀ = 2`, `V₁ = 2 Z₁`,
`V_{k+2} = 2 Z₁ V_{k+1} - V_k`. -/
def pellV (Z₁ : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => 2 * Z₁
  | k + 2 => 2 * Z₁ * pellV Z₁ (k + 1) - pellV Z₁ k

lemma pellV_eq_two_mul_pellZ (Z₁ : ℤ) : ∀ k : ℕ, pellV Z₁ k = 2 * pellZ Z₁ k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [pellV, pellZ, pellV_eq_two_mul_pellZ Z₁ (k + 1), pellV_eq_two_mul_pellZ Z₁ k]
    ring

lemma pellZ_pellU_succ (Z₁ : ℤ) : ∀ k : ℕ,
    pellZ Z₁ (k + 1) = Z₁ * pellZ Z₁ k + (Z₁ ^ 2 - 1) * pellU Z₁ k ∧
    pellU Z₁ (k + 1) = pellZ Z₁ k + Z₁ * pellU Z₁ k
  | 0 => by simp [pellZ, pellU]
  | k + 1 => by
    obtain ⟨hZ, hU⟩ := pellZ_pellU_succ Z₁ k
    constructor
    · simp only [pellZ]
      linear_combination Z₁ * hZ - (Z₁ ^ 2 - 1) * hU
    · simp only [pellU]
      linear_combination -hZ + Z₁ * hU

lemma pellZ_succ (Z₁ : ℤ) (k : ℕ) :
    pellZ Z₁ (k + 1) = Z₁ * pellZ Z₁ k + (Z₁ ^ 2 - 1) * pellU Z₁ k :=
  (pellZ_pellU_succ Z₁ k).1

lemma pellU_succ (Z₁ : ℤ) (k : ℕ) :
    pellU Z₁ (k + 1) = pellZ Z₁ k + Z₁ * pellU Z₁ k :=
  (pellZ_pellU_succ Z₁ k).2

lemma pell_zsqrtd_pow (Z₁ : ℤ) (n : ℕ) :
    (⟨Z₁, 1⟩ : Zsqrtd (Z₁ ^ 2 - 1)) ^ n = ⟨pellZ Z₁ n, pellU Z₁ n⟩ := by
  induction n with
  | zero =>
    apply Zsqrtd.ext <;> simp [pellZ, pellU]
  | succ n ih =>
    have hstep : (⟨Z₁, 1⟩ : Zsqrtd (Z₁ ^ 2 - 1)) ^ (n + 1) =
        (⟨Z₁, 1⟩ : Zsqrtd (Z₁ ^ 2 - 1)) ^ n * ⟨Z₁, 1⟩ := pow_succ _ n
    rw [hstep, ih]
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, pellZ_succ]; ring
    · rw [Zsqrtd.im_mul, pellU_succ]; ring

lemma pell_norm_eq_one (Z₁ : ℤ) (k : ℕ) :
    pellZ Z₁ k ^ 2 - (Z₁ ^ 2 - 1) * pellU Z₁ k ^ 2 = 1 := by
  induction k with
  | zero => simp [pellZ, pellU]
  | succ k ih =>
    rw [pellZ_succ, pellU_succ]
    linear_combination (Z₁ ^ 2 - (Z₁ ^ 2 - 1)) * ih

lemma pellZ_pellU_add (Z₁ : ℤ) (m n : ℕ) :
    pellZ Z₁ (m + n) = pellZ Z₁ m * pellZ Z₁ n + (Z₁ ^ 2 - 1) * pellU Z₁ m * pellU Z₁ n ∧
    pellU Z₁ (m + n) = pellU Z₁ m * pellZ Z₁ n + pellZ Z₁ m * pellU Z₁ n := by
  have h := pell_zsqrtd_pow Z₁ (m + n)
  rw [pow_add, pell_zsqrtd_pow Z₁ m, pell_zsqrtd_pow Z₁ n] at h
  have hre := congrArg Zsqrtd.re h
  have him := congrArg Zsqrtd.im h
  rw [Zsqrtd.re_mul] at hre
  rw [Zsqrtd.im_mul] at him
  exact ⟨by linarith, by linarith⟩

lemma pellZ_add (Z₁ : ℤ) (m n : ℕ) :
    pellZ Z₁ (m + n) = pellZ Z₁ m * pellZ Z₁ n + (Z₁ ^ 2 - 1) * pellU Z₁ m * pellU Z₁ n :=
  (pellZ_pellU_add Z₁ m n).1

lemma pellU_add (Z₁ : ℤ) (m n : ℕ) :
    pellU Z₁ (m + n) = pellU Z₁ m * pellZ Z₁ n + pellZ Z₁ m * pellU Z₁ n :=
  (pellZ_pellU_add Z₁ m n).2

lemma pellZ_two_mul (Z₁ : ℤ) (m : ℕ) :
    pellZ Z₁ (2 * m) = 2 * pellZ Z₁ m ^ 2 - 1 := by
  rw [two_mul, pellZ_add]
  linear_combination -(pell_norm_eq_one Z₁ m)

lemma pellU_two_mul (Z₁ : ℤ) (m : ℕ) :
    pellU Z₁ (2 * m) = 2 * pellZ Z₁ m * pellU Z₁ m := by
  rw [two_mul, pellU_add]; ring

lemma pellU_prev (Z₁ : ℤ) (k : ℕ) :
    pellU Z₁ k = Z₁ * pellU Z₁ (k + 1) - pellZ Z₁ (k + 1) := by
  rw [pellZ_succ, pellU_succ]; ring

lemma pellZ_pellU_mul (Z₁ : ℤ) (m : ℕ) : ∀ n : ℕ,
    pellZ Z₁ (m * n) = pellZ (pellZ Z₁ m) n ∧
    pellU Z₁ (m * n) = pellU Z₁ m * pellU (pellZ Z₁ m) n
  | 0 => by simp [pellZ, pellU]
  | n + 1 => by
    obtain ⟨ihZ, ihU⟩ := pellZ_pellU_mul Z₁ m n
    rw [Nat.mul_succ, pellZ_add, pellU_add, ihZ, ihU, pellZ_succ, pellU_succ]
    have hnorm := pell_norm_eq_one Z₁ m
    constructor
    · linear_combination -pellU (pellZ Z₁ m) n * hnorm
    · ring

lemma pellU_mul (Z₁ : ℤ) (m n : ℕ) :
    pellU Z₁ (m * n) = pellU Z₁ m * pellU (pellZ Z₁ m) n :=
  (pellZ_pellU_mul Z₁ m n).2

lemma pellU_dvd_of_dvd (Z₁ : ℤ) {m n : ℕ} (h : m ∣ n) :
    pellU Z₁ m ∣ pellU Z₁ n := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨pellU (pellZ Z₁ m) c, pellU_mul Z₁ m c⟩

lemma pellZ_pos_and_pellU_nonneg {Z₁ : ℤ} (hZ : 2 ≤ Z₁) : ∀ k : ℕ,
    1 ≤ pellZ Z₁ k ∧ 0 ≤ pellU Z₁ k
  | 0 => by simp [pellZ, pellU]
  | k + 1 => by
    obtain ⟨hZk, hUk⟩ := pellZ_pos_and_pellU_nonneg hZ k
    rw [pellZ_succ, pellU_succ]
    have hsq : 0 ≤ Z₁ ^ 2 - 1 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩

lemma pellU_pos {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {k : ℕ} (hk : 1 ≤ k) :
    0 < pellU Z₁ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, pellU_succ]
  obtain ⟨hZm, hUm⟩ := pellZ_pos_and_pellU_nonneg hZ m
  nlinarith

lemma pellU_mod_two (Z₁ : ℤ) : ∀ k : ℕ, pellU Z₁ k % 2 = (k % 2 : ℕ)
  | 0 => by simp [pellU]
  | 1 => by simp [pellU]
  | k + 2 => by
    simp only [pellU]
    have ih := pellU_mod_two Z₁ k
    have hmul : 2 * Z₁ * pellU Z₁ (k + 1) = 2 * (Z₁ * pellU Z₁ (k + 1)) := by ring
    rw [hmul]
    omega

lemma pellZ_mod_two_of_even {Z₁ : ℤ} (hZ : 2 ∣ Z₁) : ∀ k : ℕ,
    pellZ Z₁ k % 2 = if k % 2 = 0 then 1 else 0
  | 0 => by simp [pellZ]
  | 1 => by
    simp only [pellZ]
    obtain ⟨t, rfl⟩ := hZ
    omega
  | k + 2 => by
    simp only [pellZ]
    have ih := pellZ_mod_two_of_even hZ k
    have hmul : 2 * Z₁ * pellZ Z₁ (k + 1) = 2 * (Z₁ * pellZ Z₁ (k + 1)) := by ring
    have hmod : (k + 2) % 2 = k % 2 := by omega
    rw [hmul, hmod]
    split_ifs at ih ⊢ <;> omega

/-- Powers of `⟨0, 1⟩` in `Zsqrtd d`. -/
private lemma zsqrtd_imag_pow (d : ℤ) (k : ℕ) :
    ((⟨0, 1⟩ : Zsqrtd d) ^ k).re = (if k % 2 = 0 then d ^ (k / 2) else 0) ∧
    ((⟨0, 1⟩ : Zsqrtd d) ^ k).im = (if k % 2 = 1 then d ^ (k / 2) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hre, him⟩ := ih
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, hre, him]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp [hk, hk1, hdiv]
    · have hk' : k % 2 = 1 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      simp [hk', hk1, hdiv, pow_succ']

private lemma zsqrtd_real_pow (d a : ℤ) (k : ℕ) :
    (⟨a, 0⟩ : Zsqrtd d) ^ k = ⟨a ^ k, 0⟩ := by
  induction k with
  | zero => apply Zsqrtd.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, pow_succ]; ring
    · rw [Zsqrtd.im_mul]; ring

private lemma zsqrtd_re_sum {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma zsqrtd_im_sum {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma pellZ_pellU_binomial (Z₁ : ℤ) (n : ℕ) :
    pellZ Z₁ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℤ) * Z₁ ^ (n - k) * (if k % 2 = 0 then (Z₁ ^ 2 - 1) ^ (k / 2) else 0) ∧
    pellU Z₁ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℤ) * Z₁ ^ (n - k) * (if k % 2 = 1 then (Z₁ ^ 2 - 1) ^ (k / 2) else 0) := by
  set d₀ : ℤ := Z₁ ^ 2 - 1
  have hsum : (⟨pellZ Z₁ n, pellU Z₁ n⟩ : Zsqrtd d₀) =
      ∑ k ∈ Finset.range (n + 1),
        (⟨0, 1⟩ : Zsqrtd d₀) ^ k * (⟨Z₁, 0⟩ : Zsqrtd d₀) ^ (n - k) * ((n.choose k : ℕ) : Zsqrtd d₀) := by
    rw [← pell_zsqrtd_pow Z₁ n]
    have hsplit : (⟨Z₁, 1⟩ : Zsqrtd d₀) = (⟨0, 1⟩ : Zsqrtd d₀) + ⟨Z₁, 0⟩ := by
      apply Zsqrtd.ext <;> simp
    rw [hsplit, add_pow]
  have hterm : ∀ k : ℕ,
      (((⟨0, 1⟩ : Zsqrtd d₀) ^ k * (⟨Z₁, 0⟩ : Zsqrtd d₀) ^ (n - k) * ((n.choose k : ℕ) : Zsqrtd d₀)).re =
        (n.choose k : ℤ) * Z₁ ^ (n - k) * (if k % 2 = 0 then d₀ ^ (k / 2) else 0)) ∧
      (((⟨0, 1⟩ : Zsqrtd d₀) ^ k * (⟨Z₁, 0⟩ : Zsqrtd d₀) ^ (n - k) * ((n.choose k : ℕ) : Zsqrtd d₀)).im =
        (n.choose k : ℤ) * Z₁ ^ (n - k) * (if k % 2 = 1 then d₀ ^ (k / 2) else 0)) := by
    intro k
    rw [zsqrtd_real_pow]
    have hnat : ((n.choose k : ℕ) : Zsqrtd d₀) = ⟨(n.choose k : ℤ), 0⟩ := by
      apply Zsqrtd.ext <;> simp
    rw [hnat]
    obtain ⟨hre, him⟩ := zsqrtd_imag_pow d₀ k
    constructor
    · rw [Zsqrtd.re_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, hre]; ring
    · rw [Zsqrtd.im_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, him]; ring
  constructor
  · have h := congrArg Zsqrtd.re hsum
    rw [zsqrtd_re_sum] at h
    exact h.trans (Finset.sum_congr rfl fun k _ => (hterm k).1)
  · have h := congrArg Zsqrtd.im hsum
    rw [zsqrtd_im_sum] at h
    exact h.trans (Finset.sum_congr rfl fun k _ => (hterm k).2)

/-! ## Section 2: Rank of Apparition, Exact LTE for `pellU`, & Primitive Prime Divisor Lemma -/

private lemma pellZ_prime_mod (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    (p : ℤ) ∣ pellZ Z₁ p - Z₁ ^ p := by
  rw [(pellZ_pellU_binomial Z₁ p).1, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.zero_mod,
    ↓reduceIte, Nat.zero_div, pow_zero, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  by_cases hlast : k + 1 = p
  · rw [hlast, ite_eq_right (by omega : p % 2 ≠ 0), mul_zero]
    exact dvd_zero _
  · have hch : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
    have hchZ : (p : ℤ) ∣ (p.choose (k + 1) : ℤ) := Int.ofNat_dvd.mpr hch
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hchZ _) _

private lemma pellU_prime_mod (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    (p : ℤ) ∣ pellU Z₁ p - (Z₁ ^ 2 - 1) ^ ((p - 1) / 2) := by
  rw [(pellZ_pellU_binomial Z₁ p).2, Finset.sum_range_succ]
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, hp_odd, ↓reduceIte,
    hdiv, add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hch : p ∣ p.choose k := hp.dvd_choose_self hk0 hk
    have hchZ : (p : ℤ) ∣ (p.choose k : ℤ) := Int.ofNat_dvd.mpr hch
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hchZ _) _

private lemma pellU_mod_of_dvd_disc (Z₁ : ℤ) {p : ℕ} (hd : (p : ℤ) ∣ Z₁ ^ 2 - 1) {n : ℕ} (hn : 1 ≤ n) :
    (p : ℤ) ∣ pellU Z₁ n - (n : ℤ) * Z₁ ^ (n - 1) := by
  rw [(pellZ_pellU_binomial Z₁ n).2, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.zero_mod, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
  set m := n - 1
  have hnm : n = m + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range n,
      (n.choose (k + 1) : ℤ) * Z₁ ^ (n - (k + 1)) *
        (if (k + 1) % 2 = 1 then (Z₁ ^ 2 - 1) ^ ((k + 1) / 2) else 0) =
      (∑ k ∈ Finset.range m,
        (n.choose (k + 2) : ℤ) * Z₁ ^ (n - (k + 2)) *
          (if (k + 2) % 2 = 1 then (Z₁ ^ 2 - 1) ^ ((k + 2) / 2) else 0)) +
      (n : ℤ) * Z₁ ^ (n - 1) := by
    conv_lhs => rw [hnm]
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.choose_one_right, show (1 : ℕ) % 2 = 1 by decide, ↓reduceIte,
      show (1 : ℕ) / 2 = 0 by decide, pow_zero, mul_one, ← hnm]
  rw [hsplit, add_sub_cancel_right]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs with hodd
  · have hne : (k + 2) / 2 ≠ 0 := by omega
    have hpow : (p : ℤ) ∣ (Z₁ ^ 2 - 1) ^ ((k + 2) / 2) :=
      dvd_trans hd (dvd_pow_self (Z₁ ^ 2 - 1) hne)
    exact dvd_mul_of_dvd_right hpow _
  · exact dvd_mul_of_dvd_right (dvd_zero _) _

private lemma pellU_prime_mod_sq (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hd : (p : ℤ) ∣ Z₁ ^ 2 - 1) (hsq : (p : ℤ) ^ 2 ∣ (Z₁ ^ 2 - 1) ^ ((p - 1) / 2)) :
    (p : ℤ) ^ 2 ∣ pellU Z₁ p - (p : ℤ) * Z₁ ^ (p - 1) := by
  rw [(pellZ_pellU_binomial Z₁ p).2, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.zero_mod, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
  have hp1 : 1 ≤ p := hp.one_le
  set m := p - 1
  have hm : p = m + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range p,
      (p.choose (k + 1) : ℤ) * Z₁ ^ (p - (k + 1)) *
        (if (k + 1) % 2 = 1 then (Z₁ ^ 2 - 1) ^ ((k + 1) / 2) else 0) =
      (∑ k ∈ Finset.range m,
        (p.choose (k + 2) : ℤ) * Z₁ ^ (p - (k + 2)) *
          (if (k + 2) % 2 = 1 then (Z₁ ^ 2 - 1) ^ ((k + 2) / 2) else 0)) +
      (p : ℤ) * Z₁ ^ (p - 1) := by
    conv_lhs => rw [hm]
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.choose_one_right, show (1 : ℕ) % 2 = 1 by decide, ↓reduceIte,
      show (1 : ℕ) / 2 = 0 by decide, pow_zero, mul_one, ← hm]
  rw [hsplit, add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  split_ifs with hodd
  · by_cases hlast : k + 2 = p
    · rw [hlast, Nat.choose_self, Nat.sub_self, pow_zero]
      have hdiv : p / 2 = (p - 1) / 2 := by omega
      rw [hdiv]
      simpa using hsq
    · have hch : p ∣ p.choose (k + 2) := hp.dvd_choose_self (by omega) (by omega)
      have hchZ : (p : ℤ) ∣ (p.choose (k + 2) : ℤ) := Int.ofNat_dvd.mpr hch
      have hne : (k + 2) / 2 ≠ 0 := by omega
      have hpow : (p : ℤ) ∣ (Z₁ ^ 2 - 1) ^ ((k + 2) / 2) :=
        dvd_trans hd (dvd_pow_self (Z₁ ^ 2 - 1) hne)
      rw [sq]
      refine dvd_trans (mul_dvd_mul hchZ hpow) ⟨Z₁ ^ (p - (k + 2)), ?_⟩
      ring
  · exact dvd_mul_of_dvd_right (dvd_zero _) _

private lemma pellU_gcd_dvd (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    ∀ m n : ℕ, (p : ℤ) ∣ pellU Z₁ m → (p : ℤ) ∣ pellU Z₁ n → (p : ℤ) ∣ pellU Z₁ (Nat.gcd m n) := by
  have hstep_sub : ∀ a b : ℕ, a ≤ b → (p : ℤ) ∣ pellU Z₁ a → (p : ℤ) ∣ pellU Z₁ b →
      (p : ℤ) ∣ pellU Z₁ (b - a) := by
    intro a b hab ha hb
    have hadd := pellU_add Z₁ a (b - a)
    rw [Nat.add_sub_cancel' hab] at hadd
    have hZ_not : ¬ (p : ℤ) ∣ pellZ Z₁ a := by
      intro hZ
      have h1 : (p : ℤ) ∣ 1 := by
        rw [← pell_norm_eq_one Z₁ a]
        exact dvd_sub (dvd_pow hZ (by decide)) (dvd_mul_of_dvd_right (dvd_pow ha (by decide)) _)
      exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
    have hmul : (p : ℤ) ∣ pellZ Z₁ a * pellU Z₁ (b - a) := by
      have : pellZ Z₁ a * pellU Z₁ (b - a) = pellU Z₁ b - pellU Z₁ a * pellZ Z₁ (b - a) := by
        linarith
      rw [this]
      exact dvd_sub hb (dvd_mul_of_dvd_left ha _)
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) |>.dvd_or_dvd hmul).resolve_left hZ_not
  intro m n
  induction hsum : m + n using Nat.strong_induction_on generalizing m n with
  | ind s ih =>
    intro hm hn
    by_cases hm0 : m = 0
    · subst hm0; simpa using hn
    by_cases hn0 : n = 0
    · subst hn0; simpa using hm
    by_cases hle : m ≤ n
    · have hsub := hstep_sub m n hle hm hn
      have hgcd : Nat.gcd m n = Nat.gcd m (n - m) := by
        conv_lhs => rw [← Nat.sub_add_cancel hle, Nat.gcd_add_self_right]
      rw [hgcd]
      exact ih (m + (n - m)) (by omega) m (n - m) rfl hm hsub
    · have hle' : n ≤ m := by omega
      have hsub := hstep_sub n m hle' hn hm
      have hgcd : Nat.gcd m n = Nat.gcd (m - n) n := by
        conv_lhs => rw [← Nat.sub_add_cancel hle', Nat.gcd_add_self_left]
      rw [hgcd]
      exact ih ((m - n) + n) (by omega) (m - n) n rfl hsub hn

private lemma int_prime_dvd_pow_sub_self {p : ℕ} (hp : Nat.Prime p) (a : ℤ) :
    (p : ℤ) ∣ a ^ p - a := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

private lemma int_prime_dvd_pow_sub_one {p : ℕ} (hp : Nat.Prime p) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : (p : ℤ) ∣ a ^ (p - 1) - 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hne : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]

private lemma pellU_rank_exists_and_bound (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    ∃ r : ℕ, 1 ≤ r ∧ (p : ℤ) ∣ pellU Z₁ r ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → q ≤ p) ∧
      (p = 2 → r = 2) ∧
      (p % 2 = 1 → (p : ℤ) ∣ Z₁ ^ 2 - 1 → r = p) := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨2, by decide, ?_, ?_, fun _ => rfl, fun h => by omega⟩
    · simp [pellU]
    · intro q _ hd; exact Nat.le_of_dvd (by decide) hd
  · have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    by_cases hd : (p : ℤ) ∣ Z₁ ^ 2 - 1
    · refine ⟨p, hp.one_le, ?_, fun q _ hq => Nat.le_of_dvd hp.pos hq, fun h => absurd h hp2,
        fun _ _ => rfl⟩
      have hmod := pellU_mod_of_dvd_disc Z₁ hd hp.one_le
      have hmul : (p : ℤ) ∣ (p : ℤ) * Z₁ ^ (p - 1) := dvd_mul_right _ _
      simpa using dvd_add hmod hmul
    · have hZp : (p : ℤ) ∣ pellZ Z₁ p - Z₁ := by
        have h1 := pellZ_prime_mod Z₁ hp hp_odd
        have h2 := int_prime_dvd_pow_sub_self hp Z₁
        simpa [sub_add_sub_cancel] using dvd_add h1 h2
      set eps : ℤ := (Z₁ ^ 2 - 1) ^ ((p - 1) / 2)
      have hUp : (p : ℤ) ∣ pellU Z₁ p - eps := pellU_prime_mod Z₁ hp hp_odd
      have heps2 : (p : ℤ) ∣ eps ^ 2 - 1 := by
        have hpow : eps ^ 2 = (Z₁ ^ 2 - 1) ^ (p - 1) := by
          dsimp only [eps]
          rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
        rw [hpow]
        exact int_prime_dvd_pow_sub_one hp hd
      have hfac : eps ^ 2 - 1 = (eps - 1) * (eps + 1) := by ring
      rw [hfac] at heps2
      have hprimeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      rcases hprimeZ.dvd_or_dvd heps2 with hminus | hplus
      · have hUpm1 : (p : ℤ) ∣ pellU Z₁ (p - 1) := by
          have hprev := pellU_prev Z₁ (p - 1)
          rw [Nat.sub_add_cancel hp.one_le] at hprev
          rw [hprev]
          have hrew : Z₁ * pellU Z₁ p - pellZ Z₁ p =
              Z₁ * (pellU Z₁ p - eps) - (pellZ Z₁ p - Z₁) + Z₁ * (eps - 1) := by ring
          rw [hrew]
          exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hUp Z₁) hZp) (dvd_mul_of_dvd_right hminus Z₁)
        refine ⟨p - 1, by have := hp.two_le; omega, hUpm1, ?_, fun h => absurd h hp2,
          fun _ hd' => absurd hd' hd⟩
        intro q _ hq
        have := Nat.le_of_dvd (by have := hp.two_le; omega) hq
        omega
      · have hUpp1 : (p : ℤ) ∣ pellU Z₁ (p + 1) := by
          rw [pellU_succ]
          have hrew : pellZ Z₁ p + Z₁ * pellU Z₁ p =
              (pellZ Z₁ p - Z₁) + Z₁ * (pellU Z₁ p - eps) + Z₁ * (eps + 1) := by ring
          rw [hrew]
          exact dvd_add (dvd_add hZp (dvd_mul_of_dvd_right hUp Z₁)) (dvd_mul_of_dvd_right hplus Z₁)
        refine ⟨p + 1, by omega, hUpp1, ?_, fun h => absurd h hp2, fun _ hd' => absurd hd' hd⟩
        intro q hq hq_dvd
        by_cases hq2 : q = 2
        · subst hq2; exact hp.two_le
        · have hcop : Nat.Coprime 2 q := by
            have hq_odd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
            exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hq_odd)
          have hev : p + 1 = 2 * ((p + 1) / 2) := by omega
          rw [hev] at hq_dvd
          have hq_half : q ∣ (p + 1) / 2 := hcop.symm.dvd_of_dvd_mul_left hq_dvd
          have hle := Nat.le_of_dvd (by omega) hq_half
          omega

/-- Rank of apparition `r(p) = min { m ≥ 1 : p ∣ U_m(Z₁) }` for a prime `p`. -/
def pellRank (Z₁ : ℤ) (p : ℕ) (hp : Nat.Prime p) : ℕ :=
  Nat.find (show ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) ∣ pellU Z₁ m from
    let ⟨r, hr1, hrd, _⟩ := pellU_rank_exists_and_bound Z₁ hp
    ⟨r, hr1, hrd⟩)

lemma pellRank_pos (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) : 1 ≤ pellRank Z₁ p hp :=
  (Nat.find_spec (show ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) ∣ pellU Z₁ m from
    let ⟨r, hr1, hrd, _⟩ := pellU_rank_exists_and_bound Z₁ hp
    ⟨r, hr1, hrd⟩)).1

lemma pellRank_dvd_pellU (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    (p : ℤ) ∣ pellU Z₁ (pellRank Z₁ p hp) :=
  (Nat.find_spec (show ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) ∣ pellU Z₁ m from
    let ⟨r, hr1, hrd, _⟩ := pellU_rank_exists_and_bound Z₁ hp
    ⟨r, hr1, hrd⟩)).2

lemma pellRank_min (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) {m : ℕ}
    (hm : 1 ≤ m) (hd : (p : ℤ) ∣ pellU Z₁ m) : pellRank Z₁ p hp ≤ m :=
  Nat.find_min' _ ⟨hm, hd⟩

lemma pellU_dvd_iff_rank_dvd (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    (p : ℤ) ∣ pellU Z₁ m ↔ pellRank Z₁ p hp ∣ m := by
  constructor
  · intro hm
    by_cases hm0 : m = 0
    · subst hm0; exact dvd_zero _
    have hgcd := pellU_gcd_dvd Z₁ hp (pellRank Z₁ p hp) m (pellRank_dvd_pellU Z₁ hp) hm
    have hpos : 1 ≤ Nat.gcd (pellRank Z₁ p hp) m :=
      Nat.pos_of_ne_zero (by intro h; have := Nat.gcd_eq_zero_iff.mp h; omega)
    have hle1 := pellRank_min Z₁ hp hpos hgcd
    have hle2 := Nat.le_of_dvd (pellRank_pos Z₁ hp) (Nat.gcd_dvd_left (pellRank Z₁ p hp) m)
    have heq : Nat.gcd (pellRank Z₁ p hp) m = pellRank Z₁ p hp := le_antisymm hle2 hle1
    rw [← heq]
    exact Nat.gcd_dvd_right _ _
  · intro hd
    exact dvd_trans (pellRank_dvd_pellU Z₁ hp) (pellU_dvd_of_dvd Z₁ hd)

lemma pellRank_two (Z₁ : ℤ) : pellRank Z₁ 2 Nat.prime_two = 2 := by
  apply le_antisymm
  · exact pellRank_min Z₁ Nat.prime_two (by decide) (by simp [pellU])
  · have hpos := pellRank_pos Z₁ Nat.prime_two
    have hd := pellRank_dvd_pellU Z₁ Nat.prime_two
    by_contra hlt
    have h1 : pellRank Z₁ 2 Nat.prime_two = 1 := by omega
    rw [h1, pellU] at hd
    omega

lemma pellRank_of_odd_dvd_disc (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hd : (p : ℤ) ∣ Z₁ ^ 2 - 1) : pellRank Z₁ p hp = p := by
  obtain ⟨r, hr1, hrd, _, _, hreq⟩ := pellU_rank_exists_and_bound Z₁ hp
  have hrp : r = p := hreq hp_odd hd
  rw [hrp] at hr1 hrd
  apply le_antisymm
  · exact pellRank_min Z₁ hp hr1 hrd
  · have hpos := pellRank_pos Z₁ hp
    have hdU := pellRank_dvd_pellU Z₁ hp
    have hmod := pellU_mod_of_dvd_disc Z₁ hd hpos
    have hmul : (p : ℤ) ∣ (pellRank Z₁ p hp : ℤ) * Z₁ ^ (pellRank Z₁ p hp - 1) := by
      simpa using dvd_sub hdU hmod
    have hZ_not : ¬ (p : ℤ) ∣ Z₁ := by
      intro hZ
      have h1 : (p : ℤ) ∣ 1 := by
        simpa using dvd_sub (dvd_pow hZ (by decide : 2 ≠ 0)) hd
      exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
    have hprimeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hp_dvd_r : (p : ℤ) ∣ (pellRank Z₁ p hp : ℤ) := by
      rcases hprimeZ.dvd_or_dvd hmul with h1 | h2
      · exact h1
      · exact absurd (hprimeZ.dvd_of_dvd_pow h2) hZ_not
    exact Nat.le_of_dvd hpos (Int.ofNat_dvd.mp hp_dvd_r)

lemma pellRank_prime_factors_le (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    ∀ q : ℕ, Nat.Prime q → q ∣ pellRank Z₁ p hp → q ≤ p := by
  obtain ⟨r, _, hrd, hbound, _, _⟩ := pellU_rank_exists_and_bound Z₁ hp
  have hr : pellRank Z₁ p hp ∣ r := (pellU_dvd_iff_rank_dvd Z₁ hp r).mp hrd
  intro q hq hqr
  exact hbound q hq (dvd_trans hqr hr)

/-! ### Exact `p`-Adic Lifting-The-Exponent (LTE) for `pellU` (via `multiplicity`) -/

private lemma multiplicity_natAbs_eq_zero_of_not_dvd {p : ℕ} {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : multiplicity p a.natAbs = 0 :=
  multiplicity_eq_zero_of_not_dvd fun h => ha (Int.ofNat_dvd_left.mpr h)

private lemma multiplicity_natAbs_eq_one_of_dvd_not_sq {p : ℕ} (hp : Nat.Prime p) {a : ℤ}
    (h1 : (p : ℤ) ∣ a) (h2 : ¬ (p : ℤ) ^ 2 ∣ a) : multiplicity p a.natAbs = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have ha0 : a.natAbs ≠ 0 := by
    intro h0
    have := Int.natAbs_eq_zero.mp h0
    rw [this] at h2
    exact h2 (dvd_zero _)
  have hd1 : p ^ 1 ∣ a.natAbs := by simpa using Int.ofNat_dvd_left.mp h1
  have hd2 : ¬ p ^ 2 ∣ a.natAbs := fun h => h2 (by simpa using Int.ofNat_dvd_left.mpr h)
  have hge : 1 ≤ multiplicity p a.natAbs := (multiplicity_dvd_iff_le ha0).mp hd1
  have hlt : ¬ 2 ≤ multiplicity p a.natAbs := fun h => hd2 ((multiplicity_dvd_iff_le ha0).mpr h)
  omega

private lemma multiplicity_pellU_two_lte {Z₁ : ℤ} (hZ : 2 ≤ Z₁) :
    ∀ e : ℕ, 1 ≤ e →
      multiplicity 2 (pellU Z₁ (2 * e)).natAbs =
        multiplicity 2 (pellU Z₁ 2).natAbs + multiplicity 2 e := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_cases hev : 2 ∣ e
    · obtain ⟨e', rfl⟩ := hev
      have he' : 1 ≤ e' := by omega
      have hmul : pellU Z₁ (2 * (2 * e')) = 2 * pellZ Z₁ (2 * e') * pellU Z₁ (2 * e') := by
        rw [pellU_two_mul]
      have hZodd : ¬ (2 : ℤ) ∣ pellZ Z₁ (2 * e') := by
        rw [pellZ_two_mul]
        intro ⟨t, ht⟩
        omega
      have hZ_ne : (pellZ Z₁ (2 * e')).natAbs ≠ 0 := by
        intro h0
        have := Int.natAbs_eq_zero.mp h0
        rw [this] at hZodd
        exact hZodd (dvd_zero _)
      have hU_ne : (pellU Z₁ (2 * e')).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (ne_of_gt (pellU_pos hZ (by omega)))
      have hnatAbs : (pellU Z₁ (2 * (2 * e'))).natAbs =
          2 * (pellZ Z₁ (2 * e')).natAbs * (pellU Z₁ (2 * e')).natAbs := by
        rw [hmul, Int.natAbs_mul, Int.natAbs_mul]; rfl
      rw [hnatAbs, Nat.multiplicity_mul (by positivity) hU_ne,
          Nat.multiplicity_mul (by decide) hZ_ne, Nat.multiplicity_self (by decide),
          multiplicity_natAbs_eq_zero_of_not_dvd hZodd, add_zero,
          ih e' (by omega) he', Nat.multiplicity_mul (by decide) (by omega),
          Nat.multiplicity_self (by decide)]
      omega
    · have hodd : e % 2 = 1 := by omega
      rw [pellU_mul, Int.natAbs_mul]
      have hU2_ne : (pellU Z₁ 2).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (ne_of_gt (pellU_pos hZ (by decide)))
      have hUe_odd : ¬ (2 : ℤ) ∣ pellU (pellZ Z₁ 2) e := by
        have hm := pellU_mod_two (pellZ Z₁ 2) e
        rw [hodd] at hm
        intro ⟨t, ht⟩
        omega
      have hUe_ne : (pellU (pellZ Z₁ 2) e).natAbs ≠ 0 := by
        intro h0
        have := Int.natAbs_eq_zero.mp h0
        rw [this] at hUe_odd
        exact hUe_odd (dvd_zero _)
      rw [Nat.multiplicity_mul hU2_ne hUe_ne,
          multiplicity_natAbs_eq_zero_of_not_dvd hUe_odd,
          multiplicity_eq_zero_of_not_dvd hev]

private lemma multiplicity_pellU_odd_lte {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {p : ℕ} (hp : Nat.Prime p)
    (hp_odd : p % 2 = 1) {r : ℕ} (hr : 1 ≤ r) (hdr : (p : ℤ) ∣ pellU Z₁ r) :
    ∀ e : ℕ, 1 ≤ e →
      multiplicity p (pellU Z₁ (r * e)).natAbs =
        multiplicity p (pellU Z₁ r).natAbs + multiplicity p e := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hprimeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    by_cases hpe : p ∣ e
    · obtain ⟨e', rfl⟩ := hpe
      have he' : 1 ≤ e' := Nat.pos_of_mul_pos_left (by omega : 0 < p * e')
      have hrew : r * (p * e') = (r * e') * p := by ring
      rw [hrew, pellU_mul, Int.natAbs_mul]
      have hUre_ne : (pellU Z₁ (r * e')).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (ne_of_gt (pellU_pos hZ (Nat.mul_pos hr he')))
      have hpdvd : (p : ℤ) ∣ pellU Z₁ (r * e') :=
        dvd_trans hdr (pellU_dvd_of_dvd Z₁ (dvd_mul_right r e'))
      set A : ℤ := pellZ Z₁ (r * e')
      have hA_disc : (p : ℤ) ^ 2 ∣ A ^ 2 - 1 := by
        have hnorm := pell_norm_eq_one Z₁ (r * e')
        have hEq : A ^ 2 - 1 = (Z₁ ^ 2 - 1) * pellU Z₁ (r * e') ^ 2 := by
          dsimp only [A]; linarith
        rw [hEq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpdvd 2) _
      have hA_disc1 : (p : ℤ) ∣ A ^ 2 - 1 := dvd_trans (dvd_pow_self _ (by decide)) hA_disc
      have hA_not : ¬ (p : ℤ) ∣ A := by
        intro hA
        have h1 : (p : ℤ) ∣ 1 := by
          simpa using dvd_sub (dvd_pow hA (by decide : 2 ≠ 0)) hA_disc1
        exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
      have hpow_sq : (p : ℤ) ^ 2 ∣ (A ^ 2 - 1) ^ ((p - 1) / 2) := by
        have hne : (p - 1) / 2 ≠ 0 := by have := hp.two_le; omega
        exact dvd_trans hA_disc (dvd_pow_self (A ^ 2 - 1) hne)
      have hmod2 := pellU_prime_mod_sq A hp hp_odd hA_disc1 hpow_sq
      have hUp_dvd1 : (p : ℤ) ∣ pellU A p := by
        have h1 : (p : ℤ) ∣ pellU A p - (p : ℤ) * A ^ (p - 1) :=
          dvd_trans (dvd_pow_self _ (by decide)) hmod2
        simpa using dvd_add h1 (dvd_mul_right (p : ℤ) (A ^ (p - 1)))
      have hUp_not2 : ¬ (p : ℤ) ^ 2 ∣ pellU A p := by
        intro h2
        have hmul : (p : ℤ) ^ 2 ∣ (p : ℤ) * A ^ (p - 1) := by
          simpa using dvd_sub h2 hmod2
        rw [sq] at hmul
        have hdiv : (p : ℤ) ∣ A ^ (p - 1) :=
          (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hmul
        exact hA_not (hprimeZ.dvd_of_dvd_pow hdiv)
      have hUp_ne : (pellU A p).natAbs ≠ 0 := by
        intro h0
        have := Int.natAbs_eq_zero.mp h0
        rw [this] at hUp_not2
        exact hUp_not2 (dvd_zero _)
      rw [Nat.multiplicity_mul hUre_ne hUp_ne,
          multiplicity_natAbs_eq_one_of_dvd_not_sq hp hUp_dvd1 hUp_not2,
          ih e' (by have := hp.two_le; nlinarith) he',
          Nat.multiplicity_mul hp.ne_zero (by omega), Nat.multiplicity_self hp.one_lt]
      omega
    · rw [pellU_mul, Int.natAbs_mul]
      have hUr_ne : (pellU Z₁ r).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (ne_of_gt (pellU_pos hZ hr))
      set A : ℤ := pellZ Z₁ r
      have hA_disc1 : (p : ℤ) ∣ A ^ 2 - 1 := by
        have hnorm := pell_norm_eq_one Z₁ r
        have hEq : A ^ 2 - 1 = (Z₁ ^ 2 - 1) * pellU Z₁ r ^ 2 := by
          dsimp only [A]; linarith
        rw [hEq]
        exact dvd_mul_of_dvd_right (dvd_trans hdr (dvd_pow_self _ (by decide))) _
      have hA_not : ¬ (p : ℤ) ∣ A := by
        intro hA
        have h1 : (p : ℤ) ∣ 1 := by
          simpa using dvd_sub (dvd_pow hA (by decide : 2 ≠ 0)) hA_disc1
        exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
      have hUe_not : ¬ (p : ℤ) ∣ pellU A e := by
        intro hd
        have hmod := pellU_mod_of_dvd_disc A hA_disc1 he
        have hmul : (p : ℤ) ∣ (e : ℤ) * A ^ (e - 1) := by
          simpa using dvd_sub hd hmod
        rcases hprimeZ.dvd_or_dvd hmul with h1 | h2
        · exact hpe (Int.ofNat_dvd.mp h1)
        · exact hA_not (hprimeZ.dvd_of_dvd_pow h2)
      have hUe_ne : (pellU A e).natAbs ≠ 0 := by
        intro h0
        have := Int.natAbs_eq_zero.mp h0
        rw [this] at hUe_not
        exact hUe_not (dvd_zero _)
      rw [Nat.multiplicity_mul hUr_ne hUe_ne,
          multiplicity_natAbs_eq_zero_of_not_dvd hUe_not,
          multiplicity_eq_zero_of_not_dvd hpe]

private lemma multiplicity_pellU_rank_lte {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {p : ℕ} (hp : Nat.Prime p)
    {e : ℕ} (he : 1 ≤ e) :
    multiplicity p (pellU Z₁ (pellRank Z₁ p hp * e)).natAbs =
      multiplicity p (pellU Z₁ (pellRank Z₁ p hp)).natAbs + multiplicity p e := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [pellRank_two]
    exact multiplicity_pellU_two_lte hZ e he
  · have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    exact multiplicity_pellU_odd_lte hZ hp hp_odd (pellRank_pos Z₁ hp) (pellRank_dvd_pellU Z₁ hp) e he

private lemma multiplicity_pellU_prime_dvd_disc {Z₁ : ℤ} {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hd : (p : ℤ) ∣ Z₁ ^ 2 - 1) :
    multiplicity p (pellU Z₁ p).natAbs = 1 := by
  have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hprimeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hZ_not : ¬ (p : ℤ) ∣ Z₁ := by
    intro hZ
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_sub (dvd_pow hZ (by decide : 2 ≠ 0)) hd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
  have hsq : (p : ℤ) ^ 2 ∣ (Z₁ ^ 2 - 1) ^ ((p - 1) / 2) := by
    have hge2 : 2 ≤ (p - 1) / 2 := by omega
    exact dvd_trans (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow _ hge2)
  have hmod2 := pellU_prime_mod_sq Z₁ hp hp_odd hd hsq
  have h1 : (p : ℤ) ∣ pellU Z₁ p := by
    have h1' : (p : ℤ) ∣ pellU Z₁ p - (p : ℤ) * Z₁ ^ (p - 1) :=
      dvd_trans (dvd_pow_self _ (by decide)) hmod2
    simpa using dvd_add h1' (dvd_mul_right (p : ℤ) (Z₁ ^ (p - 1)))
  have h2 : ¬ (p : ℤ) ^ 2 ∣ pellU Z₁ p := by
    intro hd2
    have hmul : (p : ℤ) ^ 2 ∣ (p : ℤ) * Z₁ ^ (p - 1) := by
      simpa using dvd_sub hd2 hmod2
    rw [sq] at hmul
    have hdiv : (p : ℤ) ∣ Z₁ ^ (p - 1) :=
      (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hmul
    exact hZ_not (hprimeZ.dvd_of_dvd_pow hdiv)
  exact multiplicity_natAbs_eq_one_of_dvd_not_sq hp h1 h2

/-! ### Möbius Valuation Identity & Real Exponential Lower Bound -/

private lemma moebius_sum_divisors {m : ℕ} (hm : 1 ≤ m) :
    ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) = if m = 1 then 1 else 0 := by
  have h1 : ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 =
      if m = 1 then 1 else 0 := by
    have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
    rw [ArithmeticFunction.mul_apply] at hconv
    simp only [ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply] at hconv
    have hcongr : (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((if x.2 = 0 then 0 else 1 : ℕ) : ℤ)) =
        ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := by
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
        intro h0; rw [h0, mul_zero] at hmul; omega
      simp [hx2]
    rw [hcongr] at hconv
    exact hconv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x _ => ArithmeticFunction.moebius x)] at h1
  exact h1

private lemma moebius_sum_multiplicity {p : ℕ} (hp : Nat.Prime p) {m : ℕ} (hm : 1 ≤ m) :
    ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) * (multiplicity p e : ℤ) =
      letI := Classical.propDecidable
      if ∃ t : ℕ, 1 ≤ t ∧ m = p ^ t then 1 else 0 := by
  classical
  let f : ℕ → ℤ := fun n => if ∃ t : ℕ, 1 ≤ t ∧ n = p ^ t then 1 else 0
  let g : ℕ → ℤ := fun n => (multiplicity p n : ℤ)
  have hfg : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, f d = g n := by
    intro n hn
    have : Fact (Nat.Prime p) := ⟨hp⟩
    dsimp only [f, g]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    have hcard : (n.divisors.filter (fun d => ∃ t : ℕ, 1 ≤ t ∧ d = p ^ t)).card =
        (Finset.Icc 1 (multiplicity p n)).card := by
      refine Finset.card_bij (fun d _ => multiplicity p d) ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdn, _⟩, t, ht1, rfl⟩ := hd
        rw [multiplicity_base_pow hp.one_lt t, Finset.mem_Icc]
        exact ⟨ht1, (multiplicity_dvd_iff_le (by omega)).mp hdn⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_filter] at hd₁ hd₂
        obtain ⟨_, t₁, _, rfl⟩ := hd₁
        obtain ⟨_, t₂, _, rfl⟩ := hd₂
        rw [multiplicity_base_pow hp.one_lt t₁, multiplicity_base_pow hp.one_lt t₂] at heq
        rw [heq]
      · intro t ht
        rw [Finset.mem_Icc] at ht
        refine ⟨p ^ t, ?_, multiplicity_base_pow hp.one_lt t⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨(multiplicity_dvd_iff_le (by omega)).mpr ht.2, by omega⟩, t, ht.1, rfl⟩
    rw [hcard, Nat.card_Icc]
    omega
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) m hm
  have hrew : (∑ x ∈ m.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) * g x.2)) =
      ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) * g e :=
    Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * g y)
  exact hrew.symm.trans hinv

private lemma moebius_sum_id {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (d : ℤ) = (Nat.totient k : ℤ) := by
  have hfg : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, (Nat.totient d : ℤ) = (n : ℤ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) k hk
  have hrew : (∑ x ∈ k.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) * (x.2 : ℤ))) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (d : ℤ) :=
    Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * (y : ℤ))
  exact hrew.symm.trans hinv

private def mobPosDivs (k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d => ArithmeticFunction.moebius (k / d) = 1)

private def mobNegDivs (k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d => ArithmeticFunction.moebius (k / d) = -1)

private def mobNum (Z₁ : ℤ) (k : ℕ) : ℕ :=
  ∏ d ∈ mobPosDivs k, (pellU Z₁ d).natAbs

private def mobDen (Z₁ : ℤ) (k : ℕ) : ℕ :=
  ∏ d ∈ mobNegDivs k, (pellU Z₁ d).natAbs

private lemma mobNum_pos {Z₁ : ℤ} (hZ : 2 ≤ Z₁) (k : ℕ) : 0 < mobNum Z₁ k := by
  unfold mobNum
  refine Finset.prod_pos fun d hd => ?_
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  exact Int.natAbs_pos.mpr (ne_of_gt (pellU_pos hZ hd_pos))

private lemma mobDen_pos {Z₁ : ℤ} (hZ : 2 ≤ Z₁) (k : ℕ) : 0 < mobDen Z₁ k := by
  unfold mobDen
  refine Finset.prod_pos fun d hd => ?_
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  exact Int.natAbs_pos.mpr (ne_of_gt (pellU_pos hZ hd_pos))

private lemma mob_sum_split (k : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * f d =
      (∑ d ∈ mobPosDivs k, f d) - (∑ d ∈ mobNegDivs k, f d) := by
  have hdisj : Disjoint (mobPosDivs k) (mobNegDivs k) := by
    unfold mobPosDivs mobNegDivs
    rw [Finset.disjoint_filter]
    intro d _ h1 h2; omega
  have hsub : mobPosDivs k ∪ mobNegDivs k ⊆ k.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h <;> exact (Finset.mem_filter.mp h).1
  have h0 : ∀ d ∈ k.divisors, d ∉ mobPosDivs k ∪ mobNegDivs k →
      ArithmeticFunction.moebius (k / d) * f d = 0 := by
    intro d hd hnot
    rcases ArithmeticFunction.moebius_eq_or (k / d) with h | h | h
    · simp [h]
    · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩)) hnot
    · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, h⟩)) hnot
  rw [← Finset.sum_subset hsub h0, Finset.sum_union hdisj]
  have hpos : ∑ d ∈ mobPosDivs k, ArithmeticFunction.moebius (k / d) * f d =
      ∑ d ∈ mobPosDivs k, f d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2, one_mul]
  have hneg : ∑ d ∈ mobNegDivs k, ArithmeticFunction.moebius (k / d) * f d =
      -(∑ d ∈ mobNegDivs k, f d) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2, neg_one_mul]
  rw [hpos, hneg, sub_eq_add_neg]

private lemma multiplicity_finset_prod {p : ℕ} (hp : Nat.Prime p) {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [multiplicity_one_right]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.multiplicity_mul ha_ne hs_ne, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma mob_multiplicity_sub {Z₁ : ℤ} (hZ : 2 ≤ Z₁) (k : ℕ)
    {p : ℕ} (hp : Nat.Prime p) :
    (multiplicity p (mobNum Z₁ k) : ℤ) - (multiplicity p (mobDen Z₁ k) : ℤ) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (multiplicity p (pellU Z₁ d).natAbs : ℤ) := by
  have hnum := multiplicity_finset_prod hp (mobPosDivs k) (fun d => (pellU Z₁ d).natAbs) (fun d hd =>
    Int.natAbs_ne_zero.mpr (ne_of_gt (pellU_pos hZ (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1))))
  have hden := multiplicity_finset_prod hp (mobNegDivs k) (fun d => (pellU Z₁ d).natAbs) (fun d hd =>
    Int.natAbs_ne_zero.mpr (ne_of_gt (pellU_pos hZ (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1))))
  rw [mob_sum_split, mobNum, mobDen, hnum, hden]
  push_cast
  rfl

private lemma totient_sq_ge_of_odd_not_dvd_three :
    ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → ¬ 3 ∣ m →
      m ≤ (Nat.totient m) ^ 2 ∧ (2 ≤ m → 2 * m ≤ (Nat.totient m) ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hodd h3
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨by decide, fun h => by omega⟩
    set p := m.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp5 : 5 ≤ p := by
      have hp2 : p ≠ 2 := by intro h; rw [h] at hpm; omega
      have hp3 : p ≠ 3 := by intro h; rw [h] at hpm; exact h3 hpm
      have := hp.two_le
      have := hp.eq_two_or_odd
      omega
    set e := multiplicity p m
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have he1 : 1 ≤ e := one_le_multiplicity_of_dvd (by omega) hpm
    set m' := m / p ^ e
    have hpe_dvd : p ^ e ∣ m := pow_multiplicity_dvd p m
    have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' hpe_dvd).symm
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (by positivity)
    have hm'_lt : m' < m := by
      have hpe2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
      nlinarith
    have hm'_odd : m' % 2 = 1 := by
      have h2m' : ¬ 2 ∣ m' := fun h => by
        have : 2 ∣ m := hm_eq ▸ dvd_mul_of_dvd_right h _
        omega
      omega
    have hm'_3 : ¬ 3 ∣ m' := fun h => h3 (hm_eq ▸ dvd_mul_of_dvd_right h _)
    have hnot_pm' : ¬ p ∣ m' := by
      intro hpm'
      have hpe1 : p ^ (e + 1) ∣ m := by
        rw [hm_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ e) hpm'
      have := (multiplicity_dvd_iff_le (by omega)).mp hpe1
      omega
    have hcop : Nat.Coprime (p ^ e) m' :=
      (hp.coprime_iff_not_dvd.mpr hnot_pm').pow_left e
    have htot : Nat.totient m = Nat.totient (p ^ e) * Nat.totient m' := by
      rw [hm_eq, Nat.totient_mul hcop]
    have htot_pe : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) :=
      Nat.totient_prime_pow hp he1
    have hpe_bound : 2 * p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := by
      rw [htot_pe, mul_pow]
      have hsq : 2 * p ≤ (p - 1) ^ 2 := by
        have hZ1 : (2 : ℤ) * (p : ℤ) ≤ ((p : ℤ) - 1) ^ 2 := by
          have : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
          nlinarith
        have hZ2 : ((2 * p : ℕ) : ℤ) ≤ (((p - 1) ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Nat.cast_sub hp.one_le]
          push_cast; linarith
        exact_mod_cast hZ2
      have hpow : p ^ e = p ^ (e - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel he1]
      have hpow_le : p ^ (e - 1) ≤ (p ^ (e - 1)) ^ 2 := by
        rw [sq]; exact Nat.le_mul_self _
      calc 2 * p ^ e = p ^ (e - 1) * (2 * p) := by rw [hpow]; ring
        _ ≤ (p ^ (e - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hsq
    have hm'_ih := (ih m' hm'_lt hm'_pos hm'_odd hm'_3).1
    have h2m : 2 * m ≤ (Nat.totient m) ^ 2 := by
      rw [htot, mul_pow, hm_eq]
      calc 2 * (p ^ e * m') = (2 * p ^ e) * m' := by ring
        _ ≤ (Nat.totient (p ^ e)) ^ 2 * (Nat.totient m') ^ 2 :=
          Nat.mul_le_mul hpe_bound hm'_ih
    exact ⟨by omega, fun _ => h2m⟩

private lemma totient_sq_ge_of_ge_four_not_dvd_three {k : ℕ} (hk : 4 ≤ k) (h3 : ¬ 3 ∣ k) :
    k ≤ (Nat.totient k) ^ 2 := by
  set a := multiplicity 2 k
  set m := k / 2 ^ a
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2a_dvd : 2 ^ a ∣ k := pow_multiplicity_dvd 2 k
  have hk_eq : k = 2 ^ a * m := (Nat.mul_div_cancel' h2a_dvd).symm
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) h2a_dvd) (by positivity)
  have hnot2 : ¬ 2 ∣ m := by
    intro h2m
    have : 2 ^ (a + 1) ∣ k := by rw [hk_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ a) h2m
    have := (multiplicity_dvd_iff_le (by omega)).mp this
    omega
  have hm_odd : m % 2 = 1 := by omega
  have hm_3 : ¬ 3 ∣ m := fun h => h3 (hk_eq ▸ dvd_mul_of_dvd_right h _)
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left a
  have htot : Nat.totient k = Nat.totient (2 ^ a) * Nat.totient m := by
    rw [hk_eq, Nat.totient_mul hcop]
  obtain ⟨hm1, hm2⟩ := totient_sq_ge_of_odd_not_dvd_three m hm_pos hm_odd hm_3
  by_cases ha0 : a = 0
  · have hkm : k = m := by rw [hk_eq, ha0, pow_zero, one_mul]
    rw [hkm]; exact hm1
  · by_cases ha1 : a = 1
    · have hm_ge2 : 2 ≤ m := by rw [hk_eq, ha1, pow_one] at hk; omega
      rw [htot, ha1, pow_one, Nat.totient_two, one_mul, hk_eq, ha1, pow_one]
      exact hm2 hm_ge2
    · have ha2 : 2 ≤ a := by omega
      have h2tot : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
      have h2sq : 2 ^ a ≤ (Nat.totient (2 ^ a)) ^ 2 := by
        rw [h2tot, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [htot, mul_pow, hk_eq]
      exact Nat.mul_le_mul h2sq hm1

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hnonneg : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ih' hfs (le_trans hfa hfga)

private lemma pellU_real_binet {Z₁ : ℤ} (hZ : 2 ≤ Z₁) (d : ℕ) :
    (pellU Z₁ d : ℝ) * (((Z₁ : ℝ) + Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)) -
      ((Z₁ : ℝ) - Real.sqrt ((Z₁ : ℝ) ^ 2 - 1))) =
      ((Z₁ : ℝ) + Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)) ^ d -
      ((Z₁ : ℝ) - Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)) ^ d := by
  set α : ℝ := (Z₁ : ℝ) + Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)
  set β : ℝ := (Z₁ : ℝ) - Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)
  have hsq : Real.sqrt ((Z₁ : ℝ) ^ 2 - 1) ^ 2 = (Z₁ : ℝ) ^ 2 - 1 := by
    apply Real.sq_sqrt
    have : (2 : ℝ) ≤ (Z₁ : ℝ) := by exact_mod_cast hZ
    nlinarith
  have hab_sum : α + β = 2 * (Z₁ : ℝ) := by dsimp only [α, β]; ring
  have hab_mul : α * β = 1 := by dsimp only [α, β]; nlinarith [hsq]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => simp [pellU]
    | 1 => simp [pellU]
    | n + 2 =>
      simp only [pellU]
      push_cast
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      calc (2 * (Z₁ : ℝ) * (pellU Z₁ (n + 1) : ℝ) - (pellU Z₁ n : ℝ)) * (α - β)
          = (α + β) * ((pellU Z₁ (n + 1) : ℝ) * (α - β)) -
              (α * β) * ((pellU Z₁ n : ℝ) * (α - β)) := by rw [hab_sum, hab_mul]; ring
        _ = (α + β) * (α ^ (n + 1) - β ^ (n + 1)) - (α * β) * (α ^ n - β ^ n) := by
              rw [ih1, ih0]
        _ = α ^ (n + 2) - β ^ (n + 2) := by ring

private lemma eleven_mul_pow_thirteen_gt (h : ℕ) (hh : 1 ≤ h) :
    48 * h ^ 2 < 11 * 13 ^ h := by
  induction h with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hn1 : 1 ≤ n := by omega
      have ih' := ih hn1
      have hsq : (n + 1) ^ 2 ≤ 13 * n ^ 2 := by nlinarith
      calc 48 * (n + 1) ^ 2 ≤ 13 * (48 * n ^ 2) := by nlinarith
        _ < 13 * (11 * 13 ^ n) := by nlinarith
        _ = 11 * 13 ^ (n + 1) := by rw [pow_succ]; ring

private lemma mobNum_gt_k_mul_mobDen {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {k : ℕ} (hk : 4 ≤ k)
    (h3 : ¬ 3 ∣ k) : k * mobDen Z₁ k < mobNum Z₁ k := by
  set α : ℝ := (Z₁ : ℝ) + Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)
  set β : ℝ := (Z₁ : ℝ) - Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)
  have hZR : (2 : ℝ) ≤ (Z₁ : ℝ) := by exact_mod_cast hZ
  have hdisc : (3 : ℝ) ≤ (Z₁ : ℝ) ^ 2 - 1 := by nlinarith
  have hsqrt_gt : (1.7 : ℝ) < Real.sqrt ((Z₁ : ℝ) ^ 2 - 1) := by
    have h17 : (1.7 : ℝ) ^ 2 < (Z₁ : ℝ) ^ 2 - 1 := by nlinarith
    calc (1.7 : ℝ) = Real.sqrt ((1.7 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt ((Z₁ : ℝ) ^ 2 - 1) := Real.sqrt_lt_sqrt (by norm_num) h17
  have hα_gt : (3.7 : ℝ) < α := by dsimp only [α]; linarith
  have hα_pos : (0 : ℝ) < α := by linarith
  have hα2_gt : (13 : ℝ) < α ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Z₁ : ℝ) ^ 2 - 1) ^ 2 = (Z₁ : ℝ) ^ 2 - 1 :=
    Real.sq_sqrt (by linarith)
  have hab_mul : α * β = 1 := by dsimp only [α, β]; nlinarith [hsq]
  have hdiff_pos : (0 : ℝ) < α - β := by dsimp only [α, β]; linarith
  have hβ_eq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hab_mul
  have hbinet : ∀ d : ℕ, (pellU Z₁ d : ℝ) * (α - β) = α ^ d * (1 - (α ^ 2)⁻¹ ^ d) := by
    intro d
    have hb : (pellU Z₁ d : ℝ) * (α - β) = α ^ d - β ^ d := pellU_real_binet hZ d
    rw [hb, hβ_eq, inv_pow, mul_sub, mul_one, inv_pow, ← pow_mul]
    have hpow : α ^ d * (α ^ (2 * d))⁻¹ = (α ^ d)⁻¹ := by
      rw [show 2 * d = d + d by omega, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero d hα_pos.ne'), one_mul]
    rw [hpow]
  have hcard_eq : (mobPosDivs k).card = (mobNegDivs k).card := by
    have h0 := moebius_sum_divisors (by omega : 1 ≤ k)
    rw [ite_eq_right (by omega : k ≠ 1)] at h0
    have hsp := mob_sum_split k (fun _ => (1 : ℤ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hsp
    have : ((mobPosDivs k).card : ℤ) = ((mobNegDivs k).card : ℤ) := by linarith
    exact_mod_cast this
  have hsum_eq : ∑ d ∈ mobPosDivs k, d = (∑ d ∈ mobNegDivs k, d) + Nat.totient k := by
    have hid := moebius_sum_id (by omega : 1 ≤ k)
    rw [mob_sum_split] at hid
    have hZeq : ((∑ d ∈ mobPosDivs k, d : ℕ) : ℤ) =
        ((∑ d ∈ mobNegDivs k, d + Nat.totient k : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZeq
  have hprod_pos : (mobNum Z₁ k : ℝ) * (α - β) ^ (mobPosDivs k).card =
      α ^ (∑ d ∈ mobPosDivs k, d) * ∏ d ∈ mobPosDivs k, (1 - (α ^ 2)⁻¹ ^ d) := by
    unfold mobNum
    rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hUpos : 0 < pellU Z₁ d := pellU_pos hZ hd_pos
    have hZcast : ((pellU Z₁ d).natAbs : ℤ) = pellU Z₁ d := Int.natAbs_of_nonneg hUpos.le
    have hcast : ((pellU Z₁ d).natAbs : ℝ) = (pellU Z₁ d : ℝ) := by
      rw [← Int.cast_natCast, hZcast]
    rw [hcast, hbinet d]
  have hprod_neg : (mobDen Z₁ k : ℝ) * (α - β) ^ (mobNegDivs k).card ≤
      α ^ (∑ d ∈ mobNegDivs k, d) := by
    unfold mobDen
    rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib,
        ← Finset.prod_pow_eq_pow_sum]
    refine prod_le_prod_real (mobNegDivs k) _ _ (fun d _ => by positivity) (fun d hd => ?_)
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hUpos : 0 < pellU Z₁ d := pellU_pos hZ hd_pos
    have hZcast : ((pellU Z₁ d).natAbs : ℤ) = pellU Z₁ d := Int.natAbs_of_nonneg hUpos.le
    have hcast : ((pellU Z₁ d).natAbs : ℝ) = (pellU Z₁ d : ℝ) := by
      rw [← Int.cast_natCast, hZcast]
    rw [hcast, hbinet d]
    have hle1 : 1 - (α ^ 2)⁻¹ ^ d ≤ 1 := by
      have : 0 ≤ (α ^ 2)⁻¹ ^ d := by positivity
      linarith
    exact mul_le_of_le_one_right (by positivity) hle1
  set r : ℝ := (α ^ 2)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 13 := by
    dsimp only [r]
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hα2_gt
  have hgeom : ∀ n : ℕ, (1 - r) * ∑ i ∈ Finset.range n, r ^ (i + 1) = r - r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hsum_le : ∑ d ∈ mobPosDivs k, r ^ d < 1 / 12 := by
    have hsub : mobPosDivs k ⊆ (Finset.range k).image (· + 1) := by
      intro d hd
      have hmem := (Finset.mem_filter.mp hd).1
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hmem
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hmem)
      exact Finset.mem_image.mpr ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have h1 : ∑ d ∈ mobPosDivs k, r ^ d ≤ ∑ d ∈ (Finset.range k).image (· + 1), r ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ d ∈ (Finset.range k).image (· + 1), r ^ d = ∑ i ∈ Finset.range k, r ^ (i + 1) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    have h3 : ∑ i ∈ Finset.range k, r ^ (i + 1) < r / (1 - r) := by
      have h1r : 0 < 1 - r := by linarith
      rw [lt_div_iff₀ h1r, mul_comm, hgeom k]
      have : 0 < r ^ (k + 1) := by positivity
      linarith
    have h4 : r / (1 - r) < 1 / 12 := by
      have h1r : 0 < 1 - r := by linarith
      rw [div_lt_div_iff₀ h1r (by norm_num)]
      linarith
    linarith
  have htail : (11 / 12 : ℝ) < ∏ d ∈ mobPosDivs k, (1 - r ^ d) := by
    have hber := prod_one_sub_ge_one_sub_sum (mobPosDivs k) (fun d => r ^ d) (fun d _ => by
      refine ⟨by positivity, ?_⟩
      have hr1 : r ≤ 1 := by linarith
      exact pow_le_one₀ hr_pos.le hr1)
    linarith
  have htot_even : Even (Nat.totient k) := Nat.totient_even (by omega)
  obtain ⟨h, hh_eq⟩ := htot_even
  have hh_pos : 1 ≤ h := by
    have := Nat.totient_pos.mpr (by omega : 0 < k)
    omega
  have hk_le : k ≤ 4 * h ^ 2 := by
    have hsq := totient_sq_ge_of_ge_four_not_dvd_three hk h3
    rw [hh_eq] at hsq
    nlinarith
  have h13_gt : 12 * (k : ℝ) < 11 * (13 : ℝ) ^ h := by
    have hnat := eleven_mul_pow_thirteen_gt h hh_pos
    have hnat' : 12 * k < 11 * 13 ^ h := by omega
    exact_mod_cast hnat'
  have hα_phi : (13 : ℝ) ^ h < α ^ (Nat.totient k) := by
    rw [hh_eq, ← two_mul, pow_mul]
    exact pow_lt_pow_left₀ hα2_gt (by norm_num) (by omega)
  have hratio : (k : ℝ) < α ^ (Nat.totient k) * ∏ d ∈ mobPosDivs k, (1 - r ^ d) := by
    have h1 : (k : ℝ) < (11 / 12 : ℝ) * (13 : ℝ) ^ h := by linarith
    have h2 : (11 / 12 : ℝ) * (13 : ℝ) ^ h < (11 / 12 : ℝ) * α ^ (Nat.totient k) := by nlinarith
    have h3 : (11 / 12 : ℝ) * α ^ (Nat.totient k) <
        α ^ (Nat.totient k) * ∏ d ∈ mobPosDivs k, (1 - r ^ d) := by
      have : 0 < α ^ (Nat.totient k) := by positivity
      nlinarith
    linarith
  have hR : ((k * mobDen Z₁ k : ℕ) : ℝ) < (mobNum Z₁ k : ℝ) := by
    push_cast
    have hpow_pos : (0 : ℝ) < (α - β) ^ (mobPosDivs k).card := by positivity
    rw [← mul_lt_mul_iff_left₀ hpow_pos, mul_assoc, hprod_pos, hsum_eq, pow_add]
    have hstep1 : (k : ℝ) * ((mobDen Z₁ k : ℝ) * (α - β) ^ (mobPosDivs k).card) ≤
        (k : ℝ) * α ^ (∑ d ∈ mobNegDivs k, d) := by
      rw [hcard_eq]
      exact mul_le_mul_of_nonneg_left hprod_neg (by positivity)
    have hstep2 : (k : ℝ) * α ^ (∑ d ∈ mobNegDivs k, d) <
        (α ^ (∑ d ∈ mobNegDivs k, d) * α ^ (Nat.totient k)) *
          ∏ d ∈ mobPosDivs k, (1 - r ^ d) := by
      have hneg_pos : (0 : ℝ) < α ^ (∑ d ∈ mobNegDivs k, d) := by positivity
      nlinarith
    linarith
  exact_mod_cast hR

/-- **Theorem 1 (`lemma_pell_lucas_primitive_prime_divisor`, Self-Contained Elementary PPD Lemma):**
For EVERY integer `Z₁ ≥ 2` and EVERY `k ≥ 4` with `¬ 3 ∣ k`, there exists a prime `p` such that:
1. `(p : ℤ) ∣ pellU Z₁ k`,
2. `¬ (p : ℤ) ∣ 4 * (Z₁ ^ 2 - 1)`, and
3. `∀ m, 1 ≤ m → m < k → ¬ (p : ℤ) ∣ pellU Z₁ m`. -/
theorem lemma_pell_lucas_primitive_prime_divisor {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {k : ℕ}
    (hk : 4 ≤ k) (h3 : ¬ 3 ∣ k) :
    ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) ∣ pellU Z₁ k ∧ ¬ (p : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) ∧
      ∀ m : ℕ, 1 ≤ m → m < k → ¬ (p : ℤ) ∣ pellU Z₁ m := by
  classical
  by_contra hno
  push Not at hno
  have hval_bound : ∀ p : ℕ, Nat.Prime p →
      multiplicity p (mobNum Z₁ k) ≤ multiplicity p (mobDen Z₁ k) ∨
      (multiplicity p (mobNum Z₁ k) = multiplicity p (mobDen Z₁ k) + 1 ∧ p ∣ k) := by
    intro p hp
    have hdiff := mob_multiplicity_sub hZ k hp
    by_cases hpUk : (p : ℤ) ∣ pellU Z₁ k
    · set r := pellRank Z₁ p hp
      have hrk : r ∣ k := (pellU_dvd_iff_rank_dvd Z₁ hp k).mp hpUk
      set m := k / r
      have hkm : k = r * m := (Nat.mul_div_cancel' hrk).symm
      have hr_pos : 1 ≤ r := pellRank_pos Z₁ hp
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hrk) hr_pos
      have hsum_eq :
          ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (multiplicity p (pellU Z₁ d).natAbs : ℤ) =
          ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) *
            ((multiplicity p (pellU Z₁ r).natAbs : ℤ) + (multiplicity p e : ℤ)) := by
        have hsub_zero :
            ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (multiplicity p (pellU Z₁ d).natAbs : ℤ) =
            ∑ d ∈ k.divisors.filter (fun d => r ∣ d),
              ArithmeticFunction.moebius (k / d) * (multiplicity p (pellU Z₁ d).natAbs : ℤ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
          have hnot_r : ¬ r ∣ d := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
          have hnot_p : ¬ (p : ℤ) ∣ pellU Z₁ d := fun h =>
            hnot_r ((pellU_dvd_iff_rank_dvd Z₁ hp d).mp h)
          rw [multiplicity_natAbs_eq_zero_of_not_dvd hnot_p, Nat.cast_zero, mul_zero]
        rw [hsub_zero]
        refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Nat.mem_divisors]
          refine ⟨?_, by omega⟩
          obtain ⟨e, rfl⟩ := hd.2
          rw [Nat.mul_div_cancel_left e hr_pos]
          rw [hkm] at hd
          exact (Nat.mul_dvd_mul_iff_left hr_pos).mp hd.1.1
        · intro d₁ hd₁ d₂ hd₂ heq
          have hr1 := (Finset.mem_filter.mp hd₁).2
          have hr2 := (Finset.mem_filter.mp hd₂).2
          rw [← Nat.mul_div_cancel' hr1, ← Nat.mul_div_cancel' hr2, heq]
        · intro e he
          rw [Nat.mem_divisors] at he
          refine ⟨r * e, ?_, Nat.mul_div_cancel_left e hr_pos⟩
          rw [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hkm ▸ Nat.mul_dvd_mul_left r he.1, by omega⟩, dvd_mul_right r e⟩
        · intro d hd
          have hrd := (Finset.mem_filter.mp hd).2
          set e := d / r
          have hd_eq : d = r * e := (Nat.mul_div_cancel' hrd).symm
          have he_pos : 1 ≤ e := by
            have hd_pos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
            exact Nat.div_pos (Nat.le_of_dvd hd_pos hrd) hr_pos
          have hdiv_eq : k / d = m / e := by
            rw [hkm, hd_eq, Nat.mul_div_mul_left m e hr_pos]
          rw [hdiv_eq, hd_eq, multiplicity_pellU_rank_lte hZ hp he_pos]
          push_cast; rfl
      rw [hsum_eq] at hdiff
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hdiff
      have hs1 := moebius_sum_divisors hm_pos
      have hs2 := moebius_sum_multiplicity hp hm_pos
      rw [hs1, hs2] at hdiff
      by_cases hm1 : m = 1
      · have hkr : k = r := by rw [hkm, hm1, mul_one]
        have hnot_lt : ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p : ℤ) ∣ pellU Z₁ j := by
          intro j hj1 hjk hdj
          have := pellRank_min Z₁ hp hj1 hdj
          omega
        have hp_disc4 : (p : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) := by
          by_contra hnot4
          obtain ⟨j, hj1, hjk, hdj⟩ := hno p hp hpUk hnot4
          exact hnot_lt j hj1 hjk hdj
        have hp_ne2 : p ≠ 2 := by
          intro hp2; subst hp2; have := pellRank_two Z₁; omega
        have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
        have hp_disc : (p : ℤ) ∣ Z₁ ^ 2 - 1 := by
          have hprimeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
          rcases hprimeZ.dvd_or_dvd hp_disc4 with h4 | hd
          · have hp4 : p ∣ 4 := Int.ofNat_dvd.mp h4
            have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
            exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hp_ne2
          · exact hd
        have hrp : r = p := pellRank_of_odd_dvd_disc Z₁ hp hp_odd hp_disc
        have hkp : k = p := hkr.trans hrp
        have hp5 : 5 ≤ p := by
          have : p ≠ 3 := by
            intro hp3
            have h3k : 3 ∣ k := by rw [hkp, hp3]
            exact h3 h3k
          have := hp.two_le
          omega
        have hv1 : multiplicity p (pellU Z₁ r).natAbs = 1 := by
          rw [hrp]; exact multiplicity_pellU_prime_dvd_disc hp hp5 hp_disc
        have hno_pow : ¬ ∃ t : ℕ, 1 ≤ t ∧ m = p ^ t := by
          rintro ⟨t, ht1, hmt⟩
          have : 2 ≤ p ^ t := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht1
          omega
        rw [ite_eq_left hm1, ite_eq_right hno_pow, hv1] at hdiff
        right
        exact ⟨by omega, by rw [hkp]⟩
      · rw [ite_eq_right hm1, zero_mul, zero_add] at hdiff
        by_cases hpow : ∃ t : ℕ, 1 ≤ t ∧ m = p ^ t
        · rw [ite_eq_left hpow] at hdiff
          obtain ⟨t, ht1, hmt⟩ := hpow
          right
          refine ⟨by omega, ?_⟩
          rw [hkm, hmt]
          exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) r
        · rw [ite_eq_right hpow] at hdiff
          left; omega
    · have hzero : ∀ d ∈ k.divisors, multiplicity p (pellU Z₁ d).natAbs = 0 := by
        intro d hd
        apply multiplicity_natAbs_eq_zero_of_not_dvd
        intro hdU
        exact hpUk (dvd_trans hdU (pellU_dvd_of_dvd Z₁ (Nat.dvd_of_mem_divisors hd)))
      have hsum0 : ∑ d ∈ k.divisors,
          ArithmeticFunction.moebius (k / d) * (multiplicity p (pellU Z₁ d).natAbs : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun d hd => by rw [hzero d hd]; simp
      rw [hsum0] at hdiff
      left; omega
  have hnum_ne : mobNum Z₁ k ≠ 0 := (mobNum_pos hZ k).ne'
  have hden_ne : mobDen Z₁ k ≠ 0 := (mobDen_pos hZ k).ne'
  have hdvd : mobNum Z₁ k ∣ k * mobDen Z₁ k := by
    rw [← Nat.factorization_le_iff_dvd hnum_ne (by positivity)]
    intro p
    by_cases hp : Nat.Prime p
    · have : Fact (Nat.Prime p) := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
          Nat.multiplicity_mul (by omega) hden_ne]
      rcases hval_bound p hp with hle | ⟨heq, hpk⟩
      · omega
      · have h1 : 1 ≤ multiplicity p k := one_le_multiplicity_of_dvd (by omega) hpk
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hle : mobNum Z₁ k ≤ k * mobDen Z₁ k := Nat.le_of_dvd (by positivity) hdvd
  have hlt := mobNum_gt_k_mul_mobDen hZ hk h3
  omega

/-! ## Section 3: Pell Fundamental Solution Representation & `d = ±1` Modular Asymmetry -/

private lemma not_isSquare_int_of_squarefree_gt_one {D : ℕ} (hD1 : 1 < D) (hDsq : Squarefree D) :
    ¬ IsSquare (D : ℤ) := by
  rintro ⟨c, hc⟩
  have hnat : c.natAbs * c.natAbs = D := by
    have hZ : ((c.natAbs * c.natAbs : ℕ) : ℤ) = (D : ℤ) := by
      push_cast
      rw [← sq, sq_abs, sq, ← hc]
    exact_mod_cast hZ
  have hu : IsUnit c.natAbs := hDsq c.natAbs ⟨1, by rw [mul_one]; exact hnat.symm⟩
  have hc1 : c.natAbs = 1 := Nat.isUnit_iff.mp hu
  rw [hc1, mul_one] at hnat
  omega

private lemma pell_solution_pow {D : ℤ} (a₁ : Pell.Solution₁ D) (k : ℕ) :
    (a₁ ^ k).x = pellZ a₁.x k ∧ (a₁ ^ k).y = a₁.y * pellU a₁.x k := by
  induction k with
  | zero => simp [pellZ, pellU]
  | succ k ih =>
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, ih.1, ih.2, pellZ_succ, pellU_succ]
    have hpy := a₁.prop_y
    constructor
    · linear_combination pellU a₁.x k * hpy
    · ring

/-- **Theorem 2 (`pell_solutions_are_powers`):**
For EVERY squarefree `D > 1`, there exists a minimal (fundamental) solution `(Z₁, Y₁)` of
`Z^2 - D Y^2 = 1` (`Z₁ ≥ 2`, `Y₁ ≥ 1`) such that EVERY positive solution `(Z, Y)` satisfies
`Z = pellZ Z₁ k` and `Y = Y₁ * pellU Z₁ k` for some `k ≥ 1`. -/
theorem pell_solutions_are_powers {D : ℕ} (hD1 : 1 < D) (hDsq : Squarefree D) :
    ∃ Z₁ Y₁ : ℕ, 2 ≤ Z₁ ∧ 1 ≤ Y₁ ∧ (Z₁ : ℤ) ^ 2 - (D : ℤ) * (Y₁ : ℤ) ^ 2 = 1 ∧
      ∀ Z Y : ℕ, 1 ≤ Z → 1 ≤ Y → (Z : ℤ) ^ 2 - (D : ℤ) * (Y : ℤ) ^ 2 = 1 →
        ∃ k : ℕ, 1 ≤ k ∧ (Z : ℤ) = pellZ Z₁ k ∧ (Y : ℤ) = (Y₁ : ℤ) * pellU Z₁ k := by
  have hnotSq := not_isSquare_int_of_squarefree_gt_one hD1 hDsq
  obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare (by omega : (0 : ℤ) < D) hnotSq
  refine ⟨a₁.x.toNat, a₁.y.toNat, ?_, ?_, ?_, ?_⟩
  · have := ha₁.1; omega
  · have := ha₁.2.1; omega
  · have hx : (a₁.x.toNat : ℤ) = a₁.x := Int.toNat_of_nonneg (by have := ha₁.1; omega)
    have hy : (a₁.y.toNat : ℤ) = a₁.y := Int.toNat_of_nonneg (by have := ha₁.2.1; omega)
    rw [hx, hy]
    exact a₁.prop
  · intro Z Y hZ hY hEq
    let a : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk (Z : ℤ) (Y : ℤ) hEq
    have hax : 0 < a.x := by change 0 < (Z : ℤ); omega
    have hay : 0 ≤ a.y := by change 0 ≤ (Y : ℤ); omega
    obtain ⟨k, hk⟩ := ha₁.eq_pow_of_nonneg hax hay
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      have hy0 : a.y = 0 := by rw [hk]; rfl
      change (Y : ℤ) = 0 at hy0
      omega
    obtain ⟨hpowx, hpowy⟩ := pell_solution_pow a₁ k
    have hx : (a₁.x.toNat : ℤ) = a₁.x := Int.toNat_of_nonneg (by have := ha₁.1; omega)
    have hy : (a₁.y.toNat : ℤ) = a₁.y := Int.toNat_of_nonneg (by have := ha₁.2.1; omega)
    refine ⟨k, hk_pos, ?_, ?_⟩
    · rw [hx, ← hpowx, ← hk]; rfl
    · rw [hx, hy, ← hpowy, ← hk]; rfl

private lemma pell_fund_three_unique {Z₁ Y₁ : ℕ} (hZ : 2 ≤ Z₁) (hY : 1 ≤ Y₁)
    (hpell : (Z₁ : ℤ) ^ 2 - 3 * (Y₁ : ℤ) ^ 2 = 1)
    (hgen : ∀ Z Y : ℕ, 1 ≤ Z → 1 ≤ Y → (Z : ℤ) ^ 2 - 3 * (Y : ℤ) ^ 2 = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ (Z : ℤ) = pellZ Z₁ k ∧ (Y : ℤ) = (Y₁ : ℤ) * pellU Z₁ k) :
    Z₁ = 2 ∧ Y₁ = 1 := by
  obtain ⟨k, hk1, _, hY1⟩ := hgen 2 1 (by decide) (by decide) (by norm_num)
  norm_num at hY1
  have hUpos : 1 ≤ pellU Z₁ k := pellU_pos (by omega) hk1
  have hY1Z : (1 : ℤ) ≤ (Y₁ : ℤ) := by exact_mod_cast hY
  have hY1_eq : Y₁ = 1 := by
    have : (Y₁ : ℤ) = 1 := by nlinarith
    exact_mod_cast this
  subst hY1_eq
  have hZ2_eq : (Z₁ : ℤ) ^ 2 = 4 := by norm_num at hpell; linarith
  have hZ1Z : (2 : ℤ) ≤ (Z₁ : ℤ) := by exact_mod_cast hZ
  have : (Z₁ : ℤ) = 2 := by nlinarith
  exact ⟨by exact_mod_cast this, rfl⟩

private lemma pell_fund_six_unique {Z₁ Y₁ : ℕ} (hZ : 2 ≤ Z₁) (hY : 1 ≤ Y₁)
    (hpell : (Z₁ : ℤ) ^ 2 - 6 * (Y₁ : ℤ) ^ 2 = 1)
    (hgen : ∀ Z Y : ℕ, 1 ≤ Z → 1 ≤ Y → (Z : ℤ) ^ 2 - 6 * (Y : ℤ) ^ 2 = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ (Z : ℤ) = pellZ Z₁ k ∧ (Y : ℤ) = (Y₁ : ℤ) * pellU Z₁ k) :
    Z₁ = 5 ∧ Y₁ = 2 := by
  obtain ⟨k, hk1, _, hY2⟩ := hgen 5 2 (by decide) (by decide) (by norm_num)
  norm_num at hY2
  have hUpos : 1 ≤ pellU Z₁ k := pellU_pos (by omega) hk1
  have hY1Z : (1 : ℤ) ≤ (Y₁ : ℤ) := by exact_mod_cast hY
  have hYle : Y₁ ≤ 2 := by
    have : (Y₁ : ℤ) ≤ 2 := by nlinarith
    exact_mod_cast this
  have hY2_eq : Y₁ = 2 := by
    by_contra hne
    have hY1 : Y₁ = 1 := by omega
    rw [hY1] at hpell
    norm_num at hpell
    have hZ1Z : (2 : ℤ) ≤ (Z₁ : ℤ) := by exact_mod_cast hZ
    have : (Z₁ : ℤ) ≤ 2 ∨ 3 ≤ (Z₁ : ℤ) := by omega
    rcases this with h | h <;> nlinarith
  subst hY2_eq
  norm_num at hpell
  have hZ1Z : (2 : ℤ) ≤ (Z₁ : ℤ) := by exact_mod_cast hZ
  have : (Z₁ : ℤ) = 5 := by nlinarith
  exact ⟨by exact_mod_cast this, rfl⟩

/-- **Theorem 3 (`theorem_minus_one_forbids_even_Z1`, Exact `d = +1` vs. `d = -1` Asymmetry):**
For any Pell discriminant `D` divisible by `3` whose solution `(Z₁, Y₁)` has even `Z₁`,
NO power `Z_k = pellZ Z₁ k` can ever satisfy `Z_k ≡ 5 (mod 12)` (hence NO `Z₁`-even
discriminant can contribute any step to a `3x - 1` cycle!). -/
theorem theorem_minus_one_forbids_even_Z1 {D : ℕ} (h3D : 3 ∣ D) {Z₁ Y₁ : ℤ}
    (hpell : Z₁ ^ 2 - (D : ℤ) * Y₁ ^ 2 = 1) (hZeven : 2 ∣ Z₁) (k : ℕ) :
    pellZ Z₁ k % 12 ≠ 5 := by
  by_cases hk : k % 2 = 0
  · set m := k / 2
    have hkm : k = 2 * m := by omega
    rw [hkm, pellZ_two_mul]
    have hnorm := pell_norm_eq_one Z₁ m
    have h3Z : (3 : ℤ) ∣ Z₁ ^ 2 - 1 := by
      have hEq : Z₁ ^ 2 - 1 = (D : ℤ) * Y₁ ^ 2 := by linarith
      rw [hEq]
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr h3D) _
    have h3Zm : (3 : ℤ) ∣ pellZ Z₁ m ^ 2 - 1 := by
      have hEq : pellZ Z₁ m ^ 2 - 1 = (Z₁ ^ 2 - 1) * pellU Z₁ m ^ 2 := by linarith
      rw [hEq]
      exact dvd_mul_of_dvd_left h3Z _
    obtain ⟨t, ht⟩ := h3Zm
    have hval : 2 * pellZ Z₁ m ^ 2 - 1 = 6 * t + 1 := by linarith
    omega
  · have hmod2 := pellZ_mod_two_of_even hZeven k
    rw [ite_eq_right hk] at hmod2
    omega

private lemma pellZ_five_mod_twelve : ∀ k : ℕ,
    pellZ 5 k % 12 = if k % 2 = 0 then 1 else 5
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    simp only [pellZ]
    have ih1 := pellZ_five_mod_twelve (k + 1)
    have ih0 := pellZ_five_mod_twelve k
    have hm : (k + 2) % 2 = k % 2 := by omega
    rw [hm]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left hk] at ih0 ⊢
      rw [ite_eq_right hk1] at ih1
      omega
    · have hk1 : (k + 1) % 2 = 0 := by omega
      rw [ite_eq_right hk] at ih0 ⊢
      rw [ite_eq_left hk1] at ih1
      omega

/-! ## Section 4: Squarefree Decomposition, Størmer–Carmichael Bound & Pell `𝔽₂`-Rank Bound -/

/-- Squarefree part of `N`: product of primes `p` dividing `N` with odd multiplicity. -/
noncomputable def sqfreePart (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1), p

/-- Square-root cofactor of `N`: `∏_{p ∣ N} p ^ (multiplicity p N / 2)`. -/
noncomputable def sqRootPart (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p ^ (multiplicity p N / 2)

private lemma sqfreePart_pos (N : ℕ) : 0 < sqfreePart N := by
  unfold sqfreePart
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma sqRootPart_pos (N : ℕ) : 0 < sqRootPart N := by
  unfold sqRootPart
  refine Finset.prod_pos fun p hp => ?_
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : Nat.Prime p) {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    constructor
    · rintro (h | ⟨i, hi, hpi⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
    · rintro ⟨i, hi, hpi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hpi
      · exact Or.inr ⟨i, his, hpi⟩

private lemma multiplicity_prod_primes {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    {p : ℕ} (hp : Nat.Prime p) :
    multiplicity p (∏ q ∈ s, q) = if p ∈ s then 1 else 0 := by
  classical
  have hne : ∀ q ∈ s, q ≠ 0 := fun q hq => (hs q hq).ne_zero
  rw [multiplicity_finset_prod hp s (fun q => q) hne]
  have hterm : ∀ q ∈ s, multiplicity p q = if q = p then 1 else 0 := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
    · rw [ite_eq_right hqp]
      apply multiplicity_eq_zero_of_not_dvd
      intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hd).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) :
    Squarefree (∏ q ∈ s, q) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hprod_ne : (∏ q ∈ s, q) ≠ 0 :=
    (Finset.prod_pos fun q hq => (hs q hq).pos).ne'
  rw [← sq] at hdvd
  have hle : 2 ≤ multiplicity p (∏ q ∈ s, q) := (multiplicity_dvd_iff_le hprod_ne).mp hdvd
  rw [multiplicity_prod_primes hs hp] at hle
  split_ifs at hle <;> omega

private lemma sqfreePart_squarefree (N : ℕ) : Squarefree (sqfreePart N) :=
  squarefree_prod_primes fun _ hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1

private lemma sqfreePart_mul_sqRootPart_sq {N : ℕ} (hN : 0 < N) :
    sqfreePart N * (sqRootPart N) ^ 2 = N := by
  have hposL : sqfreePart N * (sqRootPart N) ^ 2 ≠ 0 :=
    mul_ne_zero (sqfreePart_pos N).ne' (pow_ne_zero 2 (sqRootPart_pos N).ne')
  apply Nat.eq_of_factorization_eq hposL hN.ne'
  intro p
  by_cases hp : Nat.Prime p
  · have : Fact (Nat.Prime p) := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        Nat.multiplicity_mul (sqfreePart_pos N).ne' (pow_ne_zero 2 (sqRootPart_pos N).ne')]
    have hsf : multiplicity p (sqfreePart N) = if multiplicity p N % 2 = 1 then 1 else 0 := by
      unfold sqfreePart
      rw [multiplicity_prod_primes (fun q hq =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hp]
      by_cases hodd : multiplicity p N % 2 = 1
      · rw [ite_eq_left hodd, ite_eq_left]
        rw [Finset.mem_filter, Nat.mem_primeFactors]
        refine ⟨⟨hp, ?_, hN.ne'⟩, hodd⟩
        have h1 : 1 ≤ multiplicity p N := by omega
        have := (multiplicity_dvd_iff_le hN.ne').mpr h1
        simpa using this
      · rw [ite_eq_right hodd, ite_eq_right]
        intro hmem
        exact hodd (Finset.mem_filter.mp hmem).2
    have hsr : multiplicity p ((sqRootPart N) ^ 2) = 2 * (multiplicity p N / 2) := by
      rw [sq, Nat.multiplicity_mul (sqRootPart_pos N).ne' (sqRootPart_pos N).ne']
      unfold sqRootPart
      have hprod_ne : ∀ q ∈ N.primeFactors, q ^ (multiplicity q N / 2) ≠ 0 :=
        fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
      rw [multiplicity_finset_prod hp N.primeFactors _ hprod_ne]
      have hterm : ∀ q ∈ N.primeFactors,
          multiplicity p (q ^ (multiplicity q N / 2)) = if q = p then multiplicity p N / 2 else 0 := by
        intro q hq
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_left rfl, multiplicity_base_pow hp.one_lt]
        · rw [ite_eq_right hqp]
          apply multiplicity_eq_zero_of_not_dvd
          intro hd
          have hqp' := hp.dvd_of_dvd_pow hd
          exact hqp ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hqp').symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : p ∈ N.primeFactors
      · rw [ite_eq_left hmem]; omega
      · rw [ite_eq_right hmem]
        have hnot : ¬ p ∣ N := fun hd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩)
        rw [multiplicity_eq_zero_of_not_dvd hnot]
        simp
    rw [hsf, hsr]
    split_ifs <;> omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma prime_dvd_sqfreePart_iff {N p : ℕ} (hN : 0 < N) (hp : Nat.Prime p) :
    p ∣ sqfreePart N ↔ multiplicity p N % 2 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h1 : p ∣ sqfreePart N ↔ 1 ≤ multiplicity p (sqfreePart N) := by
    simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (sqfreePart_pos N).ne')
  rw [h1]
  unfold sqfreePart
  rw [multiplicity_prod_primes (fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hp]
  constructor
  · intro h
    by_contra hodd
    have hnot : p ∉ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1) :=
      fun hm => hodd (Finset.mem_filter.mp hm).2
    rw [ite_eq_right hnot] at h
    omega
  · intro hodd
    have hmem : p ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1) := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      have hd : p ∣ N := by simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) hN.ne').mpr (by omega)
      exact ⟨⟨hp, hd, hN.ne'⟩, hodd⟩
    rw [ite_eq_left hmem]

private lemma prime_dvd_sqRootPart_iff {N p : ℕ} (hN : 0 < N) (hp : Nat.Prime p) :
    p ∣ sqRootPart N ↔ 2 ≤ multiplicity p N := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hmul : sqfreePart N * (sqRootPart N) ^ 2 = N := sqfreePart_mul_sqRootPart_sq hN
  have hv : multiplicity p N = multiplicity p (sqfreePart N) + 2 * multiplicity p (sqRootPart N) := by
    conv_lhs => rw [← hmul]
    rw [Nat.multiplicity_mul (sqfreePart_pos N).ne' (pow_ne_zero 2 (sqRootPart_pos N).ne'),
        sq, Nat.multiplicity_mul (sqRootPart_pos N).ne' (sqRootPart_pos N).ne']
    omega
  have hsf_le : multiplicity p (sqfreePart N) ≤ 1 := by
    unfold sqfreePart
    rw [multiplicity_prod_primes (fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hp]
    split_ifs <;> omega
  have h1 : p ∣ sqRootPart N ↔ 1 ≤ multiplicity p (sqRootPart N) := by
    simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (sqRootPart_pos N).ne')
  rw [h1]
  omega

/-- Exact combinatorial identity: `2 * ∑ S ∈ P.powerset, (1 + (P.card - S.card)) = (P.card + 2) * 2 ^ P.card`. -/
private lemma two_mul_powerset_weight_sum (P : Finset ℕ) :
    2 * ∑ S ∈ P.powerset, (1 + (P.card - S.card)) = (P.card + 2) * 2 ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [Finset.powerset_insert, Finset.card_insert_of_notMem ha]
    have hdisj : Disjoint P.powerset (P.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS hIm
      rw [Finset.mem_powerset] at hS
      rw [Finset.mem_image] at hIm
      obtain ⟨T, _, rfl⟩ := hIm
      exact ha (hS (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj]
    have hsum1 : ∑ S ∈ P.powerset, (1 + (P.card + 1 - S.card)) =
        (∑ S ∈ P.powerset, (1 + (P.card - S.card))) + 2 ^ P.card := by
      have hpt : ∀ S ∈ P.powerset, 1 + (P.card + 1 - S.card) = (1 + (P.card - S.card)) + 1 := by
        intro S hS
        have hle : S.card ≤ P.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_powerset, smul_eq_mul, mul_one]
    have hsum2 : ∑ S ∈ P.powerset.image (insert a), (1 + (P.card + 1 - S.card)) =
        ∑ S ∈ P.powerset, (1 + (P.card - S.card)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.card_insert_of_notMem haS]
        omega
      · intro S₁ hS₁ S₂ hS₂ hEq
        have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun T => T.erase a) hEq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    rw [hsum1, hsum2, pow_succ]
    linarith

private def cycleNext {K : ℕ} (hK : 2 ≤ K) (j : Fin K) : Fin K :=
  ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩

private def cycleNj {K : ℕ} (hK : 2 ≤ K) (x a : Fin K → ℕ) (j : Fin K) : ℕ :=
  3 * 2 ^ (a j + 2) * x j * x (cycleNext hK j)

private noncomputable def cycleDj {K : ℕ} (hK : 2 ≤ K) (x a : Fin K → ℕ) (j : Fin K) : ℕ :=
  sqfreePart (cycleNj hK x a j)

private noncomputable def cycleSj {K : ℕ} (hK : 2 ≤ K) (x a : Fin K → ℕ) (j : Fin K) : Finset ℕ :=
  (cycleDj hK x a j).primeFactors.filter (fun p => 5 ≤ p)

/-- Core Størmer–Carmichael per-discriminant counting engine for any nontrivial `3x ± 1` cycle. -/
private lemma cycle_pell_fiber_bounds {K : ℕ} (hK : 2 ≤ K) {d : ℤ} (hd : d = 1 ∨ d = -1)
    {x a : Fin K → ℕ} (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1)
    (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x (cycleNext hK j) : ℤ)) :
    (∀ j, 5 ≤ x j ∧ x j % 3 ≠ 0) ∧
    (∀ p ∈ (∏ j : Fin K, x j).primeFactors, Nat.Prime p ∧ 5 ≤ p) ∧
    (∀ j, cycleSj hK x a j ⊆ (∏ j : Fin K, x j).primeFactors ∧
      cycleDj hK x a j = 3 * 2 ^ (a j % 2) * ∏ p ∈ cycleSj hK x a j, p) ∧
    (∀ j p, p ∈ (∏ j : Fin K, x j).primeFactors →
      (p ∈ cycleSj hK x a j ↔ (multiplicity p (x j) + multiplicity p (x (cycleNext hK j))) % 2 = 1)) ∧
    (∀ S ⊆ (∏ j : Fin K, x j).primeFactors, ∀ eps < 2,
      (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ eps * ∏ p ∈ S, p)).card ≤
        1 + ((∏ j : Fin K, x j).primeFactors.card - S.card)) ∧
    ((Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3)).card +
     (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 6)).card ≤
      (∏ j : Fin K, x j).primeFactors.card) := by
  classical
  set next : Fin K → Fin K := cycleNext hK
  set P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
  set Nj : Fin K → ℕ := cycleNj hK x a
  set Dj : Fin K → ℕ := cycleDj hK x a
  set Sj : Fin K → Finset ℕ := cycleSj hK x a
  have hnext_surj : Function.Surjective next := by
    intro i
    refine ⟨⟨(i.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    dsimp only [next, cycleNext]
    by_cases hi : i.1 = 0
    · rw [hi]; simp only [zero_add]
      have h1 : (K - 1) % K = K - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have h1 : (i.1 + K - 1) % K = i.1 - 1 := by
        rw [show i.1 + K - 1 = (i.1 - 1) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]
  have hnext_ne : ∀ j : Fin K, next j ≠ j := by
    intro j heq
    have hv := congrArg Fin.val heq
    dsimp only [next, cycleNext] at hv
    by_cases hj : j.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hj] at hv; omega
    · have hjK : j.1 + 1 = K := by omega
      rw [hjK, Nat.mod_self] at hv; omega
  have hx_props : ∀ j : Fin K, 5 ≤ x j ∧ x j % 3 ≠ 0 := by
    intro j
    obtain ⟨j₀, hj₀⟩ := hnext_surj j
    have hst := hstep j₀
    change 3 * (x j₀ : ℤ) + d = (2 : ℤ) ^ (a j₀) * (x (next j₀) : ℤ) at hst
    rw [hj₀] at hst
    have hnot3 : x j % 3 ≠ 0 := by
      intro h3
      have h3Z : (3 : ℤ) ∣ (x j : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h3)
      have h3d : (3 : ℤ) ∣ d := by
        have hEq : d = (2 : ℤ) ^ (a j₀) * (x j : ℤ) - 3 * (x j₀ : ℤ) := by linarith
        rw [hEq]
        exact dvd_sub (dvd_mul_of_dvd_right h3Z _) (dvd_mul_right 3 _)
      rcases hd with rfl | rfl <;> omega
    have hne1 : x j ≠ 1 := by
      intro hx1
      have hstj := hstep j
      change 3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x (next j) : ℤ) at hstj
      rw [hx1] at hstj
      have hodd_next := hx_odd (next j)
      have hpow_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (a j) := by
        have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by decide) (ha_pos j)
        exact_mod_cast this
      rcases hd with rfl | rfl
      · have : x (next j) = 1 := by
          by_contra hne
          have hge3 : (3 : ℤ) ≤ (x (next j) : ℤ) := by
            have : 3 ≤ x (next j) := by omega
            exact_mod_cast this
          norm_num at hstj
          nlinarith
        exact hnext_ne j (hx_inj (this.trans hx1.symm))
      · have : x (next j) = 1 := by
          by_contra hne
          have hge3 : (3 : ℤ) ≤ (x (next j) : ℤ) := by
            have : 3 ≤ x (next j) := by omega
            exact_mod_cast this
          norm_num at hstj
          nlinarith
        exact hnext_ne j (hx_inj (this.trans hx1.symm))
    have hodd := hx_odd j
    exact ⟨by omega, hnot3⟩
  have hprod_pos : 0 < ∏ j : Fin K, x j := Finset.prod_pos fun j _ => by have := (hx_props j).1; omega
  have hP_ge5 : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpr, hdvd, _⟩ := hp
    refine ⟨hpr, ?_⟩
    have h2 : p ≠ 2 := by
      intro hp2; subst hp2
      have hodd_prod : (∏ j : Fin K, x j) % 2 = 1 := by
        rw [Finset.prod_nat_mod]
        have : ∀ j ∈ (Finset.univ : Finset (Fin K)), x j % 2 = 1 := fun j _ => hx_odd j
        rw [Finset.prod_congr rfl this, Finset.prod_const_one]
        rfl
      omega
    have h3 : p ≠ 3 := by
      intro hp3; subst hp3
      obtain ⟨j, _, hj⟩ := (prime_dvd_finset_prod_iff hpr Finset.univ x).mp hdvd
      have := (hx_props j).2
      omega
    have := hpr.two_le
    have := hpr.eq_two_or_odd
    omega
  have hNj_pos : ∀ j : Fin K, 0 < Nj j := fun j => by
    dsimp only [Nj, cycleNj]
    have h1 := (hx_props j).1
    have h2 := (hx_props (next j)).1
    positivity
  -- Exact multiplicity of primes in Nj j
  have hNj_mult3 : ∀ j : Fin K, multiplicity 3 (Nj j) = 1 := by
    intro j
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    dsimp only [Nj, cycleNj]
    have hx1 : ¬ 3 ∣ x j := fun h => (hx_props j).2 (Nat.mod_eq_zero_of_dvd h)
    have hx2 : ¬ 3 ∣ x (next j) := fun h => (hx_props (next j)).2 (Nat.mod_eq_zero_of_dvd h)
    have h2 : ¬ 3 ∣ 2 ^ (a j + 2) := fun h => by
      have := Nat.prime_three.dvd_of_dvd_pow h; omega
    have hne1 : 3 * 2 ^ (a j + 2) * x j ≠ 0 := by have := (hx_props j).1; positivity
    have hne2 : x (next j) ≠ 0 := by have := (hx_props (next j)).1; omega
    have hne3 : 3 * 2 ^ (a j + 2) ≠ 0 := by positivity
    have hne4 : x j ≠ 0 := by have := (hx_props j).1; omega
    rw [Nat.multiplicity_mul hne1 hne2, Nat.multiplicity_mul hne3 hne4,
        Nat.multiplicity_mul (by decide) (by positivity),
        Nat.multiplicity_self (by decide), multiplicity_eq_zero_of_not_dvd h2,
        multiplicity_eq_zero_of_not_dvd hx1, multiplicity_eq_zero_of_not_dvd hx2]
  have hNj_mult2 : ∀ j : Fin K, multiplicity 2 (Nj j) = a j + 2 := by
    intro j
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    dsimp only [Nj, cycleNj]
    have hx1 : ¬ 2 ∣ x j := by have := hx_odd j; omega
    have hx2 : ¬ 2 ∣ x (next j) := by have := hx_odd (next j); omega
    have h3 : ¬ 2 ∣ 3 := by decide
    have hne1 : 3 * 2 ^ (a j + 2) * x j ≠ 0 := by have := (hx_props j).1; positivity
    have hne2 : x (next j) ≠ 0 := by have := (hx_props (next j)).1; omega
    have hne3 : 3 * 2 ^ (a j + 2) ≠ 0 := by positivity
    have hne4 : x j ≠ 0 := by have := (hx_props j).1; omega
    rw [Nat.multiplicity_mul hne1 hne2, Nat.multiplicity_mul hne3 hne4,
        Nat.multiplicity_mul (by decide) (by positivity),
        multiplicity_eq_zero_of_not_dvd h3, multiplicity_base_pow (by decide),
        multiplicity_eq_zero_of_not_dvd hx1, multiplicity_eq_zero_of_not_dvd hx2]
    omega
  have hNj_mult_ge5 : ∀ j : Fin K, ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      multiplicity p (Nj j) = multiplicity p (x j) + multiplicity p (x (next j)) := by
    intro j p hp hp5
    have : Fact (Nat.Prime p) := ⟨hp⟩
    dsimp only [Nj, cycleNj]
    have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have h2 : ¬ p ∣ 2 ^ (a j + 2) := fun h => by
      have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
    have hne1 : 3 * 2 ^ (a j + 2) * x j ≠ 0 := by have := (hx_props j).1; positivity
    have hne2 : x (next j) ≠ 0 := by have := (hx_props (next j)).1; omega
    have hne3 : 3 * 2 ^ (a j + 2) ≠ 0 := by positivity
    have hne4 : x j ≠ 0 := by have := (hx_props j).1; omega
    rw [Nat.multiplicity_mul hne1 hne2, Nat.multiplicity_mul hne3 hne4,
        Nat.multiplicity_mul (by decide) (by positivity),
        multiplicity_eq_zero_of_not_dvd h3, multiplicity_eq_zero_of_not_dvd h2, zero_add, zero_add]
  have hSj_sub : ∀ j : Fin K, Sj j ⊆ P ∧ Dj j = 3 * 2 ^ (a j % 2) * ∏ p ∈ Sj j, p := by
    intro j
    constructor
    · intro p hp
      dsimp only [Sj, cycleSj] at hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      obtain ⟨⟨hpr, hdvd, _⟩, hp5⟩ := hp
      have hodd_m : multiplicity p (Nj j) % 2 = 1 := (prime_dvd_sqfreePart_iff (hNj_pos j) hpr).mp hdvd
      rw [hNj_mult_ge5 j p hpr hp5] at hodd_m
      have : Fact (Nat.Prime p) := ⟨hpr⟩
      have hpos : 1 ≤ multiplicity p (x j) ∨ 1 ≤ multiplicity p (x (next j)) := by omega
      rw [Nat.mem_primeFactors]
      refine ⟨hpr, ?_, hprod_pos.ne'⟩
      rcases hpos with h1 | h2
      · have hd1 : p ∣ x j := by
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (by have := (hx_props j).1; omega)).mpr h1
        exact dvd_trans hd1 (Finset.dvd_prod_of_mem x (Finset.mem_univ j))
      · have hd2 : p ∣ x (next j) := by
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (by have := (hx_props (next j)).1; omega)).mpr h2
        exact dvd_trans hd2 (Finset.dvd_prod_of_mem x (Finset.mem_univ (next j)))
    · have hDpos : 0 < Dj j := sqfreePart_pos (Nj j)
      have hRpos : 0 < 3 * 2 ^ (a j % 2) * ∏ p ∈ Sj j, p := by
        have hPpos : 0 < ∏ p ∈ Sj j, p :=
          Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
        positivity
      apply Nat.eq_of_factorization_eq hDpos.ne' hRpos.ne'
      intro p
      by_cases hp : Nat.Prime p
      · have : Fact (Nat.Prime p) := ⟨hp⟩
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        have hL : multiplicity p (Dj j) = if multiplicity p (Nj j) % 2 = 1 then 1 else 0 := by
          change multiplicity p (sqfreePart (Nj j)) = _
          unfold sqfreePart
          rw [multiplicity_prod_primes (fun q hq =>
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hp]
          by_cases hodd : multiplicity p (Nj j) % 2 = 1
          · rw [ite_eq_left hodd, ite_eq_left]
            rw [Finset.mem_filter, Nat.mem_primeFactors]
            have hdN : p ∣ Nj j := by
              simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (hNj_pos j).ne').mpr (by omega)
            exact ⟨⟨hp, hdN, (hNj_pos j).ne'⟩, hodd⟩
          · rw [ite_eq_right hodd, ite_eq_right]
            intro hmem
            exact hodd (Finset.mem_filter.mp hmem).2
        have hR : multiplicity p (3 * 2 ^ (a j % 2) * ∏ q ∈ Sj j, q) =
            multiplicity p 3 + multiplicity p (2 ^ (a j % 2)) +
              if p ∈ Sj j then 1 else 0 := by
          have hSj_pr : ∀ q ∈ Sj j, Nat.Prime q := fun q hq =>
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have hPne : (∏ q ∈ Sj j, q) ≠ 0 := (Finset.prod_pos fun q hq => (hSj_pr q hq).pos).ne'
          rw [Nat.multiplicity_mul (by positivity) hPne,
              Nat.multiplicity_mul (by decide) (by positivity),
              multiplicity_prod_primes hSj_pr hp]
        rw [hL, hR]
        by_cases hp2 : p = 2
        · subst hp2
          have h23 : multiplicity 2 3 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
          have h2not : 2 ∉ Sj j := fun h => by have := (Finset.mem_filter.mp h).2; omega
          rw [h23, multiplicity_base_pow (by decide), ite_eq_right h2not, zero_add, add_zero,
              hNj_mult2 j]
          have hmod2 : (a j + 2) % 2 = a j % 2 := by omega
          by_cases hodd : (a j + 2) % 2 = 1
          · rw [ite_eq_left hodd]; omega
          · rw [ite_eq_right hodd]; omega
        · by_cases hp3 : p = 3
          · subst hp3
            have h32 : multiplicity 3 (2 ^ (a j % 2)) = 0 :=
              multiplicity_eq_zero_of_not_dvd (fun h => by
                have := Nat.prime_three.dvd_of_dvd_pow h; omega)
            have h3not : 3 ∉ Sj j := fun h => by have := (Finset.mem_filter.mp h).2; omega
            rw [Nat.multiplicity_self (by decide), h32, ite_eq_right h3not, add_zero, add_zero,
                hNj_mult3 j]
            simp
          · have hp5 : 5 ≤ p := by have := hp.two_le; have := hp.eq_two_or_odd; omega
            have hp3_0 : multiplicity p 3 = 0 :=
              multiplicity_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have hp2_0 : multiplicity p (2 ^ (a j % 2)) = 0 :=
              multiplicity_eq_zero_of_not_dvd (fun h => by
                have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega)
            rw [hp3_0, hp2_0, zero_add, zero_add]
            have hiff : p ∈ Sj j ↔ multiplicity p (Nj j) % 2 = 1 := by
              have hne : Dj j ≠ 0 := hDpos.ne'
              change p ∈ (Dj j).primeFactors.filter (fun p => 5 ≤ p) ↔ _
              rw [Finset.mem_filter, Nat.mem_primeFactors]
              constructor
              · rintro ⟨⟨_, hpd, _⟩, _⟩
                exact (prime_dvd_sqfreePart_iff (hNj_pos j) hp).mp hpd
              · intro hodd
                exact ⟨⟨hp, (prime_dvd_sqfreePart_iff (hNj_pos j) hp).mpr hodd, hne⟩, hp5⟩
            by_cases hodd : multiplicity p (Nj j) % 2 = 1
            · rw [ite_eq_left hodd, ite_eq_left (hiff.mpr hodd)]
            · rw [ite_eq_right hodd, ite_eq_right (mt hiff.mp hodd)]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hSj_iff : ∀ j p, p ∈ P →
      (p ∈ Sj j ↔ (multiplicity p (x j) + multiplicity p (x (next j))) % 2 = 1) := by
    intro j p hpP
    obtain ⟨hpr, hp5⟩ := hP_ge5 p hpP
    have hDne : Dj j ≠ 0 := (sqfreePart_pos (Nj j)).ne'
    change p ∈ (Dj j).primeFactors.filter (fun p => 5 ≤ p) ↔ _
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hpd, _⟩, _⟩
      rw [← hNj_mult_ge5 j p hpr hp5]
      exact (prime_dvd_sqfreePart_iff (hNj_pos j) hpr).mp hpd
    · intro hodd
      rw [← hNj_mult_ge5 j p hpr hp5] at hodd
      exact ⟨⟨hpr, (prime_dvd_sqfreePart_iff (hNj_pos j) hpr).mpr hodd, hDne⟩, hp5⟩
  -- Pell equation Zj^2 - Dj * Yj^2 = 1 at every step j
  let Zj : Fin K → ℕ := fun j => (6 * (x j : ℤ) + d).toNat
  let Yj : Fin K → ℕ := fun j => sqRootPart (Nj j)
  have hZj_cast : ∀ j, (Zj j : ℤ) = 6 * (x j : ℤ) + d := fun j =>
    Int.toNat_of_nonneg (by have := (hx_props j).1; rcases hd with rfl | rfl <;> omega)
  have hZj_inj : Function.Injective Zj := by
    intro j₁ j₂ hEq
    have hZ : (Zj j₁ : ℤ) = (Zj j₂ : ℤ) := by exact_mod_cast hEq
    rw [hZj_cast, hZj_cast] at hZ
    exact hx_inj (by omega)
  have hPell_step : ∀ j, (Zj j : ℤ) ^ 2 - (Dj j : ℤ) * (Yj j : ℤ) ^ 2 = 1 := by
    intro j
    have hsq := sqfreePart_mul_sqRootPart_sq (hNj_pos j)
    have hsqZ : (Dj j : ℤ) * (Yj j : ℤ) ^ 2 = (Nj j : ℤ) := by exact_mod_cast hsq
    rw [hsqZ, hZj_cast j]
    have hst := hstep j
    dsimp only [Nj, cycleNj]
    push_cast
    rw [pow_add]
    have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
    linear_combination 12 * (x j : ℤ) * hst + hd2
  have hYj_not3 : ∀ j, ¬ 3 ∣ Yj j := by
    intro j h3
    have := (prime_dvd_sqRootPart_iff (hNj_pos j) Nat.prime_three).mp h3
    rw [hNj_mult3 j] at this
    omega
  have hYj_primes : ∀ j p, Nat.Prime p → p ∣ Yj j → p = 2 ∨ p ∈ P := by
    intro j p hp hpd
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : p ≠ 3 := fun h => hYj_not3 j (h ▸ hpd)
      have hp5 : 5 ≤ p := by have := hp.two_le; have := hp.eq_two_or_odd; omega
      have h2 := (prime_dvd_sqRootPart_iff (hNj_pos j) hp).mp hpd
      rw [hNj_mult_ge5 j p hp hp5] at h2
      have : Fact (Nat.Prime p) := ⟨hp⟩
      rw [Nat.mem_primeFactors]
      refine ⟨hp, ?_, hprod_pos.ne'⟩
      have hpos : 1 ≤ multiplicity p (x j) ∨ 1 ≤ multiplicity p (x (next j)) := by omega
      rcases hpos with h1 | h2'
      · have hd1 : p ∣ x j := by
          have hne : x j ≠ 0 := by have := (hx_props j).1; omega
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) hne).mpr h1
        exact dvd_trans hd1 (Finset.dvd_prod_of_mem x (Finset.mem_univ j))
      · have hd2 : p ∣ x (next j) := by
          have hne : x (next j) ≠ 0 := by have := (hx_props (next j)).1; omega
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) hne).mpr h2'
        exact dvd_trans hd2 (Finset.dvd_prod_of_mem x (Finset.mem_univ (next j)))
  -- Per-discriminant fiber bound helper
  have hfiber_general : ∀ S ⊆ P, ∀ eps < 2,
      let D := 3 * 2 ^ eps * ∏ p ∈ S, p
      let fiber := Finset.univ.filter (fun j : Fin K => Dj j = D)
      (fiber.card ≤ 1 + (P.card - S.card)) ∧
      (S = ∅ → eps = 0 → (d = 1 → fiber.card ≤ P.card) ∧ (d = -1 → fiber.card = 0)) ∧
      (S = ∅ → eps = 1 → (d = 1 → fiber.card = 0) ∧ (d = -1 → fiber.card ≤ P.card)) := by
    intro S hSP eps heps D fiber
    have hD_sqfree : Squarefree D := by
      let T : Finset ℕ := if eps = 0 then insert 3 S else insert 2 (insert 3 S)
      have hT_primes : ∀ q ∈ T, Nat.Prime q := by
        intro q hq
        dsimp only [T] at hq
        split_ifs at hq with h0
        · rcases Finset.mem_insert.mp hq with rfl | hS
          · exact Nat.prime_three
          · exact (hP_ge5 q (hSP hS)).1
        · rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact Nat.prime_two
          · rcases Finset.mem_insert.mp hq' with rfl | hS
            · exact Nat.prime_three
            · exact (hP_ge5 q (hSP hS)).1
      have hD_eq : D = ∏ q ∈ T, q := by
        have h3not : 3 ∉ S := fun h => by have := (hP_ge5 3 (hSP h)).2; omega
        have h2not : 2 ∉ insert 3 S := by
          intro h
          rcases Finset.mem_insert.mp h with h23 | hS
          · omega
          · have := (hP_ge5 2 (hSP hS)).2; omega
        dsimp only [D, T]
        by_cases h0 : eps = 0
        · rw [h0, ite_eq_left rfl, Finset.prod_insert h3not]; simp
        · have h1 : eps = 1 := by omega
          rw [h1, ite_eq_right (by decide : (1 : ℕ) ≠ 0), Finset.prod_insert h2not,
              Finset.prod_insert h3not]; ring
      rw [hD_eq]
      exact squarefree_prod_primes hT_primes
    have hD_gt1 : 1 < D := by
      have hPpos : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun q hq => (hP_ge5 q (hSP hq)).1.pos
      have h2pos : 1 ≤ 2 ^ eps := Nat.one_le_pow _ _ (by decide)
      dsimp only [D]
      nlinarith
    obtain ⟨Z₁, Y₁, hZ₁, hY₁, hPell₁, hgen₁⟩ := pell_solutions_are_powers hD_gt1 hD_sqfree
    -- Associate each j ∈ fiber to its Pell exponent kOf j ≥ 1
    have hex_k : ∀ j ∈ fiber, ∃ k : ℕ, 1 ≤ k ∧
        (Zj j : ℤ) = pellZ Z₁ k ∧ (Yj j : ℤ) = (Y₁ : ℤ) * pellU Z₁ k := by
      intro j hj
      have hDj : Dj j = D := (Finset.mem_filter.mp hj).2
      have hPstep := hPell_step j
      rw [hDj] at hPstep
      exact hgen₁ (Zj j) (Yj j)
        (by have := (hx_props j).1; have := hZj_cast j; rcases hd with rfl | rfl <;> omega)
        (sqRootPart_pos (Nj j)) hPstep
    let kOf : Fin K → ℕ := fun j =>
      if hj : j ∈ fiber then Classical.choose (hex_k j hj) else 0
    have hkOf_spec : ∀ j (hj : j ∈ fiber),
        1 ≤ kOf j ∧ (Zj j : ℤ) = pellZ Z₁ (kOf j) ∧ (Yj j : ℤ) = (Y₁ : ℤ) * pellU Z₁ (kOf j) := by
      intro j hj
      dsimp only [kOf]; rw [dite_eq_left hj]
      exact Classical.choose_spec (hex_k j hj)
    have hkOf_inj : Set.InjOn kOf fiber := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := (hkOf_spec j₁ hj₁).2.1
      have h2 := (hkOf_spec j₂ hj₂).2.1
      rw [hEq] at h1
      exact hZj_inj (by exact_mod_cast h1.trans h2.symm)
    have h3D : 3 ∣ D := ⟨2 ^ eps * ∏ p ∈ S, p, by dsimp only [D]; ring⟩
    have h3_Z1sq : (3 : ℤ) ∣ (Z₁ : ℤ) ^ 2 - 1 := by
      have hEq : (Z₁ : ℤ) ^ 2 - 1 = (D : ℤ) * (Y₁ : ℤ) ^ 2 := by linarith
      rw [hEq]
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr h3D) _
    have hkOf_not3 : ∀ j ∈ fiber, ¬ 3 ∣ kOf j := by
      intro j hj h3k
      have hU3 : (3 : ℤ) ∣ pellU Z₁ 3 := by
        have h3eq : pellU (Z₁ : ℤ) 3 = 4 * (Z₁ : ℤ) ^ 2 - 1 := by simp [pellU]; ring
        rw [h3eq]
        have : 4 * (Z₁ : ℤ) ^ 2 - 1 = 4 * ((Z₁ : ℤ) ^ 2 - 1) + 3 := by ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right h3_Z1sq 4) (dvd_refl 3)
      have hUk : (3 : ℤ) ∣ pellU Z₁ (kOf j) := dvd_trans hU3 (pellU_dvd_of_dvd Z₁ h3k)
      have h3Y : (3 : ℤ) ∣ (Yj j : ℤ) := by
        rw [(hkOf_spec j hj).2.2]
        exact dvd_mul_of_dvd_right hUk _
      exact hYj_not3 j (Int.ofNat_dvd.mp h3Y)
    -- Bound indices with kOf j ≥ 4 via primitive prime divisors landing in P \ S
    let fiber_ge4 := fiber.filter (fun j => 4 ≤ kOf j)
    let fiber_lt4 := fiber.filter (fun j => kOf j < 4)
    have hcard_split : fiber.card = fiber_lt4.card + fiber_ge4.card := by
      have hdisj : Disjoint fiber_lt4 fiber_ge4 := by
        dsimp only [fiber_lt4, fiber_ge4]
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      have hunion : fiber_lt4 ∪ fiber_ge4 = fiber := by
        ext j; simp only [fiber_lt4, fiber_ge4, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h4 : kOf j < 4
          · exact Or.inl ⟨h, h4⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hge4_le : fiber_ge4.card ≤ P.card - S.card := by
      have hex_p : ∀ j ∈ fiber_ge4, ∃ p : ℕ, Nat.Prime p ∧
          (p : ℤ) ∣ pellU Z₁ (kOf j) ∧ ¬ (p : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
          ∀ m : ℕ, 1 ≤ m → m < kOf j → ¬ (p : ℤ) ∣ pellU Z₁ m := by
        intro j hj
        have hjf := (Finset.mem_filter.mp hj).1
        have h4 := (Finset.mem_filter.mp hj).2
        exact lemma_pell_lucas_primitive_prime_divisor (by omega) h4 (hkOf_not3 j hjf)
      let pOf : Fin K → ℕ := fun j =>
        if hj : j ∈ fiber_ge4 then Classical.choose (hex_p j hj) else 0
      have hpOf_spec : ∀ j (hj : j ∈ fiber_ge4),
          Nat.Prime (pOf j) ∧ (pOf j : ℤ) ∣ pellU Z₁ (kOf j) ∧
          ¬ (pOf j : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
          ∀ m : ℕ, 1 ≤ m → m < kOf j → ¬ (pOf j : ℤ) ∣ pellU Z₁ m := by
        intro j hj
        dsimp only [pOf]; rw [dite_eq_left hj]
        exact Classical.choose_spec (hex_p j hj)
      have hcard_sdiff : (P \ S).card = P.card - S.card := Finset.card_sdiff_of_subset hSP
      rw [← hcard_sdiff]
      refine Finset.card_le_card_of_injOn pOf ?_ ?_
      · intro j hj
        have hjf := (Finset.mem_filter.mp hj).1
        obtain ⟨hpr, hpdU, hnot4, _⟩ := hpOf_spec j hj
        have hpY : pOf j ∣ Yj j := by
          apply Int.ofNat_dvd.mp
          rw [(hkOf_spec j hjf).2.2]
          exact dvd_mul_of_dvd_right hpdU _
        have hpne2 : pOf j ≠ 2 := by
          intro h2; rw [h2] at hnot4
          exact hnot4 ⟨2 * ((Z₁ : ℤ) ^ 2 - 1), by ring⟩
        have hpP : pOf j ∈ P := (hYj_primes j (pOf j) hpr hpY).resolve_left hpne2
        have hpnotS : pOf j ∉ S := by
          intro hpS
          have hdD : pOf j ∣ D := by
            dsimp only [D]
            exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
          have hd4 : (pOf j : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) := by
            have hEq : 4 * ((Z₁ : ℤ) ^ 2 - 1) = (D : ℤ) * (4 * (Y₁ : ℤ) ^ 2) := by linarith
            rw [hEq]
            exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdD) _
          exact hnot4 hd4
        exact Finset.mem_sdiff.mpr ⟨hpP, hpnotS⟩
      · intro j₁ hj₁ j₂ hj₂ hEq
        by_contra hne
        have hj₁f := (Finset.mem_filter.mp hj₁).1
        have hj₂f := (Finset.mem_filter.mp hj₂).1
        have hkne : kOf j₁ ≠ kOf j₂ := fun hk => hne (hkOf_inj hj₁f hj₂f hk)
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have h1 := (hpOf_spec j₁ hj₁).2.1
          have h2 := (hpOf_spec j₂ hj₂).2.2.2 (kOf j₁) (hkOf_spec j₁ hj₁f).1 hlt
          rw [hEq] at h1
          exact h2 h1
        · have h2 := (hpOf_spec j₂ hj₂).2.1
          have h1 := (hpOf_spec j₁ hj₁).2.2.2 (kOf j₂) (hkOf_spec j₂ hj₂f).1 hgt
          rw [← hEq] at h2
          exact h1 h2
    -- Analyze kOf j ∈ {1, 2} for j ∈ fiber_lt4
    have hnot_1_if_even : 2 ∣ Z₁ → ∀ j ∈ fiber_lt4, kOf j ≠ 1 := by
      intro h2Z₁ j hj hk1
      have hjf := (Finset.mem_filter.mp hj).1
      have hZeq := (hkOf_spec j hjf).2.1
      rw [hk1, pellZ, hZj_cast j] at hZeq
      have hodd := hx_odd j
      obtain ⟨t, ht⟩ := h2Z₁
      rcases hd with rfl | rfl <;> omega
    have hnot_2_if_odd : ¬ 2 ∣ Z₁ → ∀ j ∈ fiber_lt4, kOf j ≠ 2 := by
      intro hoddZ₁ j hj hk2
      have hjf := (Finset.mem_filter.mp hj).1
      have hZeq := (hkOf_spec j hjf).2.1
      rw [hk2, pellZ, pellZ, pellZ, hZj_cast j] at hZeq
      have hodd := hx_odd j
      rcases hd with rfl | rfl
      · -- d = 1: 6 x j + 1 ≡ 3 (mod 4), while 2 Z₁^2 - 1 ≡ 1 (mod 4) for odd Z₁
        have hZ1mod : Z₁ % 2 = 1 := by omega
        have h4 : (2 * (Z₁ : ℤ) * (Z₁ : ℤ) - 1) % 4 = 1 := by
          have : ∃ t : ℕ, Z₁ = 2 * t + 1 := ⟨Z₁ / 2, by omega⟩
          obtain ⟨t, ht⟩ := this
          rw [ht]; push_cast
          have : 2 * (2 * (t : ℤ) + 1) * (2 * (t : ℤ) + 1) - 1 = 4 * (2 * (t : ℤ) ^ 2 + 2 * t) + 1 := by ring
          omega
        have h3 : (6 * (x j : ℤ) + 1) % 4 = 3 := by omega
        omega
      · -- d = -1: 6 x j - 1 ≡ 2 (mod 3), while 2 Z₁^2 - 1 ≡ 1 (mod 3) since 3 ∣ Z₁^2 - 1
        obtain ⟨t, ht⟩ := h3_Z1sq
        have : 2 * (Z₁ : ℤ) * (Z₁ : ℤ) - 1 = 6 * t + 1 := by linarith
        omega
    have hlt4_le1 : fiber_lt4.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      have hj₁f := (Finset.mem_filter.mp hj₁).1
      have hj₂f := (Finset.mem_filter.mp hj₂).1
      have h1_lt : kOf j₁ < 4 := (Finset.mem_filter.mp hj₁).2
      have h2_lt : kOf j₂ < 4 := (Finset.mem_filter.mp hj₂).2
      have h1_ge := (hkOf_spec j₁ hj₁f).1
      have h2_ge := (hkOf_spec j₂ hj₂f).1
      have h1_n3 := hkOf_not3 j₁ hj₁f
      have h2_n3 := hkOf_not3 j₂ hj₂f
      by_cases hev : 2 ∣ Z₁
      · have h1_n1 := hnot_1_if_even hev j₁ hj₁
        have h2_n1 := hnot_1_if_even hev j₂ hj₂
        exact hkOf_inj hj₁f hj₂f (by omega)
      · have h1_n2 := hnot_2_if_odd hev j₁ hj₁
        have h2_n2 := hnot_2_if_odd hev j₂ hj₂
        exact hkOf_inj hj₁f hj₂f (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · -- S = ∅, eps = 0 (D = 3): (Z₁, Y₁) = (2, 1)
      intro hS0 heps0
      have hD3 : D = 3 := by dsimp only [D]; rw [hS0, heps0]; simp
      rw [hD3] at hPell₁ hgen₁
      obtain ⟨rfl, rfl⟩ := pell_fund_three_unique hZ₁ hY₁ (by simpa using hPell₁)
        (fun Z Y hZ hY hEq => hgen₁ Z Y hZ hY (by simpa using hEq))
      constructor
      · intro hd1
        have hlt4_empty : fiber_lt4 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have hjf := (Finset.mem_filter.mp hj).1
          have hk1 := hnot_1_if_even (by decide) j hj
          have hkn3 := hkOf_not3 j hjf
          have hkl := (Finset.mem_filter.mp hj).2
          have hkg := (hkOf_spec j hjf).1
          have hk2 : kOf j = 2 := by omega
          have hZeq := (hkOf_spec j hjf).2.1
          rw [hk2, hZj_cast j, hd1] at hZeq
          simp only [pellZ] at hZeq
          have := (hx_props j).1
          omega
        rw [hcard_split, hlt4_empty, Finset.card_empty, zero_add]
        rw [hS0, Finset.card_empty, Nat.sub_zero] at hge4_le
        exact hge4_le
      · intro hdm1
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hZeq := (hkOf_spec j hj).2.1
        rw [hZj_cast j, hdm1] at hZeq
        simp only [Nat.cast_ofNat] at hZeq
        have hforbid := theorem_minus_one_forbids_even_Z1 (D := 3) (dvd_refl 3)
          (by norm_num : (2 : ℤ) ^ 2 - 3 * (1 : ℤ) ^ 2 = 1) (dvd_refl 2) (kOf j)
        have hmod : (6 * (x j : ℤ) - 1) % 12 = 5 := by have := hx_odd j; omega
        rw [← hZeq] at hforbid
        exact hforbid (by omega)
    · -- S = ∅, eps = 1 (D = 6): (Z₁, Y₁) = (5, 2)
      intro hS0 heps1
      have hD6 : D = 6 := by dsimp only [D]; rw [hS0, heps1]; simp
      rw [hD6] at hPell₁ hgen₁
      obtain ⟨rfl, rfl⟩ := pell_fund_six_unique hZ₁ hY₁ (by simpa using hPell₁)
        (fun Z Y hZ hY hEq => hgen₁ Z Y hZ hY (by simpa using hEq))
      constructor
      · intro hd1
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hZeq := (hkOf_spec j hj).2.1
        rw [hZj_cast j, hd1] at hZeq
        simp only [Nat.cast_ofNat] at hZeq
        have hmod5 := pellZ_five_mod_twelve (kOf j)
        have hodd := hx_odd j
        rw [← hZeq] at hmod5
        split_ifs at hmod5 <;> omega
      · intro hdm1
        have hlt4_empty : fiber_lt4 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have hjf := (Finset.mem_filter.mp hj).1
          have hk2 := hnot_2_if_odd (by decide) j hj
          have hkn3 := hkOf_not3 j hjf
          have hkl := (Finset.mem_filter.mp hj).2
          have hkg := (hkOf_spec j hjf).1
          have hk1 : kOf j = 1 := by omega
          have hZeq := (hkOf_spec j hjf).2.1
          rw [hk1, hZj_cast j, hdm1] at hZeq
          simp only [pellZ] at hZeq
          have := (hx_props j).1
          omega
        rw [hcard_split, hlt4_empty, Finset.card_empty, zero_add]
        rw [hS0, Finset.card_empty, Nat.sub_zero] at hge4_le
        exact hge4_le
  refine ⟨hx_props, hP_ge5, hSj_sub, hSj_iff, fun S hS eps heps => (hfiber_general S hS eps heps).1, ?_⟩
  have h3 := (hfiber_general ∅ (Finset.empty_subset P) 0 (by decide)).2.1 rfl rfl
  have h6 := (hfiber_general ∅ (Finset.empty_subset P) 1 (by decide)).2.2 rfl rfl
  simp only [pow_zero, pow_one, Finset.prod_empty, mul_one, show (3 : ℕ) * 2 = 6 by decide] at h3 h6
  rcases hd with rfl | rfl
  · have h3' := h3.1 rfl
    have h6' := h6.1 rfl
    omega
  · have h3' := h3.2 rfl
    have h6' := h6.2 rfl
    omega

/-- **Theorem 4 (`theorem_stormer_carmichael_cycle_prime_support`, Main Størmer–Carmichael Bound):**
For EVERY nontrivial `3x ± 1` cycle (`K ≥ 2`, `d ∈ {+1, -1}`, pairwise distinct odd `x_0, ..., x_{K-1}`
with `3 x_j + d = 2^{a_j} x_{j+1}` and `a_j ≥ 1`), letting `P := (∏ j, x_j).primeFactors` and
`ω := P.card`:
1. every prime `p ∈ P` satisfies `Nat.Prime p ∧ 5 ≤ p`, and
2. **`K ≤ (ω + 2) * (2 ^ ω - 1)`**! -/
theorem theorem_stormer_carmichael_cycle_prime_support {K : ℕ} (hK : 2 ≤ K) {d : ℤ}
    (hd : d = 1 ∨ d = -1) {x a : Fin K → ℕ}
    (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1) (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ)) :
    let P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
    (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) ∧ K ≤ (P.card + 2) * (2 ^ P.card - 1) := by
  classical
  set P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
  obtain ⟨_, hP_ge5, hSj_sub, _, hfiber_le, h36_le⟩ :=
    cycle_pell_fiber_bounds hK hd hx_inj hx_odd ha_pos hstep
  refine ⟨hP_ge5, ?_⟩
  have hK_eq : K = ∑ S ∈ P.powerset,
      (Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = S)).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin K)))
      (t := P.powerset) (f := cycleSj hK x a) (fun j _ => Finset.mem_powerset.mpr (hSj_sub j).1)
    simpa [Fintype.card_fin] using hcard
  have hsplit_eps : ∀ S ∈ P.powerset,
      (Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = S)).card ≤
        (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ S, p)).card +
        (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ S, p)).card := by
    intro S _
    have hsub : Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = S) ⊆
        Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ S, p) ∪
        Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ S, p) := by
      intro j hj
      have hSjeq : cycleSj hK x a j = S := (Finset.mem_filter.mp hj).2
      have hDjeq := (hSj_sub j).2
      rw [hSjeq] at hDjeq
      by_cases hev : a j % 2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hev] at hDjeq; exact hDjeq⟩)
      · have h1 : a j % 2 = 1 := by omega
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [h1] at hDjeq; exact hDjeq⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hempty_mem : (∅ : Finset ℕ) ∈ P.powerset := Finset.empty_mem_powerset P
  rw [hK_eq, ← Finset.add_sum_erase _ _ hempty_mem]
  have h0_bound : (Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = ∅)).card ≤ P.card := by
    have hsp := hsplit_eps ∅ hempty_mem
    simp only [pow_zero, pow_one, Finset.prod_empty, mul_one, show (3 : ℕ) * 2 = 6 by decide] at hsp
    exact hsp.trans h36_le
  have hrest_bound :
      ∑ S ∈ P.powerset.erase ∅, (Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = S)).card ≤
        ∑ S ∈ P.powerset.erase ∅, 2 * (1 + (P.card - S.card)) := by
    refine Finset.sum_le_sum fun S hS => ?_
    have hSP : S ∈ P.powerset := Finset.mem_of_mem_erase hS
    have hSsub : S ⊆ P := Finset.mem_powerset.mp hSP
    have h1 := hsplit_eps S hSP
    have h2 : (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ S, p)).card ≤
        1 + (P.card - S.card) := hfiber_le S hSsub 0 (by decide)
    have h3 : (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ S, p)).card ≤
        1 + (P.card - S.card) := hfiber_le S hSsub 1 (by decide)
    omega
  have hsum_all := two_mul_powerset_weight_sum P
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hempty_mem] at hsum_all
  simp only [Finset.card_empty, Nat.sub_zero] at hsum_all
  have h2pow : 1 ≤ 2 ^ P.card := Nat.one_le_pow _ _ (by decide)
  have hfinal : P.card + ∑ S ∈ P.powerset.erase ∅, 2 * (1 + (P.card - S.card)) =
      (P.card + 2) * (2 ^ P.card - 1) := by
    zify [h2pow]
    have hsumZ : (2 * (1 + P.card) : ℤ) +
        ((∑ S ∈ P.powerset.erase ∅, 2 * (1 + (P.card - S.card)) : ℕ) : ℤ) =
        ((P.card + 2 : ℕ) : ℤ) * (2 ^ P.card : ℤ) := by
      exact_mod_cast hsum_all
    push_cast at hsumZ ⊢
    linarith
  omega

/-- **Theorem 5 (`theorem_pell_F2_rank_bound`, Pell Discriminant `𝔽₂`-Rank Rigidity):**
For EVERY nontrivial `3x ± 1` cycle (`K ≥ 2`, `d ∈ {+1, -1}`), let
`stepVec j p := ((multiplicity p (x j) + multiplicity p (x (next j))) : ZMod 2)` be the
`𝔽₂`-exponent difference vector of step `j`. If all `stepVec j` lie in a finite set `V` of
cardinality `≤ 2 ^ R`, then **`K ≤ 2 * (ω + 1) * 2 ^ R`**! -/
theorem theorem_pell_F2_rank_bound {K R : ℕ} (hK : 2 ≤ K) {d : ℤ}
    (hd : d = 1 ∨ d = -1) {x a : Fin K → ℕ}
    (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1) (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ))
    (V : Finset (ℕ → ZMod 2)) (hVcard : V.card ≤ 2 ^ R)
    (hVmem : ∀ j : Fin K,
      (fun p => ((multiplicity p (x j) +
        multiplicity p (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩) : ℕ) : ZMod 2)) ∈ V) :
    let P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
    K ≤ 2 * (P.card + 1) * 2 ^ R := by
  classical
  set P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
  obtain ⟨_, _, hSj_sub, hSj_iff, hfiber_le, _⟩ :=
    cycle_pell_fiber_bounds hK hd hx_inj hx_odd ha_pos hstep
  let toSupp : (ℕ → ZMod 2) → Finset ℕ := fun v => P.filter (fun p => v p = 1)
  let T : Finset (Finset ℕ) := V.image toSupp
  have hSj_eq : ∀ j : Fin K,
      cycleSj hK x a j =
        toSupp (fun p => ((multiplicity p (x j) + multiplicity p (x (cycleNext hK j)) : ℕ) : ZMod 2)) := by
    intro j
    ext p
    dsimp only [toSupp]
    rw [Finset.mem_filter]
    constructor
    · intro hp
      have hpP : p ∈ P := (hSj_sub j).1 hp
      have hodd := (hSj_iff j p hpP).mp hp
      refine ⟨hpP, ?_⟩
      have h2 : ((multiplicity p (x j) + multiplicity p (x (cycleNext hK j))) % 2 : ℕ) = 1 := hodd
      rw [← ZMod.natCast_mod, h2, Nat.cast_one]
    · rintro ⟨hpP, hv1⟩
      refine (hSj_iff j p hpP).mpr ?_
      rw [← ZMod.natCast_mod] at hv1
      have hlt : (multiplicity p (x j) + multiplicity p (x (cycleNext hK j))) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : (multiplicity p (x j) + multiplicity p (x (cycleNext hK j))) % 2 = 0 ∨
          (multiplicity p (x j) + multiplicity p (x (cycleNext hK j))) % 2 = 1) with h0 | h1
      · rw [h0, Nat.cast_zero] at hv1
        exact absurd hv1 zero_ne_one
      · exact h1
  have hSj_in_T : ∀ j : Fin K, cycleSj hK x a j ∈ T := fun j =>
    Finset.mem_image.mpr ⟨_, hVmem j, (hSj_eq j).symm⟩
  have hK_eq : K = ∑ S ∈ T, (Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = S)).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin K)))
      (t := T) (f := cycleSj hK x a) (fun j _ => hSj_in_T j)
    simpa [Fintype.card_fin] using hcard
  have hterm : ∀ S ∈ T,
      (Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = S)).card ≤ 2 * (P.card + 1) := by
    intro S hS
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    have hSsub : toSupp v ⊆ P := Finset.filter_subset _ _
    have hsub : Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = toSupp v) ⊆
        Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ toSupp v, p) ∪
        Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ toSupp v, p) := by
      intro j hj
      have hSjeq : cycleSj hK x a j = toSupp v := (Finset.mem_filter.mp hj).2
      have hDjeq := (hSj_sub j).2
      rw [hSjeq] at hDjeq
      by_cases hev : a j % 2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hev] at hDjeq; exact hDjeq⟩)
      · have h1 : a j % 2 = 1 := by omega
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [h1] at hDjeq; exact hDjeq⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ toSupp v, p)).card ≤
        1 + (P.card - (toSupp v).card) := hfiber_le (toSupp v) hSsub 0 (by decide)
    have h3 : (Finset.univ.filter (fun j : Fin K => cycleDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ toSupp v, p)).card ≤
        1 + (P.card - (toSupp v).card) := hfiber_le (toSupp v) hSsub 1 (by decide)
    omega
  have hsum : K ≤ T.card * (2 * (P.card + 1)) := by
    rw [hK_eq]
    calc ∑ S ∈ T, (Finset.univ.filter (fun j : Fin K => cycleSj hK x a j = S)).card
        ≤ ∑ _S ∈ T, (2 * (P.card + 1)) := Finset.sum_le_sum hterm
      _ = T.card * (2 * (P.card + 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hTcard : T.card ≤ 2 ^ R := (Finset.card_image_le).trans hVcard
  calc K ≤ T.card * (2 * (P.card + 1)) := hsum
    _ ≤ 2 ^ R * (2 * (P.card + 1)) := Nat.mul_le_mul_right _ hTcard
    _ = 2 * (P.card + 1) * 2 ^ R := by ring

/-- Corollary of `theorem_pell_F2_rank_bound` for an explicit `R`-element `𝔽₂`-spanning family `B`. -/
theorem theorem_pell_F2_span_rank_bound {K R : ℕ} (hK : 2 ≤ K) {d : ℤ}
    (hd : d = 1 ∨ d = -1) {x a : Fin K → ℕ}
    (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1) (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ))
    (B : Fin R → (ℕ → ZMod 2))
    (hspan : ∀ j : Fin K, ∃ c : Fin R → ZMod 2,
      (fun p => ((multiplicity p (x j) +
        multiplicity p (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩) : ℕ) : ZMod 2)) =
      fun p => ∑ i : Fin R, c i * B i p) :
    let P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
    K ≤ 2 * (P.card + 1) * 2 ^ R := by
  classical
  let V : Finset (ℕ → ZMod 2) :=
    (Finset.univ : Finset (Fin R → ZMod 2)).image (fun c p => ∑ i : Fin R, c i * B i p)
  have hVcard : V.card ≤ 2 ^ R := by
    calc V.card ≤ (Finset.univ : Finset (Fin R → ZMod 2)).card := Finset.card_image_le
      _ = 2 ^ R := by simp [Fintype.card_pi, ZMod.card]
  have hVmem : ∀ j : Fin K,
      (fun p => ((multiplicity p (x j) +
        multiplicity p (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩) : ℕ) : ZMod 2)) ∈ V := by
    intro j
    obtain ⟨c, hc⟩ := hspan j
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩
  exact theorem_pell_F2_rank_bound hK hd hx_inj hx_odd ha_pos hstep V hVcard hVmem

/-! ## Section 5: Frozen `Collatz.iter` Corollaries (Unconditional `ω ≥ 14` & `RawFloor 71` `ω ≥ 32`) -/

/-- Product of all odd elements visited along `i ∈ {0, ..., L - 1}` in a frozen `Collatz.iter` orbit. -/
def frozenCycleOddProd (n L : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1), Collatz.iter i n

/-- Set of distinct primes dividing the odd elements of a frozen `Collatz.iter` orbit. -/
def frozenCyclePrimeSupport (n L : ℕ) : Finset ℕ :=
  (frozenCycleOddProd n L).primeFactors

/-- Squarefree radical `rad(P(C)) = ∏_{p ∈ P} p` of the odd elements of a frozen `Collatz.iter` orbit. -/
def frozenCycleRad (n L : ℕ) : ℕ :=
  ∏ p ∈ frozenCyclePrimeSupport n L, p

private lemma frozen_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private lemma frozen_iter_mul_period {L n : ℕ} (hcyc : Collatz.iter L n = n) (m : ℕ) :
    Collatz.iter (m * L) n = n := by
  induction m with
  | zero => simp [Collatz.iter]
  | succ m ih => rw [Nat.succ_mul, frozen_iter_add, ih, hcyc]

private lemma frozen_iter_mod_period {L n : ℕ} (hcyc : Collatz.iter L n = n) (t : ℕ) :
    Collatz.iter t n = Collatz.iter (t % L) n := by
  have hdiv : L * (t / L) + t % L = t := Nat.div_add_mod t L
  conv_lhs => rw [← hdiv, Nat.mul_comm, frozen_iter_add, frozen_iter_mul_period hcyc]

private lemma frozen_iter_pos (k n : ℕ) (hn : 0 < n) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    simp only [Collatz.step]
    split <;> omega

private lemma frozen_oddCount_succ (L n : ℕ) :
    oddCount (L + 1) n = oddCount L n + (if Collatz.iter L n % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · rfl

private lemma frozen_oddCount_add (a b n : ℕ) :
    oddCount (a + b) n = oddCount a n + oddCount b (Collatz.iter a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, frozen_oddCount_succ, frozen_oddCount_succ, ih, frozen_iter_add]
    omega

private lemma frozen_oddCount_mono {a b n : ℕ} (hab : a ≤ b) : oddCount a n ≤ oddCount b n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [frozen_oddCount_add]
  omega

private lemma frozen_oddCount_shift {L n : ℕ} (hcyc : Collatz.iter L n = n) (i : ℕ) :
    oddCount L (Collatz.iter i n) = oddCount L n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    have hcyc' : Collatz.iter L (Collatz.step n) = Collatz.step n := by
      have h1 : Collatz.iter (L + 1) n = Collatz.step n := by
        rw [frozen_iter_add, hcyc]; rfl
      rw [Nat.add_comm, frozen_iter_add] at h1
      exact h1
    have hshift1 : oddCount L (Collatz.step n) = oddCount L n := by
      have h1 := frozen_oddCount_add 1 L n
      have h2 := frozen_oddCount_succ L n
      have h10 : oddCount 1 n = if n % 2 = 1 then 1 else 0 := by
        have := frozen_oddCount_succ 0 n
        simp [oddCount, Collatz.iter] at this ⊢
        exact this
      rw [Nat.add_comm 1 L] at h1
      rw [hcyc] at h2
      have hi1 : Collatz.iter 1 n = Collatz.step n := rfl
      rw [hi1, h10] at h1
      omega
    change oddCount L (Collatz.iter i (Collatz.step n)) = oddCount L n
    rw [ih hcyc', hshift1]

private lemma frozen_halves_even (a u : ℕ) :
    ∀ t < a, Collatz.iter t (2 ^ a * u) = 2 ^ (a - t) * u ∧
      Collatz.iter t (2 ^ a * u) % 2 = 0 := by
  induction a with
  | zero => intro t ht; omega
  | succ a ih =>
    intro t ht
    cases t with
    | zero =>
      refine ⟨by simp [Collatz.iter], ?_⟩
      simp only [Collatz.iter]
      rw [pow_succ', mul_assoc]; omega
    | succ t =>
      have hstep : Collatz.step (2 ^ (a + 1) * u) = 2 ^ a * u := by
        have hm : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by rw [pow_succ', mul_assoc]
        have hev : (2 ^ (a + 1) * u) % 2 = 0 := by omega
        unfold Collatz.step
        rw [ite_eq_left hev, hm]
        exact Nat.mul_div_cancel_left (2 ^ a * u) (by decide : 0 < 2)
      have hiter : Collatz.iter (t + 1) (2 ^ (a + 1) * u) = Collatz.iter t (2 ^ a * u) := by
        change Collatz.iter t (Collatz.step (2 ^ (a + 1) * u)) = _
        rw [hstep]
      rw [hiter, Nat.succ_sub_succ]
      exact ih t (by omega)

private lemma frozen_syrStep_oddCount_and_evens {m : ℕ} (hm : m % 2 = 1) :
    oddCount (syrExp m + 1) m = 1 ∧
    ∀ u : ℕ, 0 < u → u < syrExp m + 1 → Collatz.iter u m % 2 = 0 := by
  have hstep : Collatz.step m = 2 ^ syrExp m * syrStep m := by
    simp only [Collatz.step, show ¬ m % 2 = 0 by omega, ↓reduceIte]
    exact (syrStep_factor m).symm
  have hev : ∀ u : ℕ, 0 < u → u < syrExp m + 1 → Collatz.iter u m % 2 = 0 := by
    intro u hu1 hu2
    cases u with
    | zero => omega
    | succ t =>
      change Collatz.iter t (Collatz.step m) % 2 = 0
      rw [hstep]
      exact (frozen_halves_even (syrExp m) (syrStep m) t (by omega)).2
  have hodd : oddCount (syrExp m + 1) m = 1 := by
    unfold oddCount
    have hsing : (Finset.range (syrExp m + 1)).filter (fun i => Collatz.iter i m % 2 = 1) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hodd_i⟩
        by_contra hi0
        have := hev i (by omega) hlt
        omega
      · rintro rfl
        exact ⟨by omega, hm⟩
    rw [hsing, Finset.card_singleton]
  exact ⟨hodd, hev⟩

private lemma frozen_syrIter_oddCount {m : ℕ} (hm : m % 2 = 1) : ∀ k : ℕ,
    oddCount (k + (syrPath k m).sum) m = k := by
  intro k
  induction k generalizing m with
  | zero => simp [syrPath, oddCount]
  | succ k ih =>
    simp only [syrPath, List.sum_cons]
    have hrew : k + 1 + (syrExp m + (syrPath k (syrStep m)).sum) =
        (syrExp m + 1) + (k + (syrPath k (syrStep m)).sum) := by omega
    rw [hrew, frozen_oddCount_add, (frozen_syrStep_oddCount_and_evens hm).1,
        ← syrStep_eq_iter hm, ih (syrStep_odd m)]
    omega

/-- Extract a minimal-period odd Syracuse cycle `(K, x, a)` directly from any
`IsNontrivialFrozenCycle n L`, preserving exact prime support `frozenCyclePrimeSupport n L`. -/
private lemma frozen_cycle_to_syracuse_cycle {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ (L_min K : ℕ) (x a : Fin K → ℕ),
      IsNontrivialFrozenCycle n L_min ∧
      L_min ≤ L ∧
      K = oddCount L_min n ∧
      2 ≤ K ∧
      Function.Injective x ∧
      (∀ j, x j % 2 = 1) ∧
      (∀ j, 1 ≤ a j) ∧
      (∀ j : Fin K,
        3 * (x j : ℤ) + 1 = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ : ℤ)) ∧
      frozenCyclePrimeSupport n L = (∏ j : Fin K, x j).primeFactors ∧
      (∀ j : Fin K, ∃ i < L, Collatz.iter i n = x j) := by
  classical
  -- Step 1: minimal period L_min of n
  have hexP : ∃ m : ℕ, 1 ≤ m ∧ Collatz.iter m n = n := ⟨L, h.1, h.2.1⟩
  let L_min := Nat.find hexP
  have hLmin_spec := Nat.find_spec hexP
  have hLmin_le : L_min ≤ L := Nat.find_min' hexP ⟨h.1, h.2.1⟩
  have hmin_cyc : IsNontrivialFrozenCycle n L_min := ⟨hLmin_spec.1, hLmin_spec.2, h.2.2.1, h.2.2.2⟩
  have hmin_inj : ∀ i j : ℕ, i < L_min → j < L_min → Collatz.iter i n = Collatz.iter j n → i = j := by
    intro i j hi hj hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper : Collatz.iter (j - i) n = n := by
        have hstep1 : Collatz.iter (L_min - j) (Collatz.iter i n) = Collatz.iter (L_min - j) (Collatz.iter j n) :=
          congrArg (Collatz.iter (L_min - j)) hEq
        rw [← frozen_iter_add, ← frozen_iter_add, Nat.add_sub_cancel' hj.le, hLmin_spec.2] at hstep1
        have hadd : i + (L_min - j) + (j - i) = L_min := by omega
        have hstep2 : Collatz.iter (j - i) n = Collatz.iter (i + (L_min - j) + (j - i)) n := by
          rw [frozen_iter_add, hstep1]
        rw [hadd, hLmin_spec.2] at hstep2
        exact hstep2
      have := Nat.find_min' hexP ⟨by omega, hper⟩
      omega
    · have hper : Collatz.iter (i - j) n = n := by
        have hstep1 : Collatz.iter (L_min - i) (Collatz.iter j n) = Collatz.iter (L_min - i) (Collatz.iter i n) :=
          congrArg (Collatz.iter (L_min - i)) hEq.symm
        rw [← frozen_iter_add, ← frozen_iter_add, Nat.add_sub_cancel' hi.le, hLmin_spec.2] at hstep1
        have hadd : j + (L_min - i) + (i - j) = L_min := by omega
        have hstep2 : Collatz.iter (i - j) n = Collatz.iter (j + (L_min - i) + (i - j)) n := by
          rw [frozen_iter_add, hstep1]
        rw [hadd, hLmin_spec.2] at hstep2
        exact hstep2
      have := Nat.find_min' hexP ⟨by omega, hper⟩
      omega
  -- Step 2: get K ≥ 190537 ≥ 2 and pick an odd starting point x₀ = iter i₀ n
  have hlen := unconditional_frozen_cycle_length_ge_492531 hmin_cyc
  set K := oddCount L_min n
  have hK2 : 2 ≤ K := by have := hlen.2.2.1; omega
  have hodd_nonempty : ((Finset.range L_min).filter (fun i => Collatz.iter i n % 2 = 1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : K = 0 := by dsimp only [K, oddCount]; rw [hemp, Finset.card_empty]
    omega
  obtain ⟨i₀, hi₀⟩ := hodd_nonempty
  rw [Finset.mem_filter, Finset.mem_range] at hi₀
  set x₀ := Collatz.iter i₀ n
  have hx₀_odd : x₀ % 2 = 1 := hi₀.2
  have hx₀_cyc : Collatz.iter L_min x₀ = x₀ := by
    dsimp only [x₀]
    rw [← frozen_iter_add, Nat.add_comm, frozen_iter_add, hLmin_spec.2]
  have hx₀_oddCount : oddCount L_min x₀ = K := frozen_oddCount_shift hLmin_spec.2 i₀
  have hx₀_inj : ∀ u v : ℕ, u < L_min → v < L_min → Collatz.iter u x₀ = Collatz.iter v x₀ → u = v := by
    intro u v hu hv hEq
    dsimp only [x₀] at hEq
    rw [← frozen_iter_add, ← frozen_iter_add,
        frozen_iter_mod_period hLmin_spec.2 (i₀ + u),
        frozen_iter_mod_period hLmin_spec.2 (i₀ + v)] at hEq
    have hmod_eq := hmin_inj _ _ (Nat.mod_lt _ hLmin_spec.1) (Nat.mod_lt _ hLmin_spec.1) hEq
    have hmod_eval : ∀ w < L_min,
        (i₀ + w) % L_min = if i₀ + w < L_min then i₀ + w else i₀ + w - L_min := by
      intro w hw
      by_cases hlt : i₀ + w < L_min
      · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [ite_eq_right hlt]
        have heq : i₀ + w = (i₀ + w - L_min) + L_min := by omega
        have hlt' : i₀ + w - L_min < L_min := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
    rw [hmod_eval u hu, hmod_eval v hv] at hmod_eq
    split_ifs at hmod_eq <;> omega
  -- Step 3: relate Syracuse step times t j := j + (syrPath j x₀).sum to L_min
  let t : ℕ → ℕ := fun j => j + (syrPath j x₀).sum
  have ht_succ : ∀ j : ℕ, t (j + 1) = t j + (syrExp (syrIter j x₀) + 1) := by
    intro j
    have hsum_succ : ∀ k m : ℕ, (syrPath (k + 1) m).sum = (syrPath k m).sum + syrExp (syrIter k m) := by
      intro k
      induction k with
      | zero => intro m; simp [syrPath, syrIter]
      | succ k ih =>
        intro m
        change (syrExp m :: syrPath (k + 1) (syrStep m)).sum =
          (syrExp m :: syrPath k (syrStep m)).sum + syrExp (syrIter k (syrStep m))
        simp only [List.sum_cons]
        rw [ih (syrStep m)]
        omega
    dsimp only [t]
    rw [hsum_succ j x₀]
    omega
  have ht_strictMono : StrictMono t := strictMono_nat_of_lt_succ fun j => by
    rw [ht_succ j]; omega
  have ht_lt_Lmin : ∀ j < K, t j < L_min := by
    intro j hj
    by_contra hge
    have hle : L_min ≤ t j := by omega
    have h1 := frozen_oddCount_mono (n := x₀) hle
    rw [hx₀_oddCount, frozen_syrIter_oddCount hx₀_odd j] at h1
    omega
  have htK_eq : t K = L_min := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := frozen_oddCount_mono (n := x₀) (show t K + 1 ≤ L_min by omega)
      rw [frozen_oddCount_succ, frozen_syrIter_oddCount hx₀_odd K, hx₀_oddCount] at h1
      have hoddK : Collatz.iter (t K) x₀ % 2 = 1 := by
        rw [← syrIter_eq_iter K x₀ hx₀_odd]
        exact syrIter_odd K x₀ hx₀_odd
      rw [ite_eq_left hoddK] at h1
      omega
    · have hprev_lt : t (K - 1) < L_min := ht_lt_Lmin (K - 1) (by omega)
      have hsuccK : t K = t (K - 1) + (syrExp (syrIter (K - 1) x₀) + 1) := by
        have := ht_succ (K - 1)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hev := (frozen_syrStep_oddCount_and_evens (syrIter_odd (K - 1) x₀ hx₀_odd)).2
        (L_min - t (K - 1)) (by omega) (by omega)
      have hiter_eq : Collatz.iter (L_min - t (K - 1)) (syrIter (K - 1) x₀) = x₀ := by
        rw [syrIter_eq_iter (K - 1) x₀ hx₀_odd, ← frozen_iter_add,
            Nat.add_sub_cancel' hprev_lt.le, hx₀_cyc]
      rw [hiter_eq] at hev
      omega
  -- Step 4: define x, a on Fin K and verify all properties
  let x : Fin K → ℕ := fun j => syrIter j.1 x₀
  let a : Fin K → ℕ := fun j => syrExp (x j)
  have hx_iter : ∀ j : Fin K, x j = Collatz.iter (t j.1) x₀ := fun j =>
    syrIter_eq_iter j.1 x₀ hx₀_odd
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ hEq
    rw [hx_iter j₁, hx_iter j₂] at hEq
    have ht_eq := hx₀_inj (t j₁.1) (t j₂.1) (ht_lt_Lmin j₁.1 j₁.2) (ht_lt_Lmin j₂.1 j₂.2) hEq
    exact Fin.ext (ht_strictMono.injective ht_eq)
  have hx_odd : ∀ j : Fin K, x j % 2 = 1 := fun j => syrIter_odd j.1 x₀ hx₀_odd
  have ha_pos : ∀ j : Fin K, 1 ≤ a j := fun j => syrExp_pos (hx_odd j)
  have hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + 1 = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ) := by
    intro j
    have hfac : 2 ^ a j * syrStep (x j) = 3 * x j + 1 := syrStep_factor (x j)
    have hnext_eq : x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ = syrStep (x j) := by
      have hstep_iter : ∀ k m : ℕ, syrIter (k + 1) m = syrStep (syrIter k m) := by
        intro k
        induction k with
        | zero => intro m; rfl
        | succ k ih => intro m; exact ih (syrStep m)
      by_cases hlast : j.1 + 1 < K
      · dsimp only [x]
        rw [Nat.mod_eq_of_lt hlast, hstep_iter]
      · have hjK : j.1 + 1 = K := by omega
        dsimp only [x]
        rw [hjK, Nat.mod_self]
        have hKeq : syrIter K x₀ = x₀ := by
          rw [syrIter_eq_iter K x₀ hx₀_odd]
          change Collatz.iter (t K) x₀ = x₀
          rw [htK_eq, hx₀_cyc]
        calc syrIter 0 x₀ = x₀ := rfl
          _ = syrIter K x₀ := hKeq.symm
          _ = syrIter (j.1 + 1) x₀ := by rw [hjK]
          _ = syrStep (syrIter j.1 x₀) := hstep_iter j.1 x₀
    rw [hnext_eq]
    exact_mod_cast hfac.symm
  have hx_mem_L : ∀ j : Fin K, ∃ i < L, Collatz.iter i n = x j := by
    intro j
    refine ⟨(i₀ + t j.1) % L, Nat.mod_lt _ h.1, ?_⟩
    rw [← frozen_iter_mod_period h.2.1, frozen_iter_add, ← hx_iter j]
  -- Step 5: prime support equality frozenCyclePrimeSupport n L = (∏ j, x j).primeFactors
  have hsupp_eq : frozenCyclePrimeSupport n L = (∏ j : Fin K, x j).primeFactors := by
    have hprod1_pos : 0 < frozenCycleOddProd n L :=
      Finset.prod_pos fun i _ => frozen_iter_pos i n h.2.2.1
    have hprod2_pos : 0 < ∏ j : Fin K, x j :=
      Finset.prod_pos fun j _ => by have := hx_odd j; omega
    ext p
    rw [frozenCyclePrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
    simp only [hprod1_pos.ne', hprod2_pos.ne', ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      refine ⟨hp, ?_⟩
      obtain ⟨i, hi, hp_i⟩ := (prime_dvd_finset_prod_iff hp _ _).mp hdvd
      rw [Finset.mem_filter, Finset.mem_range] at hi
      -- Every odd orbit element Collatz.iter i n equals some x j
      have hcard_map : (Finset.univ.image (fun j : Fin K => t j.1)).card = K := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (ht_strictMono.injective h)),
            Finset.card_univ, Fintype.card_fin]
      have hsub_odds : Finset.univ.image (fun j : Fin K => t j.1) ⊆
          (Finset.range L_min).filter (fun u => Collatz.iter u x₀ % 2 = 1) := by
        intro u hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ht_lt_Lmin j.1 j.2, by rw [← hx_iter j]; exact hx_odd j⟩
      have heq_odds : Finset.univ.image (fun j : Fin K => t j.1) =
          (Finset.range L_min).filter (fun u => Collatz.iter u x₀ % 2 = 1) :=
        Finset.eq_of_subset_of_card_le hsub_odds (by rw [hcard_map]; exact le_of_eq hx₀_oddCount)
      -- Express Collatz.iter i n as Collatz.iter u x₀ with u < L_min
      let u := (i + L_min - i₀ % L_min) % L_min
      have hu_lt : u < L_min := Nat.mod_lt _ hLmin_spec.1
      have hiter_u : Collatz.iter u x₀ = Collatz.iter i n := by
        dsimp only [x₀]
        rw [← frozen_iter_add, frozen_iter_mod_period hLmin_spec.2 (i₀ + u),
            frozen_iter_mod_period hLmin_spec.2 i]
        congr 1
        dsimp only [u]
        have hi0_lt : i₀ % L_min = i₀ := Nat.mod_eq_of_lt hi₀.1
        rw [hi0_lt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i₀ + (i + L_min - i₀) = i + L_min by omega, Nat.add_mod_right]
      have hu_mem : u ∈ (Finset.range L_min).filter (fun u => Collatz.iter u x₀ % 2 = 1) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hu_lt, by rw [hiter_u]; exact hi.2⟩
      rw [← heq_odds] at hu_mem
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hu_mem
      have hxj_eq : x j = Collatz.iter i n := by rw [hx_iter j, hj_eq, hiter_u]
      rw [← hxj_eq] at hp_i
      exact dvd_trans hp_i (Finset.dvd_prod_of_mem x (Finset.mem_univ j))
    · rintro ⟨hp, hdvd⟩
      refine ⟨hp, ?_⟩
      obtain ⟨j, _, hp_j⟩ := (prime_dvd_finset_prod_iff hp _ _).mp hdvd
      obtain ⟨i, hi_lt, hi_eq⟩ := hx_mem_L j
      have hi_mem : i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hi_lt, by rw [hi_eq]; exact hx_odd j⟩
      rw [← hi_eq] at hp_j
      exact dvd_trans hp_j (Finset.dvd_prod_of_mem (fun i => Collatz.iter i n) hi_mem)
  exact ⟨L_min, K, x, a, hmin_cyc, hLmin_le, rfl, hK2, hx_inj, hx_odd, ha_pos, hstep,
    hsupp_eq, hx_mem_L⟩

/-! ### Prime-Counting & Radical Lower Bound Helpers -/

private lemma exists_large_prime_of_card_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) {M : ℕ}
    (hcard : ((Finset.range M).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card < P.card) :
    ∃ p ∈ P, M ≤ p := by
  by_contra hno
  push Not at hno
  have hsub : P ⊆ (Finset.range M).filter (fun p => Nat.Prime p ∧ 5 ≤ p) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hno p hp, hP p hp⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma prod_ge_first_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) {M : ℕ} (hM : 1 ≤ M)
    (hcard : ((Finset.range (M + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card ≤ P.card) :
    ∏ q ∈ (Finset.range (M + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p), q ≤ ∏ p ∈ P, p := by
  classical
  set Q := (Finset.range (M + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  have hdisj1 : Disjoint (P ∩ Q) (P \ Q) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (P ∩ Q) (Q \ P) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hU1 : (P ∩ Q) ∪ (P \ Q) = P := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hU2 : (P ∩ Q) ∪ (Q \ P) = Q := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hP_split : ∏ p ∈ P, p = (∏ p ∈ P ∩ Q, p) * (∏ p ∈ P \ Q, p) := by
    rw [← Finset.prod_union hdisj1, hU1]
  have hQ_split : ∏ q ∈ Q, q = (∏ q ∈ P ∩ Q, q) * (∏ q ∈ Q \ P, q) := by
    rw [← Finset.prod_union hdisj2, hU2]
  have hcard_sdiff : (Q \ P).card ≤ (P \ Q).card := by
    have h1 := Finset.card_sdiff_add_card_inter Q P
    have h2 := Finset.card_sdiff_add_card_inter P Q
    rw [Finset.inter_comm] at h1
    omega
  have hQ_ub : ∏ q ∈ Q \ P, q ≤ M ^ (Q \ P).card := by
    calc ∏ q ∈ Q \ P, q ≤ ∏ _q ∈ Q \ P, M := by
          refine Finset.prod_le_prod fun q hq => ?_
          have hmem := (Finset.mem_sdiff.mp hq).1
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
          omega
      _ = M ^ (Q \ P).card := Finset.prod_const M
  have hP_lb : M ^ (P \ Q).card ≤ ∏ p ∈ P \ Q, p := by
    calc M ^ (P \ Q).card = ∏ _p ∈ P \ Q, M := (Finset.prod_const M).symm
      _ ≤ ∏ p ∈ P \ Q, p := by
          refine Finset.prod_le_prod fun p hp => ?_
          obtain ⟨hpP, hpnotQ⟩ := Finset.mem_sdiff.mp hp
          by_contra hlt
          have hle : p < M + 1 := by omega
          exact hpnotQ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle, hP p hpP⟩)
  have hpow_le : M ^ (Q \ P).card ≤ M ^ (P \ Q).card := Nat.pow_le_pow_right hM hcard_sdiff
  rw [hP_split, hQ_split]
  exact Nat.mul_le_mul_left _ (hQ_ub.trans (hpow_le.trans hP_lb))

private lemma stormer_bound_mono {a b : ℕ} (hab : a ≤ b) :
    (a + 2) * (2 ^ a - 1) ≤ (b + 2) * (2 ^ b - 1) := by
  have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma omega_ge_14_of_K_ge_190537 {K ω : ℕ} (hK : 190537 ≤ K)
    (hbound : K ≤ (ω + 2) * (2 ^ ω - 1)) : 14 ≤ ω := by
  by_contra hlt
  have hle : ω ≤ 13 := by omega
  have h1 := stormer_bound_mono hle
  have h2 : (13 + 2) * (2 ^ 13 - 1) = 122865 := by decide
  omega

private lemma omega_ge_32_of_K_ge_72057431991 {K ω : ℕ} (hK : 72057431991 ≤ K)
    (hbound : K ≤ (ω + 2) * (2 ^ ω - 1)) : 32 ≤ ω := by
  by_contra hlt
  have hle : ω ≤ 31 := by omega
  have h1 := stormer_bound_mono hle
  have h2 : (31 + 2) * (2 ^ 31 - 1) = 70866960351 := by decide
  omega

private lemma primes_ge5_lt_53_card :
    ((Finset.range 53).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card = 13 := by decide

private lemma primes_ge5_le_53_card_and_prod :
    ((Finset.range 54).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card = 14 ∧
    ∏ p ∈ (Finset.range 54).filter (fun p => Nat.Prime p ∧ 5 ≤ p), p = 5431526412865007455 := by
  decide

private lemma primes_ge5_lt_139_card :
    ((Finset.range 139).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card = 31 := by decide

private lemma primes_ge5_le_139_card_and_prod :
    ((Finset.range 140).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card = 32 ∧
    ∏ p ∈ (Finset.range 140).filter (fun p => Nat.Prime p ∧ 5 ≤ p), p =
      1669107775099865011251538855274990009561055775533405515 := by
  decide

/-- **Theorem 6 (`theorem_unconditional_frozen_cycle_prime_support_ge_14`, 100% Unconditional):**
With **ZERO external hypotheses, ZERO `RawFloor`, ZERO Tao/Baker/Subspace black boxes, and ZERO
custom axioms**, EVERY nontrivial periodic orbit `IsNontrivialFrozenCycle n L` of frozen
`Collatz.iter` satisfies:
1. **`14 ≤ (frozenCyclePrimeSupport n L).card`** (at least `14` distinct odd primes `≥ 5` divide
   the odd elements of the cycle),
2. **`∃ p ≥ 53`** prime dividing an odd element of the cycle, and
3. **`5,431,526,412,865,007,455 ≤ frozenCycleRad n L`** (and `2 ^ 62 < frozenCycleRad n L`)! -/
theorem theorem_unconditional_frozen_cycle_prime_support_ge_14 {n L : ℕ}
    (h : IsNontrivialFrozenCycle n L) :
    14 ≤ (frozenCyclePrimeSupport n L).card ∧
    (∃ p ∈ frozenCyclePrimeSupport n L, Nat.Prime p ∧ 53 ≤ p ∧
      ∃ i < L, Collatz.iter i n % 2 = 1 ∧ p ∣ Collatz.iter i n) ∧
    5431526412865007455 ≤ frozenCycleRad n L ∧
    2 ^ 62 < frozenCycleRad n L := by
  obtain ⟨L_min, K, x, a, hmin_cyc, _, hK_eq, hK2, hx_inj, hx_odd, ha_pos, hstep,
    hsupp_eq, hx_mem_L⟩ := frozen_cycle_to_syracuse_cycle h
  have hK190 : 190537 ≤ K := by
    rw [hK_eq]
    exact (unconditional_frozen_cycle_length_ge_492531 hmin_cyc).2.2.1
  obtain ⟨hP_ge5, hSC⟩ :=
    theorem_stormer_carmichael_cycle_prime_support hK2 (Or.inl rfl) hx_inj hx_odd ha_pos hstep
  rw [← hsupp_eq] at hP_ge5 hSC
  have hω14 : 14 ≤ (frozenCyclePrimeSupport n L).card := omega_ge_14_of_K_ge_190537 hK190 hSC
  have hex53 : ∃ p ∈ frozenCyclePrimeSupport n L, 53 ≤ p :=
    exists_large_prime_of_card_primes hP_ge5 (by rw [primes_ge5_lt_53_card]; omega)
  obtain ⟨p, hp_mem, hp53⟩ := hex53
  have hp_prime : Nat.Prime p := (hP_ge5 p hp_mem).1
  have hp_witness : ∃ i < L, Collatz.iter i n % 2 = 1 ∧ p ∣ Collatz.iter i n := by
    rw [frozenCyclePrimeSupport, Nat.mem_primeFactors] at hp_mem
    obtain ⟨i, hi_mem, hpi⟩ := (prime_dvd_finset_prod_iff hp_prime _ _).mp hp_mem.2.1
    rw [Finset.mem_filter, Finset.mem_range] at hi_mem
    exact ⟨i, hi_mem.1, hi_mem.2, hpi⟩
  have hrad : 5431526412865007455 ≤ frozenCycleRad n L := by
    obtain ⟨hc14, hprod14⟩ := primes_ge5_le_53_card_and_prod
    unfold frozenCycleRad
    rw [← hprod14]
    exact prod_ge_first_primes hP_ge5 (by decide : 1 ≤ 53) (by rw [hc14]; exact hω14)
  exact ⟨hω14, ⟨p, hp_mem, hp_prime, hp53, hp_witness⟩, hrad,
    lt_of_lt_of_le (by decide : 2 ^ 62 < 5431526412865007455) hrad⟩

/-- **Theorem 7a (`theorem_cycle_prime_support_ge_32_of_K_ge`, Abstract `K ≥ 72,057,431,991` Form):**
For ANY nontrivial `3x ± 1` cycle with `72,057,431,991 ≤ K`, letting
`P := (∏ j, x_j).primeFactors` and `rad := ∏ p ∈ P, p`:
1. `32 ≤ P.card`,
2. `∃ p ∈ P, Nat.Prime p ∧ 139 ≤ p`, and
3. `1,669,107,775,099,865,011,251,538,855,274,990,009,561,055,775,533,405,515 ≤ rad`
   (in particular `1669000000000000000000000000000000000000000000000000000 ≤ rad` and `2 ^ 180 < rad`). -/
theorem theorem_cycle_prime_support_ge_32_of_K_ge {K : ℕ} (hK : 72057431991 ≤ K) {d : ℤ}
    (hd : d = 1 ∨ d = -1) {x a : Fin K → ℕ}
    (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1) (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ)) :
    let P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
    let rad : ℕ := ∏ p ∈ P, p
    32 ≤ P.card ∧
    (∃ p ∈ P, Nat.Prime p ∧ 139 ≤ p) ∧
    1669107775099865011251538855274990009561055775533405515 ≤ rad ∧
    1669000000000000000000000000000000000000000000000000000 ≤ rad ∧
    2 ^ 180 < rad := by
  set P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
  set rad : ℕ := ∏ p ∈ P, p
  obtain ⟨hP_ge5, hSC⟩ :=
    theorem_stormer_carmichael_cycle_prime_support (by omega) hd hx_inj hx_odd ha_pos hstep
  have hω32 : 32 ≤ P.card := omega_ge_32_of_K_ge_72057431991 hK hSC
  have hlt32 : ((Finset.range 139).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card <
      (∏ j : Fin K, x j).primeFactors.card := by
    rw [primes_ge5_lt_139_card]
    change 31 < P.card
    omega
  obtain ⟨p, hp_mem, hp139⟩ := exists_large_prime_of_card_primes hP_ge5 hlt32
  have hrad : 1669107775099865011251538855274990009561055775533405515 ≤ rad := by
    obtain ⟨hc32, hprod32⟩ := primes_ge5_le_139_card_and_prod
    dsimp only [rad]
    rw [← hprod32]
    exact prod_ge_first_primes hP_ge5 (by decide : 1 ≤ 139) (by rw [hc32]; exact hω32)
  exact ⟨hω32, ⟨p, hp_mem, (hP_ge5 p hp_mem).1, hp139⟩, hrad,
    le_trans (by decide) hrad, lt_of_lt_of_le (by decide) hrad⟩

/-- **Theorem 7b (`theorem_barina_cycle_prime_support_ge_32`, `RawFloor 71` Frozen-`Collatz.iter` Corollary):**
Assuming ONLY Bařina's `2^71` floor (`RawFloor 71`), EVERY nontrivial periodic orbit
`IsNontrivialFrozenCycle n L` of frozen `Collatz.iter` satisfies:
1. **`32 ≤ (frozenCyclePrimeSupport n L).card`**,
2. **`∃ p ≥ 139`** prime dividing an odd element of the cycle, and
3. **`1,669,107,775,099,865,011,251,538,855,274,990,009,561,055,775,533,405,515 ≤ frozenCycleRad n L`**
   (`≥ 1.669 × 10^54 > 2^180`)! -/
theorem theorem_barina_cycle_prime_support_ge_32 (h71 : RawFloor 71) {n L : ℕ}
    (h : IsNontrivialFrozenCycle n L) :
    32 ≤ (frozenCyclePrimeSupport n L).card ∧
    (∃ p ∈ frozenCyclePrimeSupport n L, Nat.Prime p ∧ 139 ≤ p ∧
      ∃ i < L, Collatz.iter i n % 2 = 1 ∧ p ∣ Collatz.iter i n) ∧
    1669107775099865011251538855274990009561055775533405515 ≤ frozenCycleRad n L ∧
    1669000000000000000000000000000000000000000000000000000 ≤ frozenCycleRad n L ∧
    2 ^ 180 < frozenCycleRad n L := by
  obtain ⟨L_min, K, x, a, hmin_cyc, _, hK_eq, _, hx_inj, hx_odd, ha_pos, hstep,
    hsupp_eq, _⟩ := frozen_cycle_to_syracuse_cycle h
  have hK72B : 72057431991 ≤ K := by
    rw [hK_eq]
    exact (eliahou_hercher_barina_cycle_length_ge_186_billion h71 hmin_cyc).2.2.1
  obtain ⟨hω32, ⟨p, hp_mem, hp_prime, hp139⟩, hrad_exact, hrad_round, hrad_pow2⟩ :=
    theorem_cycle_prime_support_ge_32_of_K_ge hK72B (Or.inl rfl) hx_inj hx_odd ha_pos hstep
  rw [← hsupp_eq] at hω32 hp_mem hrad_exact hrad_round hrad_pow2
  have hp_witness : ∃ i < L, Collatz.iter i n % 2 = 1 ∧ p ∣ Collatz.iter i n := by
    rw [frozenCyclePrimeSupport, Nat.mem_primeFactors] at hp_mem
    obtain ⟨i, hi_mem, hpi⟩ := (prime_dvd_finset_prod_iff hp_prime _ _).mp hp_mem.2.1
    rw [Finset.mem_filter, Finset.mem_range] at hi_mem
    exact ⟨i, hi_mem.1, hi_mem.2, hpi⟩
  exact ⟨hω32, ⟨p, hp_mem, hp_prime, hp139, hp_witness⟩, hrad_exact, hrad_round, hrad_pow2⟩

/-! ## Section 6: Axiom Audit (`[propext, Classical.choice, Quot.sound]`) -/

#print axioms lemma_pell_lucas_primitive_prime_divisor
#print axioms pell_solutions_are_powers
#print axioms theorem_minus_one_forbids_even_Z1
#print axioms theorem_stormer_carmichael_cycle_prime_support
#print axioms theorem_pell_F2_rank_bound
#print axioms theorem_pell_F2_span_rank_bound
#print axioms theorem_unconditional_frozen_cycle_prime_support_ge_14
#print axioms theorem_cycle_prime_support_ge_32_of_K_ge
#print axioms theorem_barina_cycle_prime_support_ge_32

end Collatz.Wave244.StormerCarmichaelPrimeSupport
