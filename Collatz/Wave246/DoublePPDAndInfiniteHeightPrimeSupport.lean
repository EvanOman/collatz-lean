import Collatz.Wave244.StormerCarmichaelPrimeSupport

/-!
# Wave 246 — Double/Triple-PPD Størmer–Carmichael Upgrade (`ω ≥ 15, P⁺ ≥ 59, rad > 2^68`) & Zero-Search Infinite-Height Smooth Exclusion (`{5, 7, 11, 13}`)

This standalone module (`Collatz/Wave246/DoublePPDAndInfiniteHeightPrimeSupport.lean`) builds
strictly on top of `Collatz.Wave244.StormerCarmichaelPrimeSupport` (reusing its `pellZ`, `pellU`,
`pellRank`, `lemma_pell_lucas_primitive_prime_divisor`, `pell_solutions_are_powers`,
`theorem_minus_one_forbids_even_Z1`, `sqfreePart`, `sqRootPart`, `frozenCyclePrimeSupport`, and
`frozenCycleRad`) and proves **100% unconditionally** (zero external hypotheses, zero `RawFloor`,
zero custom axioms):

## Main Kernel-Verified Theorems

1. **Exact Half-Angle Split & Double/Triple-PPD Lemmas (`lemma_pell_double_ppd`, `lemma_pell_triple_ppd`):**
   Defining `pellA Z₁ m := pellU Z₁ (m + 1) + pellU Z₁ m` and
   `pellB Z₁ m := pellU Z₁ (m + 1) - pellU Z₁ m`:
   - `pellA Z₁ m * pellB Z₁ m = pellU Z₁ (2 * m + 1)`,
   - `pellZ Z₁ (2 * m + 1) - 1 = (Z₁ - 1) * (pellA Z₁ m) ^ 2`,
   - `pellZ Z₁ (2 * m + 1) + 1 = (Z₁ + 1) * (pellB Z₁ m) ^ 2`,
   - `Nat.Coprime (pellA Z₁ m).natAbs (pellB Z₁ m).natAbs`,
   - EVERY odd `k ≥ 5` with `¬ 3 ∣ k` supplies **TWO** distinct primitive prime divisors
     `p⁻ ∣ pellA Z₁ (k / 2)` and `p⁺ ∣ pellB Z₁ (k / 2)` of `pellU Z₁ k`,
   - EVERY even `k = 2 * m` (`m ≥ 5` odd, `¬ 3 ∣ m`) supplies **THREE** pairwise distinct
     primitive prime divisors `p⁻ ∣ pellA Z₁ (m / 2)`, `p⁺ ∣ pellB Z₁ (m / 2)`, and
     `p₃ ∣ pellZ Z₁ m` dividing `pellU Z₁ (2 * m)`.

2. **Exact `r = 1` Quadratic-Reciprocity Exclusions (`theorem_r1_qr_exclusion_6p`, `theorem_r1_qr_exclusion_3p_mod12`):**
   For every prime `p ≥ 5`, `m_{+1}(6p) = 0` identically; and if `p ≡ 11 (mod 12)`, then
   `m_{+1}(3p) = 0` as well.

3. **Sharpened Double/Triple-PPD Størmer–Carmichael Bounds (`theorem_double_ppd_cycle_prime_support`, `theorem_double_ppd_pell_F2_rank_bound`):**
   For every nontrivial `3x ± 1` cycle (`K ≥ 2`), letting `ω := P.card`:
   - Universal `d = ±1`: `K ≤ (ω + 3) * 2 ^ (ω - 1) - 2 * (1 + ω / 2) + ω / 2`,
   - Sharpened `d = +1`: `K ≤ (ω + 3) * 2 ^ (ω - 1) - 2 * (1 + ω / 2) + ω / 3 - ω * (1 + (ω - 1) / 2)`,
   - Sharpened `𝔽₂`-rank bound: `K ≤ 2 * (1 + ω / 2) * 2 ^ R`.

4. **100% Unconditional Upgrade on Frozen `Collatz.Statement` (`theorem_unconditional_frozen_cycle_prime_support_ge_15`):**
   Anchored directly to frozen `Collatz.iter` (ZERO `RawFloor`, ZERO external hypotheses):
   - **`15 ≤ (frozenCyclePrimeSupport n L).card`** (upgrading Wave 244's `14` to **`15`**),
   - **`∃ p ∈ frozenCyclePrimeSupport n L, Nat.Prime p ∧ 59 ≤ p`** (upgrading `53` to **`59`**),
   - **`320460058359035439845 ≤ frozenCycleRad n L ∧ 2 ^ 68 < frozenCycleRad n L`** (a `59×` radical jump!).

5. **Zero-Height-Search Infinite-Height Smooth Exclusion (`theorem_infinite_height_no_cycle_on_5_7_11_13`, `theorem_infinite_height_frozen_cycle_not_on_5_7_11_13`):**
   With **ZERO height search and arbitrary `x_min ≥ 5`**, NO nontrivial `3x + 1` cycle of ANY length
   `K ≥ 2` can have prime support `⊆ {5, 7, 11, 13}`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave246.DoublePPDAndInfiniteHeightPrimeSupport

open Collatz
open Collatz.Theory
open Collatz.Wave15D
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave244.StormerCarmichaelPrimeSupport
open ArithmeticFunction

/-! ## Section 1: Exact Half-Angle Split `pellA`, `pellB` & Strong Odd-Index Divisibility -/

/-- Half-angle factor `A_{2m+1}(Z₁) = U_{m+1}(Z₁) + U_m(Z₁)`. -/
def pellA (Z₁ : ℤ) (m : ℕ) : ℤ :=
  pellU Z₁ (m + 1) + pellU Z₁ m

/-- Companion half-angle factor `B_{2m+1}(Z₁) = U_{m+1}(Z₁) - U_m(Z₁)`. -/
def pellB (Z₁ : ℤ) (m : ℕ) : ℤ :=
  pellU Z₁ (m + 1) - pellU Z₁ m

/-- Exact product identity: `A_{2m+1} * B_{2m+1} = U_{2m+1}`. -/
theorem pellA_mul_pellB (Z₁ : ℤ) (m : ℕ) :
    pellA Z₁ m * pellB Z₁ m = pellU Z₁ (2 * m + 1) := by
  have hadd := pellU_add Z₁ (m + 1) m
  have h2m : m + 1 + m = 2 * m + 1 := by omega
  rw [h2m] at hadd
  have hsucc := pellU_succ Z₁ m
  have hprev := pellU_prev Z₁ m
  unfold pellA pellB
  linear_combination -hadd + pellU Z₁ (m + 1) * hsucc - pellU Z₁ m * hprev

/-- Exact half-angle factorization of `Z_{2m+1} - 1`: `Z_{2m+1} - 1 = (Z₁ - 1) A_{2m+1}^2`. -/
theorem pellZ_sub_one_eq_pellA_sq (Z₁ : ℤ) (m : ℕ) :
    pellZ Z₁ (2 * m + 1) - 1 = (Z₁ - 1) * (pellA Z₁ m) ^ 2 := by
  have hadd := pellZ_add Z₁ (m + 1) m
  have h2m : m + 1 + m = 2 * m + 1 := by omega
  rw [h2m] at hadd
  have hZm : pellZ Z₁ m = pellU Z₁ (m + 1) - Z₁ * pellU Z₁ m := by linarith [pellU_succ Z₁ m]
  have hZm1 : pellZ Z₁ (m + 1) = Z₁ * pellU Z₁ (m + 1) - pellU Z₁ m := by linarith [pellU_prev Z₁ m]
  have hnorm := pell_norm_eq_one Z₁ m
  rw [hZm, hZm1] at hadd
  rw [hZm] at hnorm
  unfold pellA
  linear_combination hadd + hnorm

/-- Exact half-angle factorization of `Z_{2m+1} + 1`: `Z_{2m+1} + 1 = (Z₁ + 1) B_{2m+1}^2`. -/
theorem pellZ_add_one_eq_pellB_sq (Z₁ : ℤ) (m : ℕ) :
    pellZ Z₁ (2 * m + 1) + 1 = (Z₁ + 1) * (pellB Z₁ m) ^ 2 := by
  have hadd := pellZ_add Z₁ (m + 1) m
  have h2m : m + 1 + m = 2 * m + 1 := by omega
  rw [h2m] at hadd
  have hZm : pellZ Z₁ m = pellU Z₁ (m + 1) - Z₁ * pellU Z₁ m := by linarith [pellU_succ Z₁ m]
  have hZm1 : pellZ Z₁ (m + 1) = Z₁ * pellU Z₁ (m + 1) - pellU Z₁ m := by linarith [pellU_prev Z₁ m]
  have hnorm := pell_norm_eq_one Z₁ m
  rw [hZm, hZm1] at hadd
  rw [hZm] at hnorm
  unfold pellB
  linear_combination hadd - hnorm

lemma pellZ_ge_two {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {k : ℕ} (hk : 1 ≤ k) : 2 ≤ pellZ Z₁ k := by
  cases k with
  | zero => omega
  | succ m =>
    rw [pellZ_succ]
    obtain ⟨hZm, hUm⟩ := pellZ_pos_and_pellU_nonneg hZ m
    have hsq : 0 ≤ Z₁ ^ 2 - 1 := by nlinarith
    nlinarith

lemma pellA_pos_and_pellB_pos {Z₁ : ℤ} (hZ : 2 ≤ Z₁) (m : ℕ) :
    1 ≤ pellA Z₁ m ∧ 1 ≤ pellB Z₁ m := by
  unfold pellA pellB
  rw [pellU_succ]
  obtain ⟨hZm, hUm⟩ := pellZ_pos_and_pellU_nonneg hZ m
  exact ⟨by nlinarith, by nlinarith⟩

lemma pellA_odd_and_pellB_odd (Z₁ : ℤ) (m : ℕ) :
    pellA Z₁ m % 2 = 1 ∧ pellB Z₁ m % 2 = 1 := by
  unfold pellA pellB
  have h1 := pellU_mod_two Z₁ (m + 1)
  have h0 := pellU_mod_two Z₁ m
  omega

/-- Exact coprimality: `gcd(A_{2m+1}, B_{2m+1}) = 1`. -/
theorem pellA_pellB_coprime (Z₁ : ℤ) (m : ℕ) :
    Nat.Coprime (pellA Z₁ m).natAbs (pellB Z₁ m).natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g := Nat.gcd (pellA Z₁ m).natAbs (pellB Z₁ m).natAbs
  have hg1 : g ≠ 1 := hne
  have hg0 : g ≠ 0 := by
    intro h0
    have hA0 : (pellA Z₁ m).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
    have := Int.natAbs_eq_zero.mp hA0
    have hodd := (pellA_odd_and_pellB_odd Z₁ m).1
    omega
  set p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg1
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpA : (p : ℤ) ∣ pellA Z₁ m := Int.ofNat_dvd_left.mpr (dvd_trans hpg (Nat.gcd_dvd_left _ _))
  have hpB : (p : ℤ) ∣ pellB Z₁ m := Int.ofNat_dvd_left.mpr (dvd_trans hpg (Nat.gcd_dvd_right _ _))
  have hp_sub : (p : ℤ) ∣ pellZ Z₁ (2 * m + 1) - 1 := by
    rw [pellZ_sub_one_eq_pellA_sq]
    exact dvd_mul_of_dvd_right (dvd_pow hpA (by decide : 2 ≠ 0)) _
  have hp_add : (p : ℤ) ∣ pellZ Z₁ (2 * m + 1) + 1 := by
    rw [pellZ_add_one_eq_pellB_sq]
    exact dvd_mul_of_dvd_right (dvd_pow hpB (by decide : 2 ≠ 0)) _
  have hp2 : (p : ℤ) ∣ 2 := by
    have : (2 : ℤ) = (pellZ Z₁ (2 * m + 1) + 1) - (pellZ Z₁ (2 * m + 1) - 1) := by ring
    rw [this]; exact dvd_sub hp_add hp_sub
  have hp2N : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp hp2)
  rw [hp2N] at hpA
  have hodd := (pellA_odd_and_pellB_odd Z₁ m).1
  omega

private def aTerm (Z₁ : ℤ) (d : ℕ) : ℤ := pellA Z₁ (d / 2)
private def bTerm (Z₁ : ℤ) (d : ℕ) : ℤ := pellB Z₁ (d / 2)

private lemma aTerm_mul_bTerm (Z₁ : ℤ) {d : ℕ} (hd : d % 2 = 1) :
    aTerm Z₁ d * bTerm Z₁ d = pellU Z₁ d := by
  unfold aTerm bTerm
  rw [pellA_mul_pellB, show 2 * (d / 2) + 1 = d by omega]

private lemma aTerm_mul {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {d c : ℕ} (hd : d % 2 = 1) (hc : c % 2 = 1) :
    aTerm Z₁ (d * c) = aTerm Z₁ d * aTerm (pellZ Z₁ d) c := by
  have hdc_odd : (d * c) % 2 = 1 := by
    rw [Nat.mul_mod, hd, hc]
  have hZd_ge2 : 2 ≤ pellZ Z₁ d := pellZ_ge_two hZ (by omega)
  have h1 : (Z₁ - 1) * (aTerm Z₁ (d * c)) ^ 2 = (Z₁ - 1) * (aTerm Z₁ d * aTerm (pellZ Z₁ d) c) ^ 2 := by
    unfold aTerm
    have hdc_eq : 2 * (d * c / 2) + 1 = d * c := by omega
    have hd_eq : 2 * (d / 2) + 1 = d := by omega
    have hc_eq : 2 * (c / 2) + 1 = c := by omega
    calc (Z₁ - 1) * (pellA Z₁ (d * c / 2)) ^ 2
        = pellZ Z₁ (2 * (d * c / 2) + 1) - 1 := (pellZ_sub_one_eq_pellA_sq Z₁ (d * c / 2)).symm
      _ = pellZ Z₁ (d * c) - 1 := by rw [hdc_eq]
      _ = pellZ (pellZ Z₁ d) c - 1 := by rw [(pellZ_pellU_mul Z₁ d c).1]
      _ = pellZ (pellZ Z₁ d) (2 * (c / 2) + 1) - 1 := by rw [hc_eq]
      _ = (pellZ Z₁ d - 1) * (pellA (pellZ Z₁ d) (c / 2)) ^ 2 :=
          pellZ_sub_one_eq_pellA_sq (pellZ Z₁ d) (c / 2)
      _ = (pellZ Z₁ (2 * (d / 2) + 1) - 1) * (pellA (pellZ Z₁ d) (c / 2)) ^ 2 := by rw [hd_eq]
      _ = ((Z₁ - 1) * (pellA Z₁ (d / 2)) ^ 2) * (pellA (pellZ Z₁ d) (c / 2)) ^ 2 := by
          rw [pellZ_sub_one_eq_pellA_sq]
      _ = (Z₁ - 1) * (pellA Z₁ (d / 2) * pellA (pellZ Z₁ d) (c / 2)) ^ 2 := by ring
  have hpos1 : 1 ≤ aTerm Z₁ (d * c) := (pellA_pos_and_pellB_pos hZ _).1
  have hpos2 : 1 ≤ aTerm Z₁ d := (pellA_pos_and_pellB_pos hZ _).1
  have hpos3 : 1 ≤ aTerm (pellZ Z₁ d) c := (pellA_pos_and_pellB_pos hZd_ge2 _).1
  have hpos23 : 1 ≤ aTerm Z₁ d * aTerm (pellZ Z₁ d) c := by nlinarith
  have hsq_eq : (aTerm Z₁ (d * c)) ^ 2 = (aTerm Z₁ d * aTerm (pellZ Z₁ d) c) ^ 2 := by nlinarith
  have hfac : (aTerm Z₁ (d * c) - aTerm Z₁ d * aTerm (pellZ Z₁ d) c) *
      (aTerm Z₁ (d * c) + aTerm Z₁ d * aTerm (pellZ Z₁ d) c) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h <;> linarith

private lemma bTerm_mul {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {d c : ℕ} (hd : d % 2 = 1) (hc : c % 2 = 1) :
    bTerm Z₁ (d * c) = bTerm Z₁ d * bTerm (pellZ Z₁ d) c := by
  have hdc_odd : (d * c) % 2 = 1 := by
    rw [Nat.mul_mod, hd, hc]
  have hZd_ge2 : 2 ≤ pellZ Z₁ d := pellZ_ge_two hZ (by omega)
  have h1 : (Z₁ + 1) * (bTerm Z₁ (d * c)) ^ 2 = (Z₁ + 1) * (bTerm Z₁ d * bTerm (pellZ Z₁ d) c) ^ 2 := by
    unfold bTerm
    have hdc_eq : 2 * (d * c / 2) + 1 = d * c := by omega
    have hd_eq : 2 * (d / 2) + 1 = d := by omega
    have hc_eq : 2 * (c / 2) + 1 = c := by omega
    calc (Z₁ + 1) * (pellB Z₁ (d * c / 2)) ^ 2
        = pellZ Z₁ (2 * (d * c / 2) + 1) + 1 := (pellZ_add_one_eq_pellB_sq Z₁ (d * c / 2)).symm
      _ = pellZ Z₁ (d * c) + 1 := by rw [hdc_eq]
      _ = pellZ (pellZ Z₁ d) c + 1 := by rw [(pellZ_pellU_mul Z₁ d c).1]
      _ = pellZ (pellZ Z₁ d) (2 * (c / 2) + 1) + 1 := by rw [hc_eq]
      _ = (pellZ Z₁ d + 1) * (pellB (pellZ Z₁ d) (c / 2)) ^ 2 :=
          pellZ_add_one_eq_pellB_sq (pellZ Z₁ d) (c / 2)
      _ = (pellZ Z₁ (2 * (d / 2) + 1) + 1) * (pellB (pellZ Z₁ d) (c / 2)) ^ 2 := by rw [hd_eq]
      _ = ((Z₁ + 1) * (pellB Z₁ (d / 2)) ^ 2) * (pellB (pellZ Z₁ d) (c / 2)) ^ 2 := by
          rw [pellZ_add_one_eq_pellB_sq]
      _ = (Z₁ + 1) * (pellB Z₁ (d / 2) * pellB (pellZ Z₁ d) (c / 2)) ^ 2 := by ring
  have hpos1 : 1 ≤ bTerm Z₁ (d * c) := (pellA_pos_and_pellB_pos hZ _).2
  have hpos2 : 1 ≤ bTerm Z₁ d := (pellA_pos_and_pellB_pos hZ _).2
  have hpos3 : 1 ≤ bTerm (pellZ Z₁ d) c := (pellA_pos_and_pellB_pos hZd_ge2 _).2
  have hpos23 : 1 ≤ bTerm Z₁ d * bTerm (pellZ Z₁ d) c := by nlinarith
  have hsq_eq : (bTerm Z₁ (d * c)) ^ 2 = (bTerm Z₁ d * bTerm (pellZ Z₁ d) c) ^ 2 := by nlinarith
  have hfac : (bTerm Z₁ (d * c) - bTerm Z₁ d * bTerm (pellZ Z₁ d) c) *
      (bTerm Z₁ (d * c) + bTerm Z₁ d * bTerm (pellZ Z₁ d) c) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h <;> linarith

private lemma odd_of_mul_odd {d c : ℕ} (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  simp [Nat.mul_mod, hd, hc] at h ⊢

private lemma aTerm_dvd_of_dvd {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {d k : ℕ} (hk_odd : k % 2 = 1) (hdk : d ∣ k) :
    aTerm Z₁ d ∣ aTerm Z₁ k := by
  obtain ⟨c, rfl⟩ := hdk
  obtain ⟨hd_odd, hc_odd⟩ := odd_of_mul_odd hk_odd
  exact ⟨aTerm (pellZ Z₁ d) c, aTerm_mul hZ hd_odd hc_odd⟩

private lemma bTerm_dvd_of_dvd {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {d k : ℕ} (hk_odd : k % 2 = 1) (hdk : d ∣ k) :
    bTerm Z₁ d ∣ bTerm Z₁ k := by
  obtain ⟨c, rfl⟩ := hdk
  obtain ⟨hd_odd, hc_odd⟩ := odd_of_mul_odd hk_odd
  exact ⟨bTerm (pellZ Z₁ d) c, bTerm_mul hZ hd_odd hc_odd⟩

/-! ## Section 2: Odd-Index LTE, Möbius Factorization, & Double/Triple-PPD Lemmas -/

private lemma zsqrtd_imag_pow' (d : ℤ) (k : ℕ) :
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

private lemma zsqrtd_real_pow' (d a : ℤ) (k : ℕ) :
    (⟨a, 0⟩ : Zsqrtd d) ^ k = ⟨a ^ k, 0⟩ := by
  induction k with
  | zero => apply Zsqrtd.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, pow_succ]; ring
    · rw [Zsqrtd.im_mul]; ring

private lemma zsqrtd_im_sum' {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma pellU_binomial' (Z₁ : ℤ) (n : ℕ) :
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
  have h := congrArg Zsqrtd.im hsum
  rw [zsqrtd_im_sum'] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [zsqrtd_real_pow']
  have hnat : ((n.choose k : ℕ) : Zsqrtd d₀) = ⟨(n.choose k : ℤ), 0⟩ := by
    apply Zsqrtd.ext <;> simp
  rw [hnat]
  obtain ⟨_, him⟩ := zsqrtd_imag_pow' d₀ k
  rw [Zsqrtd.im_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, him]
  ring

private lemma pellU_mod_of_dvd_disc' (Z₁ : ℤ) {p : ℕ} (hd : (p : ℤ) ∣ Z₁ ^ 2 - 1) {n : ℕ} (hn : 1 ≤ n) :
    (p : ℤ) ∣ pellU Z₁ n - (n : ℤ) * Z₁ ^ (n - 1) := by
  rw [pellU_binomial' Z₁ n, Finset.sum_range_succ']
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
    exact dvd_mul_of_dvd_right (dvd_trans hd (dvd_pow_self (Z₁ ^ 2 - 1) hne)) _
  · exact dvd_mul_of_dvd_right (dvd_zero _) _

private lemma pellU_prime_mod_sq' (Z₁ : ℤ) {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hd : (p : ℤ) ∣ Z₁ ^ 2 - 1) (hsq : (p : ℤ) ^ 2 ∣ (Z₁ ^ 2 - 1) ^ ((p - 1) / 2)) :
    (p : ℤ) ^ 2 ∣ pellU Z₁ p - (p : ℤ) * Z₁ ^ (p - 1) := by
  rw [pellU_binomial' Z₁ p, Finset.sum_range_succ']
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
    · have hchZ : (p : ℤ) ∣ (p.choose (k + 2) : ℤ) :=
        Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) (by omega))
      have hpow : (p : ℤ) ∣ (Z₁ ^ 2 - 1) ^ ((k + 2) / 2) :=
        dvd_trans hd (dvd_pow_self (Z₁ ^ 2 - 1) (by omega))
      rw [sq]
      refine dvd_trans (mul_dvd_mul hchZ hpow) ⟨Z₁ ^ (p - (k + 2)), ?_⟩
      ring
  · exact dvd_mul_of_dvd_right (dvd_zero _) _

private lemma mult_natAbs_eq_zero {p : ℕ} {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    multiplicity p a.natAbs = 0 :=
  multiplicity_eq_zero_of_not_dvd fun h => ha (Int.ofNat_dvd_left.mpr h)

private lemma mult_natAbs_eq_one {p : ℕ} (hp : Nat.Prime p) {a : ℤ}
    (h1 : (p : ℤ) ∣ a) (h2 : ¬ (p : ℤ) ^ 2 ∣ a) : multiplicity p a.natAbs = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have ha0 : a.natAbs ≠ 0 := by
    intro h0; rw [Int.natAbs_eq_zero.mp h0] at h2; exact h2 (dvd_zero _)
  have hd1 : p ^ 1 ∣ a.natAbs := by simpa using Int.ofNat_dvd_left.mp h1
  have hd2 : ¬ p ^ 2 ∣ a.natAbs := fun h => h2 (by simpa using Int.ofNat_dvd_left.mpr h)
  have hge : 1 ≤ multiplicity p a.natAbs := (multiplicity_dvd_iff_le ha0).mp hd1
  have hlt : ¬ 2 ≤ multiplicity p a.natAbs := fun h => hd2 ((multiplicity_dvd_iff_le ha0).mpr h)
  omega

private lemma mult_pellU_odd_lte' {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {p : ℕ} (hp : Nat.Prime p)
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
        have hEq : A ^ 2 - 1 = (Z₁ ^ 2 - 1) * pellU Z₁ (r * e') ^ 2 := by dsimp only [A]; linarith
        rw [hEq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpdvd 2) _
      have hA_disc1 : (p : ℤ) ∣ A ^ 2 - 1 := dvd_trans (dvd_pow_self _ (by decide)) hA_disc
      have hA_not : ¬ (p : ℤ) ∣ A := fun hA =>
        hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_sub (dvd_pow hA (by decide : 2 ≠ 0)) hA_disc1))
      have hpow_sq : (p : ℤ) ^ 2 ∣ (A ^ 2 - 1) ^ ((p - 1) / 2) :=
        dvd_trans hA_disc (dvd_pow_self (A ^ 2 - 1) (by have := hp.two_le; omega))
      have hmod2 := pellU_prime_mod_sq' A hp hp_odd hA_disc1 hpow_sq
      have hUp_dvd1 : (p : ℤ) ∣ pellU A p := by
        have h1 : (p : ℤ) ∣ pellU A p - (p : ℤ) * A ^ (p - 1) :=
          dvd_trans (dvd_pow_self _ (by decide)) hmod2
        simpa using dvd_add h1 (dvd_mul_right (p : ℤ) (A ^ (p - 1)))
      have hUp_not2 : ¬ (p : ℤ) ^ 2 ∣ pellU A p := by
        intro h2
        have hmul : (p : ℤ) ^ 2 ∣ (p : ℤ) * A ^ (p - 1) := by simpa using dvd_sub h2 hmod2
        rw [sq] at hmul
        exact hA_not (hprimeZ.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hmul))
      have hUp_ne : (pellU A p).natAbs ≠ 0 := fun h0 => by
        rw [Int.natAbs_eq_zero.mp h0] at hUp_not2; exact hUp_not2 (dvd_zero _)
      rw [Nat.multiplicity_mul hUre_ne hUp_ne, mult_natAbs_eq_one hp hUp_dvd1 hUp_not2,
          ih e' (by have := hp.two_le; nlinarith) he',
          Nat.multiplicity_mul hp.ne_zero (by omega), Nat.multiplicity_self hp.one_lt]
      omega
    · rw [pellU_mul, Int.natAbs_mul]
      have hUr_ne : (pellU Z₁ r).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt (pellU_pos hZ hr))
      set A : ℤ := pellZ Z₁ r
      have hA_disc1 : (p : ℤ) ∣ A ^ 2 - 1 := by
        have hnorm := pell_norm_eq_one Z₁ r
        have hEq : A ^ 2 - 1 = (Z₁ ^ 2 - 1) * pellU Z₁ r ^ 2 := by dsimp only [A]; linarith
        rw [hEq]; exact dvd_mul_of_dvd_right (dvd_trans hdr (dvd_pow_self _ (by decide))) _
      have hA_not : ¬ (p : ℤ) ∣ A := fun hA =>
        hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_sub (dvd_pow hA (by decide : 2 ≠ 0)) hA_disc1))
      have hUe_not : ¬ (p : ℤ) ∣ pellU A e := by
        intro hd
        have hmul : (p : ℤ) ∣ (e : ℤ) * A ^ (e - 1) := by
          simpa using dvd_sub hd (pellU_mod_of_dvd_disc' A hA_disc1 he)
        rcases hprimeZ.dvd_or_dvd hmul with h1 | h2
        · exact hpe (Int.ofNat_dvd.mp h1)
        · exact hA_not (hprimeZ.dvd_of_dvd_pow h2)
      have hUe_ne : (pellU A e).natAbs ≠ 0 := fun h0 => by
        rw [Int.natAbs_eq_zero.mp h0] at hUe_not; exact hUe_not (dvd_zero _)
      rw [Nat.multiplicity_mul hUr_ne hUe_ne, mult_natAbs_eq_zero hUe_not,
          multiplicity_eq_zero_of_not_dvd hpe]

private lemma mult_pellU_prime_dvd_disc' {Z₁ : ℤ} {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hd : (p : ℤ) ∣ Z₁ ^ 2 - 1) : multiplicity p (pellU Z₁ p).natAbs = 1 := by
  have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hprimeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hZ_not : ¬ (p : ℤ) ∣ Z₁ := fun hZ =>
    hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_sub (dvd_pow hZ (by decide : 2 ≠ 0)) hd))
  have hsq : (p : ℤ) ^ 2 ∣ (Z₁ ^ 2 - 1) ^ ((p - 1) / 2) :=
    dvd_trans (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow _ (by omega))
  have hmod2 := pellU_prime_mod_sq' Z₁ hp hp_odd hd hsq
  have h1 : (p : ℤ) ∣ pellU Z₁ p := by
    have h1' : (p : ℤ) ∣ pellU Z₁ p - (p : ℤ) * Z₁ ^ (p - 1) :=
      dvd_trans (dvd_pow_self _ (by decide)) hmod2
    simpa using dvd_add h1' (dvd_mul_right (p : ℤ) (Z₁ ^ (p - 1)))
  have h2 : ¬ (p : ℤ) ^ 2 ∣ pellU Z₁ p := by
    intro hd2
    have hmul : (p : ℤ) ^ 2 ∣ (p : ℤ) * Z₁ ^ (p - 1) := by simpa using dvd_sub hd2 hmod2
    rw [sq] at hmul
    exact hZ_not (hprimeZ.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hmul))
  exact mult_natAbs_eq_one hp h1 h2

private lemma mob_sum_divisors' {m : ℕ} (hm : 1 ≤ m) :
    ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) = if m = 1 then 1 else 0 := by
  have h1 : ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 = if m = 1 then 1 else 0 := by
    have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
    rw [ArithmeticFunction.mul_apply] at hconv
    simp only [ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply] at hconv
    refine Eq.trans ?_ hconv
    symm
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      intro h0; rw [h0, mul_zero] at hmul; omega
    simp [hx2]
  rwa [Nat.sum_divisorsAntidiagonal' (f := fun x _ => ArithmeticFunction.moebius x)] at h1

private lemma mob_sum_mult' {p : ℕ} (hp : Nat.Prime p) {m : ℕ} (hm : 1 ≤ m) :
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
        obtain ⟨_, t₁, _, rfl⟩ := Finset.mem_filter.mp hd₁
        obtain ⟨_, t₂, _, rfl⟩ := Finset.mem_filter.mp hd₂
        rw [multiplicity_base_pow hp.one_lt t₁, multiplicity_base_pow hp.one_lt t₂] at heq
        rw [heq]
      · intro t ht
        rw [Finset.mem_Icc] at ht
        refine ⟨p ^ t, ?_, multiplicity_base_pow hp.one_lt t⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨(multiplicity_dvd_iff_le (by omega)).mpr ht.2, by omega⟩, t, ht.1, rfl⟩
    rw [hcard, Nat.card_Icc]; omega
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) m hm
  have hrew : (∑ x ∈ m.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) * g x.2)) =
      ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) * g e :=
    Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * g y)
  exact hrew.symm.trans hinv

private lemma mob_sum_id' {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (d : ℤ) = (Nat.totient k : ℤ) := by
  have hfg : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, (Nat.totient d : ℤ) = (n : ℤ) := fun n _ => by
    exact_mod_cast Nat.sum_totient n
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) k hk
  have hrew : (∑ x ∈ k.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) * (x.2 : ℤ))) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (d : ℤ) :=
    Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * (y : ℤ))
  exact hrew.symm.trans hinv

private def mobPos (k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d => ArithmeticFunction.moebius (k / d) = 1)

private def mobNeg (k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d => ArithmeticFunction.moebius (k / d) = -1)

private def mobNumA (Z₁ : ℤ) (k : ℕ) : ℕ := ∏ d ∈ mobPos k, (aTerm Z₁ d).natAbs
private def mobDenA (Z₁ : ℤ) (k : ℕ) : ℕ := ∏ d ∈ mobNeg k, (aTerm Z₁ d).natAbs
private def mobNumB (Z₁ : ℤ) (k : ℕ) : ℕ := ∏ d ∈ mobPos k, (bTerm Z₁ d).natAbs
private def mobDenB (Z₁ : ℤ) (k : ℕ) : ℕ := ∏ d ∈ mobNeg k, (bTerm Z₁ d).natAbs

private lemma mob_sum_split' (k : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * f d =
      (∑ d ∈ mobPos k, f d) - (∑ d ∈ mobNeg k, f d) := by
  have hdisj : Disjoint (mobPos k) (mobNeg k) := by
    unfold mobPos mobNeg; rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
  have hsub : mobPos k ∪ mobNeg k ⊆ k.divisors := fun d hd => by
    rcases Finset.mem_union.mp hd with h | h <;> exact (Finset.mem_filter.mp h).1
  have h0 : ∀ d ∈ k.divisors, d ∉ mobPos k ∪ mobNeg k →
      ArithmeticFunction.moebius (k / d) * f d = 0 := by
    intro d hd hnot
    rcases ArithmeticFunction.moebius_eq_or (k / d) with h | h | h
    · simp [h]
    · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩)) hnot
    · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, h⟩)) hnot
  rw [← Finset.sum_subset hsub h0, Finset.sum_union hdisj]
  have hpos : ∑ d ∈ mobPos k, ArithmeticFunction.moebius (k / d) * f d = ∑ d ∈ mobPos k, f d :=
    Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2, one_mul]
  have hneg : ∑ d ∈ mobNeg k, ArithmeticFunction.moebius (k / d) * f d = -(∑ d ∈ mobNeg k, f d) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2, neg_one_mul]
  rw [hpos, hneg, sub_eq_add_neg]

private lemma mult_finset_prod' {p : ℕ} (hp : Nat.Prime p) {ι : Type*}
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

private lemma totient_sq_ge_odd' :
    ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → ¬ 3 ∣ m →
      m ≤ (Nat.totient m) ^ 2 ∧ (2 ≤ m → 2 * m ≤ (Nat.totient m) ^ 2 ∧ 4 ≤ Nat.totient m) := by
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
      have hp2 : p ≠ 2 := fun h => by rw [h] at hpm; omega
      have hp3 : p ≠ 3 := fun h => h3 (h ▸ hpm)
      have := hp.two_le; have := hp.eq_two_or_odd; omega
    set e := multiplicity p m
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have he1 : 1 ≤ e := one_le_multiplicity_of_dvd (by omega) hpm
    set m' := m / p ^ e
    have hpe_dvd : p ^ e ∣ m := pow_multiplicity_dvd p m
    have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' hpe_dvd).symm
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (by positivity)
    have hm'_lt : m' < m := by
      have hpe2 : 2 ≤ p ^ e := calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
      nlinarith
    have hm'_odd : m' % 2 = 1 := by
      have h2m' : ¬ 2 ∣ m' := fun h => by have : 2 ∣ m := hm_eq ▸ dvd_mul_of_dvd_right h _; omega
      omega
    have hm'_3 : ¬ 3 ∣ m' := fun h => h3 (hm_eq ▸ dvd_mul_of_dvd_right h _)
    have hnot_pm' : ¬ p ∣ m' := fun hpm' => by
      have hpe1 : p ^ (e + 1) ∣ m := by rw [hm_eq, pow_succ]; exact mul_dvd_mul_left (p ^ e) hpm'
      have := (multiplicity_dvd_iff_le (by omega)).mp hpe1
      omega
    have htot : Nat.totient m = Nat.totient (p ^ e) * Nat.totient m' := by
      rw [hm_eq, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hnot_pm').pow_left e)]
    have htot_pe : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp he1
    have htot_ge4 : 4 ≤ Nat.totient m := by
      have h1 : 1 ≤ Nat.totient m' := Nat.totient_pos.mpr hm'_pos
      have h2 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
      have h3' : 4 ≤ p - 1 := by omega
      rw [htot, htot_pe]
      nlinarith
    have hpe_bound : 2 * p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := by
      rw [htot_pe, mul_pow]
      have hsq : 2 * p ≤ (p - 1) ^ 2 := by
        have hZ1 : (2 : ℤ) * (p : ℤ) ≤ ((p : ℤ) - 1) ^ 2 := by
          have : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
          nlinarith
        have hZ2 : ((2 * p : ℕ) : ℤ) ≤ (((p - 1) ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Nat.cast_sub hp.one_le]; push_cast; linarith
        exact_mod_cast hZ2
      have hpow : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he1]
      have hpow_le : p ^ (e - 1) ≤ (p ^ (e - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      calc 2 * p ^ e = p ^ (e - 1) * (2 * p) := by rw [hpow]; ring
        _ ≤ (p ^ (e - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hsq
    have hm'_ih := (ih m' hm'_lt hm'_pos hm'_odd hm'_3).1
    have h2m : 2 * m ≤ (Nat.totient m) ^ 2 := by
      rw [htot, mul_pow, hm_eq]
      calc 2 * (p ^ e * m') = (2 * p ^ e) * m' := by ring
        _ ≤ (Nat.totient (p ^ e)) ^ 2 * (Nat.totient m') ^ 2 := Nat.mul_le_mul hpe_bound hm'_ih
    exact ⟨by omega, fun _ => ⟨h2m, htot_ge4⟩⟩

private lemma prod_one_sub_ge' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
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

private lemma prod_le_prod_real' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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

private lemma pellZ_real_binet {Z₁ : ℤ} (hZ : 2 ≤ Z₁) (d : ℕ) :
    2 * (pellZ Z₁ d : ℝ) =
      ((Z₁ : ℝ) + Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)) ^ d +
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
    | 0 => simp [pellZ]; norm_num
    | 1 => simp [pellZ, α, β]; ring
    | n + 2 =>
      simp only [pellZ]
      push_cast
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      calc 2 * (2 * (Z₁ : ℝ) * (pellZ Z₁ (n + 1) : ℝ) - (pellZ Z₁ n : ℝ))
          = (α + β) * (2 * (pellZ Z₁ (n + 1) : ℝ)) - (α * β) * (2 * (pellZ Z₁ n : ℝ)) := by
              rw [hab_sum, hab_mul]; ring
        _ = (α + β) * (α ^ (n + 1) + β ^ (n + 1)) - (α * β) * (α ^ n + β ^ n) := by
              rw [ih1, ih0]
        _ = α ^ (n + 2) + β ^ (n + 2) := by ring

private lemma twenty_h_sq_lt_seven_pow (h : ℕ) (hh : 2 ≤ h) :
    20 * (h : ℝ) ^ 2 < 7 * ((37 / 10 : ℝ) ^ h) := by
  induction h with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 1
    · subst hn; norm_num
    · have hn2 : 2 ≤ n := by omega
      have ih' := ih hn2
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (9 / 4 : ℝ) * (n : ℝ) ^ 2 := by
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        push_cast; nlinarith
      have hpow : (37 / 10 : ℝ) ^ (n + 1) = (37 / 10 : ℝ) * (37 / 10 : ℝ) ^ n := pow_succ' _ n
      rw [hpow]
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        positivity
      nlinarith

private lemma mobNumAB_gt_k_mul_mobDenAB {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {k : ℕ}
    (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (h3 : ¬ 3 ∣ k) :
    k * mobDenA Z₁ k < mobNumA Z₁ k ∧ k * mobDenB Z₁ k < mobNumB Z₁ k := by
  set α : ℝ := (Z₁ : ℝ) + Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)
  set β : ℝ := (Z₁ : ℝ) - Real.sqrt ((Z₁ : ℝ) ^ 2 - 1)
  set γ : ℝ := Real.sqrt α
  have hZR : (2 : ℝ) ≤ (Z₁ : ℝ) := by exact_mod_cast hZ
  have hsqrt_gt : (173 / 100 : ℝ) < Real.sqrt ((Z₁ : ℝ) ^ 2 - 1) := by
    have h173 : (173 / 100 : ℝ) ^ 2 < (Z₁ : ℝ) ^ 2 - 1 := by nlinarith
    calc (173 / 100 : ℝ) = Real.sqrt ((173 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt ((Z₁ : ℝ) ^ 2 - 1) := Real.sqrt_lt_sqrt (by norm_num) h173
  have hα_gt : (37 / 10 : ℝ) < α := by dsimp only [α]; linarith
  have hα_pos : (0 : ℝ) < α := by linarith
  have hγ_sq : γ ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hγ_gt1 : (1 : ℝ) < γ := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hγ_pos : (0 : ℝ) < γ := by linarith
  have hsq : Real.sqrt ((Z₁ : ℝ) ^ 2 - 1) ^ 2 = (Z₁ : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hab_mul : α * β = 1 := by dsimp only [α, β]; nlinarith [hsq]
  have hβ_eq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hab_mul
  have hγinv_sq : (γ⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hγ_sq]
  have hγdiff_pos : (0 : ℝ) < γ - γ⁻¹ := by
    have : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ_gt1
    linarith
  have hγsum_pos : (0 : ℝ) < γ + γ⁻¹ := by positivity
  set r : ℝ := α⁻¹
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr_lt : r < 10 / 37 := by
    dsimp only [r]
    rw [show (10 / 37 : ℝ) = (37 / 10 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hα_gt
  have hbinetA : ∀ d : ℕ, d % 2 = 1 →
      (aTerm Z₁ d : ℝ) * (γ - γ⁻¹) = γ ^ d * (1 - r ^ d) := by
    intro d hd
    have hd_eq : 2 * (d / 2) + 1 = d := by omega
    have hZbin : 2 * (pellZ Z₁ d : ℝ) = α ^ d + β ^ d := pellZ_real_binet hZ d
    rw [hβ_eq] at hZbin
    have hsqA : ((aTerm Z₁ d : ℝ) * (γ - γ⁻¹)) ^ 2 = (γ ^ d - γ⁻¹ ^ d) ^ 2 := by
      have h1 : (γ - γ⁻¹) ^ 2 = 2 * ((Z₁ : ℝ) - 1) := by
        have hsum : α + r = 2 * (Z₁ : ℝ) := by rw [← hβ_eq]; dsimp only [α, β]; ring
        have : (γ - γ⁻¹) ^ 2 = γ ^ 2 - 2 * (γ * γ⁻¹) + (γ⁻¹) ^ 2 := by ring
        rw [this, hγ_sq, hγinv_sq, mul_inv_cancel₀ hγ_pos.ne']
        linarith
      have h2 : (aTerm Z₁ d : ℝ) ^ 2 * (2 * ((Z₁ : ℝ) - 1)) = 2 * ((pellZ Z₁ d : ℝ) - 1) := by
        have hZsub := pellZ_sub_one_eq_pellA_sq Z₁ (d / 2)
        rw [hd_eq] at hZsub
        have hR : (pellZ Z₁ d : ℝ) - 1 = ((Z₁ : ℝ) - 1) * (aTerm Z₁ d : ℝ) ^ 2 := by
          unfold aTerm; exact_mod_cast hZsub
        linarith
      have h3 : (γ ^ d - γ⁻¹ ^ d) ^ 2 = α ^ d + r ^ d - 2 := by
        have hg : γ ^ d * γ⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
        have hg2 : (γ ^ d) ^ 2 = α ^ d := by rw [← pow_mul, mul_comm, pow_mul, hγ_sq]
        have hgi2 : (γ⁻¹ ^ d) ^ 2 = r ^ d := by rw [← pow_mul, mul_comm, pow_mul, hγinv_sq]
        nlinarith [hg, hg2, hgi2]
      calc ((aTerm Z₁ d : ℝ) * (γ - γ⁻¹)) ^ 2
          = (aTerm Z₁ d : ℝ) ^ 2 * (γ - γ⁻¹) ^ 2 := mul_pow _ _ 2
        _ = (aTerm Z₁ d : ℝ) ^ 2 * (2 * ((Z₁ : ℝ) - 1)) := by rw [h1]
        _ = 2 * ((pellZ Z₁ d : ℝ) - 1) := h2
        _ = α ^ d + r ^ d - 2 := by linarith [hZbin]
        _ = (γ ^ d - γ⁻¹ ^ d) ^ 2 := h3.symm
    have hposL : 0 < (aTerm Z₁ d : ℝ) * (γ - γ⁻¹) := by
      have : (1 : ℝ) ≤ (aTerm Z₁ d : ℝ) := by exact_mod_cast (pellA_pos_and_pellB_pos hZ _).1
      nlinarith
    have hposR : 0 < γ ^ d - γ⁻¹ ^ d := by
      have h1 : (1 : ℝ) < γ ^ d := one_lt_pow₀ hγ_gt1 (by omega)
      have h2 : γ⁻¹ ^ d < 1 := by
        rw [inv_pow]; exact inv_lt_one_of_one_lt₀ h1
      linarith
    have hlin : (aTerm Z₁ d : ℝ) * (γ - γ⁻¹) = γ ^ d - γ⁻¹ ^ d := by nlinarith
    rw [hlin, mul_sub, mul_one]
    congr 1
    dsimp only [r]
    rw [← hγ_sq, inv_pow, inv_pow, ← pow_mul, show 2 * d = d + d by omega, pow_add, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hγ_pos.ne'), one_mul]
  have hbinetB : ∀ d : ℕ, d % 2 = 1 →
      (bTerm Z₁ d : ℝ) * (γ + γ⁻¹) = γ ^ d * (1 + r ^ d) := by
    intro d hd
    have hd_eq : 2 * (d / 2) + 1 = d := by omega
    have hZbin : 2 * (pellZ Z₁ d : ℝ) = α ^ d + β ^ d := pellZ_real_binet hZ d
    rw [hβ_eq] at hZbin
    have hsqB : ((bTerm Z₁ d : ℝ) * (γ + γ⁻¹)) ^ 2 = (γ ^ d + γ⁻¹ ^ d) ^ 2 := by
      have h1 : (γ + γ⁻¹) ^ 2 = 2 * ((Z₁ : ℝ) + 1) := by
        have hsum : α + r = 2 * (Z₁ : ℝ) := by rw [← hβ_eq]; dsimp only [α, β]; ring
        have : (γ + γ⁻¹) ^ 2 = γ ^ 2 + 2 * (γ * γ⁻¹) + (γ⁻¹) ^ 2 := by ring
        rw [this, hγ_sq, hγinv_sq, mul_inv_cancel₀ hγ_pos.ne']
        linarith
      have h2 : (bTerm Z₁ d : ℝ) ^ 2 * (2 * ((Z₁ : ℝ) + 1)) = 2 * ((pellZ Z₁ d : ℝ) + 1) := by
        have hZadd := pellZ_add_one_eq_pellB_sq Z₁ (d / 2)
        rw [hd_eq] at hZadd
        have hR : (pellZ Z₁ d : ℝ) + 1 = ((Z₁ : ℝ) + 1) * (bTerm Z₁ d : ℝ) ^ 2 := by
          unfold bTerm; exact_mod_cast hZadd
        linarith
      have h3 : (γ ^ d + γ⁻¹ ^ d) ^ 2 = α ^ d + r ^ d + 2 := by
        have hg : γ ^ d * γ⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
        have hg2 : (γ ^ d) ^ 2 = α ^ d := by rw [← pow_mul, mul_comm, pow_mul, hγ_sq]
        have hgi2 : (γ⁻¹ ^ d) ^ 2 = r ^ d := by rw [← pow_mul, mul_comm, pow_mul, hγinv_sq]
        nlinarith [hg, hg2, hgi2]
      calc ((bTerm Z₁ d : ℝ) * (γ + γ⁻¹)) ^ 2
          = (bTerm Z₁ d : ℝ) ^ 2 * (γ + γ⁻¹) ^ 2 := mul_pow _ _ 2
        _ = (bTerm Z₁ d : ℝ) ^ 2 * (2 * ((Z₁ : ℝ) + 1)) := by rw [h1]
        _ = 2 * ((pellZ Z₁ d : ℝ) + 1) := h2
        _ = α ^ d + r ^ d + 2 := by linarith [hZbin]
        _ = (γ ^ d + γ⁻¹ ^ d) ^ 2 := h3.symm
    have hposL : 0 < (bTerm Z₁ d : ℝ) * (γ + γ⁻¹) := by
      have : (1 : ℝ) ≤ (bTerm Z₁ d : ℝ) := by exact_mod_cast (pellA_pos_and_pellB_pos hZ _).2
      nlinarith
    have hposR : 0 < γ ^ d + γ⁻¹ ^ d := by positivity
    have hlin : (bTerm Z₁ d : ℝ) * (γ + γ⁻¹) = γ ^ d + γ⁻¹ ^ d := by nlinarith
    rw [hlin, mul_add, mul_one]
    congr 1
    dsimp only [r]
    rw [← hγ_sq, inv_pow, inv_pow, ← pow_mul, show 2 * d = d + d by omega, pow_add, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hγ_pos.ne'), one_mul]
  -- Cardinality and sum identities for mobPos / mobNeg
  have hcard_eq : (mobPos k).card = (mobNeg k).card := by
    have h0 := mob_sum_divisors' (by omega : 1 ≤ k)
    rw [ite_eq_right (by omega : k ≠ 1)] at h0
    have hsp := mob_sum_split' k (fun _ => (1 : ℤ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hsp
    exact_mod_cast (by linarith : ((mobPos k).card : ℤ) = ((mobNeg k).card : ℤ))
  have hsum_eq : ∑ d ∈ mobPos k, d = (∑ d ∈ mobNeg k, d) + Nat.totient k := by
    have hid := mob_sum_id' (by omega : 1 ≤ k)
    rw [mob_sum_split'] at hid
    have hZeq : ((∑ d ∈ mobPos k, d : ℕ) : ℤ) = ((∑ d ∈ mobNeg k, d + Nat.totient k : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZeq
  have hdiv_odd : ∀ d ∈ k.divisors, d % 2 = 1 := fun d hd => by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hd
    exact (odd_of_mul_odd (hc ▸ hk_odd)).1
  -- Odd geometric series bound: ∑_{d ∈ S} r^d < 3 / 10 for any S ⊆ k.divisors
  have hodd_sum_lt : ∀ S : Finset ℕ, S ⊆ k.divisors → ∑ d ∈ S, r ^ d < 3 / 10 := by
    intro S hSk
    have hsub : S ⊆ (Finset.range k).image (fun j => 2 * j + 1) := by
      intro d hd
      have hdm := hSk hd
      have hd_odd := hdiv_odd d hdm
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hdm)
      exact Finset.mem_image.mpr ⟨d / 2, Finset.mem_range.mpr (by omega), by omega⟩
    have h1 : ∑ d ∈ S, r ^ d ≤ ∑ d ∈ (Finset.range k).image (fun j => 2 * j + 1), r ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ d ∈ (Finset.range k).image (fun j => 2 * j + 1), r ^ d =
        ∑ j ∈ Finset.range k, r ^ (2 * j + 1) :=
      Finset.sum_image (fun a _ b _ h => by omega)
    have hgeom_all : ∀ n : ℕ, (1 - r ^ 2) * ∑ j ∈ Finset.range n, r ^ (2 * j + 1) = r - r ^ (2 * n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1' : r ^ (2 * (n + 1) + 1) = r ^ 2 * r ^ (2 * n + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1']; ring
    have hgeom := hgeom_all k
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have h3' : ∑ j ∈ Finset.range k, r ^ (2 * j + 1) < r / (1 - r ^ 2) := by
      rw [lt_div_iff₀ h1r2, mul_comm, hgeom]
      have : 0 < r ^ (2 * k + 1) := by positivity
      linarith
    have h4' : r / (1 - r ^ 2) < 3 / 10 := by
      rw [div_lt_div_iff₀ h1r2 (by norm_num)]
      nlinarith
    linarith
  -- Common totient exponential bound: (10 / 7) * k < γ ^ φ(k)
  obtain ⟨_, h2k_le⟩ := totient_sq_ge_odd' k (by omega) hk_odd h3
  have h2k := (h2k_le (by omega)).1
  have h4tot := (h2k_le (by omega)).2
  obtain ⟨h, hh_eq⟩ := Nat.totient_even (by omega : 2 < k)
  have hh_ge2 : 2 ≤ h := by omega
  have hk_le_2h2 : (k : ℝ) ≤ 2 * (h : ℝ) ^ 2 := by
    have : k ≤ 2 * h ^ 2 := by rw [hh_eq] at h2k; nlinarith
    exact_mod_cast this
  have hγ_phi_gt : (37 / 10 : ℝ) ^ h < γ ^ (Nat.totient k) := by
    rw [hh_eq, ← two_mul, pow_mul, hγ_sq]
    exact pow_lt_pow_left₀ hα_gt (by norm_num) (by omega)
  have hk_lt_710 : (k : ℝ) < (7 / 10 : ℝ) * γ ^ (Nat.totient k) := by
    have h20 := twenty_h_sq_lt_seven_pow h hh_ge2
    nlinarith
  -- Part A: k * mobDenA < mobNumA
  have hA : k * mobDenA Z₁ k < mobNumA Z₁ k := by
    have hprod_pos : (mobNumA Z₁ k : ℝ) * (γ - γ⁻¹) ^ (mobPos k).card =
        γ ^ (∑ d ∈ mobPos k, d) * ∏ d ∈ mobPos k, (1 - r ^ d) := by
      unfold mobNumA
      rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib,
          ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd_odd := hdiv_odd d (Finset.mem_filter.mp hd).1
      have hpos := (pellA_pos_and_pellB_pos hZ (d / 2)).1
      have hZcast : ((aTerm Z₁ d).natAbs : ℤ) = aTerm Z₁ d := Int.natAbs_of_nonneg (by unfold aTerm; omega)
      have hcast : ((aTerm Z₁ d).natAbs : ℝ) = (aTerm Z₁ d : ℝ) := by rw [← Int.cast_natCast, hZcast]
      rw [hcast, hbinetA d hd_odd]
    have hprod_neg : (mobDenA Z₁ k : ℝ) * (γ - γ⁻¹) ^ (mobNeg k).card ≤
        γ ^ (∑ d ∈ mobNeg k, d) := by
      unfold mobDenA
      rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib,
          ← Finset.prod_pow_eq_pow_sum]
      refine prod_le_prod_real' (mobNeg k) _ _ (fun _ _ => by positivity) fun d hd => ?_
      have hd_odd := hdiv_odd d (Finset.mem_filter.mp hd).1
      have hpos := (pellA_pos_and_pellB_pos hZ (d / 2)).1
      have hZcast : ((aTerm Z₁ d).natAbs : ℤ) = aTerm Z₁ d := Int.natAbs_of_nonneg (by unfold aTerm; omega)
      have hcast : ((aTerm Z₁ d).natAbs : ℝ) = (aTerm Z₁ d : ℝ) := by rw [← Int.cast_natCast, hZcast]
      rw [hcast, hbinetA d hd_odd]
      exact mul_le_of_le_one_right (by positivity) (by have h0 := pow_nonneg hr_pos.le d; linarith)
    have htail : (7 / 10 : ℝ) < ∏ d ∈ mobPos k, (1 - r ^ d) := by
      have hber := prod_one_sub_ge' (mobPos k) (fun d => r ^ d) fun d _ =>
        ⟨by positivity, pow_le_one₀ hr_pos.le (by linarith)⟩
      have hs := hodd_sum_lt (mobPos k) (Finset.filter_subset _ _)
      linarith
    have hR : ((k * mobDenA Z₁ k : ℕ) : ℝ) < (mobNumA Z₁ k : ℝ) := by
      push_cast
      have hpow_pos : (0 : ℝ) < (γ - γ⁻¹) ^ (mobPos k).card := by positivity
      rw [← mul_lt_mul_iff_left₀ hpow_pos, mul_assoc, hprod_pos, hsum_eq, pow_add]
      have hstep1 : (k : ℝ) * ((mobDenA Z₁ k : ℝ) * (γ - γ⁻¹) ^ (mobPos k).card) ≤
          (k : ℝ) * γ ^ (∑ d ∈ mobNeg k, d) := by
        rw [hcard_eq]; exact mul_le_mul_of_nonneg_left hprod_neg (by positivity)
      have hneg_pos : (0 : ℝ) < γ ^ (∑ d ∈ mobNeg k, d) := by positivity
      have hphi_pos : (0 : ℝ) < γ ^ (Nat.totient k) := by positivity
      have hstep2 : (k : ℝ) < γ ^ (Nat.totient k) * ∏ d ∈ mobPos k, (1 - r ^ d) := by nlinarith
      nlinarith [hstep1, hstep2, hneg_pos]
    exact_mod_cast hR
  -- Part B: k * mobDenB < mobNumB
  have hB : k * mobDenB Z₁ k < mobNumB Z₁ k := by
    have hprod_pos : γ ^ (∑ d ∈ mobPos k, d) ≤
        (mobNumB Z₁ k : ℝ) * (γ + γ⁻¹) ^ (mobPos k).card := by
      unfold mobNumB
      rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib,
          ← Finset.prod_pow_eq_pow_sum]
      refine prod_le_prod_real' (mobPos k) _ _ (fun _ _ => by positivity) fun d hd => ?_
      have hd_odd := hdiv_odd d (Finset.mem_filter.mp hd).1
      have hpos := (pellA_pos_and_pellB_pos hZ (d / 2)).2
      have hZcast : ((bTerm Z₁ d).natAbs : ℤ) = bTerm Z₁ d := Int.natAbs_of_nonneg (by unfold bTerm; omega)
      have hcast : ((bTerm Z₁ d).natAbs : ℝ) = (bTerm Z₁ d : ℝ) := by rw [← Int.cast_natCast, hZcast]
      rw [hcast, hbinetB d hd_odd]
      exact le_mul_of_one_le_right (by positivity) (by have h0 := pow_nonneg hr_pos.le d; linarith)
    have hprod_neg : (mobDenB Z₁ k : ℝ) * (γ + γ⁻¹) ^ (mobNeg k).card =
        γ ^ (∑ d ∈ mobNeg k, d) * ∏ d ∈ mobNeg k, (1 + r ^ d) := by
      unfold mobDenB
      rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib,
          ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd_odd := hdiv_odd d (Finset.mem_filter.mp hd).1
      have hpos := (pellA_pos_and_pellB_pos hZ (d / 2)).2
      have hZcast : ((bTerm Z₁ d).natAbs : ℤ) = bTerm Z₁ d := Int.natAbs_of_nonneg (by unfold bTerm; omega)
      have hcast : ((bTerm Z₁ d).natAbs : ℝ) = (bTerm Z₁ d : ℝ) := by rw [← Int.cast_natCast, hZcast]
      rw [hcast, hbinetB d hd_odd]
    have htail_neg : (7 / 10 : ℝ) * ∏ d ∈ mobNeg k, (1 + r ^ d) < 1 := by
      have hber : (7 / 10 : ℝ) < ∏ d ∈ mobNeg k, (1 - r ^ d) := by
        have h1 := prod_one_sub_ge' (mobNeg k) (fun d => r ^ d) fun d _ =>
          ⟨by positivity, pow_le_one₀ hr_pos.le (by linarith)⟩
        have hs := hodd_sum_lt (mobNeg k) (Finset.filter_subset _ _)
        linarith
      have hprod_le1 : (∏ d ∈ mobNeg k, (1 - r ^ d)) * (∏ d ∈ mobNeg k, (1 + r ^ d)) ≤ 1 := by
        rw [← Finset.prod_mul_distrib]
        calc ∏ d ∈ mobNeg k, (1 - r ^ d) * (1 + r ^ d)
            ≤ ∏ _d ∈ mobNeg k, (1 : ℝ) := by
              refine prod_le_prod_real' (mobNeg k) _ _ ?_ ?_
              · intro d _
                have hr1 : r ^ d ≤ 1 := pow_le_one₀ hr_pos.le (by linarith)
                have hr0 : 0 ≤ r ^ d := pow_nonneg hr_pos.le d
                nlinarith
              · intro d _
                have : 0 ≤ (r ^ d) ^ 2 := sq_nonneg _
                nlinarith
          _ = 1 := Finset.prod_const_one
      have hpos_plus : 0 < ∏ d ∈ mobNeg k, (1 + r ^ d) :=
        Finset.prod_pos fun d _ => by have h0 := pow_nonneg hr_pos.le d; linarith
      nlinarith
    have hR : ((k * mobDenB Z₁ k : ℕ) : ℝ) < (mobNumB Z₁ k : ℝ) := by
      push_cast
      have hpow_pos : (0 : ℝ) < (γ + γ⁻¹) ^ (mobPos k).card := by positivity
      rw [← mul_lt_mul_iff_left₀ hpow_pos, mul_assoc, hcard_eq, hprod_neg]
      have hneg_pos : (0 : ℝ) < γ ^ (∑ d ∈ mobNeg k, d) := by positivity
      have hplus_pos : (0 : ℝ) < ∏ d ∈ mobNeg k, (1 + r ^ d) :=
        Finset.prod_pos fun d _ => by have h0 := pow_nonneg hr_pos.le d; linarith
      have hstep : (k : ℝ) * (γ ^ (∑ d ∈ mobNeg k, d) * ∏ d ∈ mobNeg k, (1 + r ^ d)) <
          γ ^ (∑ d ∈ mobNeg k, d) * γ ^ (Nat.totient k) := by
        have h1 : (k : ℝ) * ∏ d ∈ mobNeg k, (1 + r ^ d) < γ ^ (Nat.totient k) := by nlinarith
        nlinarith
      rw [← pow_add, ← hsum_eq] at hstep
      rw [← hcard_eq]
      linarith
    exact_mod_cast hR
  exact ⟨hA, hB⟩

/-- Shared prime-valuation helper for odd-index Möbius products (`mobNumA/mobDenA` or `mobNumB/mobDenB`). -/
private lemma mob_odd_ppd_exists {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {k : ℕ}
    (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (h3 : ¬ 3 ∣ k)
    (T : ℤ → ℕ → ℤ) (T' : ℤ → ℕ → ℤ)
    (hT_pos : ∀ d : ℕ, 1 ≤ T Z₁ d)
    (hT_odd : ∀ d : ℕ, T Z₁ d % 2 = 1)
    (hT_mul_T' : ∀ d : ℕ, d % 2 = 1 → T Z₁ d * T' Z₁ d = pellU Z₁ d)
    (hT_cop : ∀ d : ℕ, Nat.Coprime (T Z₁ d).natAbs (T' Z₁ d).natAbs)
    (hT_dvd : ∀ d : ℕ, d ∣ k → T Z₁ d ∣ T Z₁ k)
    (hT'_dvd : ∀ d : ℕ, d ∣ k → T' Z₁ d ∣ T' Z₁ k)
    (hbound : k * (∏ d ∈ mobNeg k, (T Z₁ d).natAbs) < ∏ d ∈ mobPos k, (T Z₁ d).natAbs) :
    ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) ∣ T Z₁ k ∧ ¬ (p : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) ∧
      ∀ m : ℕ, 1 ≤ m → m < k → ¬ (p : ℤ) ∣ pellU Z₁ m := by
  classical
  set num := ∏ d ∈ mobPos k, (T Z₁ d).natAbs
  set den := ∏ d ∈ mobNeg k, (T Z₁ d).natAbs
  by_contra hno
  push Not at hno
  have hT_ne : ∀ d : ℕ, (T Z₁ d).natAbs ≠ 0 := fun d =>
    Int.natAbs_ne_zero.mpr (by have := hT_pos d; omega)
  have hval_bound : ∀ p : ℕ, Nat.Prime p →
      multiplicity p num ≤ multiplicity p den ∨
      (multiplicity p num = multiplicity p den + 1 ∧ p ∣ k) := by
    intro p hp
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hdiff : (multiplicity p num : ℤ) - (multiplicity p den : ℤ) =
        ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (multiplicity p (T Z₁ d).natAbs : ℤ) := by
      dsimp only [num, den]
      rw [mult_finset_prod' hp (mobPos k) _ (fun d _ => hT_ne d),
          mult_finset_prod' hp (mobNeg k) _ (fun d _ => hT_ne d), mob_sum_split']
      push_cast; rfl
    by_cases hpTk : (p : ℤ) ∣ T Z₁ k
    · have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hpTk; have := hT_odd k; omega
      have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
      have hp_not_T'k : ¬ (p : ℤ) ∣ T' Z₁ k := by
        intro hT'
        have h1 : p ∣ (T Z₁ k).natAbs := Int.ofNat_dvd_left.mp hpTk
        have h2 : p ∣ (T' Z₁ k).natAbs := Int.ofNat_dvd_left.mp hT'
        have hg : p ∣ Nat.gcd (T Z₁ k).natAbs (T' Z₁ k).natAbs := Nat.dvd_gcd h1 h2
        rw [(hT_cop k).gcd_eq_one] at hg
        exact hp.not_dvd_one hg
      have hmult_eq_U : ∀ d ∈ k.divisors,
          multiplicity p (T Z₁ d).natAbs = multiplicity p (pellU Z₁ d).natAbs := by
        intro d hd
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hd_odd : d % 2 = 1 := by
          obtain ⟨c, hc⟩ := hdk
          exact (odd_of_mul_odd (hc ▸ hk_odd)).1
        have hnot_T'd : ¬ (p : ℤ) ∣ T' Z₁ d := fun h => hp_not_T'k (dvd_trans h (hT'_dvd d hdk))
        have hT'd_ne : (T' Z₁ d).natAbs ≠ 0 := fun h0 => by
          rw [Int.natAbs_eq_zero.mp h0] at hnot_T'd; exact hnot_T'd (dvd_zero _)
        rw [← hT_mul_T' d hd_odd, Int.natAbs_mul, Nat.multiplicity_mul (hT_ne d) hT'd_ne,
            mult_natAbs_eq_zero hnot_T'd, add_zero]
      have hcongr : ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (multiplicity p (T Z₁ d).natAbs : ℤ) =
          ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * (multiplicity p (pellU Z₁ d).natAbs : ℤ) :=
        Finset.sum_congr rfl fun d hd => by rw [hmult_eq_U d hd]
      rw [hcongr] at hdiff
      have hpUk : (p : ℤ) ∣ pellU Z₁ k := by
        rw [← hT_mul_T' k hk_odd]; exact dvd_mul_of_dvd_left hpTk _
      set r := pellRank Z₁ p hp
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
          have hnot_p : ¬ (p : ℤ) ∣ pellU Z₁ d := fun h => hnot_r ((pellU_dvd_iff_rank_dvd Z₁ hp d).mp h)
          rw [mult_natAbs_eq_zero hnot_p, Nat.cast_zero, mul_zero]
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
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2, heq]
        · intro e he
          rw [Nat.mem_divisors] at he
          refine ⟨r * e, ?_, Nat.mul_div_cancel_left e hr_pos⟩
          rw [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hkm ▸ Nat.mul_dvd_mul_left r he.1, by omega⟩, dvd_mul_right r e⟩
        · intro d hd
          have hrd := (Finset.mem_filter.mp hd).2
          set e := d / r
          have hd_eq : d = r * e := (Nat.mul_div_cancel' hrd).symm
          have he_pos : 1 ≤ e :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1) hrd) hr_pos
          have hdiv_eq : k / d = m / e := by rw [hkm, hd_eq, Nat.mul_div_mul_left m e hr_pos]
          rw [hdiv_eq, hd_eq, mult_pellU_odd_lte' hZ hp hp_odd hr_pos (pellRank_dvd_pellU Z₁ hp) e he_pos]
          push_cast; rfl
      rw [hsum_eq] at hdiff
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hdiff
      rw [mob_sum_divisors' hm_pos, mob_sum_mult' hp hm_pos] at hdiff
      by_cases hm1 : m = 1
      · have hkr : k = r := by rw [hkm, hm1, mul_one]
        have hp_disc4 : (p : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) := by
          by_contra hnot4
          obtain ⟨j, hj1, hjk, hdj⟩ := hno p hp hpTk hnot4
          have := pellRank_min Z₁ hp hj1 hdj
          omega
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
          have : p ≠ 3 := fun hp3 => h3 (by rw [hkp, hp3])
          have := hp.two_le; omega
        have hv1 : multiplicity p (pellU Z₁ r).natAbs = 1 := by
          rw [hrp]; exact mult_pellU_prime_dvd_disc' hp hp5 hp_disc
        have hno_pow : ¬ ∃ t : ℕ, 1 ≤ t ∧ m = p ^ t := by
          rintro ⟨t, ht1, hmt⟩
          have : 2 ≤ p ^ t := calc
            2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht1
          omega
        rw [ite_eq_left hm1, ite_eq_right hno_pow, hv1] at hdiff
        right; exact ⟨by omega, by rw [hkp]⟩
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
    · have hzero : ∀ d ∈ k.divisors, multiplicity p (T Z₁ d).natAbs = 0 := fun d hd =>
        mult_natAbs_eq_zero fun hdT => hpTk (dvd_trans hdT (hT_dvd d (Nat.dvd_of_mem_divisors hd)))
      have hsum0 : ∑ d ∈ k.divisors,
          ArithmeticFunction.moebius (k / d) * (multiplicity p (T Z₁ d).natAbs : ℤ) = 0 :=
        Finset.sum_eq_zero fun d hd => by rw [hzero d hd]; simp
      rw [hsum0] at hdiff
      left; omega
  have hnum_ne : num ≠ 0 := (Finset.prod_pos fun d _ => Nat.pos_of_ne_zero (hT_ne d)).ne'
  have hden_ne : den ≠ 0 := (Finset.prod_pos fun d _ => Nat.pos_of_ne_zero (hT_ne d)).ne'
  have hdvd : num ∣ k * den := by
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
  have hle : num ≤ k * den := Nat.le_of_dvd (by positivity) hdvd
  omega

/-- **Theorem 1A (`lemma_pell_double_ppd`, Self-Contained Double-PPD Lemma):**
For EVERY integer `Z₁ ≥ 2` and EVERY odd integer `k ≥ 5` with `¬ 3 ∣ k`, there exist **TWO**
distinct primitive prime divisors `p⁻ ≠ p⁺` of `pellU Z₁ k` such that `(p⁻ : ℤ) ∣ pellA Z₁ (k / 2)`
and `(p⁺ : ℤ) ∣ pellB Z₁ (k / 2)`, neither dividing `4 * (Z₁ ^ 2 - 1)` nor any `pellU Z₁ m`
with `1 ≤ m < k`. -/
theorem lemma_pell_double_ppd {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {k : ℕ}
    (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (h3 : ¬ 3 ∣ k) :
    ∃ p1 p2 : ℕ,
      Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 ≠ p2 ∧
      (p1 : ℤ) ∣ pellA Z₁ (k / 2) ∧ (p2 : ℤ) ∣ pellB Z₁ (k / 2) ∧
      ¬ (p1 : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) ∧ ¬ (p2 : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) ∧
      (∀ m : ℕ, 1 ≤ m → m < k → ¬ (p1 : ℤ) ∣ pellU Z₁ m) ∧
      (∀ m : ℕ, 1 ≤ m → m < k → ¬ (p2 : ℤ) ∣ pellU Z₁ m) := by
  obtain ⟨hA_gt, hB_gt⟩ := mobNumAB_gt_k_mul_mobDenAB hZ hk hk_odd h3
  obtain ⟨p1, hp1, hdA, hnd4A, hprimA⟩ :=
    mob_odd_ppd_exists hZ hk hk_odd h3 aTerm bTerm
      (fun d => (pellA_pos_and_pellB_pos hZ (d / 2)).1)
      (fun d => (pellA_odd_and_pellB_odd Z₁ (d / 2)).1)
      (fun d hd => aTerm_mul_bTerm Z₁ hd)
      (fun d => pellA_pellB_coprime Z₁ (d / 2))
      (fun d hdk => aTerm_dvd_of_dvd hZ hk_odd hdk)
      (fun d hdk => bTerm_dvd_of_dvd hZ hk_odd hdk)
      hA_gt
  obtain ⟨p2, hp2, hdB, hnd4B, hprimB⟩ :=
    mob_odd_ppd_exists hZ hk hk_odd h3 bTerm aTerm
      (fun d => (pellA_pos_and_pellB_pos hZ (d / 2)).2)
      (fun d => (pellA_odd_and_pellB_odd Z₁ (d / 2)).2)
      (fun d hd => by rw [mul_comm]; exact aTerm_mul_bTerm Z₁ hd)
      (fun d => (pellA_pellB_coprime Z₁ (d / 2)).symm)
      (fun d hdk => bTerm_dvd_of_dvd hZ hk_odd hdk)
      (fun d hdk => aTerm_dvd_of_dvd hZ hk_odd hdk)
      hB_gt
  have hne : p1 ≠ p2 := by
    intro hEq
    subst hEq
    have h1 : p1 ∣ (pellA Z₁ (k / 2)).natAbs := Int.ofNat_dvd_left.mp hdA
    have h2 : p1 ∣ (pellB Z₁ (k / 2)).natAbs := Int.ofNat_dvd_left.mp hdB
    have hg : p1 ∣ Nat.gcd (pellA Z₁ (k / 2)).natAbs (pellB Z₁ (k / 2)).natAbs := Nat.dvd_gcd h1 h2
    rw [(pellA_pellB_coprime Z₁ (k / 2)).gcd_eq_one] at hg
    exact hp1.not_dvd_one hg
  exact ⟨p1, p2, hp1, hp2, hne, hdA, hdB, hnd4A, hnd4B, hprimA, hprimB⟩

/-- **Theorem 1B (`lemma_pell_triple_ppd`, Self-Contained Triple-PPD Lemma at Even Indices `2m`):**
For EVERY integer `Z₁ ≥ 2` and EVERY odd integer `m ≥ 5` with `¬ 3 ∣ m`, `pellU Z₁ (2 * m)` has
**THREE** pairwise distinct primitive prime divisors `p1, p2, p3`:
- `p1 ∣ pellA Z₁ (m / 2)` (rank `m`),
- `p2 ∣ pellB Z₁ (m / 2)` (rank `m`),
- `p3 ∣ pellZ Z₁ m` (rank `2 * m`),
none dividing `4 * (Z₁ ^ 2 - 1)`. -/
theorem lemma_pell_triple_ppd {Z₁ : ℤ} (hZ : 2 ≤ Z₁) {m : ℕ}
    (hm : 5 ≤ m) (hm_odd : m % 2 = 1) (h3 : ¬ 3 ∣ m) :
    ∃ p1 p2 p3 : ℕ, ∃ hp1 : Nat.Prime p1, ∃ hp2 : Nat.Prime p2, ∃ hp3 : Nat.Prime p3,
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      (p1 : ℤ) ∣ pellA Z₁ (m / 2) ∧ (p2 : ℤ) ∣ pellB Z₁ (m / 2) ∧ (p3 : ℤ) ∣ pellZ Z₁ m ∧
      (p1 : ℤ) ∣ pellU Z₁ (2 * m) ∧ (p2 : ℤ) ∣ pellU Z₁ (2 * m) ∧ (p3 : ℤ) ∣ pellU Z₁ (2 * m) ∧
      ¬ (p1 : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) ∧ ¬ (p2 : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) ∧ ¬ (p3 : ℤ) ∣ 4 * (Z₁ ^ 2 - 1) ∧
      pellRank Z₁ p1 hp1 = m ∧ pellRank Z₁ p2 hp2 = m ∧ pellRank Z₁ p3 hp3 = 2 * m := by
  obtain ⟨p1, p2, hp1, hp2, hne12, hdA, hdB, hnd4A, hnd4B, hprimA, hprimB⟩ :=
    lemma_pell_double_ppd hZ hm hm_odd h3
  have h3_2m : ¬ 3 ∣ 2 * m := fun h =>
    h3 ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  obtain ⟨p3, hp3, hdU2m, hnd4_3, hprim3⟩ :=
    lemma_pell_lucas_primitive_prime_divisor hZ (by omega : 4 ≤ 2 * m) h3_2m
  have hdUmA : (p1 : ℤ) ∣ pellU Z₁ m := by
    rw [← aTerm_mul_bTerm Z₁ hm_odd]; exact dvd_mul_of_dvd_left hdA _
  have hdUmB : (p2 : ℤ) ∣ pellU Z₁ m := by
    rw [← aTerm_mul_bTerm Z₁ hm_odd]; exact dvd_mul_of_dvd_right hdB _
  have hdU2mA : (p1 : ℤ) ∣ pellU Z₁ (2 * m) :=
    dvd_trans hdUmA (pellU_dvd_of_dvd Z₁ (dvd_mul_left m 2))
  have hdU2mB : (p2 : ℤ) ∣ pellU Z₁ (2 * m) :=
    dvd_trans hdUmB (pellU_dvd_of_dvd Z₁ (dvd_mul_left m 2))
  have hnot_p3_Um : ¬ (p3 : ℤ) ∣ pellU Z₁ m := hprim3 m (by omega) (by omega)
  have hp3_ne2 : p3 ≠ 2 := fun h => by
    rw [h] at hnd4_3; exact hnd4_3 ⟨2 * (Z₁ ^ 2 - 1), by ring⟩
  have hdZm : (p3 : ℤ) ∣ pellZ Z₁ m := by
    rw [pellU_two_mul] at hdU2m
    have hprimeZ : Prime (p3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp3)
    rcases hprimeZ.dvd_or_dvd hdU2m with h2Z | hU
    · rcases hprimeZ.dvd_or_dvd h2Z with h2 | hZ'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp3 Nat.prime_two).mp (Int.ofNat_dvd.mp h2)) hp3_ne2
      · exact hZ'
    · exact absurd hU hnot_p3_Um
  have hne13 : p1 ≠ p3 := fun h => hnot_p3_Um (h ▸ hdUmA)
  have hne23 : p2 ≠ p3 := fun h => hnot_p3_Um (h ▸ hdUmB)
  have hrA : pellRank Z₁ p1 hp1 = m := by
    apply le_antisymm
    · exact pellRank_min Z₁ hp1 (by omega) hdUmA
    · by_contra hlt
      exact hprimA (pellRank Z₁ p1 hp1) (pellRank_pos Z₁ hp1) (by omega) (pellRank_dvd_pellU Z₁ hp1)
  have hrB : pellRank Z₁ p2 hp2 = m := by
    apply le_antisymm
    · exact pellRank_min Z₁ hp2 (by omega) hdUmB
    · by_contra hlt
      exact hprimB (pellRank Z₁ p2 hp2) (pellRank_pos Z₁ hp2) (by omega) (pellRank_dvd_pellU Z₁ hp2)
  have hr3 : pellRank Z₁ p3 hp3 = 2 * m := by
    apply le_antisymm
    · exact pellRank_min Z₁ hp3 (by omega) hdU2m
    · by_contra hlt
      exact hprim3 (pellRank Z₁ p3 hp3) (pellRank_pos Z₁ hp3) (by omega) (pellRank_dvd_pellU Z₁ hp3)
  exact ⟨p1, p2, p3, hp1, hp2, hp3, hne12, hne13, hne23, hdA, hdB, hdZm,
    hdU2mA, hdU2mB, hdU2m, hnd4A, hnd4B, hnd4_3, hrA, hrB, hr3⟩

/-! ## Section 3: Exact `r = 1` Quadratic-Reciprocity Exclusions (`m_{+1}(6p) = 0`) -/

private lemma sqfree_mul_sqRoot_sq' {N : ℕ} (hN : 0 < N) :
    sqfreePart N * (sqRootPart N) ^ 2 = N := by
  have hposSF : 0 < sqfreePart N := by
    unfold sqfreePart
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hposSR : 0 < sqRootPart N := by
    unfold sqRootPart
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hposL : sqfreePart N * (sqRootPart N) ^ 2 ≠ 0 := mul_ne_zero hposSF.ne' (pow_ne_zero 2 hposSR.ne')
  apply Nat.eq_of_factorization_eq hposL hN.ne'
  intro p
  by_cases hp : Nat.Prime p
  · have : Fact (Nat.Prime p) := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        Nat.multiplicity_mul hposSF.ne' (pow_ne_zero 2 hposSR.ne')]
    have hsf : multiplicity p (sqfreePart N) = if multiplicity p N % 2 = 1 then 1 else 0 := by
      unfold sqfreePart
      have hpr : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1), Nat.Prime q :=
        fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [mult_finset_prod' hp _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
      have hterm : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1),
          multiplicity p q = if q = p then 1 else 0 := fun q hq => by
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
        · rw [ite_eq_right hqp]
          exact multiplicity_eq_zero_of_not_dvd fun hd =>
            hqp ((Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hd).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hodd : multiplicity p N % 2 = 1
      · rw [ite_eq_left hodd, ite_eq_left]
        rw [Finset.mem_filter, Nat.mem_primeFactors]
        have hd : p ∣ N := by simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) hN.ne').mpr (by omega)
        exact ⟨⟨hp, hd, hN.ne'⟩, hodd⟩
      · rw [ite_eq_right hodd, ite_eq_right]
        intro hmem; exact hodd (Finset.mem_filter.mp hmem).2
    have hsr : multiplicity p ((sqRootPart N) ^ 2) = 2 * (multiplicity p N / 2) := by
      rw [sq, Nat.multiplicity_mul hposSR.ne' hposSR.ne']
      unfold sqRootPart
      rw [mult_finset_prod' hp N.primeFactors _ (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      have hterm : ∀ q ∈ N.primeFactors,
          multiplicity p (q ^ (multiplicity q N / 2)) = if q = p then multiplicity p N / 2 else 0 := fun q hq => by
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_left rfl, multiplicity_base_pow hp.one_lt]
        · rw [ite_eq_right hqp]
          exact multiplicity_eq_zero_of_not_dvd fun hd =>
            hqp ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp (hp.dvd_of_dvd_pow hd)).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : p ∈ N.primeFactors
      · rw [ite_eq_left hmem]; omega
      · rw [ite_eq_right hmem]
        rw [multiplicity_eq_zero_of_not_dvd fun hd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩)]
        simp
    rw [hsf, hsr]; split_ifs <;> omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma prime_dvd_sqfreePart_iff' {N p : ℕ} (hN : 0 < N) (hp : Nat.Prime p) :
    p ∣ sqfreePart N ↔ multiplicity p N % 2 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hposSF : 0 < sqfreePart N := by
    unfold sqfreePart
    exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  have h1 : p ∣ sqfreePart N ↔ 1 ≤ multiplicity p (sqfreePart N) := by
    simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) hposSF.ne')
  rw [h1]
  unfold sqfreePart
  have hpr : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1), Nat.Prime q :=
    fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [mult_finset_prod' hp _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
  have hterm : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1),
      multiplicity p q = if q = p then 1 else 0 := fun q hq => by
    by_cases hqp : q = p
    · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
    · rw [ite_eq_right hqp]
      exact multiplicity_eq_zero_of_not_dvd fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hd).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  constructor
  · intro h
    by_contra hodd
    have hnot : p ∉ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1) :=
      fun hm => hodd (Finset.mem_filter.mp hm).2
    rw [ite_eq_right hnot] at h; omega
  · intro hodd
    have hmem : p ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1) := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      have hd : p ∣ N := by simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) hN.ne').mpr (by omega)
      exact ⟨⟨hp, hd, hN.ne'⟩, hodd⟩
    rw [ite_eq_left hmem]

private lemma prime_dvd_sqRootPart_iff' {N p : ℕ} (hN : 0 < N) (hp : Nat.Prime p) :
    p ∣ sqRootPart N ↔ 2 ≤ multiplicity p N := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hposSF : 0 < sqfreePart N := by
    unfold sqfreePart
    exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  have hposSR : 0 < sqRootPart N := by
    unfold sqRootPart
    exact Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have hmul : sqfreePart N * (sqRootPart N) ^ 2 = N := sqfree_mul_sqRoot_sq' hN
  have hv : multiplicity p N = multiplicity p (sqfreePart N) + 2 * multiplicity p (sqRootPart N) := by
    conv_lhs => rw [← hmul]
    rw [Nat.multiplicity_mul hposSF.ne' (pow_ne_zero 2 hposSR.ne'),
        sq, Nat.multiplicity_mul hposSR.ne' hposSR.ne']
    omega
  have hsf_le : multiplicity p (sqfreePart N) ≤ 1 := by
    unfold sqfreePart
    have hpr : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1), Nat.Prime q :=
      fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rw [mult_finset_prod' hp _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
    have hterm : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1),
        multiplicity p q = if q = p then 1 else 0 := fun q hq => by
      by_cases hqp : q = p
      · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
      · rw [ite_eq_right hqp]
        exact multiplicity_eq_zero_of_not_dvd fun hd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hd).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs <;> omega
  have h1 : p ∣ sqRootPart N ↔ 1 ≤ multiplicity p (sqRootPart N) := by
    simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) hposSR.ne')
  rw [h1]; omega

/-- Elementary proof (without importing quadratic reciprocity): if `-3` is a square mod prime
`p ≥ 5`, then `p % 3 = 1` (via the cube root of unity `u = (r - 1) / 2` in `ZMod p`). -/
private lemma prime_mod_three_eq_one_of_neg_three_sq {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 + 3) : p % 3 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp_not3 : p % 3 ≠ 0 := fun h => by
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega
  by_contra hne1
  have hp_mod3 : p % 3 = 2 := by omega
  have hrZ : (r : ZMod p) ^ 2 + 3 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 + 3) p).mpr hr
    push_cast at h0
    exact h0
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hq2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hq2
    omega
  set u : ZMod p := ((r : ZMod p) - 1) * (2 : ZMod p)⁻¹
  have hu_quad : u ^ 2 + u + 1 = 0 := by
    dsimp only [u]
    have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne0
    have h4 : ((2 : ZMod p) * (2 : ZMod p)) * (((2 : ZMod p)⁻¹) * ((2 : ZMod p)⁻¹)) = 1 := by
      calc ((2 : ZMod p) * (2 : ZMod p)) * (((2 : ZMod p)⁻¹) * ((2 : ZMod p)⁻¹))
          = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
        _ = 1 := by rw [hinv, mul_one]
    have hmul4 : (2 : ZMod p) ^ 2 * ((((r : ZMod p) - 1) * (2 : ZMod p)⁻¹) ^ 2 +
        ((r : ZMod p) - 1) * (2 : ZMod p)⁻¹ + 1) = (r : ZMod p) ^ 2 + 3 := by
      linear_combination ((r : ZMod p) - 1) ^ 2 * h4 + 2 * ((r : ZMod p) - 1) * hinv
    rw [hrZ] at hmul4
    have h4ne0 : (2 : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 h2ne0
    exact (mul_eq_zero.mp hmul4).resolve_left h4ne0
  have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hu_quad
  have hu_ne0 : u ≠ 0 := fun h0 => by rw [h0] at hu_quad; norm_num at hu_quad
  have hu_ne1 : u ≠ 1 := by
    intro h1
    rw [h1] at hu_quad
    have h3z : (3 : ZMod p) = 0 := by linear_combination hu_quad
    have hp3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have := Nat.le_of_dvd (by decide) hp3
    omega
  have hfermat : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne0
  have hdecomp : p - 1 = 3 * ((p - 1) / 3) + 1 := by omega
  rw [hdecomp, pow_succ, pow_mul, hu3, one_pow, one_mul] at hfermat
  exact hu_ne1 hfermat

private lemma coprime_of_three_mul_add_one {x y a : ℕ} (hy_odd : y % 2 = 1)
    (hstep : 3 * x + 1 = 2 ^ a * y) : Nat.Coprime x y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g := Nat.gcd x y
  have hg0 : g ≠ 0 := fun h0 => by
    have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
  set p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hne
  have hpx : p ∣ x := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left x y)
  have hpy : p ∣ y := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right x y)
  have hp1 : p ∣ 1 := by
    have h1 : (p : ℤ) ∣ (2 ^ a * y : ℤ) - 3 * (x : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpy) _)
              (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpx) _)
    have hEq : (2 ^ a * y : ℤ) - 3 * (x : ℤ) = 1 := by
      have : ((3 * x + 1 : ℕ) : ℤ) = ((2 ^ a * y : ℕ) : ℤ) := by exact_mod_cast hstep
      push_cast at this; linarith
    rw [hEq] at h1
    exact Int.ofNat_dvd.mp h1
  exact hp.not_dvd_one hp1

private lemma sqfreePart_mul_of_coprime {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) : sqfreePart (x * y) = sqfreePart x * sqfreePart y := by
  have hposL : 0 < sqfreePart (x * y) := by
    unfold sqfreePart
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hposX : 0 < sqfreePart x := by
    unfold sqfreePart
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hposY : 0 < sqfreePart y := by
    unfold sqfreePart
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  apply Nat.eq_of_factorization_eq hposL.ne' (Nat.mul_pos hposX hposY).ne'
  intro p
  by_cases hp : Nat.Prime p
  · have : Fact (Nat.Prime p) := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        Nat.multiplicity_mul hposX.ne' hposY.ne']
    have hsf_val : ∀ N : ℕ, 0 < N → multiplicity p (sqfreePart N) = if multiplicity p N % 2 = 1 then 1 else 0 := by
      intro N hN
      by_cases hodd : multiplicity p N % 2 = 1
      · rw [ite_eq_left hodd]
        have hd : p ∣ sqfreePart N := (prime_dvd_sqfreePart_iff' hN hp).mpr hodd
        have hposSF : 0 < sqfreePart N := by
          unfold sqfreePart
          exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
        have hge : 1 ≤ multiplicity p (sqfreePart N) :=
          (multiplicity_dvd_iff_le (p := p) (n := 1) hposSF.ne').mp (by simpa using hd)
        have hle : multiplicity p (sqfreePart N) ≤ 1 := by
          unfold sqfreePart
          have hpr : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1), Nat.Prime q :=
            fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          rw [mult_finset_prod' hp _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
          have hterm : ∀ q ∈ N.primeFactors.filter (fun p => multiplicity p N % 2 = 1),
              multiplicity p q = if q = p then 1 else 0 := fun q hq => by
            by_cases hqp : q = p
            · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
            · rw [ite_eq_right hqp]
              exact multiplicity_eq_zero_of_not_dvd fun hd =>
                hqp ((Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hd).symm
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          split_ifs <;> omega
        omega
      · rw [ite_eq_right hodd]
        exact multiplicity_eq_zero_of_not_dvd (mt (prime_dvd_sqfreePart_iff' hN hp).mp hodd)
    rw [hsf_val (x * y) (Nat.mul_pos hx hy), hsf_val x hx, hsf_val y hy,
        Nat.multiplicity_mul hx.ne' hy.ne']
    by_cases hpx : p ∣ x
    · have hpy : ¬ p ∣ y := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx h)
      rw [multiplicity_eq_zero_of_not_dvd hpy, add_zero]
      simp
    · rw [multiplicity_eq_zero_of_not_dvd hpx, zero_add]
      simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Theorem 2A (`theorem_r1_qr_exclusion_6p`, Exact `r = 1` QR Exclusion `m_{+1}(6p) = 0`):**
For EVERY prime `p ≥ 5`, NO `3x + 1 = 2^a y` step (with `x, y` odd, `3 ∤ x`, `3 ∤ y`, `a ≥ 1`)
can have Pell discriminant `D = 6 * p`! -/
theorem theorem_r1_qr_exclusion_6p {p x y a : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1) (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0)
    (ha : 1 ≤ a) (hstep : 3 * x + 1 = 2 ^ a * y) :
    sqfreePart (3 * 2 ^ (a + 2) * x * y) ≠ 6 * p := by
  intro hD
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  have hN_pos : 0 < 3 * 2 ^ (a + 2) * x * y := by positivity
  -- First show a is odd (since 2 ∣ 6 * p)
  have h2D : 2 ∣ sqfreePart (3 * 2 ^ (a + 2) * x * y) := by rw [hD]; exact ⟨3 * p, by ring⟩
  have h2m : multiplicity 2 (3 * 2 ^ (a + 2) * x * y) % 2 = 1 :=
    (prime_dvd_sqfreePart_iff' hN_pos Nat.prime_two).mp h2D
  have ha_odd : a % 2 = 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hx2 : ¬ 2 ∣ x := by omega
    have hy2 : ¬ 2 ∣ y := by omega
    have h32 : ¬ 2 ∣ 3 := by decide
    rw [Nat.multiplicity_mul (by positivity) hy_pos.ne',
        Nat.multiplicity_mul (by positivity) hx_pos.ne',
        Nat.multiplicity_mul (by decide) (by positivity),
        multiplicity_eq_zero_of_not_dvd h32, multiplicity_base_pow (by decide),
        multiplicity_eq_zero_of_not_dvd hx2, multiplicity_eq_zero_of_not_dvd hy2] at h2m
    omega
  -- Show sqfreePart (x * y) = p
  have hxy_sf : sqfreePart (x * y) = p := by
    have hcop1 : Nat.Coprime (3 * 2 ^ (a + 2)) (x * y) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h => hx3 (Nat.mod_eq_zero_of_dvd h)
        · exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h => hy3 (Nat.mod_eq_zero_of_dvd h)
      · refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left (a + 2)
        intro h2
        rcases Nat.prime_two.dvd_mul.mp h2 with h | h <;> omega
    have hsf_32 : sqfreePart (3 * 2 ^ (a + 2)) = 6 := by
      have hpos32 : 0 < 3 * 2 ^ (a + 2) := by positivity
      have hposSF : 0 < sqfreePart (3 * 2 ^ (a + 2)) := by
        unfold sqfreePart
        exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
      apply Nat.eq_of_factorization_eq hposSF.ne' (by decide)
      intro q
      by_cases hq : Nat.Prime q
      · have : Fact (Nat.Prime q) := ⟨hq⟩
        rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
        by_cases hq2 : q = 2
        · subst hq2
          have h2m' : multiplicity 2 (3 * 2 ^ (a + 2)) % 2 = 1 := by
            rw [Nat.multiplicity_mul (by decide) (by positivity),
                multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_base_pow (by decide)]
            omega
          have hd : 2 ∣ sqfreePart (3 * 2 ^ (a + 2)) := (prime_dvd_sqfreePart_iff' hpos32 Nat.prime_two).mpr h2m'
          have hge : 1 ≤ multiplicity 2 (sqfreePart (3 * 2 ^ (a + 2))) := by
            simpa using (multiplicity_dvd_iff_le (p := 2) (n := 1) hposSF.ne').mp hd
          have hle : multiplicity 2 (sqfreePart (3 * 2 ^ (a + 2))) ≤ 1 := by
            unfold sqfreePart
            have hpr : ∀ q ∈ (3 * 2 ^ (a + 2)).primeFactors.filter (fun p => multiplicity p (3 * 2 ^ (a + 2)) % 2 = 1), Nat.Prime q :=
              fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            rw [mult_finset_prod' Nat.prime_two _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
            have hterm : ∀ q ∈ (3 * 2 ^ (a + 2)).primeFactors.filter (fun p => multiplicity p (3 * 2 ^ (a + 2)) % 2 = 1),
                multiplicity 2 q = if q = 2 then 1 else 0 := fun q hq => by
              by_cases hqp : q = 2
              · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self (by decide)
              · rw [ite_eq_right hqp]
                exact multiplicity_eq_zero_of_not_dvd fun hd =>
                  hqp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hpr q hq)).mp hd).symm
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            split_ifs <;> omega
          have hm6 : multiplicity 2 6 = 1 := by
            rw [show (6 : ℕ) = 2 * 3 by decide, Nat.multiplicity_mul (by decide) (by decide),
                Nat.multiplicity_self (by decide), multiplicity_eq_zero_of_not_dvd (by decide)]
          omega
        · by_cases hq3 : q = 3
          · subst hq3
            have h3m' : multiplicity 3 (3 * 2 ^ (a + 2)) % 2 = 1 := by
              rw [Nat.multiplicity_mul (by decide) (by positivity),
                  Nat.multiplicity_self (by decide),
                  multiplicity_eq_zero_of_not_dvd fun h => by have := Nat.prime_three.dvd_of_dvd_pow h; omega]
            have hd : 3 ∣ sqfreePart (3 * 2 ^ (a + 2)) := (prime_dvd_sqfreePart_iff' hpos32 Nat.prime_three).mpr h3m'
            have hge : 1 ≤ multiplicity 3 (sqfreePart (3 * 2 ^ (a + 2))) := by
              simpa using (multiplicity_dvd_iff_le (p := 3) (n := 1) hposSF.ne').mp hd
            have hle : multiplicity 3 (sqfreePart (3 * 2 ^ (a + 2))) ≤ 1 := by
              unfold sqfreePart
              have hpr : ∀ q ∈ (3 * 2 ^ (a + 2)).primeFactors.filter (fun p => multiplicity p (3 * 2 ^ (a + 2)) % 2 = 1), Nat.Prime q :=
                fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
              rw [mult_finset_prod' Nat.prime_three _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
              have hterm : ∀ q ∈ (3 * 2 ^ (a + 2)).primeFactors.filter (fun p => multiplicity p (3 * 2 ^ (a + 2)) % 2 = 1),
                  multiplicity 3 q = if q = 3 then 1 else 0 := fun q hq => by
                by_cases hqp : q = 3
                · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self (by decide)
                · rw [ite_eq_right hqp]
                  exact multiplicity_eq_zero_of_not_dvd fun hd =>
                    hqp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hpr q hq)).mp hd).symm
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
              split_ifs <;> omega
            have hm6 : multiplicity 3 6 = 1 := by
              rw [show (6 : ℕ) = 2 * 3 by decide, Nat.multiplicity_mul (by decide) (by decide),
                  Nat.multiplicity_self (by decide), multiplicity_eq_zero_of_not_dvd (by decide)]
            omega
          · have hq5 : 5 ≤ q := by have := hq.two_le; have := hq.eq_two_or_odd; omega
            have hnd1 : ¬ q ∣ sqfreePart (3 * 2 ^ (a + 2)) := by
              rw [prime_dvd_sqfreePart_iff' hpos32 hq]
              have hnd3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
              have hnd2 : ¬ q ∣ 2 ^ (a + 2) := fun h => by
                have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h); omega
              rw [Nat.multiplicity_mul (by decide) (by positivity),
                  multiplicity_eq_zero_of_not_dvd hnd3, multiplicity_eq_zero_of_not_dvd hnd2]
              decide
            have hnd6 : ¬ q ∣ 6 := fun h => by
              rcases hq.dvd_mul.mp (show q ∣ 2 * 3 from h) with h2 | h3
              · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
              · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
            rw [multiplicity_eq_zero_of_not_dvd hnd1, multiplicity_eq_zero_of_not_dvd hnd6]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    have hmul_eq : 3 * 2 ^ (a + 2) * x * y = (3 * 2 ^ (a + 2)) * (x * y) := by ring
    rw [hmul_eq, sqfreePart_mul_of_coprime (by positivity) (Nat.mul_pos hx_pos hy_pos) hcop1, hsf_32] at hD
    omega
  have hcop_xy : Nat.Coprime x y := coprime_of_three_mul_add_one hy_odd hstep
  rw [sqfreePart_mul_of_coprime hx_pos hy_pos hcop_xy] at hxy_sf
  -- Since sqfreePart x * sqfreePart y = p prime, either sqfreePart y = 1 or (sqfreePart x = 1 ∧ sqfreePart y = p)
  have hpow2_mod3 : 2 ^ a % 3 = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    have h4m : (2 ^ (2 * m)) % 3 = 1 := by
      rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.pow_mod]; simp
    rw [pow_succ, Nat.mul_mod, h4m]
  have hstep_mod3 : (2 ^ a * y) % 3 = 1 := by rw [← hstep]; omega
  have hy_mod3 : y % 3 = 2 := by
    rw [Nat.mul_mod, hpow2_mod3] at hstep_mod3
    omega
  -- y = sqfreePart y * (sqRootPart y)^2 and (sqRootPart y)^2 ≡ 1 (mod 3)
  have hSRy_mod3 : (sqRootPart y) ^ 2 % 3 = 1 := by
    have hnot3 : sqRootPart y % 3 ≠ 0 := fun h3 => by
      have hdiv : 3 ∣ sqRootPart y := Nat.dvd_of_mod_eq_zero h3
      have hy3' : 3 ∣ y := by
        rw [← sqfree_mul_sqRoot_sq' hy_pos]
        exact dvd_mul_of_dvd_right (dvd_pow hdiv (by decide : 2 ≠ 0)) _
      exact hy3 (Nat.mod_eq_zero_of_dvd hy3')
    have : sqRootPart y % 3 = 1 ∨ sqRootPart y % 3 = 2 := by omega
    rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
  have hSFy_mod3 : sqfreePart y % 3 = 2 := by
    have hmul := sqfree_mul_sqRoot_sq' hy_pos
    rw [← hmul, Nat.mul_mod, hSRy_mod3] at hy_mod3
    omega
  have hSFy_ne1 : sqfreePart y ≠ 1 := fun h => by rw [h] at hSFy_mod3; omega
  have hSFy_dvd : sqfreePart y ∣ p := ⟨sqfreePart x, by linarith⟩
  have hSFy_eq_p : sqfreePart y = p := (hp.eq_one_or_self_of_dvd _ hSFy_dvd).resolve_left hSFy_ne1
  have hSFx_eq_1 : sqfreePart x = 1 := by rw [hSFy_eq_p] at hxy_sf; nlinarith [hp.pos]
  -- Now x = (sqRootPart x)^2 and p ∣ y, so 3 * s^2 + 1 ≡ 0 (mod p), giving (3s)^2 + 3 ≡ 0 (mod p)
  have hx_sq : x = (sqRootPart x) ^ 2 := by
    have := sqfree_mul_sqRoot_sq' hx_pos
    rw [hSFx_eq_1, one_mul] at this
    exact this.symm
  have hpy : p ∣ y := by
    rw [← sqfree_mul_sqRoot_sq' hy_pos, hSFy_eq_p]
    exact dvd_mul_right p _
  have hp_div : (p : ℤ) ∣ (3 * (sqRootPart x : ℤ)) ^ 2 + 3 := by
    have h1 : (3 * (sqRootPart x : ℤ)) ^ 2 + 3 = 3 * (3 * (x : ℤ) + 1) := by
      conv_rhs => rw [hx_sq]
      push_cast; ring
    have h2 : (3 * (x : ℤ) + 1) = (2 : ℤ) ^ a * (y : ℤ) := by exact_mod_cast hstep
    rw [h1, h2]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpy) _) 3
  have hp_mod3_1 : p % 3 = 1 := prime_mod_three_eq_one_of_neg_three_sq hp hp5 hp_div
  rw [hSFy_eq_p] at hSFy_mod3
  omega

/-- **Theorem 2B (`theorem_r1_qr_exclusion_3p_mod12`):**
For EVERY prime `p ≥ 5` with `p ≡ 11 (mod 12)`, NO `3x + 1 = 2^a y` step can have Pell
discriminant `D = 3 * p` either (so both `m_{+1}(3p) = 0` and `m_{+1}(6p) = 0`)! -/
theorem theorem_r1_qr_exclusion_3p_mod12 {p x y a : ℕ} (hp : Nat.Prime p) (hp11 : p % 12 = 11)
    (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1) (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0)
    (ha : 1 ≤ a) (hstep : 3 * x + 1 = 2 ^ a * y) :
    sqfreePart (3 * 2 ^ (a + 2) * x * y) ≠ 3 * p := by
  intro hD
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  have hN_pos : 0 < 3 * 2 ^ (a + 2) * x * y := by positivity
  have hp5 : 5 ≤ p := by omega
  -- 2 ∤ 3 * p, so a is even (and since a ≥ 1, a ≥ 2)
  have h2notD : ¬ 2 ∣ sqfreePart (3 * 2 ^ (a + 2) * x * y) := by
    rw [hD]; have : p % 2 = 1 := by omega
    omega
  have ha_even : a % 2 = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnot1 : multiplicity 2 (3 * 2 ^ (a + 2) * x * y) % 2 ≠ 1 :=
      mt (prime_dvd_sqfreePart_iff' hN_pos Nat.prime_two).mpr h2notD
    have hx2 : ¬ 2 ∣ x := by omega
    have hy2 : ¬ 2 ∣ y := by omega
    have h32 : ¬ 2 ∣ 3 := by decide
    rw [Nat.multiplicity_mul (by positivity) hy_pos.ne',
        Nat.multiplicity_mul (by positivity) hx_pos.ne',
        Nat.multiplicity_mul (by decide) (by positivity),
        multiplicity_eq_zero_of_not_dvd h32, multiplicity_base_pow (by decide),
        multiplicity_eq_zero_of_not_dvd hx2, multiplicity_eq_zero_of_not_dvd hy2] at hnot1
    omega
  have ha2 : 2 ≤ a := by omega
  -- Hence 4 ∣ 3 * x + 1, so x % 4 = 1
  have hx_mod4 : x % 4 = 1 := by
    have h4 : 4 ∣ 2 ^ a := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 ha2
    have h4x : 4 ∣ 3 * x + 1 := by rw [hstep]; exact dvd_mul_of_dvd_left h4 y
    omega
  -- Also 2^a ≡ 1 (mod 3), so y % 3 = 1
  have hpow2_mod3 : 2 ^ a % 3 = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.pow_mod]; simp
  have hy_mod3 : y % 3 = 1 := by
    have hstep3 : (2 ^ a * y) % 3 = 1 := by rw [← hstep]; omega
    rw [Nat.mul_mod, hpow2_mod3] at hstep3; omega
  -- Since p ∣ 3 * p = sqfreePart(3 * 2^(a+2) * x * y), p divides sqfreePart x or sqfreePart y
  have hcop_xy : Nat.Coprime x y := coprime_of_three_mul_add_one hy_odd hstep
  have hxy_sf : sqfreePart x * sqfreePart y = p := by
    have hcop1 : Nat.Coprime (3 * 2 ^ (a + 2)) (x * y) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h => hx3 (Nat.mod_eq_zero_of_dvd h)
        · exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h => hy3 (Nat.mod_eq_zero_of_dvd h)
      · refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left (a + 2)
        intro h2; rcases Nat.prime_two.dvd_mul.mp h2 with h | h <;> omega
    have hsf_32 : sqfreePart (3 * 2 ^ (a + 2)) = 3 := by
      have hpos32 : 0 < 3 * 2 ^ (a + 2) := by positivity
      have hposSF : 0 < sqfreePart (3 * 2 ^ (a + 2)) := by
        unfold sqfreePart
        exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
      apply Nat.eq_of_factorization_eq hposSF.ne' (by decide)
      intro q
      by_cases hq : Nat.Prime q
      · have : Fact (Nat.Prime q) := ⟨hq⟩
        rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
        by_cases hq3 : q = 3
        · subst hq3
          have h3m' : multiplicity 3 (3 * 2 ^ (a + 2)) % 2 = 1 := by
            rw [Nat.multiplicity_mul (by decide) (by positivity),
                Nat.multiplicity_self (by decide),
                multiplicity_eq_zero_of_not_dvd fun h => by have := Nat.prime_three.dvd_of_dvd_pow h; omega]
          have hd : 3 ∣ sqfreePart (3 * 2 ^ (a + 2)) := (prime_dvd_sqfreePart_iff' hpos32 Nat.prime_three).mpr h3m'
          have hge : 1 ≤ multiplicity 3 (sqfreePart (3 * 2 ^ (a + 2))) := by
            simpa using (multiplicity_dvd_iff_le (p := 3) (n := 1) hposSF.ne').mp hd
          have hle : multiplicity 3 (sqfreePart (3 * 2 ^ (a + 2))) ≤ 1 := by
            unfold sqfreePart
            have hpr : ∀ q ∈ (3 * 2 ^ (a + 2)).primeFactors.filter (fun p => multiplicity p (3 * 2 ^ (a + 2)) % 2 = 1), Nat.Prime q :=
              fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            rw [mult_finset_prod' Nat.prime_three _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
            have hterm : ∀ q ∈ (3 * 2 ^ (a + 2)).primeFactors.filter (fun p => multiplicity p (3 * 2 ^ (a + 2)) % 2 = 1),
                multiplicity 3 q = if q = 3 then 1 else 0 := fun q hq => by
              by_cases hqp : q = 3
              · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self (by decide)
              · rw [ite_eq_right hqp]
                exact multiplicity_eq_zero_of_not_dvd fun hd =>
                  hqp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hpr q hq)).mp hd).symm
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            split_ifs <;> omega
          rw [Nat.multiplicity_self (by decide)]; omega
        · have hnd1 : ¬ q ∣ sqfreePart (3 * 2 ^ (a + 2)) := by
            rw [prime_dvd_sqfreePart_iff' hpos32 hq]
            by_cases hq2 : q = 2
            · subst hq2
              rw [Nat.multiplicity_mul (by decide) (by positivity),
                  multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_base_pow (by decide)]
              omega
            · have hq5 : 5 ≤ q := by have := hq.two_le; have := hq.eq_two_or_odd; omega
              have hnd3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
              have hnd2 : ¬ q ∣ 2 ^ (a + 2) := fun h => by
                have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h); omega
              rw [Nat.multiplicity_mul (by decide) (by positivity),
                  multiplicity_eq_zero_of_not_dvd hnd3, multiplicity_eq_zero_of_not_dvd hnd2]
              decide
          have hnd3 : ¬ q ∣ 3 := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
          rw [multiplicity_eq_zero_of_not_dvd hnd1, multiplicity_eq_zero_of_not_dvd hnd3]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    have hmul_eq : 3 * 2 ^ (a + 2) * x * y = (3 * 2 ^ (a + 2)) * (x * y) := by ring
    rw [hmul_eq, sqfreePart_mul_of_coprime (by positivity) (Nat.mul_pos hx_pos hy_pos) hcop1,
        hsf_32, sqfreePart_mul_of_coprime hx_pos hy_pos hcop_xy] at hD
    omega
  rcases hp.eq_one_or_self_of_dvd (sqfreePart x) ⟨sqfreePart y, hxy_sf.symm⟩ with hSFx1 | hSFxp
  · -- sqfreePart y = p, so y = p * t^2 => p % 3 = y % 3 = 1, contradicting p % 12 = 11
    have hSFyp : sqfreePart y = p := by rw [hSFx1, one_mul] at hxy_sf; exact hxy_sf
    have hSRy_mod3 : (sqRootPart y) ^ 2 % 3 = 1 := by
      have hnot3 : sqRootPart y % 3 ≠ 0 := fun h3 => by
        have hy3' : 3 ∣ y := by
          rw [← sqfree_mul_sqRoot_sq' hy_pos]
          exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero h3) (by decide : 2 ≠ 0)) _
        exact hy3 (Nat.mod_eq_zero_of_dvd hy3')
      have : sqRootPart y % 3 = 1 ∨ sqRootPart y % 3 = 2 := by omega
      rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
    have hmul := sqfree_mul_sqRoot_sq' hy_pos
    rw [← hmul, hSFyp, Nat.mul_mod, hSRy_mod3] at hy_mod3
    omega
  · -- sqfreePart x = p, so x = p * s^2 => p % 4 = x % 4 = 1, contradicting p % 12 = 11
    have hSRx_mod4 : (sqRootPart x) ^ 2 % 4 = 1 := by
      have hodd : sqRootPart x % 2 = 1 := by
        by_contra hev
        have h2 : 2 ∣ sqRootPart x := by omega
        have hx2 : 2 ∣ x := by
          rw [← sqfree_mul_sqRoot_sq' hx_pos]
          exact dvd_mul_of_dvd_right (dvd_pow h2 (by decide : 2 ≠ 0)) _
        omega
      have : sqRootPart x % 4 = 1 ∨ sqRootPart x % 4 = 3 := by omega
      rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
    have hmul := sqfree_mul_sqRoot_sq' hx_pos
    rw [← hmul, hSFxp, Nat.mul_mod, hSRx_mod4] at hx_mod4
    omega

/-! ## Section 4: Sharpened Double/Triple-PPD Størmer–Carmichael Bounds & Unconditional `ω ≥ 15` -/

private lemma two_mul_powerset_half_sum (P : Finset ℕ) (hP : P.Nonempty) :
    2 * ∑ S ∈ P.powerset, (1 + (P.card - S.card) / 2) = (P.card + 3) * 2 ^ (P.card - 1) := by
  classical
  -- First prove linear powerset sum: 2 * ∑_{T ⊆ Q} (2 + |Q| - |T|) = (|Q| + 4) * 2^|Q|
  have hlin : ∀ Q : Finset ℕ, 2 * ∑ T ∈ Q.powerset, (2 + (Q.card - T.card)) = (Q.card + 4) * 2 ^ Q.card := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp
    | insert b Q hb ih =>
      rw [Finset.powerset_insert, Finset.card_insert_of_notMem hb]
      have hdisj : Disjoint Q.powerset (Q.powerset.image (insert b)) := by
        rw [Finset.disjoint_left]
        intro T hT hIm
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hIm
        exact hb (Finset.mem_powerset.mp hT (Finset.mem_insert_self b U))
      rw [Finset.sum_union hdisj]
      have h1 : ∑ T ∈ Q.powerset, (2 + (Q.card + 1 - T.card)) =
          (∑ T ∈ Q.powerset, (2 + (Q.card - T.card))) + 2 ^ Q.card := by
        have hpt : ∀ T ∈ Q.powerset, 2 + (Q.card + 1 - T.card) = (2 + (Q.card - T.card)) + 1 := fun T hT => by
          have := Finset.card_le_card (Finset.mem_powerset.mp hT); omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_powerset, smul_eq_mul, mul_one]
      have h2 : ∑ T ∈ Q.powerset.image (insert b), (2 + (Q.card + 1 - T.card)) =
          ∑ T ∈ Q.powerset, (2 + (Q.card - T.card)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT => ?_
          rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_powerset.mp hT h))]; omega
        · intro T₁ hT₁ T₂ hT₂ hEq
          have hb₁ : b ∉ T₁ := fun h => hb (Finset.mem_powerset.mp hT₁ h)
          have hb₂ : b ∉ T₂ := fun h => hb (Finset.mem_powerset.mp hT₂ h)
          simpa [Finset.erase_insert hb₁, Finset.erase_insert hb₂] using congrArg (fun U => U.erase b) hEq
      rw [h1, h2, pow_succ]; linarith
  -- Split P = insert a Q where Q = P.erase a
  obtain ⟨a, ha⟩ := hP
  set Q := P.erase a
  have haQ : a ∉ Q := Finset.notMem_erase a P
  have hPeq : P = insert a Q := (Finset.insert_erase ha).symm
  have hcard : P.card = Q.card + 1 := by rw [hPeq, Finset.card_insert_of_notMem haQ]
  rw [hPeq, Finset.powerset_insert, Finset.card_insert_of_notMem haQ]
  have hdisj : Disjoint Q.powerset (Q.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS hIm
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hIm
    exact haQ (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))
  rw [Finset.sum_union hdisj]
  have h2 : ∑ S ∈ Q.powerset.image (insert a), (1 + (Q.card + 1 - S.card) / 2) =
      ∑ T ∈ Q.powerset, (1 + (Q.card - T.card) / 2) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.card_insert_of_notMem (fun h => haQ (Finset.mem_powerset.mp hT h))]; omega
    · intro T₁ hT₁ T₂ hT₂ hEq
      have ha₁ : a ∉ T₁ := fun h => haQ (Finset.mem_powerset.mp hT₁ h)
      have ha₂ : a ∉ T₂ := fun h => haQ (Finset.mem_powerset.mp hT₂ h)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (fun U => U.erase a) hEq
  rw [h2, ← Finset.sum_add_distrib]
  have hpair : ∑ T ∈ Q.powerset, ((1 + (Q.card + 1 - T.card) / 2) + (1 + (Q.card - T.card) / 2)) =
      ∑ T ∈ Q.powerset, (2 + (Q.card - T.card)) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have := Finset.card_le_card (Finset.mem_powerset.mp hT)
    omega
  rw [hpair, hlin Q]
  have hsub : Q.card + 1 - 1 = Q.card := by omega
  rw [hsub]

private def cycNext {K : ℕ} (hK : 2 ≤ K) (j : Fin K) : Fin K :=
  ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩

private def cycNj {K : ℕ} (hK : 2 ≤ K) (x a : Fin K → ℕ) (j : Fin K) : ℕ :=
  3 * 2 ^ (a j + 2) * x j * x (cycNext hK j)

private noncomputable def cycDj {K : ℕ} (hK : 2 ≤ K) (x a : Fin K → ℕ) (j : Fin K) : ℕ :=
  sqfreePart (cycNj hK x a j)

private noncomputable def cycSj {K : ℕ} (hK : 2 ≤ K) (x a : Fin K → ℕ) (j : Fin K) : Finset ℕ :=
  (cycDj hK x a j).primeFactors.filter (fun p => 5 ≤ p)

private lemma prime_dvd_finset_prod_iff' {p : ℕ} (hp : Nat.Prime p) {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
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

private lemma squarefree_prod_primes' {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) :
    Squarefree (∏ q ∈ s, q) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hprod_ne : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq => (hs q hq).pos).ne'
  rw [← sq] at hdvd
  have hle : 2 ≤ multiplicity p (∏ q ∈ s, q) := (multiplicity_dvd_iff_le hprod_ne).mp hdvd
  rw [mult_finset_prod' hp s (fun q => q) (fun q hq => (hs q hq).ne_zero)] at hle
  have hterm : ∀ q ∈ s, multiplicity p q = if q = p then 1 else 0 := fun q hq => by
    by_cases hqp : q = p
    · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
    · rw [ite_eq_right hqp]
      exact multiplicity_eq_zero_of_not_dvd fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hd).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hle
  split_ifs at hle <;> omega

private lemma pellZ_mod_two_of_odd {Z₁ : ℤ} (hZ : Z₁ % 2 = 1) : ∀ k : ℕ, pellZ Z₁ k % 2 = 1
  | 0 => by simp [pellZ]
  | 1 => by simpa [pellZ] using hZ
  | k + 2 => by
    simp only [pellZ]
    have ih := pellZ_mod_two_of_odd hZ k
    have hmul : 2 * Z₁ * pellZ Z₁ (k + 1) = 2 * (Z₁ * pellZ Z₁ (k + 1)) := by ring
    rw [hmul]; omega

private lemma pellZ_four_mul_mod_four {Z₁ : ℤ} (hZ : 2 ∣ Z₁) (t : ℕ) :
    pellZ Z₁ (4 * t) % 4 = 1 := by
  rw [show 4 * t = 2 * (2 * t) by ring, pellZ_two_mul]
  have hodd : pellZ Z₁ (2 * t) % 2 = 1 := by
    have := pellZ_mod_two_of_even hZ (2 * t)
    simpa using this
  have hsq : (pellZ Z₁ (2 * t)) ^ 2 % 4 = 1 := by
    have : pellZ Z₁ (2 * t) = 2 * (pellZ Z₁ (2 * t) / 2) + 1 := by omega
    set q := pellZ Z₁ (2 * t) / 2
    have hEq : (pellZ Z₁ (2 * t)) ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [this]; ring
    omega
  omega

private lemma pell_fund_three_unique' {Z₁ Y₁ : ℕ} (hZ : 2 ≤ Z₁) (hY : 1 ≤ Y₁)
    (hpell : (Z₁ : ℤ) ^ 2 - 3 * (Y₁ : ℤ) ^ 2 = 1)
    (hgen : ∀ Z Y : ℕ, 1 ≤ Z → 1 ≤ Y → (Z : ℤ) ^ 2 - 3 * (Y : ℤ) ^ 2 = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ (Z : ℤ) = pellZ Z₁ k ∧ (Y : ℤ) = (Y₁ : ℤ) * pellU Z₁ k) :
    Z₁ = 2 ∧ Y₁ = 1 := by
  obtain ⟨k, hk1, _, hY1⟩ := hgen 2 1 (by decide) (by decide) (by norm_num)
  norm_num at hY1
  have hUpos : 1 ≤ pellU Z₁ k := pellU_pos (by omega) hk1
  have hY1Z : (1 : ℤ) ≤ (Y₁ : ℤ) := by exact_mod_cast hY
  have hY1_eq : Y₁ = 1 := by exact_mod_cast (by nlinarith : (Y₁ : ℤ) = 1)
  subst hY1_eq
  norm_num at hpell
  have hZ1Z : (2 : ℤ) ≤ (Z₁ : ℤ) := by exact_mod_cast hZ
  exact ⟨by exact_mod_cast (by nlinarith : (Z₁ : ℤ) = 2), rfl⟩

private lemma pell_fund_six_unique' {Z₁ Y₁ : ℕ} (hZ : 2 ≤ Z₁) (hY : 1 ≤ Y₁)
    (hpell : (Z₁ : ℤ) ^ 2 - 6 * (Y₁ : ℤ) ^ 2 = 1)
    (hgen : ∀ Z Y : ℕ, 1 ≤ Z → 1 ≤ Y → (Z : ℤ) ^ 2 - 6 * (Y : ℤ) ^ 2 = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ (Z : ℤ) = pellZ Z₁ k ∧ (Y : ℤ) = (Y₁ : ℤ) * pellU Z₁ k) :
    Z₁ = 5 ∧ Y₁ = 2 := by
  obtain ⟨k, hk1, _, hY2⟩ := hgen 5 2 (by decide) (by decide) (by norm_num)
  norm_num at hY2
  have hUpos : 1 ≤ pellU Z₁ k := pellU_pos (by omega) hk1
  have hY1Z : (1 : ℤ) ≤ (Y₁ : ℤ) := by exact_mod_cast hY
  have hYle : Y₁ ≤ 2 := by exact_mod_cast (by nlinarith : (Y₁ : ℤ) ≤ 2)
  have hY2_eq : Y₁ = 2 := by
    by_contra hne
    have hY1 : Y₁ = 1 := by omega
    rw [hY1] at hpell; norm_num at hpell
    have hZ1Z : (2 : ℤ) ≤ (Z₁ : ℤ) := by exact_mod_cast hZ
    rcases (by omega : (Z₁ : ℤ) ≤ 2 ∨ 3 ≤ (Z₁ : ℤ)) with h | h <;> nlinarith
  subst hY2_eq
  norm_num at hpell
  have hZ1Z : (2 : ℤ) ≤ (Z₁ : ℤ) := by exact_mod_cast hZ
  exact ⟨by exact_mod_cast (by nlinarith : (Z₁ : ℤ) = 5), rfl⟩

private lemma pellZ_five_mod_twelve' : ∀ k : ℕ,
    pellZ 5 k % 12 = if k % 2 = 0 then 1 else 5
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    simp only [pellZ]
    have ih1 := pellZ_five_mod_twelve' (k + 1)
    have ih0 := pellZ_five_mod_twelve' k
    have hm : (k + 2) % 2 = k % 2 := by omega
    rw [hm]
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk] at ih0 ⊢; rw [ite_eq_right (by omega : (k + 1) % 2 ≠ 0)] at ih1; omega
    · rw [ite_eq_right hk] at ih0 ⊢; rw [ite_eq_left (by omega : (k + 1) % 2 = 0)] at ih1; omega

/-- Core Double/Triple-PPD per-discriminant fiber counting engine for any nontrivial `3x ± 1` cycle. -/
private lemma cycle_double_ppd_fiber_bounds {K : ℕ} (hK : 2 ≤ K) {d : ℤ} (hd : d = 1 ∨ d = -1)
    {x a : Fin K → ℕ} (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1)
    (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x (cycNext hK j) : ℤ)) :
    (∀ j, 5 ≤ x j ∧ x j % 3 ≠ 0) ∧
    (∀ p ∈ (∏ j : Fin K, x j).primeFactors, Nat.Prime p ∧ 5 ≤ p) ∧
    (∏ j : Fin K, x j).primeFactors.Nonempty ∧
    (∀ j, cycSj hK x a j ⊆ (∏ j : Fin K, x j).primeFactors ∧
      cycDj hK x a j = 3 * 2 ^ (a j % 2) * ∏ p ∈ cycSj hK x a j, p) ∧
    (∀ j p, p ∈ (∏ j : Fin K, x j).primeFactors →
      (p ∈ cycSj hK x a j ↔ (multiplicity p (x j) + multiplicity p (x (cycNext hK j))) % 2 = 1)) ∧
    (∀ S ⊆ (∏ j : Fin K, x j).primeFactors, ∀ eps < 2,
      (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ eps * ∏ p ∈ S, p)).card ≤
        1 + ((∏ j : Fin K, x j).primeFactors.card - S.card) / 2) ∧
    (d = 1 → (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3)).card ≤
        (∏ j : Fin K, x j).primeFactors.card / 3 ∧
      (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 6)).card = 0) ∧
    (d = -1 → (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3)).card = 0 ∧
      (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 6)).card ≤
        (∏ j : Fin K, x j).primeFactors.card / 2) ∧
    (d = 1 → ∀ p ∈ (∏ j : Fin K, x j).primeFactors,
      (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 6 * p)).card = 0) := by
  classical
  set next : Fin K → Fin K := cycNext hK
  set P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
  set Nj : Fin K → ℕ := cycNj hK x a
  set Dj : Fin K → ℕ := cycDj hK x a
  set Sj : Fin K → Finset ℕ := cycSj hK x a
  have hnext_surj : Function.Surjective next := by
    intro i
    refine ⟨⟨(i.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    dsimp only [next, cycNext]
    by_cases hi : i.1 = 0
    · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K),
          Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have h1 : (i.1 + K - 1) % K = i.1 - 1 := by
        rw [show i.1 + K - 1 = (i.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]
  have hnext_ne : ∀ j : Fin K, next j ≠ j := fun j heq => by
    have hv := congrArg Fin.val heq
    dsimp only [next, cycNext] at hv
    by_cases hj : j.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hj] at hv; omega
    · rw [show j.1 + 1 = K by omega, Nat.mod_self] at hv; omega
  have hx_props : ∀ j : Fin K, 5 ≤ x j ∧ x j % 3 ≠ 0 := by
    intro j
    obtain ⟨j₀, hj₀⟩ := hnext_surj j
    have hst := hstep j₀
    change 3 * (x j₀ : ℤ) + d = (2 : ℤ) ^ (a j₀) * (x (next j₀) : ℤ) at hst
    rw [hj₀] at hst
    have hnot3 : x j % 3 ≠ 0 := by
      intro h3
      have h3d : (3 : ℤ) ∣ d := by
        have hEq : d = (2 : ℤ) ^ (a j₀) * (x j : ℤ) - 3 * (x j₀ : ℤ) := by linarith
        rw [hEq]
        exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h3)) _)
                      (dvd_mul_right 3 _)
      rcases hd with rfl | rfl <;> omega
    have hne1 : x j ≠ 1 := by
      intro hx1
      have hstj := hstep j
      change 3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x (next j) : ℤ) at hstj
      rw [hx1] at hstj
      have hodd_next := hx_odd (next j)
      have hpow_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (a j) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (ha_pos j)
      rcases hd with rfl | rfl <;>
        (have : x (next j) = 1 := by
          by_contra hne
          have hge3 : (3 : ℤ) ≤ (x (next j) : ℤ) := by exact_mod_cast (by omega : 3 ≤ x (next j))
          norm_num at hstj; nlinarith
         exact hnext_ne j (hx_inj (this.trans hx1.symm)))
    have hodd := hx_odd j
    exact ⟨by omega, hnot3⟩
  have hprod_pos : 0 < ∏ j : Fin K, x j := Finset.prod_pos fun j _ => by have := (hx_props j).1; omega
  have hP_ge5 : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpr, hdvd, _⟩ := hp
    refine ⟨hpr, ?_⟩
    have h2 : p ≠ 2 := fun hp2 => by
      subst hp2
      have hodd_prod : (∏ j : Fin K, x j) % 2 = 1 := by
        rw [Finset.prod_nat_mod, Finset.prod_congr rfl (fun j _ => hx_odd j), Finset.prod_const_one]; rfl
      omega
    have h3 : p ≠ 3 := fun hp3 => by
      subst hp3
      obtain ⟨j, _, hj⟩ := (prime_dvd_finset_prod_iff' hpr Finset.univ x).mp hdvd
      have := (hx_props j).2; omega
    have := hpr.two_le; have := hpr.eq_two_or_odd; omega
  have hP_nonempty : P.Nonempty := by
    have hgt1 : 1 < ∏ j : Fin K, x j := by
      have h0 : Fin K := ⟨0, by omega⟩
      have hle := Finset.single_le_prod (f := x) (fun j _ => by have := (hx_props j).1; omega) (Finset.mem_univ h0)
      have := (hx_props h0).1; omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hprod_pos.ne'⟩⟩
  have hNj_pos : ∀ j : Fin K, 0 < Nj j := fun j => by
    dsimp only [Nj, cycNj]; have := (hx_props j).1; have := (hx_props (next j)).1; positivity
  have hNj_mult3 : ∀ j : Fin K, multiplicity 3 (Nj j) = 1 := fun j => by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    dsimp only [Nj, cycNj]
    have h1 : 3 * 2 ^ (a j + 2) * x j ≠ 0 := by have := (hx_props j).1; positivity
    have h2 : x (next j) ≠ 0 := by have := (hx_props (next j)).1; omega
    have h3 : 3 * 2 ^ (a j + 2) ≠ 0 := by positivity
    have h4 : x j ≠ 0 := by have := (hx_props j).1; omega
    rw [Nat.multiplicity_mul h1 h2, Nat.multiplicity_mul h3 h4,
        Nat.multiplicity_mul (by decide) (by positivity), Nat.multiplicity_self (by decide),
        multiplicity_eq_zero_of_not_dvd (fun h => by have := Nat.prime_three.dvd_of_dvd_pow h; omega),
        multiplicity_eq_zero_of_not_dvd (fun h => (hx_props j).2 (Nat.mod_eq_zero_of_dvd h)),
        multiplicity_eq_zero_of_not_dvd (fun h => (hx_props (next j)).2 (Nat.mod_eq_zero_of_dvd h))]
  have hNj_mult2 : ∀ j : Fin K, multiplicity 2 (Nj j) = a j + 2 := fun j => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    dsimp only [Nj, cycNj]
    have h1 : 3 * 2 ^ (a j + 2) * x j ≠ 0 := by have := (hx_props j).1; positivity
    have h2 : x (next j) ≠ 0 := by have := (hx_props (next j)).1; omega
    have h3 : 3 * 2 ^ (a j + 2) ≠ 0 := by positivity
    have h4 : x j ≠ 0 := by have := (hx_props j).1; omega
    rw [Nat.multiplicity_mul h1 h2, Nat.multiplicity_mul h3 h4,
        Nat.multiplicity_mul (by decide) (by positivity),
        multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_base_pow (by decide),
        multiplicity_eq_zero_of_not_dvd (by have := hx_odd j; omega),
        multiplicity_eq_zero_of_not_dvd (by have := hx_odd (next j); omega)]
    omega
  have hNj_mult_ge5 : ∀ j : Fin K, ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      multiplicity p (Nj j) = multiplicity p (x j) + multiplicity p (x (next j)) := fun j p hp hp5 => by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    dsimp only [Nj, cycNj]
    have h1 : 3 * 2 ^ (a j + 2) * x j ≠ 0 := by have := (hx_props j).1; positivity
    have h2 : x (next j) ≠ 0 := by have := (hx_props (next j)).1; omega
    have h3 : 3 * 2 ^ (a j + 2) ≠ 0 := by positivity
    have h4 : x j ≠ 0 := by have := (hx_props j).1; omega
    rw [Nat.multiplicity_mul h1 h2, Nat.multiplicity_mul h3 h4,
        Nat.multiplicity_mul (by decide) (by positivity),
        multiplicity_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega),
        multiplicity_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h); omega),
        zero_add, zero_add]
  have hSj_sub : ∀ j : Fin K, Sj j ⊆ P ∧ Dj j = 3 * 2 ^ (a j % 2) * ∏ p ∈ Sj j, p := by
    intro j
    constructor
    · intro p hp
      dsimp only [Sj, cycSj] at hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      obtain ⟨⟨hpr, hdvd, _⟩, hp5⟩ := hp
      have hodd_m := (prime_dvd_sqfreePart_iff' (hNj_pos j) hpr).mp hdvd
      rw [hNj_mult_ge5 j p hpr hp5] at hodd_m
      have : Fact (Nat.Prime p) := ⟨hpr⟩
      rw [Nat.mem_primeFactors]
      refine ⟨hpr, ?_, hprod_pos.ne'⟩
      rcases (by omega : 1 ≤ multiplicity p (x j) ∨ 1 ≤ multiplicity p (x (next j))) with h1 | h2
      · have hd1 : p ∣ x j := by
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (by have := (hx_props j).1; omega)).mpr h1
        exact dvd_trans hd1 (Finset.dvd_prod_of_mem x (Finset.mem_univ j))
      · have hd2 : p ∣ x (next j) := by
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (by have := (hx_props (next j)).1; omega)).mpr h2
        exact dvd_trans hd2 (Finset.dvd_prod_of_mem x (Finset.mem_univ (next j)))
    · have hDpos : 0 < Dj j := by
        unfold Dj cycDj sqfreePart
        exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
      have hRpos : 0 < 3 * 2 ^ (a j % 2) * ∏ p ∈ Sj j, p := by
        have : 0 < ∏ p ∈ Sj j, p :=
          Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
        positivity
      apply Nat.eq_of_factorization_eq hDpos.ne' hRpos.ne'
      intro p
      by_cases hp : Nat.Prime p
      · have : Fact (Nat.Prime p) := ⟨hp⟩
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        have hL : multiplicity p (Dj j) = if multiplicity p (Nj j) % 2 = 1 then 1 else 0 := by
          by_cases hodd : multiplicity p (Nj j) % 2 = 1
          · rw [ite_eq_left hodd]
            have hd : p ∣ Dj j := (prime_dvd_sqfreePart_iff' (hNj_pos j) hp).mpr hodd
            have hge : 1 ≤ multiplicity p (Dj j) :=
              (multiplicity_dvd_iff_le (p := p) (n := 1) hDpos.ne').mp (by simpa using hd)
            have hle : multiplicity p (Dj j) ≤ 1 := by
              unfold Dj cycDj sqfreePart
              have hpr : ∀ q ∈ (Nj j).primeFactors.filter (fun p => multiplicity p (Nj j) % 2 = 1), Nat.Prime q :=
                fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
              rw [mult_finset_prod' hp _ (fun q => q) (fun q hq => (hpr q hq).ne_zero)]
              have hterm : ∀ q ∈ (Nj j).primeFactors.filter (fun p => multiplicity p (Nj j) % 2 = 1),
                  multiplicity p q = if q = p then 1 else 0 := fun q hq => by
                by_cases hqp : q = p
                · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
                · rw [ite_eq_right hqp]
                  exact multiplicity_eq_zero_of_not_dvd fun hd =>
                    hqp ((Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hd).symm
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs <;> omega
            omega
          · rw [ite_eq_right hodd]
            exact multiplicity_eq_zero_of_not_dvd (mt (prime_dvd_sqfreePart_iff' (hNj_pos j) hp).mp hodd)
        have hSj_pr : ∀ q ∈ Sj j, Nat.Prime q := fun q hq =>
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hPne : (∏ q ∈ Sj j, q) ≠ 0 := (Finset.prod_pos fun q hq => (hSj_pr q hq).pos).ne'
        have hR : multiplicity p (3 * 2 ^ (a j % 2) * ∏ q ∈ Sj j, q) =
            multiplicity p 3 + multiplicity p (2 ^ (a j % 2)) + if p ∈ Sj j then 1 else 0 := by
          rw [Nat.multiplicity_mul (by positivity) hPne,
              Nat.multiplicity_mul (by decide) (by positivity),
              mult_finset_prod' hp (Sj j) (fun q => q) (fun q hq => (hSj_pr q hq).ne_zero)]
          have hterm : ∀ q ∈ Sj j, multiplicity p q = if q = p then 1 else 0 := fun q hq => by
            by_cases hqp : q = p
            · subst hqp; rw [ite_eq_left rfl]; exact Nat.multiplicity_self hp.one_lt
            · rw [ite_eq_right hqp]
              exact multiplicity_eq_zero_of_not_dvd fun hd =>
                hqp ((Nat.prime_dvd_prime_iff_eq hp (hSj_pr q hq)).mp hd).symm
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        rw [hL, hR]
        by_cases hp2 : p = 2
        · subst hp2
          have h2not : 2 ∉ Sj j := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have h23 : multiplicity 2 3 = 0 := multiplicity_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)
          rw [h23, multiplicity_base_pow (by decide), ite_eq_right h2not, zero_add, add_zero, hNj_mult2 j]
          by_cases hodd : (a j + 2) % 2 = 1
          · rw [ite_eq_left hodd]; omega
          · rw [ite_eq_right hodd]; omega
        · by_cases hp3 : p = 3
          · subst hp3
            have h3not : 3 ∉ Sj j := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h32 : multiplicity 3 (2 ^ (a j % 2)) = 0 :=
              multiplicity_eq_zero_of_not_dvd (fun h => by have := Nat.prime_three.dvd_of_dvd_pow h; omega)
            rw [Nat.multiplicity_self (by decide), h32, ite_eq_right h3not, add_zero, add_zero, hNj_mult3 j]; simp
          · have hp5 : 5 ≤ p := by have := hp.two_le; have := hp.eq_two_or_odd; omega
            have hp3_0 : multiplicity p 3 = 0 :=
              multiplicity_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have hp2_0 : multiplicity p (2 ^ (a j % 2)) = 0 :=
              multiplicity_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h); omega)
            rw [hp3_0, hp2_0, zero_add, zero_add]
            have hiff : p ∈ Sj j ↔ multiplicity p (Nj j) % 2 = 1 := by
              change p ∈ (Dj j).primeFactors.filter (fun p => 5 ≤ p) ↔ _
              rw [Finset.mem_filter, Nat.mem_primeFactors]
              constructor
              · rintro ⟨⟨_, hpd, _⟩, _⟩; exact (prime_dvd_sqfreePart_iff' (hNj_pos j) hp).mp hpd
              · intro hodd; exact ⟨⟨hp, (prime_dvd_sqfreePart_iff' (hNj_pos j) hp).mpr hodd, hDpos.ne'⟩, hp5⟩
            by_cases hodd : multiplicity p (Nj j) % 2 = 1
            · rw [ite_eq_left hodd, ite_eq_left (hiff.mpr hodd)]
            · rw [ite_eq_right hodd, ite_eq_right (mt hiff.mp hodd)]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hSj_iff : ∀ j p, p ∈ P →
      (p ∈ Sj j ↔ (multiplicity p (x j) + multiplicity p (x (next j))) % 2 = 1) := by
    intro j p hpP
    obtain ⟨hpr, hp5⟩ := hP_ge5 p hpP
    have hDne : Dj j ≠ 0 := by
      unfold Dj cycDj sqfreePart
      exact (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'
    change p ∈ (Dj j).primeFactors.filter (fun p => 5 ≤ p) ↔ _
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hpd, _⟩, _⟩
      rw [← hNj_mult_ge5 j p hpr hp5]
      exact (prime_dvd_sqfreePart_iff' (hNj_pos j) hpr).mp hpd
    · intro hodd
      rw [← hNj_mult_ge5 j p hpr hp5] at hodd
      exact ⟨⟨hpr, (prime_dvd_sqfreePart_iff' (hNj_pos j) hpr).mpr hodd, hDne⟩, hp5⟩
  -- Pell equation Zj^2 - Dj * Yj^2 = 1 at every step j
  let Zj : Fin K → ℕ := fun j => (6 * (x j : ℤ) + d).toNat
  let Yj : Fin K → ℕ := fun j => sqRootPart (Nj j)
  have hZj_cast : ∀ j, (Zj j : ℤ) = 6 * (x j : ℤ) + d := fun j =>
    Int.toNat_of_nonneg (by have := (hx_props j).1; rcases hd with rfl | rfl <;> omega)
  have hZj_inj : Function.Injective Zj := fun j₁ j₂ hEq => by
    have hZ : (Zj j₁ : ℤ) = (Zj j₂ : ℤ) := by exact_mod_cast hEq
    rw [hZj_cast, hZj_cast] at hZ
    exact hx_inj (by omega)
  have hPell_step : ∀ j, (Zj j : ℤ) ^ 2 - (Dj j : ℤ) * (Yj j : ℤ) ^ 2 = 1 := fun j => by
    have hsqZ : (Dj j : ℤ) * (Yj j : ℤ) ^ 2 = (Nj j : ℤ) := by exact_mod_cast sqfree_mul_sqRoot_sq' (hNj_pos j)
    rw [hsqZ, hZj_cast j]
    have hst := hstep j
    dsimp only [Nj, cycNj]
    push_cast; rw [pow_add]
    have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
    linear_combination 12 * (x j : ℤ) * hst + hd2
  have hYj_not3 : ∀ j, ¬ 3 ∣ Yj j := fun j h3 => by
    have := (prime_dvd_sqRootPart_iff' (hNj_pos j) Nat.prime_three).mp h3
    rw [hNj_mult3 j] at this; omega
  have hYj_primes : ∀ j p, Nat.Prime p → p ∣ Yj j → p = 2 ∨ p ∈ P := by
    intro j p hp hpd
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : p ≠ 3 := fun h => hYj_not3 j (h ▸ hpd)
      have hp5 : 5 ≤ p := by have := hp.two_le; have := hp.eq_two_or_odd; omega
      have h2 := (prime_dvd_sqRootPart_iff' (hNj_pos j) hp).mp hpd
      rw [hNj_mult_ge5 j p hp hp5] at h2
      have : Fact (Nat.Prime p) := ⟨hp⟩
      rw [Nat.mem_primeFactors]
      refine ⟨hp, ?_, hprod_pos.ne'⟩
      rcases (by omega : 1 ≤ multiplicity p (x j) ∨ 1 ≤ multiplicity p (x (next j))) with h1 | h2'
      · have hd1 : p ∣ x j := by
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (by have := (hx_props j).1; omega)).mpr h1
        exact dvd_trans hd1 (Finset.dvd_prod_of_mem x (Finset.mem_univ j))
      · have hd2 : p ∣ x (next j) := by
          simpa using (multiplicity_dvd_iff_le (p := p) (n := 1) (by have := (hx_props (next j)).1; omega)).mpr h2'
        exact dvd_trans hd2 (Finset.dvd_prod_of_mem x (Finset.mem_univ (next j)))
  -- Double/Triple-PPD per-discriminant fiber bound
  have hfiber_general : ∀ S ⊆ P, ∀ eps < 2,
      let D := 3 * 2 ^ eps * ∏ p ∈ S, p
      let fiber := Finset.univ.filter (fun j : Fin K => Dj j = D)
      (fiber.card ≤ 1 + (P.card - S.card) / 2) ∧
      (S = ∅ → eps = 0 → (d = 1 → fiber.card ≤ P.card / 3) ∧ (d = -1 → fiber.card = 0)) ∧
      (S = ∅ → eps = 1 → (d = 1 → fiber.card = 0) ∧ (d = -1 → fiber.card ≤ P.card / 2)) := by
    intro S hSP eps heps D fiber
    have hD_sqfree : Squarefree D := by
      let T : Finset ℕ := if eps = 0 then insert 3 S else insert 2 (insert 3 S)
      have hT_primes : ∀ q ∈ T, Nat.Prime q := fun q hq => by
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
        have h2not : 2 ∉ insert 3 S := fun h => by
          rcases Finset.mem_insert.mp h with h23 | hS
          · omega
          · have := (hP_ge5 2 (hSP hS)).2; omega
        dsimp only [D, T]
        by_cases h0 : eps = 0
        · rw [h0, ite_eq_left rfl, Finset.prod_insert h3not]; simp
        · have h1 : eps = 1 := by omega
          rw [h1, ite_eq_right (by decide : (1 : ℕ) ≠ 0), Finset.prod_insert h2not,
              Finset.prod_insert h3not]; ring
      rw [hD_eq]; exact squarefree_prod_primes' hT_primes
    have hD_gt1 : 1 < D := by
      have hPpos : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun q hq => (hP_ge5 q (hSP hq)).1.pos
      have h2pos : 1 ≤ 2 ^ eps := Nat.one_le_pow _ _ (by decide)
      dsimp only [D]; nlinarith
    obtain ⟨Z₁, Y₁, hZ₁, hY₁, hPell₁, hgen₁⟩ := pell_solutions_are_powers hD_gt1 hD_sqfree
    have hYj_pos : ∀ j, 1 ≤ Yj j := fun j => by
      dsimp only [Yj, sqRootPart]
      exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hex_k : ∀ j ∈ fiber, ∃ k : ℕ, 1 ≤ k ∧
        (Zj j : ℤ) = pellZ Z₁ k ∧ (Yj j : ℤ) = (Y₁ : ℤ) * pellU Z₁ k := by
      intro j hj
      have hDj : Dj j = D := (Finset.mem_filter.mp hj).2
      have hPstep := hPell_step j; rw [hDj] at hPstep
      exact hgen₁ (Zj j) (Yj j)
        (by have := (hx_props j).1; have := hZj_cast j; rcases hd with rfl | rfl <;> omega)
        (hYj_pos j) hPstep
    let kOf : Fin K → ℕ := fun j => if hj : j ∈ fiber then Classical.choose (hex_k j hj) else 0
    have hkOf_spec : ∀ j (hj : j ∈ fiber),
        1 ≤ kOf j ∧ (Zj j : ℤ) = pellZ Z₁ (kOf j) ∧ (Yj j : ℤ) = (Y₁ : ℤ) * pellU Z₁ (kOf j) := fun j hj => by
      dsimp only [kOf]; rw [dite_eq_left hj]; exact Classical.choose_spec (hex_k j hj)
    have hkOf_inj : Set.InjOn kOf fiber := fun j₁ hj₁ j₂ hj₂ hEq => by
      have h1 := (hkOf_spec j₁ hj₁).2.1
      have h2 := (hkOf_spec j₂ hj₂).2.1
      rw [hEq] at h1
      exact hZj_inj (by exact_mod_cast h1.trans h2.symm)
    have h3D : 3 ∣ D := ⟨2 ^ eps * ∏ p ∈ S, p, by dsimp only [D]; ring⟩
    have h3_Z1sq : (3 : ℤ) ∣ (Z₁ : ℤ) ^ 2 - 1 := by
      have hEq : (Z₁ : ℤ) ^ 2 - 1 = (D : ℤ) * (Y₁ : ℤ) ^ 2 := by linarith
      rw [hEq]; exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr h3D) _
    have hkOf_not3 : ∀ j ∈ fiber, ¬ 3 ∣ kOf j := fun j hj h3k => by
      have hU3 : (3 : ℤ) ∣ pellU Z₁ 3 := by
        have h3eq : pellU (Z₁ : ℤ) 3 = 4 * ((Z₁ : ℤ) ^ 2 - 1) + 3 := by simp [pellU]; ring
        rw [h3eq]; exact dvd_add (dvd_mul_of_dvd_right h3_Z1sq 4) (dvd_refl 3)
      have h3Y : (3 : ℤ) ∣ (Yj j : ℤ) := by
        rw [(hkOf_spec j hj).2.2]; exact dvd_mul_of_dvd_right (dvd_trans hU3 (pellU_dvd_of_dvd Z₁ h3k)) _
      exact hYj_not3 j (Int.ofNat_dvd.mp h3Y)
    have hp_in_Psdiff : ∀ j ∈ fiber, ∀ p : ℕ, Nat.Prime p →
        (p : ℤ) ∣ pellU Z₁ (kOf j) → ¬ (p : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) → p ∈ P \ S := by
      intro j hj p hp hpdU hnot4
      have hpY : p ∣ Yj j := Int.ofNat_dvd.mp (by rw [(hkOf_spec j hj).2.2]; exact dvd_mul_of_dvd_right hpdU _)
      have hpne2 : p ≠ 2 := fun h2 => by rw [h2] at hnot4; exact hnot4 ⟨2 * ((Z₁ : ℤ) ^ 2 - 1), by ring⟩
      have hpP : p ∈ P := (hYj_primes j p hp hpY).resolve_left hpne2
      have hpnotS : p ∉ S := fun hpS => by
        have hdD : p ∣ D := by dsimp only [D]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
        have hd4 : (p : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) := by
          have hEq : 4 * ((Z₁ : ℤ) ^ 2 - 1) = (D : ℤ) * (4 * (Y₁ : ℤ) ^ 2) := by linarith
          rw [hEq]; exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdD) _
        exact hnot4 hd4
      exact Finset.mem_sdiff.mpr ⟨hpP, hpnotS⟩
    -- Split fiber into k < 4 and k ≥ 4
    let fiber_ge4 := fiber.filter (fun j => 4 ≤ kOf j)
    let fiber_lt4 := fiber.filter (fun j => kOf j < 4)
    have hcard_split : fiber.card = fiber_lt4.card + fiber_ge4.card := by
      have hdisj : Disjoint fiber_lt4 fiber_ge4 := by
        dsimp only [fiber_lt4, fiber_ge4]; rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      have hunion : fiber_lt4 ∪ fiber_ge4 = fiber := by
        ext j; simp only [fiber_lt4, fiber_ge4, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h4 : kOf j < 4
          · exact Or.inl ⟨h, h4⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_sdiff : (P \ S).card = P.card - S.card := Finset.card_sdiff_of_subset hSP
    -- Double-PPD for Z₁ odd, Triple-PPD for Z₁ even!
    have hge4_bound : (¬ 2 ∣ Z₁ → 2 * fiber_ge4.card ≤ P.card - S.card) ∧
        (2 ∣ Z₁ → d = 1 → 3 * fiber_ge4.card ≤ P.card - S.card) ∧
        (2 ∣ Z₁ → d = -1 → fiber.card = 0) := by
      refine ⟨?_, ?_, ?_⟩
      · -- Z₁ odd: every k ∈ fiber is ODD, so kOf j ≥ 5 odd (¬ 3 ∣ kOf j) gives 2 distinct PPDs
        intro hoddZ₁
        have hk_odd : ∀ j ∈ fiber, kOf j % 2 = 1 := by
          intro j hj
          by_contra hev
          have hm : kOf j = 2 * (kOf j / 2) := by omega
          have hZeq := (hkOf_spec j hj).2.1
          rw [hm, pellZ_two_mul, hZj_cast j] at hZeq
          rcases hd with rfl | rfl
          · have hZodd : pellZ (Z₁ : ℤ) (kOf j / 2) % 2 = 1 := pellZ_mod_two_of_odd (by omega) _
            have hsq4 : (pellZ (Z₁ : ℤ) (kOf j / 2)) ^ 2 % 4 = 1 := by
              set q := pellZ (Z₁ : ℤ) (kOf j / 2) / 2
              have hq : pellZ (Z₁ : ℤ) (kOf j / 2) = 2 * q + 1 := by omega
              have hEq : (pellZ (Z₁ : ℤ) (kOf j / 2)) ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
              omega
            have hodd_x := hx_odd j
            omega
          · have h3Zm : (3 : ℤ) ∣ pellZ (Z₁ : ℤ) (kOf j / 2) ^ 2 - 1 := by
              have hnorm := pell_norm_eq_one (Z₁ : ℤ) (kOf j / 2)
              have hEq : pellZ (Z₁ : ℤ) (kOf j / 2) ^ 2 - 1 = ((Z₁ : ℤ) ^ 2 - 1) * pellU (Z₁ : ℤ) (kOf j / 2) ^ 2 := by linarith
              rw [hEq]; exact dvd_mul_of_dvd_left h3_Z1sq _
            obtain ⟨t, ht⟩ := h3Zm
            have : 2 * pellZ (Z₁ : ℤ) (kOf j / 2) ^ 2 - 1 = 6 * t + 1 := by linarith
            omega
        have hex2 : ∀ j ∈ fiber_ge4, ∃ p1 p2 : ℕ,
            Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 ≠ p2 ∧
            (p1 : ℤ) ∣ pellA Z₁ (kOf j / 2) ∧ (p2 : ℤ) ∣ pellB Z₁ (kOf j / 2) ∧
            ¬ (p1 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧ ¬ (p2 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
            (∀ m : ℕ, 1 ≤ m → m < kOf j → ¬ (p1 : ℤ) ∣ pellU Z₁ m) ∧
            (∀ m : ℕ, 1 ≤ m → m < kOf j → ¬ (p2 : ℤ) ∣ pellU Z₁ m) := by
          intro j hj
          have hjf := (Finset.mem_filter.mp hj).1
          have h4 := (Finset.mem_filter.mp hj).2
          have hko := hk_odd j hjf
          exact lemma_pell_double_ppd (by omega) (by omega) hko (hkOf_not3 j hjf)
        let p1 : Fin K → ℕ := fun j => if hj : j ∈ fiber_ge4 then Classical.choose (hex2 j hj) else 0
        let p2 : Fin K → ℕ := fun j => if hj : j ∈ fiber_ge4 then Classical.choose (Classical.choose_spec (hex2 j hj)) else 0
        have hp12_spec : ∀ j (hj : j ∈ fiber_ge4),
            Nat.Prime (p1 j) ∧ Nat.Prime (p2 j) ∧ p1 j ≠ p2 j ∧
            (p1 j : ℤ) ∣ pellU Z₁ (kOf j) ∧ (p2 j : ℤ) ∣ pellU Z₁ (kOf j) ∧
            ¬ (p1 j : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧ ¬ (p2 j : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
            (∀ m : ℕ, 1 ≤ m → m < kOf j → ¬ (p1 j : ℤ) ∣ pellU Z₁ m) ∧
            (∀ m : ℕ, 1 ≤ m → m < kOf j → ¬ (p2 j : ℤ) ∣ pellU Z₁ m) := by
          intro j hj
          have hjf := (Finset.mem_filter.mp hj).1
          have hko := hk_odd j hjf
          have hspec := Classical.choose_spec (Classical.choose_spec (hex2 j hj))
          dsimp only [p1, p2]
          rw [dite_eq_left hj, dite_eq_left hj]
          refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_, ?_, hspec.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2⟩
          · rw [← aTerm_mul_bTerm Z₁ hko]; exact dvd_mul_of_dvd_left hspec.2.2.2.1 _
          · rw [← aTerm_mul_bTerm Z₁ hko]; exact dvd_mul_of_dvd_right hspec.2.2.2.2.1 _
        -- Inject fiber_ge4 × Bool into P \ S via (j, b) ↦ if b then p1 j else p2 j
        let dom2 : Finset (Fin K × Bool) := fiber_ge4 ×ˢ (Finset.univ : Finset Bool)
        let cod : Finset ℕ := P \ S
        have hinj : Set.InjOn (fun jb : Fin K × Bool => if jb.2 then p1 jb.1 else p2 jb.1) dom2 := by
          intro ⟨j₁, b₁⟩ h₁ ⟨j₂, b₂⟩ h₂ hEq
          have hj₁ : j₁ ∈ fiber_ge4 := (Finset.mem_product.mp h₁).1
          have hj₂ : j₂ ∈ fiber_ge4 := (Finset.mem_product.mp h₂).1
          have hj₁f := (Finset.mem_filter.mp hj₁).1
          have hj₂f := (Finset.mem_filter.mp hj₂).1
          have hs₁ := hp12_spec j₁ hj₁
          have hs₂ := hp12_spec j₂ hj₂
          -- First show j₁ = j₂ by comparing ranks (kOf j₁ = kOf j₂)
          have hkeq : kOf j₁ = kOf j₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq
              · exact hs₂.2.2.2.2.2.2.2.2 (kOf j₁) (hkOf_spec j₁ hj₁f).1 hlt (hEq ▸ hs₁.2.2.2.2.1)
              · exact hs₂.2.2.2.2.2.2.2.1 (kOf j₁) (hkOf_spec j₁ hj₁f).1 hlt (hEq ▸ hs₁.2.2.2.2.1)
              · exact hs₂.2.2.2.2.2.2.2.2 (kOf j₁) (hkOf_spec j₁ hj₁f).1 hlt (hEq ▸ hs₁.2.2.2.1)
              · exact hs₂.2.2.2.2.2.2.2.1 (kOf j₁) (hkOf_spec j₁ hj₁f).1 hlt (hEq ▸ hs₁.2.2.2.1)
            · cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq
              · exact hs₁.2.2.2.2.2.2.2.2 (kOf j₂) (hkOf_spec j₂ hj₂f).1 hgt (hEq.symm ▸ hs₂.2.2.2.2.1)
              · exact hs₁.2.2.2.2.2.2.2.2 (kOf j₂) (hkOf_spec j₂ hj₂f).1 hgt (hEq.symm ▸ hs₂.2.2.2.1)
              · exact hs₁.2.2.2.2.2.2.2.1 (kOf j₂) (hkOf_spec j₂ hj₂f).1 hgt (hEq.symm ▸ hs₂.2.2.2.2.1)
              · exact hs₁.2.2.2.2.2.2.2.1 (kOf j₂) (hkOf_spec j₂ hj₂f).1 hgt (hEq.symm ▸ hs₂.2.2.2.1)
          have hjeq : j₁ = j₂ := hkOf_inj hj₁f hj₂f hkeq
          subst hjeq
          cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          · rfl
          · exact absurd hEq.symm hs₁.2.2.1
          · exact absurd hEq hs₁.2.2.1
          · rfl
        have hmaps : Set.MapsTo (fun jb : Fin K × Bool => if jb.2 then p1 jb.1 else p2 jb.1) dom2 cod := by
          intro ⟨j, b⟩ hjb
          have hj : j ∈ fiber_ge4 := (Finset.mem_product.mp hjb).1
          have hjf := (Finset.mem_filter.mp hj).1
          have hs := hp12_spec j hj
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hp_in_Psdiff j hjf (p2 j) hs.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2.1
          · exact hp_in_Psdiff j hjf (p1 j) hs.1 hs.2.2.2.1 hs.2.2.2.2.2.1
        have hcard_le := Finset.card_le_card_of_injOn _ hmaps hinj
        dsimp only [dom2, cod] at hcard_le
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, hcard_sdiff] at hcard_le
        omega
      · -- Z₁ even, d = 1: every k ∈ fiber is 2 * m with m odd (¬ 4 ∣ k!), so k ≥ 4 gives m ≥ 5 odd (¬ 3 ∣ m) -> 3 distinct PPDs!
        intro hevZ₁ hd1
        have hk_2odd : ∀ j ∈ fiber, kOf j % 4 = 2 := by
          intro j hj
          have hZeq := (hkOf_spec j hj).2.1
          rw [hZj_cast j, hd1] at hZeq
          have hodd_x := hx_odd j
          have h2Z : (2 : ℤ) ∣ (Z₁ : ℤ) := Int.ofNat_dvd.mpr hevZ₁
          have hkeven : kOf j % 2 = 0 := by
            by_contra hodd
            have hmod2 := pellZ_mod_two_of_even h2Z (kOf j)
            rw [ite_eq_right hodd] at hmod2
            omega
          by_contra hnot2
          have h4k : kOf j = 4 * (kOf j / 4) := by omega
          rw [h4k] at hZeq
          have hmod4 := pellZ_four_mul_mod_four h2Z (kOf j / 4)
          omega
        have hex3 : ∀ j ∈ fiber_ge4, ∃ p1 p2 p3 : ℕ,
            ∃ hp1 : Nat.Prime p1, ∃ hp2 : Nat.Prime p2, ∃ hp3 : Nat.Prime p3,
            p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
            (p1 : ℤ) ∣ pellU Z₁ (kOf j) ∧ (p2 : ℤ) ∣ pellU Z₁ (kOf j) ∧ (p3 : ℤ) ∣ pellU Z₁ (kOf j) ∧
            ¬ (p1 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧ ¬ (p2 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
            ¬ (p3 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
            pellRank Z₁ p1 hp1 = kOf j / 2 ∧ pellRank Z₁ p2 hp2 = kOf j / 2 ∧
            pellRank Z₁ p3 hp3 = kOf j := by
          intro j hj
          have hjf := (Finset.mem_filter.mp hj).1
          have h4 := (Finset.mem_filter.mp hj).2
          have hmod4 := hk_2odd j hjf
          have hnot3 := hkOf_not3 j hjf
          set m := kOf j / 2
          have hkm : kOf j = 2 * m := by omega
          have hm_odd : m % 2 = 1 := by omega
          have hm_not3 : ¬ 3 ∣ m := fun h => hnot3 (hkm ▸ dvd_mul_of_dvd_right h 2)
          have hm5 : 5 ≤ m := by
            have : m ≠ 1 := by omega
            have : m ≠ 3 := fun h => hm_not3 (by rw [h])
            omega
          obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23, _, _, _, hU1, hU2, hU3,
            hnd1, hnd2, hnd3, hr1, hr2, hr3⟩ :=
            lemma_pell_triple_ppd (Z₁ := (Z₁ : ℤ)) (by exact_mod_cast hZ₁) hm5 hm_odd hm_not3
          rw [← hkm] at hU1 hU2 hU3 hr3
          exact ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23, hU1, hU2, hU3, hnd1, hnd2, hnd3, hr1, hr2, hr3⟩
        let f3 : Fin K → Fin 3 → ℕ := fun j idx =>
          if hj : j ∈ fiber_ge4 then
            let h1 := Classical.choose_spec (hex3 j hj)
            let h2 := Classical.choose_spec h1
            if idx = 0 then Classical.choose (hex3 j hj)
            else if idx = 1 then Classical.choose h1
            else Classical.choose h2
          else 0
        have hf3_spec : ∀ j (hj : j ∈ fiber_ge4),
            ∃ hp0 : Nat.Prime (f3 j 0), ∃ hp1 : Nat.Prime (f3 j 1), ∃ hp2 : Nat.Prime (f3 j 2),
              f3 j 0 ≠ f3 j 1 ∧ f3 j 0 ≠ f3 j 2 ∧ f3 j 1 ≠ f3 j 2 ∧
              (f3 j 0 : ℤ) ∣ pellU Z₁ (kOf j) ∧ (f3 j 1 : ℤ) ∣ pellU Z₁ (kOf j) ∧ (f3 j 2 : ℤ) ∣ pellU Z₁ (kOf j) ∧
              ¬ (f3 j 0 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧ ¬ (f3 j 1 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
              ¬ (f3 j 2 : ℤ) ∣ 4 * ((Z₁ : ℤ) ^ 2 - 1) ∧
              pellRank Z₁ (f3 j 0) hp0 = kOf j / 2 ∧ pellRank Z₁ (f3 j 1) hp1 = kOf j / 2 ∧
              pellRank Z₁ (f3 j 2) hp2 = kOf j := by
          intro j hj
          obtain ⟨hp0, hp1, hp2, hrest⟩ :=
            Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex3 j hj)))
          have h0 : f3 j 0 = Classical.choose (hex3 j hj) := by simp [f3, hj]
          have h1 : f3 j 1 = Classical.choose (Classical.choose_spec (hex3 j hj)) := by simp [f3, hj]
          have h2 : f3 j 2 = Classical.choose (Classical.choose_spec (Classical.choose_spec (hex3 j hj))) := by
            simp [f3, hj]
          rw [h0, h1, h2]
          exact ⟨hp0, hp1, hp2, hrest⟩
        let dom3 : Finset (Fin K × Fin 3) := fiber_ge4 ×ˢ (Finset.univ : Finset (Fin 3))
        let cod3 : Finset ℕ := P \ S
        have hmaps : Set.MapsTo (fun ji : Fin K × Fin 3 => f3 ji.1 ji.2) dom3 cod3 := by
          intro ⟨j, idx⟩ hji
          have hj : j ∈ fiber_ge4 := (Finset.mem_product.mp hji).1
          have hjf := (Finset.mem_filter.mp hj).1
          obtain ⟨hp0, hp1, hp2, _, _, _, hU0, hU1, hU2, hnd0, hnd1, hnd2, _, _, _⟩ := hf3_spec j hj
          fin_cases idx
          · exact hp_in_Psdiff j hjf (f3 j 0) hp0 hU0 hnd0
          · exact hp_in_Psdiff j hjf (f3 j 1) hp1 hU1 hnd1
          · exact hp_in_Psdiff j hjf (f3 j 2) hp2 hU2 hnd2
        have hinj : Set.InjOn (fun ji : Fin K × Fin 3 => f3 ji.1 ji.2) dom3 := by
          intro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ hEq
          have hj₁ : j₁ ∈ fiber_ge4 := (Finset.mem_product.mp h₁).1
          have hj₂ : j₂ ∈ fiber_ge4 := (Finset.mem_product.mp h₂).1
          have hj₁f := (Finset.mem_filter.mp hj₁).1
          have hj₂f := (Finset.mem_filter.mp hj₂).1
          have hm₁ := hk_2odd j₁ hj₁f
          have hm₂ := hk_2odd j₂ hj₂f
          obtain ⟨hp0₁, hp1₁, hp2₁, hne01₁, hne02₁, hne12₁, _, _, _, _, _, _, hr0₁, hr1₁, hr2₁⟩ := hf3_spec j₁ hj₁
          obtain ⟨hp0₂, hp1₂, hp2₂, _, _, _, _, _, _, _, _, _, hr0₂, hr1₂, hr2₂⟩ := hf3_spec j₂ hj₂
          have hrank_eq : ∀ {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q),
              p = q → pellRank Z₁ p hp = pellRank Z₁ q hq := fun _ _ h => by subst h; rfl
          fin_cases i₁ <;> fin_cases i₂ <;> simp only at hEq
          · have hkeq : kOf j₁ = kOf j₂ := by
              have := hrank_eq hp0₁ hp0₂ hEq; rw [hr0₁, hr0₂] at this; omega
            rw [hkOf_inj hj₁f hj₂f hkeq]
          · have hkeq : kOf j₁ = kOf j₂ := by
              have := hrank_eq hp0₁ hp1₂ hEq; rw [hr0₁, hr1₂] at this; omega
            have hjeq := hkOf_inj hj₁f hj₂f hkeq
            subst hjeq; exact absurd hEq hne01₁
          · have := hrank_eq hp0₁ hp2₂ hEq; rw [hr0₁, hr2₂] at this; omega
          · have hkeq : kOf j₁ = kOf j₂ := by
              have := hrank_eq hp1₁ hp0₂ hEq; rw [hr1₁, hr0₂] at this; omega
            have hjeq := hkOf_inj hj₁f hj₂f hkeq
            subst hjeq; exact absurd hEq.symm hne01₁
          · have hkeq : kOf j₁ = kOf j₂ := by
              have := hrank_eq hp1₁ hp1₂ hEq; rw [hr1₁, hr1₂] at this; omega
            rw [hkOf_inj hj₁f hj₂f hkeq]
          · have := hrank_eq hp1₁ hp2₂ hEq; rw [hr1₁, hr2₂] at this; omega
          · have := hrank_eq hp2₁ hp0₂ hEq; rw [hr2₁, hr0₂] at this; omega
          · have := hrank_eq hp2₁ hp1₂ hEq; rw [hr2₁, hr1₂] at this; omega
          · have hkeq : kOf j₁ = kOf j₂ := by
              have := hrank_eq hp2₁ hp2₂ hEq; rw [hr2₁, hr2₂] at this; exact this
            rw [hkOf_inj hj₁f hj₂f hkeq]
        have hcard_le := Finset.card_le_card_of_injOn _ hmaps hinj
        dsimp only [dom3, cod3] at hcard_le
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hcard_sdiff] at hcard_le
        omega
      · -- Z₁ even, d = -1: forbidden by Wave 244 theorem_minus_one_forbids_even_Z1!
        intro hevZ₁ hdm1
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hZeq := (hkOf_spec j hj).2.1
        rw [hZj_cast j, hdm1] at hZeq
        have hforbid := theorem_minus_one_forbids_even_Z1 h3D hPell₁ (Int.ofNat_dvd.mpr hevZ₁) (kOf j)
        have hodd := hx_odd j
        rw [← hZeq] at hforbid
        exact hforbid (by omega)
    -- Bound fiber_lt4.card ≤ 1
    have hnot_1_if_even : 2 ∣ Z₁ → ∀ j ∈ fiber_lt4, kOf j ≠ 1 := fun h2Z₁ j hj hk1 => by
      have hjf := (Finset.mem_filter.mp hj).1
      have hZeq := (hkOf_spec j hjf).2.1
      rw [hk1, pellZ, hZj_cast j] at hZeq
      obtain ⟨t, ht⟩ := h2Z₁
      have := hx_odd j
      rcases hd with rfl | rfl <;> omega
    have hnot_2_if_odd : ¬ 2 ∣ Z₁ → ∀ j ∈ fiber_lt4, kOf j ≠ 2 := fun hoddZ₁ j hj hk2 => by
      have hjf := (Finset.mem_filter.mp hj).1
      have hZeq := (hkOf_spec j hjf).2.1
      rw [hk2, pellZ, pellZ, pellZ, hZj_cast j] at hZeq
      have := hx_odd j
      rcases hd with rfl | rfl
      · have h4 : (2 * (Z₁ : ℤ) * (Z₁ : ℤ) - 1) % 4 = 1 := by
          obtain ⟨t, ht⟩ : ∃ t : ℕ, Z₁ = 2 * t + 1 := ⟨Z₁ / 2, by omega⟩
          rw [ht]; push_cast
          have : 2 * (2 * (t : ℤ) + 1) * (2 * (t : ℤ) + 1) - 1 = 4 * (2 * (t : ℤ) ^ 2 + 2 * t) + 1 := by ring
          omega
        omega
      · obtain ⟨t, ht⟩ := h3_Z1sq
        have : 2 * (Z₁ : ℤ) * (Z₁ : ℤ) - 1 = 6 * t + 1 := by linarith
        omega
    have hlt4_le1 : fiber_lt4.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      have hj₁f := (Finset.mem_filter.mp hj₁).1
      have hj₂f := (Finset.mem_filter.mp hj₂).1
      have h1_lt := (Finset.mem_filter.mp hj₁).2
      have h2_lt := (Finset.mem_filter.mp hj₂).2
      have h1_ge := (hkOf_spec j₁ hj₁f).1
      have h2_ge := (hkOf_spec j₂ hj₂f).1
      have h1_n3 := hkOf_not3 j₁ hj₁f
      have h2_n3 := hkOf_not3 j₂ hj₂f
      by_cases hev : 2 ∣ Z₁
      · have := hnot_1_if_even hev j₁ hj₁; have := hnot_1_if_even hev j₂ hj₂
        exact hkOf_inj hj₁f hj₂f (by omega)
      · have := hnot_2_if_odd hev j₁ hj₁; have := hnot_2_if_odd hev j₂ hj₂
        exact hkOf_inj hj₁f hj₂f (by omega)
    have hgen_bound : fiber.card ≤ 1 + (P.card - S.card) / 2 := by
      by_cases hev : 2 ∣ Z₁
      · rcases hd with rfl | rfl
        · have h3b := hge4_bound.2.1 hev rfl
          omega
        · have h0 := hge4_bound.2.2 hev rfl
          omega
      · have h2b := hge4_bound.1 hev
        omega
    refine ⟨hgen_bound, ?_, ?_⟩
    · -- S = ∅, eps = 0 (D = 3, Z₁ = 2, Y₁ = 1)
      intro hS0 heps0
      have hD3 : D = 3 := by dsimp only [D]; rw [hS0, heps0]; simp
      rw [hD3] at hPell₁ hgen₁
      obtain ⟨rfl, rfl⟩ := pell_fund_three_unique' hZ₁ hY₁ (by simpa using hPell₁)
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
          have := (hx_props j).1; omega
        have h3b := hge4_bound.2.1 (by decide) hd1
        rw [hS0, Finset.card_empty, Nat.sub_zero] at h3b
        rw [hcard_split, hlt4_empty, Finset.card_empty, zero_add]
        omega
      · intro hdm1
        exact hge4_bound.2.2 (by decide) hdm1
    · -- S = ∅, eps = 1 (D = 6, Z₁ = 5, Y₁ = 2)
      intro hS0 heps1
      have hD6 : D = 6 := by dsimp only [D]; rw [hS0, heps1]; simp
      rw [hD6] at hPell₁ hgen₁
      obtain ⟨rfl, rfl⟩ := pell_fund_six_unique' hZ₁ hY₁ (by simpa using hPell₁)
        (fun Z Y hZ hY hEq => hgen₁ Z Y hZ hY (by simpa using hEq))
      constructor
      · intro hd1
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hZeq := (hkOf_spec j hj).2.1
        rw [hZj_cast j, hd1] at hZeq
        simp only [Nat.cast_ofNat] at hZeq
        have hmod5 := pellZ_five_mod_twelve' (kOf j)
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
          have := (hx_props j).1; omega
        have h2b := hge4_bound.1 (by decide)
        rw [hS0, Finset.card_empty, Nat.sub_zero] at h2b
        rw [hcard_split, hlt4_empty, Finset.card_empty, zero_add]
        omega
  -- r = 1 exclusion for d = 1: m_{+1}(6p) = 0
  have hr1_excl : d = 1 → ∀ p ∈ P, (Finset.univ.filter (fun j : Fin K => Dj j = 6 * p)).card = 0 := by
    intro hd1 p hpP
    obtain ⟨hp, hp5⟩ := hP_ge5 p hpP
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hDj : Dj j = 6 * p := (Finset.mem_filter.mp hj).2
    have hst := hstep j
    rw [hd1] at hst
    have hstN : 3 * x j + 1 = 2 ^ (a j) * x (next j) := by exact_mod_cast hst
    exact theorem_r1_qr_exclusion_6p hp hp5 (hx_odd j) (hx_odd (next j))
      (hx_props j).2 (hx_props (next j)).2 (ha_pos j) hstN hDj
  refine ⟨hx_props, hP_ge5, hP_nonempty, hSj_sub, hSj_iff,
    fun S hS eps heps => (hfiber_general S hS eps heps).1, ?_, ?_, hr1_excl⟩
  · intro hd1
    have h3 := (hfiber_general ∅ (Finset.empty_subset P) 0 (by decide)).2.1 rfl rfl
    have h6 := (hfiber_general ∅ (Finset.empty_subset P) 1 (by decide)).2.2 rfl rfl
    simp only [pow_zero, pow_one, Finset.prod_empty, mul_one, show (3 : ℕ) * 2 = 6 by decide] at h3 h6
    exact ⟨h3.1 hd1, h6.1 hd1⟩
  · intro hdm1
    have h3 := (hfiber_general ∅ (Finset.empty_subset P) 0 (by decide)).2.1 rfl rfl
    have h6 := (hfiber_general ∅ (Finset.empty_subset P) 1 (by decide)).2.2 rfl rfl
    simp only [pow_zero, pow_one, Finset.prod_empty, mul_one, show (3 : ℕ) * 2 = 6 by decide] at h3 h6
    exact ⟨h3.2 hdm1, h6.2 hdm1⟩

/-- **Theorem 3A (`theorem_double_ppd_cycle_prime_support`, Sharpened Double/Triple-PPD Bound):**
For EVERY nontrivial `3x ± 1` cycle (`K ≥ 2`, `d ∈ {+1, -1}`), letting
`P := (∏ j, x j).primeFactors` and `ω := P.card`:
1. every `p ∈ P` satisfies `Nat.Prime p ∧ 5 ≤ p`, and `1 ≤ ω`,
2. universally for BOTH `d = ±1`:
   `K ≤ (ω + 3) * 2 ^ (ω - 1) - 2 * (1 + ω / 2) + ω / 2` (and `K ≤ (ω + 3) * 2 ^ (ω - 1)`),
3. for `d = +1` (combining Triple-PPD on `D = 3` and `r = 1` QR exclusion `m_{+1}(6p) = 0`):
   `K ≤ (ω + 3) * 2 ^ (ω - 1) - 2 * (1 + ω / 2) + ω / 3 - ω * (1 + (ω - 1) / 2)`! -/
theorem theorem_double_ppd_cycle_prime_support {K : ℕ} (hK : 2 ≤ K) {d : ℤ}
    (hd : d = 1 ∨ d = -1) {x a : Fin K → ℕ}
    (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1) (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ)) :
    let P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
    (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) ∧
    1 ≤ P.card ∧
    K ≤ (P.card + 3) * 2 ^ (P.card - 1) - 2 * (1 + P.card / 2) + P.card / 2 ∧
    (d = 1 →
      K + 2 * (1 + P.card / 2) + P.card * (1 + (P.card - 1) / 2) ≤
        (P.card + 3) * 2 ^ (P.card - 1) + P.card / 3) := by
  classical
  set P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
  obtain ⟨_, hP_ge5, hP_ne, hSj_sub, _, hfiber_le, hd1_0, hdm1_0, hr1_excl⟩ :=
    cycle_double_ppd_fiber_bounds hK hd hx_inj hx_odd ha_pos hstep
  have hω1 : 1 ≤ P.card := Finset.Nonempty.card_pos hP_ne
  have hK_eq : K = ∑ S ∈ P.powerset,
      (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin K)))
      (t := P.powerset) (f := cycSj hK x a) (fun j _ => Finset.mem_powerset.mpr (hSj_sub j).1)
    simpa [Fintype.card_fin] using hcard
  have hsplit_eps : ∀ S ∈ P.powerset,
      (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card ≤
        (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ S, p)).card +
        (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ S, p)).card := by
    intro S _
    have hsub : Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S) ⊆
        Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ S, p) ∪
        Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ S, p) := by
      intro j hj
      have hSjeq : cycSj hK x a j = S := (Finset.mem_filter.mp hj).2
      have hDjeq := (hSj_sub j).2
      rw [hSjeq] at hDjeq
      by_cases hev : a j % 2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hev] at hDjeq; exact hDjeq⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [show a j % 2 = 1 by omega] at hDjeq; exact hDjeq⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum_all := two_mul_powerset_half_sum P hP_ne
  rw [Finset.mul_sum] at hsum_all
  have hempty_mem : (∅ : Finset ℕ) ∈ P.powerset := Finset.empty_mem_powerset P
  have hterm_le : ∀ S ∈ P.powerset,
      (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card ≤
        2 * (1 + (P.card - S.card) / 2) := fun S hS => by
    have h1 := hsplit_eps S hS
    have hSsub := Finset.mem_powerset.mp hS
    have h2 : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ S, p)).card ≤
        1 + (P.card - S.card) / 2 := hfiber_le S hSsub 0 (by decide)
    have h3 : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ S, p)).card ≤
        1 + (P.card - S.card) / 2 := hfiber_le S hSsub 1 (by decide)
    omega
  -- Universal d = ±1 bound
  have huniv : K ≤ (P.card + 3) * 2 ^ (P.card - 1) - 2 * (1 + P.card / 2) + P.card / 2 := by
    have h0_bound : (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = ∅)).card ≤ P.card / 2 := by
      have hsp := hsplit_eps ∅ hempty_mem
      simp only [pow_zero, pow_one, Finset.prod_empty, mul_one, show (3 : ℕ) * 2 = 6 by decide] at hsp
      rcases hd with rfl | rfl
      · obtain ⟨h3, h6⟩ := hd1_0 rfl
        have h3' : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3)).card ≤ P.card / 3 := h3
        omega
      · obtain ⟨h3, h6⟩ := hdm1_0 rfl
        have h6' : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 6)).card ≤ P.card / 2 := h6
        omega
    have hrest : ∑ S ∈ P.powerset.erase ∅, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card ≤
        ∑ S ∈ P.powerset.erase ∅, 2 * (1 + (P.card - S.card) / 2) :=
      Finset.sum_le_sum fun S hS => hterm_le S (Finset.mem_of_mem_erase hS)
    rw [← Finset.add_sum_erase _ _ hempty_mem] at hK_eq hsum_all
    simp only [Finset.card_empty, Nat.sub_zero] at hsum_all
    omega
  -- Sharpened d = +1 bound with r = 0 Triple-PPD + r = 1 QR exclusion
  have hd1_sharp : d = 1 →
      K + 2 * (1 + P.card / 2) + P.card * (1 + (P.card - 1) / 2) ≤
        (P.card + 3) * 2 ^ (P.card - 1) + P.card / 3 := by
    intro hd1
    let sing : Finset (Finset ℕ) := P.image (fun p => ({p} : Finset ℕ))
    have hsing_sub : sing ⊆ P.powerset.erase ∅ := by
      intro S hS
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty p,
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hpP)⟩
    have hsing_card : sing.card = P.card :=
      Finset.card_image_of_injective P Finset.singleton_injective
    have h0_bound : (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = ∅)).card ≤ P.card / 3 := by
      have hsp := hsplit_eps ∅ hempty_mem
      simp only [pow_zero, pow_one, Finset.prod_empty, mul_one, show (3 : ℕ) * 2 = 6 by decide] at hsp
      obtain ⟨h3, h6⟩ := hd1_0 hd1
      have h3' : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3)).card ≤ P.card / 3 := h3
      omega
    have hsing_bound : ∑ S ∈ sing, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card ≤
        P.card * (1 + (P.card - 1) / 2) := by
      calc ∑ S ∈ sing, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card
          ≤ ∑ _S ∈ sing, (1 + (P.card - 1) / 2) := by
            refine Finset.sum_le_sum fun S hS => ?_
            obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hS
            have hsp := hsplit_eps {p} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hpP))
            simp only [pow_zero, pow_one, Finset.prod_singleton, mul_one,
              show (3 : ℕ) * 2 = 6 by decide] at hsp
            have h6p := hr1_excl hd1 p hpP
            have h3p : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * p)).card ≤
                1 + (P.card - 1) / 2 := by
              have := hfiber_le {p} (Finset.singleton_subset_iff.mpr hpP) 0 (by decide)
              simpa [pow_zero, Finset.prod_singleton, mul_one, Finset.card_singleton] using this
            omega
        _ = sing.card * (1 + (P.card - 1) / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = P.card * (1 + (P.card - 1) / 2) := by rw [hsing_card]
    have hsing_rhs : ∑ S ∈ sing, 2 * (1 + (P.card - S.card) / 2) =
        2 * (P.card * (1 + (P.card - 1) / 2)) := by
      have hconst : ∀ S ∈ sing, 2 * (1 + (P.card - S.card) / 2) = 2 * (1 + (P.card - 1) / 2) := by
        intro S hS; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS; simp
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hsing_card]; ring
    have hrest_split1 : ∑ S ∈ P.powerset.erase ∅, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card =
        (∑ S ∈ sing, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card) +
        (∑ S ∈ (P.powerset.erase ∅) \ sing, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card) := by
      rw [add_comm, Finset.sum_sdiff hsing_sub]
    have hrest_split2 : ∑ S ∈ P.powerset.erase ∅, 2 * (1 + (P.card - S.card) / 2) =
        (∑ S ∈ sing, 2 * (1 + (P.card - S.card) / 2)) +
        (∑ S ∈ (P.powerset.erase ∅) \ sing, 2 * (1 + (P.card - S.card) / 2)) := by
      rw [add_comm, Finset.sum_sdiff hsing_sub]
    have hother_le : ∑ S ∈ (P.powerset.erase ∅) \ sing,
        (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card ≤
        ∑ S ∈ (P.powerset.erase ∅) \ sing, 2 * (1 + (P.card - S.card) / 2) :=
      Finset.sum_le_sum fun S hS => hterm_le S (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hS).1)
    rw [← Finset.add_sum_erase _ _ hempty_mem] at hK_eq hsum_all
    simp only [Finset.card_empty, Nat.sub_zero] at hsum_all
    rw [hrest_split1] at hK_eq
    rw [hrest_split2, hsing_rhs] at hsum_all
    omega
  exact ⟨hP_ge5, hω1, huniv, hd1_sharp⟩

/-- **Theorem 3B (`theorem_double_ppd_pell_F2_rank_bound`, Sharpened Pell `𝔽₂`-Rank Bound):**
Cuts Wave 244's `2 * (ω + 1) * 2 ^ R` nearly in half to **`K ≤ 2 * (1 + ω / 2) * 2 ^ R`**! -/
theorem theorem_double_ppd_pell_F2_rank_bound {K R : ℕ} (hK : 2 ≤ K) {d : ℤ}
    (hd : d = 1 ∨ d = -1) {x a : Fin K → ℕ}
    (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1) (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + d = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ))
    (V : Finset (ℕ → ZMod 2)) (hVcard : V.card ≤ 2 ^ R)
    (hVmem : ∀ j : Fin K,
      (fun p => ((multiplicity p (x j) +
        multiplicity p (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩) : ℕ) : ZMod 2)) ∈ V) :
    let P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
    K ≤ 2 * (1 + P.card / 2) * 2 ^ R := by
  classical
  set P : Finset ℕ := (∏ j : Fin K, x j).primeFactors
  obtain ⟨_, _, _, hSj_sub, hSj_iff, hfiber_le, _, _, _⟩ :=
    cycle_double_ppd_fiber_bounds hK hd hx_inj hx_odd ha_pos hstep
  let toSupp : (ℕ → ZMod 2) → Finset ℕ := fun v => P.filter (fun p => v p = 1)
  let T : Finset (Finset ℕ) := V.image toSupp
  have hSj_eq : ∀ j : Fin K,
      cycSj hK x a j =
        toSupp (fun p => ((multiplicity p (x j) + multiplicity p (x (cycNext hK j)) : ℕ) : ZMod 2)) := by
    intro j; ext p; dsimp only [toSupp]; rw [Finset.mem_filter]
    constructor
    · intro hp
      have hpP := (hSj_sub j).1 hp
      have hodd := (hSj_iff j p hpP).mp hp
      refine ⟨hpP, ?_⟩
      rw [← ZMod.natCast_mod, hodd, Nat.cast_one]
    · rintro ⟨hpP, hv1⟩
      refine (hSj_iff j p hpP).mpr ?_
      rw [← ZMod.natCast_mod] at hv1
      have hlt : (multiplicity p (x j) + multiplicity p (x (cycNext hK j))) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : (multiplicity p (x j) + multiplicity p (x (cycNext hK j))) % 2 = 0 ∨
          (multiplicity p (x j) + multiplicity p (x (cycNext hK j))) % 2 = 1) with h0 | h1
      · rw [h0, Nat.cast_zero] at hv1; exact absurd hv1 zero_ne_one
      · exact h1
  have hK_eq : K = ∑ S ∈ T, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin K)))
      (t := T) (f := cycSj hK x a) (fun j _ => Finset.mem_image.mpr ⟨_, hVmem j, (hSj_eq j).symm⟩)
    simpa [Fintype.card_fin] using hcard
  have hterm : ∀ S ∈ T,
      (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card ≤ 2 * (1 + P.card / 2) := by
    intro S hS
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    have hSsub : toSupp v ⊆ P := Finset.filter_subset _ _
    have hsub : Finset.univ.filter (fun j : Fin K => cycSj hK x a j = toSupp v) ⊆
        Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ toSupp v, p) ∪
        Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ toSupp v, p) := by
      intro j hj
      have hSjeq : cycSj hK x a j = toSupp v := (Finset.mem_filter.mp hj).2
      have hDjeq := (hSj_sub j).2; rw [hSjeq] at hDjeq
      by_cases hev : a j % 2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hev] at hDjeq; exact hDjeq⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [show a j % 2 = 1 by omega] at hDjeq; exact hDjeq⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 0 * ∏ p ∈ toSupp v, p)).card ≤
        1 + (P.card - (toSupp v).card) / 2 := hfiber_le (toSupp v) hSsub 0 (by decide)
    have h3 : (Finset.univ.filter (fun j : Fin K => cycDj hK x a j = 3 * 2 ^ 1 * ∏ p ∈ toSupp v, p)).card ≤
        1 + (P.card - (toSupp v).card) / 2 := hfiber_le (toSupp v) hSsub 1 (by decide)
    omega
  have hsum : K ≤ T.card * (2 * (1 + P.card / 2)) := by
    rw [hK_eq]
    calc ∑ S ∈ T, (Finset.univ.filter (fun j : Fin K => cycSj hK x a j = S)).card
        ≤ ∑ _S ∈ T, (2 * (1 + P.card / 2)) := Finset.sum_le_sum hterm
      _ = T.card * (2 * (1 + P.card / 2)) := by rw [Finset.sum_const, smul_eq_mul]
  calc K ≤ T.card * (2 * (1 + P.card / 2)) := hsum
    _ ≤ 2 ^ R * (2 * (1 + P.card / 2)) := Nat.mul_le_mul_right _ ((Finset.card_image_le).trans hVcard)
    _ = 2 * (1 + P.card / 2) * 2 ^ R := by ring

/-! ### Frozen `Collatz.iter` Extraction (Zero-Search!) & Unconditional `ω ≥ 15` Upgrade -/

private lemma frozen_iter_add' (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private lemma frozen_iter_mul_period' {L n : ℕ} (hcyc : Collatz.iter L n = n) (m : ℕ) :
    Collatz.iter (m * L) n = n := by
  induction m with
  | zero => simp [Collatz.iter]
  | succ m ih => rw [Nat.succ_mul, frozen_iter_add', ih, hcyc]

private lemma frozen_iter_mod_period' {L n : ℕ} (hcyc : Collatz.iter L n = n) (t : ℕ) :
    Collatz.iter t n = Collatz.iter (t % L) n := by
  have hdiv : L * (t / L) + t % L = t := Nat.div_add_mod t L
  conv_lhs => rw [← hdiv, Nat.mul_comm, frozen_iter_add', frozen_iter_mul_period' hcyc]

private lemma frozen_iter_pos' (k n : ℕ) (hn : 0 < n) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => apply ih; simp only [Collatz.step]; split <;> omega

private lemma frozen_oddCount_succ' (L n : ℕ) :
    oddCount (L + 1) n = oddCount L n + (if Collatz.iter L n % 2 = 1 then 1 else 0) := by
  unfold oddCount; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · rfl

private lemma frozen_oddCount_add' (a b n : ℕ) :
    oddCount (a + b) n = oddCount a n + oddCount b (Collatz.iter a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, frozen_oddCount_succ', frozen_oddCount_succ', ih, frozen_iter_add']; omega

private lemma frozen_oddCount_mono' {a b n : ℕ} (hab : a ≤ b) : oddCount a n ≤ oddCount b n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [frozen_oddCount_add']; omega

private lemma frozen_oddCount_shift' {L n : ℕ} (hcyc : Collatz.iter L n = n) (i : ℕ) :
    oddCount L (Collatz.iter i n) = oddCount L n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    have hcyc' : Collatz.iter L (Collatz.step n) = Collatz.step n := by
      have h1 : Collatz.iter (L + 1) n = Collatz.step n := by rw [frozen_iter_add', hcyc]; rfl
      rw [Nat.add_comm, frozen_iter_add'] at h1; exact h1
    have hshift1 : oddCount L (Collatz.step n) = oddCount L n := by
      have h1 := frozen_oddCount_add' 1 L n
      have h2 := frozen_oddCount_succ' L n
      have h10 : oddCount 1 n = if n % 2 = 1 then 1 else 0 := by
        have := frozen_oddCount_succ' 0 n; simp [oddCount, Collatz.iter] at this ⊢; exact this
      rw [Nat.add_comm 1 L] at h1; rw [hcyc] at h2
      have hi1 : Collatz.iter 1 n = Collatz.step n := rfl
      rw [hi1, h10] at h1; omega
    change oddCount L (Collatz.iter i (Collatz.step n)) = oddCount L n
    rw [ih hcyc', hshift1]

private lemma frozen_halves_even' (a u : ℕ) :
    ∀ t < a, Collatz.iter t (2 ^ a * u) = 2 ^ (a - t) * u ∧ Collatz.iter t (2 ^ a * u) % 2 = 0 := by
  induction a with
  | zero => intro t ht; omega
  | succ a ih =>
    intro t ht
    cases t with
    | zero =>
      refine ⟨by simp [Collatz.iter], ?_⟩
      simp only [Collatz.iter]; rw [pow_succ', mul_assoc]; omega
    | succ t =>
      have hstep : Collatz.step (2 ^ (a + 1) * u) = 2 ^ a * u := by
        have hm : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by rw [pow_succ', mul_assoc]
        unfold Collatz.step; rw [ite_eq_left (by omega), hm]
        exact Nat.mul_div_cancel_left (2 ^ a * u) (by decide : 0 < 2)
      have hiter : Collatz.iter (t + 1) (2 ^ (a + 1) * u) = Collatz.iter t (2 ^ a * u) := by
        change Collatz.iter t (Collatz.step (2 ^ (a + 1) * u)) = _; rw [hstep]
      rw [hiter, Nat.succ_sub_succ]; exact ih t (by omega)

private lemma frozen_syrStep_oddCount_and_evens' {m : ℕ} (hm : m % 2 = 1) :
    oddCount (syrExp m + 1) m = 1 ∧
    ∀ u : ℕ, 0 < u → u < syrExp m + 1 → Collatz.iter u m % 2 = 0 := by
  have hstep : Collatz.step m = 2 ^ syrExp m * syrStep m := by
    simp only [Collatz.step, show ¬ m % 2 = 0 by omega, ↓reduceIte]; exact (syrStep_factor m).symm
  have hev : ∀ u : ℕ, 0 < u → u < syrExp m + 1 → Collatz.iter u m % 2 = 0 := by
    intro u hu1 hu2
    cases u with
    | zero => omega
    | succ t => change Collatz.iter t (Collatz.step m) % 2 = 0; rw [hstep]
                exact (frozen_halves_even' (syrExp m) (syrStep m) t (by omega)).2
  have hodd : oddCount (syrExp m + 1) m = 1 := by
    unfold oddCount
    have hsing : (Finset.range (syrExp m + 1)).filter (fun i => Collatz.iter i m % 2 = 1) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hodd_i⟩; by_contra hi0; have := hev i (by omega) hlt; omega
      · rintro rfl; exact ⟨by omega, hm⟩
    rw [hsing, Finset.card_singleton]
  exact ⟨hodd, hev⟩

private lemma frozen_syrIter_oddCount' {m : ℕ} (hm : m % 2 = 1) : ∀ k : ℕ,
    oddCount (k + (syrPath k m).sum) m = k := by
  intro k
  induction k generalizing m with
  | zero => simp [syrPath, oddCount]
  | succ k ih =>
    simp only [syrPath, List.sum_cons]
    have hrew : k + 1 + (syrExp m + (syrPath k (syrStep m)).sum) =
        (syrExp m + 1) + (k + (syrPath k (syrStep m)).sum) := by omega
    rw [hrew, frozen_oddCount_add', (frozen_syrStep_oddCount_and_evens' hm).1,
        ← syrStep_eq_iter hm, ih (syrStep_odd m)]
    omega

/-- Purely elementary (ZERO height search!) extraction of a minimal-period odd Syracuse cycle
`(K, x, a)` with `2 ≤ K` from any `IsNontrivialFrozenCycle n L`. -/
private lemma frozen_cycle_to_syracuse_cycle_pure {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ (L_min K : ℕ) (x a : Fin K → ℕ),
      IsNontrivialFrozenCycle n L_min ∧
      K = oddCount L_min n ∧
      2 ≤ K ∧
      Function.Injective x ∧
      (∀ j, x j % 2 = 1) ∧
      (∀ j, 1 ≤ a j) ∧
      (∀ j : Fin K,
        3 * (x j : ℤ) + 1 = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ : ℤ)) ∧
      frozenCyclePrimeSupport n L = (∏ j : Fin K, x j).primeFactors := by
  classical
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
        rw [← frozen_iter_add', ← frozen_iter_add', Nat.add_sub_cancel' hj.le, hLmin_spec.2] at hstep1
        have hstep2 : Collatz.iter (j - i) n = Collatz.iter (i + (L_min - j) + (j - i)) n := by
          rw [frozen_iter_add', hstep1]
        rw [show i + (L_min - j) + (j - i) = L_min by omega, hLmin_spec.2] at hstep2; exact hstep2
      have := Nat.find_min' hexP ⟨by omega, hper⟩; omega
    · have hper : Collatz.iter (i - j) n = n := by
        have hstep1 : Collatz.iter (L_min - i) (Collatz.iter j n) = Collatz.iter (L_min - i) (Collatz.iter i n) :=
          congrArg (Collatz.iter (L_min - i)) hEq.symm
        rw [← frozen_iter_add', ← frozen_iter_add', Nat.add_sub_cancel' hi.le, hLmin_spec.2] at hstep1
        have hstep2 : Collatz.iter (i - j) n = Collatz.iter (j + (L_min - i) + (i - j)) n := by
          rw [frozen_iter_add', hstep1]
        rw [show j + (L_min - i) + (i - j) = L_min by omega, hLmin_spec.2] at hstep2; exact hstep2
      have := Nat.find_min' hexP ⟨by omega, hper⟩; omega
  set K := oddCount L_min n
  -- Elementary proof that K ≥ 1 (cannot be all even!)
  have hK1 : 1 ≤ K := by
    by_contra hK0
    have hall_even : ∀ i < L_min, Collatz.iter i n % 2 = 0 := by
      intro i hi
      by_contra hodd
      have hmem : i ∈ (Finset.range L_min).filter (fun i => Collatz.iter i n % 2 = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by omega⟩
      have hpos : 0 < K := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hdec : ∀ k ≤ L_min, Collatz.iter k n ≤ n ∧ (1 ≤ k → Collatz.iter k n < n) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨le_rfl, fun h => by omega⟩
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hstep_k : Collatz.iter (k + 1) n = Collatz.step (Collatz.iter k n) := by
          rw [frozen_iter_add']; rfl
        have hev : Collatz.iter k n % 2 = 0 := hall_even k (by omega)
        have hpos_k : 0 < Collatz.iter k n := frozen_iter_pos' k n h.2.2.1
        have hlt : Collatz.iter (k + 1) n < Collatz.iter k n := by
          rw [hstep_k]; simp only [Collatz.step, ite_eq_left hev]; omega
        exact ⟨by omega, fun _ => by omega⟩
    have := (hdec L_min le_rfl).2 hLmin_spec.1
    rw [hLmin_spec.2] at this; omega
  have hodd_nonempty : ((Finset.range L_min).filter (fun i => Collatz.iter i n % 2 = 1)).Nonempty := by
    refine Finset.card_pos.mp ?_
    change 0 < K; omega
  obtain ⟨i₀, hi₀⟩ := hodd_nonempty
  rw [Finset.mem_filter, Finset.mem_range] at hi₀
  set x₀ := Collatz.iter i₀ n
  have hx₀_odd : x₀ % 2 = 1 := hi₀.2
  have hx₀_ne1 : x₀ ≠ 1 := hmin_cyc.2.2.2 i₀
  have hx₀_cyc : Collatz.iter L_min x₀ = x₀ := by
    dsimp only [x₀]; rw [← frozen_iter_add', Nat.add_comm, frozen_iter_add', hLmin_spec.2]
  have hx₀_oddCount : oddCount L_min x₀ = K := frozen_oddCount_shift' hLmin_spec.2 i₀
  have hx₀_inj : ∀ u v : ℕ, u < L_min → v < L_min → Collatz.iter u x₀ = Collatz.iter v x₀ → u = v := by
    intro u v hu hv hEq
    dsimp only [x₀] at hEq
    rw [← frozen_iter_add', ← frozen_iter_add',
        frozen_iter_mod_period' hLmin_spec.2 (i₀ + u),
        frozen_iter_mod_period' hLmin_spec.2 (i₀ + v)] at hEq
    have hmod_eq := hmin_inj _ _ (Nat.mod_lt _ hLmin_spec.1) (Nat.mod_lt _ hLmin_spec.1) hEq
    have hmod_eval : ∀ w < L_min, (i₀ + w) % L_min = if i₀ + w < L_min then i₀ + w else i₀ + w - L_min := by
      intro w hw
      by_cases hlt : i₀ + w < L_min
      · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [ite_eq_right hlt]
        conv_lhs => rw [show i₀ + w = (i₀ + w - L_min) + L_min by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_eval u hu, hmod_eval v hv] at hmod_eq
    split_ifs at hmod_eq <;> omega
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
        simp only [List.sum_cons]; rw [ih (syrStep m)]; omega
    dsimp only [t]; rw [hsum_succ j x₀]; omega
  have ht_strictMono : StrictMono t := strictMono_nat_of_lt_succ fun j => by rw [ht_succ j]; omega
  have ht_lt_Lmin : ∀ j < K, t j < L_min := fun j hj => by
    by_contra hge
    have h1 := frozen_oddCount_mono' (n := x₀) (show L_min ≤ t j by omega)
    rw [hx₀_oddCount, frozen_syrIter_oddCount' hx₀_odd j] at h1; omega
  have htK_eq : t K = L_min := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := frozen_oddCount_mono' (n := x₀) (show t K + 1 ≤ L_min by omega)
      rw [frozen_oddCount_succ', frozen_syrIter_oddCount' hx₀_odd K, hx₀_oddCount] at h1
      have hoddK : Collatz.iter (t K) x₀ % 2 = 1 := by
        rw [← syrIter_eq_iter K x₀ hx₀_odd]; exact syrIter_odd K x₀ hx₀_odd
      rw [ite_eq_left hoddK] at h1; omega
    · have hprev_lt : t (K - 1) < L_min := ht_lt_Lmin (K - 1) (by omega)
      have hsuccK : t K = t (K - 1) + (syrExp (syrIter (K - 1) x₀) + 1) := by
        have := ht_succ (K - 1); rwa [Nat.sub_add_cancel hK1] at this
      have hev := (frozen_syrStep_oddCount_and_evens' (syrIter_odd (K - 1) x₀ hx₀_odd)).2
        (L_min - t (K - 1)) (by omega) (by omega)
      have hiter_eq : Collatz.iter (L_min - t (K - 1)) (syrIter (K - 1) x₀) = x₀ := by
        rw [syrIter_eq_iter (K - 1) x₀ hx₀_odd, ← frozen_iter_add',
            Nat.add_sub_cancel' hprev_lt.le, hx₀_cyc]
      rw [hiter_eq] at hev; omega
  -- Elementary proof that K ≥ 2 (cannot be K = 1 since 2^a * x₀ = 3 * x₀ + 1 forces x₀ = 1!)
  have hK2 : 2 ≤ K := by
    by_contra hlt2
    have hKeq1 : K = 1 := by omega
    have ht1 : t 1 = L_min := by rw [← hKeq1]; exact htK_eq
    have hfix : syrStep x₀ = x₀ := by
      change syrIter 1 x₀ = x₀
      rw [syrIter_eq_iter 1 x₀ hx₀_odd]
      change Collatz.iter (t 1) x₀ = x₀
      rw [ht1, hx₀_cyc]
    have hfac := syrStep_factor x₀
    rw [hfix] at hfac
    have ha1 : 1 ≤ syrExp x₀ := syrExp_pos hx₀_odd
    have hx₀_ge3 : 3 ≤ x₀ := by omega
    have hcases : syrExp x₀ = 1 ∨ 2 ≤ syrExp x₀ := by omega
    rcases hcases with ha_1 | ha_2
    · rw [ha_1] at hfac; omega
    · have h4 : 4 ≤ 2 ^ syrExp x₀ := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ syrExp x₀ := Nat.pow_le_pow_right (by decide) ha_2
      nlinarith
  let x : Fin K → ℕ := fun j => syrIter j.1 x₀
  let a : Fin K → ℕ := fun j => syrExp (x j)
  have hx_iter : ∀ j : Fin K, x j = Collatz.iter (t j.1) x₀ := fun j => syrIter_eq_iter j.1 x₀ hx₀_odd
  have hx_inj : Function.Injective x := fun j₁ j₂ hEq => by
    rw [hx_iter j₁, hx_iter j₂] at hEq
    exact Fin.ext (ht_strictMono.injective (hx₀_inj _ _ (ht_lt_Lmin j₁.1 j₁.2) (ht_lt_Lmin j₂.1 j₂.2) hEq))
  have hx_odd : ∀ j : Fin K, x j % 2 = 1 := fun j => syrIter_odd j.1 x₀ hx₀_odd
  have ha_pos : ∀ j : Fin K, 1 ≤ a j := fun j => syrExp_pos (hx_odd j)
  have hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + 1 = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ) := by
    intro j
    have hfac : 2 ^ a j * syrStep (x j) = 3 * x j + 1 := syrStep_factor (x j)
    have hstep_iter : ∀ k m : ℕ, syrIter (k + 1) m = syrStep (syrIter k m) := by
      intro k; induction k with | zero => intro m; rfl | succ k ih => intro m; exact ih (syrStep m)
    have hnext_eq : x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ = syrStep (x j) := by
      by_cases hlast : j.1 + 1 < K
      · dsimp only [x]; rw [Nat.mod_eq_of_lt hlast, hstep_iter]
      · have hjK : j.1 + 1 = K := by omega
        dsimp only [x]; rw [hjK, Nat.mod_self]
        have hKeq : syrIter K x₀ = x₀ := by
          rw [syrIter_eq_iter K x₀ hx₀_odd]; change Collatz.iter (t K) x₀ = x₀; rw [htK_eq, hx₀_cyc]
        calc syrIter 0 x₀ = x₀ := rfl
          _ = syrIter K x₀ := hKeq.symm
          _ = syrIter (j.1 + 1) x₀ := by rw [hjK]
          _ = syrStep (syrIter j.1 x₀) := hstep_iter j.1 x₀
    rw [hnext_eq]; exact_mod_cast hfac.symm
  have hx_mem_L : ∀ j : Fin K, ∃ i < L, Collatz.iter i n = x j := fun j =>
    ⟨(i₀ + t j.1) % L, Nat.mod_lt _ h.1, by rw [← frozen_iter_mod_period' h.2.1, frozen_iter_add', ← hx_iter j]⟩
  have hsupp_eq : frozenCyclePrimeSupport n L = (∏ j : Fin K, x j).primeFactors := by
    have hprod1_pos : 0 < frozenCycleOddProd n L := Finset.prod_pos fun i _ => frozen_iter_pos' i n h.2.2.1
    have hprod2_pos : 0 < ∏ j : Fin K, x j := Finset.prod_pos fun j _ => by have := hx_odd j; omega
    ext p
    rw [frozenCyclePrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
    simp only [hprod1_pos.ne', hprod2_pos.ne', ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      refine ⟨hp, ?_⟩
      obtain ⟨i, hi, hp_i⟩ := (prime_dvd_finset_prod_iff' hp _ _).mp hdvd
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hcard_map : (Finset.univ.image (fun j : Fin K => t j.1)).card = K := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (ht_strictMono.injective h)),
            Finset.card_univ, Fintype.card_fin]
      have hsub_odds : Finset.univ.image (fun j : Fin K => t j.1) ⊆
          (Finset.range L_min).filter (fun u => Collatz.iter u x₀ % 2 = 1) := by
        intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ht_lt_Lmin j.1 j.2, by rw [← hx_iter j]; exact hx_odd j⟩
      have heq_odds := Finset.eq_of_subset_of_card_le hsub_odds (by rw [hcard_map]; exact le_of_eq hx₀_oddCount)
      let u := (i + L_min - i₀ % L_min) % L_min
      have hiter_u : Collatz.iter u x₀ = Collatz.iter i n := by
        dsimp only [x₀]
        rw [← frozen_iter_add', frozen_iter_mod_period' hLmin_spec.2 (i₀ + u),
            frozen_iter_mod_period' hLmin_spec.2 i]
        congr 1; dsimp only [u]
        rw [Nat.mod_eq_of_lt hi₀.1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i₀ + (i + L_min - i₀) = i + L_min by omega, Nat.add_mod_right]
      have hu_mem : u ∈ (Finset.range L_min).filter (fun u => Collatz.iter u x₀ % 2 = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hLmin_spec.1), by rw [hiter_u]; exact hi.2⟩
      rw [← heq_odds] at hu_mem
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hu_mem
      have hxj_eq : x j = Collatz.iter i n := by rw [hx_iter j, hj_eq, hiter_u]
      rw [← hxj_eq] at hp_i
      exact dvd_trans hp_i (Finset.dvd_prod_of_mem x (Finset.mem_univ j))
    · rintro ⟨hp, hdvd⟩
      refine ⟨hp, ?_⟩
      obtain ⟨j, _, hp_j⟩ := (prime_dvd_finset_prod_iff' hp _ _).mp hdvd
      obtain ⟨i, hi_lt, hi_eq⟩ := hx_mem_L j
      have hi_mem : i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, by rw [hi_eq]; exact hx_odd j⟩
      rw [← hi_eq] at hp_j
      exact dvd_trans hp_j (Finset.dvd_prod_of_mem (fun i => Collatz.iter i n) hi_mem)
  exact ⟨L_min, K, x, a, hmin_cyc, rfl, hK2, hx_inj, hx_odd, ha_pos, hstep, hsupp_eq⟩

private lemma exists_large_prime_of_card' {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) {M : ℕ}
    (hcard : ((Finset.range M).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card < P.card) :
    ∃ p ∈ P, M ≤ p := by
  by_contra hno; push Not at hno
  have hsub : P ⊆ (Finset.range M).filter (fun p => Nat.Prime p ∧ 5 ≤ p) :=
    fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hno p hp), hP p hp⟩
  have := Finset.card_le_card hsub; omega

private lemma prod_ge_first_primes' {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) {M : ℕ} (hM : 1 ≤ M)
    (hcard : ((Finset.range (M + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card ≤ P.card) :
    ∏ q ∈ (Finset.range (M + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p), q ≤ ∏ p ∈ P, p := by
  classical
  set Q := (Finset.range (M + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  have hdisj1 : Disjoint (P ∩ Q) (P \ Q) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (P ∩ Q) (Q \ P) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hU1 : (P ∩ Q) ∪ (P \ Q) = P := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hU2 : (P ∩ Q) ∪ (Q \ P) = Q := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hP_split : ∏ p ∈ P, p = (∏ p ∈ P ∩ Q, p) * (∏ p ∈ P \ Q, p) := by rw [← Finset.prod_union hdisj1, hU1]
  have hQ_split : ∏ q ∈ Q, q = (∏ q ∈ P ∩ Q, q) * (∏ q ∈ Q \ P, q) := by rw [← Finset.prod_union hdisj2, hU2]
  have hcard_sdiff : (Q \ P).card ≤ (P \ Q).card := by
    have h1 := Finset.card_sdiff_add_card_inter Q P
    have h2 := Finset.card_sdiff_add_card_inter P Q
    rw [Finset.inter_comm] at h1; omega
  have hQ_ub : ∏ q ∈ Q \ P, q ≤ M ^ (Q \ P).card := by
    calc ∏ q ∈ Q \ P, q ≤ ∏ _q ∈ Q \ P, M := Finset.prod_le_prod fun q hq => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1; omega
      _ = M ^ (Q \ P).card := Finset.prod_const M
  have hP_lb : M ^ (P \ Q).card ≤ ∏ p ∈ P \ Q, p := by
    calc M ^ (P \ Q).card = ∏ _p ∈ P \ Q, M := (Finset.prod_const M).symm
      _ ≤ ∏ p ∈ P \ Q, p := Finset.prod_le_prod fun p hp => by
            obtain ⟨hpP, hpnotQ⟩ := Finset.mem_sdiff.mp hp
            by_contra hlt
            exact hpnotQ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP p hpP⟩)
  rw [hP_split, hQ_split]
  exact Nat.mul_le_mul_left _ (hQ_ub.trans ((Nat.pow_le_pow_right hM hcard_sdiff).trans hP_lb))

private lemma double_ppd_bound_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a + 3) * 2 ^ (a - 1) ≤ (b + 3) * 2 ^ (b - 1) :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma primes_ge5_lt_59_card :
    ((Finset.range 59).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card = 14 := by decide

private lemma primes_ge5_le_59_card_and_prod :
    ((Finset.range 60).filter (fun p => Nat.Prime p ∧ 5 ≤ p)).card = 15 ∧
    ∏ p ∈ (Finset.range 60).filter (fun p => Nat.Prime p ∧ 5 ≤ p), p = 320460058359035439845 := by
  decide

/-- **Theorem 4 (`theorem_unconditional_frozen_cycle_prime_support_ge_15`, 100% Unconditional Upgrade):**
With **ZERO external hypotheses, ZERO `RawFloor`, ZERO Baker/Tao/Subspace black boxes, and ZERO
custom axioms**, EVERY nontrivial periodic orbit `IsNontrivialFrozenCycle n L` of frozen
`Collatz.iter` satisfies:
1. **`15 ≤ (frozenCyclePrimeSupport n L).card`** (upgrading Wave 244's `14` to **`15`**!),
2. **`∃ p ∈ frozenCyclePrimeSupport n L, Nat.Prime p ∧ 59 ≤ p`** (upgrading `53` to **`59`**!),
3. **`320460058359035439845 ≤ frozenCycleRad n L`** and **`2 ^ 68 < frozenCycleRad n L`**
   (a **`59×`** jump in unconditional kernel-verified radical lower bound!). -/
theorem theorem_unconditional_frozen_cycle_prime_support_ge_15 {n L : ℕ}
    (h : IsNontrivialFrozenCycle n L) :
    15 ≤ (frozenCyclePrimeSupport n L).card ∧
    (∃ p ∈ frozenCyclePrimeSupport n L, Nat.Prime p ∧ 59 ≤ p ∧
      ∃ i < L, Collatz.iter i n % 2 = 1 ∧ p ∣ Collatz.iter i n) ∧
    320460058359035439845 ≤ frozenCycleRad n L ∧
    2 ^ 68 < frozenCycleRad n L := by
  obtain ⟨L_min, K, x, a, hmin_cyc, hK_eq, hK2, hx_inj, hx_odd, ha_pos, hstep, hsupp_eq⟩ :=
    frozen_cycle_to_syracuse_cycle_pure h
  have hK190 : 190537 ≤ K := by
    rw [hK_eq]
    exact (unconditional_frozen_cycle_length_ge_492531 hmin_cyc).2.2.1
  obtain ⟨hP_ge5, hω1, _, hSC1⟩ :=
    theorem_double_ppd_cycle_prime_support hK2 (Or.inl rfl) hx_inj hx_odd ha_pos hstep
  have hSC := hSC1 rfl
  rw [← hsupp_eq] at hP_ge5 hω1 hSC
  have hω15 : 15 ≤ (frozenCyclePrimeSupport n L).card := by
    by_contra hlt
    have hle14 : (frozenCyclePrimeSupport n L).card ≤ 14 := by omega
    have hmono := double_ppd_bound_mono hω1 hle14
    have h14 : (14 + 3) * 2 ^ (14 - 1) = 139264 := by decide
    omega
  obtain ⟨p, hp_mem, hp59⟩ :=
    exists_large_prime_of_card' hP_ge5 (by rw [primes_ge5_lt_59_card]; omega)
  have hp_prime : Nat.Prime p := (hP_ge5 p hp_mem).1
  have hp_witness : ∃ i < L, Collatz.iter i n % 2 = 1 ∧ p ∣ Collatz.iter i n := by
    rw [frozenCyclePrimeSupport, Nat.mem_primeFactors] at hp_mem
    obtain ⟨i, hi_mem, hpi⟩ := (prime_dvd_finset_prod_iff' hp_prime _ _).mp hp_mem.2.1
    rw [Finset.mem_filter, Finset.mem_range] at hi_mem
    exact ⟨i, hi_mem.1, hi_mem.2, hpi⟩
  have hrad : 320460058359035439845 ≤ frozenCycleRad n L := by
    obtain ⟨hc15, hprod15⟩ := primes_ge5_le_59_card_and_prod
    unfold frozenCycleRad
    rw [← hprod15]
    exact prod_ge_first_primes' hP_ge5 (by decide : 1 ≤ 59) (by rw [hc15]; exact hω15)
  exact ⟨hω15, ⟨p, hp_mem, hp_prime, hp59, hp_witness⟩, hrad,
    lt_of_lt_of_le (by decide : 2 ^ 68 < 320460058359035439845) hrad⟩

/-! ## Section 5: Zero-Height-Search Infinite-Height Smooth Exclusion on `{5, 7, 11, 13}` -/

private def S16 : List ℕ :=
  [1, 5, 7, 11, 13, 35, 55, 65, 77, 91, 143, 385, 455, 715, 1001, 5005]

private def isSqMod (a p : ℕ) : Bool :=
  (List.range p).any (fun r => (r * r) % p == a % p)

private def isNeg3SqMod (u p : ℕ) : Bool :=
  (List.range p).any (fun r => (r * r + 3 * u) % p == 0)

/-- Decidable local mod-24 + quadratic-reciprocity admissibility predicate on `S16` for `3x + 1`. -/
private def localAdm571113 (u v : ℕ) : Bool :=
  let eps := if v % 3 == 1 then 0 else 1
  (Nat.gcd u v == 1) &&
  (u % 3 != 0) &&
  (v % 3 != 0) &&
  (if u % 8 == 3 || u % 8 == 7 then eps == 1 else if u % 8 == 1 then eps == 0 else true) &&
  ([5, 7, 11, 13].all fun p =>
    (if u % p == 0 then isSqMod (2 ^ eps * v) p else true) &&
    (if v % p == 0 then isNeg3SqMod u p else true))

/-- Kernel-decidable 2-step obstruction on `{5, 7, 11, 13}`:
in the local QR digraph on `S16`, NO vertex `u ≡ 3 (mod 4)` admits a 2-step walk `u → v → w`! -/
private lemma localAdm571113_two_step_mod4 :
    S16.all (fun u =>
      if u % 4 == 3 then
        S16.all (fun v => !(localAdm571113 u v) || S16.all (fun w => !(localAdm571113 v w)))
      else true) = true := by
  decide

private lemma sqfreePart_mem_S16 {x : ℕ} (hsub : x.primeFactors ⊆ {5, 7, 11, 13}) :
    sqfreePart x ∈ S16 := by
  unfold sqfreePart
  have hT_mem : x.primeFactors.filter (fun p => multiplicity p x % 2 = 1) ∈
      ({5, 7, 11, 13} : Finset ℕ).powerset :=
    Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hsub)
  have hcheck : ∀ T ∈ ({5, 7, 11, 13} : Finset ℕ).powerset, (∏ p ∈ T, p) ∈ S16 := by decide
  exact hcheck _ hT_mem

private lemma isSqMod_of_dvd_sq {a p t : ℕ} (hp : 0 < p) (h : (t * t) % p = a % p) :
    isSqMod a p = true := by
  unfold isSqMod
  rw [List.any_eq_true]
  refine ⟨t % p, List.mem_range.mpr (Nat.mod_lt t hp), ?_⟩
  simp only [beq_iff_eq]
  rw [← Nat.mul_mod, h]

private lemma isNeg3SqMod_of_dvd {u p t : ℕ} (hp : 0 < p) (h : p ∣ t * t + 3 * u) :
    isNeg3SqMod u p = true := by
  unfold isNeg3SqMod
  rw [List.any_eq_true]
  refine ⟨t % p, List.mem_range.mpr (Nat.mod_lt t hp), ?_⟩
  simp only [beq_iff_eq]
  have h1 : ((t % p) * (t % p) + 3 * u) % p = (t * t + 3 * u) % p := by
    rw [Nat.add_mod, Nat.mul_mod (t % p) (t % p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1, Nat.mod_eq_zero_of_dvd h]

private lemma step_implies_localAdm571113 {x y a : ℕ}
    (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1) (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0)
    (ha : 1 ≤ a) (hstep : 3 * x + 1 = 2 ^ a * y) :
    localAdm571113 (sqfreePart x) (sqfreePart y) = true := by
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  set u := sqfreePart x
  set s := sqRootPart x
  set v := sqfreePart y
  set t := sqRootPart y
  have hxm : u * s ^ 2 = x := sqfree_mul_sqRoot_sq' hx_pos
  have hym : v * t ^ 2 = y := sqfree_mul_sqRoot_sq' hy_pos
  have hs_odd : s % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ s := by omega
    have hx2 : 2 ∣ x := by rw [← hxm]; exact dvd_mul_of_dvd_right (dvd_pow h2 (by decide : 2 ≠ 0)) _
    omega
  have ht_odd : t % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ t := by omega
    have hy2 : 2 ∣ y := by rw [← hym]; exact dvd_mul_of_dvd_right (dvd_pow h2 (by decide : 2 ≠ 0)) _
    omega
  have hs_not3 : s % 3 ≠ 0 := fun h3 => hx3 (Nat.mod_eq_zero_of_dvd (by
    rw [← hxm]; exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero h3) (by decide : 2 ≠ 0)) _))
  have ht_not3 : t % 3 ≠ 0 := fun h3 => hy3 (Nat.mod_eq_zero_of_dvd (by
    rw [← hym]; exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero h3) (by decide : 2 ≠ 0)) _))
  have hu3 : u % 3 ≠ 0 := fun h3 => hx3 (Nat.mod_eq_zero_of_dvd (by
    rw [← hxm]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3) _))
  have hv3 : v % 3 ≠ 0 := fun h3 => hy3 (Nat.mod_eq_zero_of_dvd (by
    rw [← hym]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3) _))
  have hcop_uv : Nat.gcd u v = 1 := by
    have hcop_xy : Nat.Coprime x y := coprime_of_three_mul_add_one hy_odd hstep
    have h1 : Nat.gcd u v ∣ Nat.gcd x y :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left u v) ⟨s ^ 2, hxm.symm⟩)
                  (dvd_trans (Nat.gcd_dvd_right u v) ⟨t ^ 2, hym.symm⟩)
    rw [hcop_xy.gcd_eq_one] at h1
    exact Nat.eq_one_of_dvd_one h1
  have hs2_mod8 : s ^ 2 % 8 = 1 := by
    have : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
  have ht2_mod3 : t ^ 2 % 3 = 1 := by
    have : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
  have hx_mod8 : x % 8 = u % 8 := by rw [← hxm, Nat.mul_mod, hs2_mod8, mul_one, Nat.mod_mod]
  have hy_mod3 : y % 3 = v % 3 := by rw [← hym, Nat.mul_mod, ht2_mod3, mul_one, Nat.mod_mod]
  -- Exact parity of a from v % 3
  have ha_mod2 : a % 2 = if v % 3 = 1 then 0 else 1 := by
    have h3st : (2 ^ a * y) % 3 = 1 := by rw [← hstep]; omega
    rw [Nat.mul_mod, hy_mod3] at h3st
    by_cases hae : a % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
      have h2m : 2 ^ a % 3 = 1 := by rw [hm, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.pow_mod]; simp
      rw [h2m] at h3st
      have hv1 : v % 3 = 1 := by omega
      rw [ite_eq_left hv1]; exact hae
    · obtain ⟨m, hm⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
      have h2m : 2 ^ a % 3 = 2 := by
        rw [hm, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_mod, Nat.pow_mod]; simp
      rw [h2m] at h3st
      have hv2 : v % 3 ≠ 1 := by omega
      rw [ite_eq_right hv2]; omega
  set eps := if v % 3 == 1 then 0 else 1
  have heps_eq : a % 2 = eps := by
    dsimp only [eps]
    by_cases hv1 : v % 3 = 1
    · rw [ha_mod2, ite_eq_left hv1]; simp [hv1]
    · rw [ha_mod2, ite_eq_right hv1]; simp [hv1]
  -- Mod 8 lock
  have hmod8 : (if u % 8 == 3 || u % 8 == 7 then eps == 1 else if u % 8 == 1 then eps == 0 else true) = true := by
    by_cases h37 : u % 8 = 3 ∨ u % 8 = 7
    · have ha1 : a = 1 := by
        by_contra hne
        have h4 : 4 ∣ 2 ^ a := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
        have h4x : 4 ∣ 3 * x + 1 := by rw [hstep]; exact dvd_mul_of_dvd_left h4 y
        omega
      have : eps = 1 := by rw [← heps_eq, ha1]
      rcases h37 with h | h <;> simp [h, this]
    · by_cases h1 : u % 8 = 1
      · have ha2 : a = 2 := by
          have h4 : (3 * x + 1) % 8 = 4 := by omega
          have h2a_gt : ¬ 3 ≤ a := by
            intro h3
            have h8 : 8 ∣ 2 ^ a := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 h3
            have h8x : 8 ∣ 3 * x + 1 := by rw [hstep]; exact dvd_mul_of_dvd_left h8 y
            omega
          have h2a_ge : 2 ≤ a := by
            by_contra h1'
            have ha1 : a = 1 := by omega
            rw [ha1] at hstep; omega
          omega
        have : eps = 0 := by rw [← heps_eq, ha2]
        simp [h1, this]
      · have hne3 : u % 8 ≠ 3 := by omega
        have hne7 : u % 8 ≠ 7 := by omega
        simp [hne3, hne7, h1]
  -- QR checks for p ∈ [5, 7, 11, 13]
  have hqr : ([5, 7, 11, 13].all fun p =>
      (if u % p == 0 then isSqMod (2 ^ eps * v) p else true) &&
      (if v % p == 0 then isNeg3SqMod u p else true)) = true := by
    rw [List.all_eq_true]
    intro p hp_mem
    have hp : Nat.Prime p ∧ 5 ≤ p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    have : Fact (Nat.Prime p) := ⟨hp.1⟩
    rw [Bool.and_eq_true]
    constructor
    · by_cases hpu : u % p = 0
      · simp only [hpu, beq_self_eq_true, ↓reduceIte]
        have hpu_dvd : p ∣ u := Nat.dvd_of_mod_eq_zero hpu
        have hpx : p ∣ x := by rw [← hxm]; exact dvd_mul_of_dvd_left hpu_dvd _
        have h2a_eq : 2 ^ a = (2 ^ (a / 2)) ^ 2 * 2 ^ eps := by
          rw [← pow_mul, ← pow_add, ← heps_eq, Nat.div_add_mod' a 2]
        -- 2^a * y = (2^(a/2) * t)^2 * (2^eps * v) ≡ 1 (mod p), so 2^eps * v = ((2^(a/2)*t)⁻¹)^2 in ZMod p!
        set c : ℕ := 2 ^ (a / 2) * t
        have hc_eq : (c * c) * (2 ^ eps * v) = 2 ^ a * y := by
          dsimp only [c]; rw [← hym, h2a_eq]; ring
        have hc_mod : ((c : ZMod p) * (c : ZMod p)) * ((2 ^ eps * v : ℕ) : ZMod p) = 1 := by
          have h1 : ((3 * x + 1 : ℕ) : ZMod p) = 1 := by
            push_cast; rw [(ZMod.natCast_eq_zero_iff x p).mpr hpx]; simp
          have h2 : (((c * c) * (2 ^ eps * v) : ℕ) : ZMod p) = 1 := by rw [hc_eq, ← hstep]; exact h1
          rw [Nat.cast_mul, Nat.cast_mul] at h2; exact h2
        have hc_ne0 : (c : ZMod p) ≠ 0 := fun h0 => by rw [h0, zero_mul, zero_mul] at hc_mod; exact zero_ne_one hc_mod
        set rZ : ZMod p := (c : ZMod p)⁻¹
        have hrZ_sq : rZ * rZ = ((2 ^ eps * v : ℕ) : ZMod p) := by
          have hinv : rZ * (c : ZMod p) = 1 := inv_mul_cancel₀ hc_ne0
          calc rZ * rZ = (rZ * rZ) * (((c : ZMod p) * (c : ZMod p)) * ((2 ^ eps * v : ℕ) : ZMod p)) := by
                rw [hc_mod, mul_one]
            _ = ((rZ * (c : ZMod p)) * (rZ * (c : ZMod p))) * ((2 ^ eps * v : ℕ) : ZMod p) := by ring
            _ = ((2 ^ eps * v : ℕ) : ZMod p) := by rw [hinv, one_mul, one_mul]
        refine isSqMod_of_dvd_sq hp.1.pos (t := rZ.val) ?_
        have hcast : ((rZ.val * rZ.val : ℕ) : ZMod p) = ((2 ^ eps * v : ℕ) : ZMod p) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hrZ_sq
        exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast
      · simp [hpu]
    · by_cases hpv : v % p = 0
      · simp only [hpv, beq_self_eq_true, ↓reduceIte]
        have hpv_dvd : p ∣ v := Nat.dvd_of_mod_eq_zero hpv
        have hpy : p ∣ y := by rw [← hym]; exact dvd_mul_of_dvd_left hpv_dvd _
        -- 3 * u * s^2 + 1 ≡ 0 (mod p) => s ≢ 0 (mod p) and (s⁻¹)^2 + 3 * u ≡ 0 (mod p)!
        have hs_mod : (3 * u : ZMod p) * ((s : ZMod p) * (s : ZMod p)) + 1 = 0 := by
          have h1 : ((3 * (u * s ^ 2) + 1 : ℕ) : ZMod p) = 0 := by
            rw [hxm, hstep]; push_cast; rw [(ZMod.natCast_eq_zero_iff y p).mpr hpy, mul_zero]
          push_cast at h1; linear_combination h1
        have hs_ne0 : (s : ZMod p) ≠ 0 := fun h0 => by rw [h0, zero_mul, mul_zero, zero_add] at hs_mod; exact one_ne_zero hs_mod
        set rZ : ZMod p := (s : ZMod p)⁻¹
        have hrZ_eq : rZ * rZ + (3 * u : ZMod p) = 0 := by
          have hinv : rZ * (s : ZMod p) = 1 := inv_mul_cancel₀ hs_ne0
          have hmul : (rZ * rZ) * ((3 * u : ZMod p) * ((s : ZMod p) * (s : ZMod p)) + 1) = 0 := by
            rw [hs_mod, mul_zero]
          have hrew : (rZ * rZ) * ((3 * u : ZMod p) * ((s : ZMod p) * (s : ZMod p)) + 1) =
              (3 * u : ZMod p) * ((rZ * (s : ZMod p)) * (rZ * (s : ZMod p))) + rZ * rZ := by ring
          rw [hrew, hinv, one_mul, mul_one] at hmul
          linear_combination hmul
        refine isNeg3SqMod_of_dvd hp.1.pos (t := rZ.val) ?_
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; rw [ZMod.natCast_zmod_val]; exact hrZ_eq
      · simp [hpv]
  unfold localAdm571113
  change ((((Nat.gcd u v == 1) && (u % 3 != 0)) && (v % 3 != 0)) &&
    (if u % 8 == 3 || u % 8 == 7 then eps == 1 else if u % 8 == 1 then eps == 0 else true)) &&
    ([5, 7, 11, 13].all fun p =>
      (if u % p == 0 then isSqMod (2 ^ eps * v) p else true) &&
      (if v % p == 0 then isNeg3SqMod u p else true)) = true
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, bne_iff_ne]
  exact ⟨⟨⟨⟨hcop_uv, hu3⟩, hv3⟩, hmod8⟩, hqr⟩

/-- **Theorem 5A (`theorem_infinite_height_no_cycle_on_5_7_11_13`, Zero-Height-Search Infinite-Height Exclusion):**
With **ZERO height search, ZERO Eliahou/Hercher/Barina bounds, and arbitrary `x_min ≥ 5`**, NO
nontrivial `3x + 1` cycle of ANY length `K ≥ 2` can have prime support `⊆ {5, 7, 11, 13}`! -/
theorem theorem_infinite_height_no_cycle_on_5_7_11_13 {K : ℕ} (hK : 2 ≤ K) {x a : Fin K → ℕ}
    (hx_inj : Function.Injective x) (hx_odd : ∀ j, x j % 2 = 1) (ha_pos : ∀ j, 1 ≤ a j)
    (hstep : ∀ j : Fin K,
      3 * (x j : ℤ) + 1 = (2 : ℤ) ^ (a j) * (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ))
    (hsmooth : (∏ j : Fin K, x j).primeFactors ⊆ {5, 7, 11, 13}) : False := by
  classical
  set next : Fin K → Fin K := cycNext hK
  -- Extract 5 ≤ x j and 3 ∤ x j (purely elementary from K ≥ 2, zero height search)
  have hnext_surj : Function.Surjective next := by
    intro i; refine ⟨⟨(i.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
    dsimp only [next, cycNext]
    by_cases hi : i.1 = 0
    · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K), Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have h1 : (i.1 + K - 1) % K = i.1 - 1 := by
        rw [show i.1 + K - 1 = (i.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]
  have hnext_ne : ∀ j : Fin K, next j ≠ j := fun j heq => by
    have hv := congrArg Fin.val heq; dsimp only [next, cycNext] at hv
    by_cases hj : j.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hj] at hv; omega
    · rw [show j.1 + 1 = K by omega, Nat.mod_self] at hv; omega
  have hx_props : ∀ j : Fin K, 5 ≤ x j ∧ x j % 3 ≠ 0 := by
    intro j
    obtain ⟨j₀, hj₀⟩ := hnext_surj j
    have hst := hstep j₀
    change 3 * (x j₀ : ℤ) + 1 = (2 : ℤ) ^ (a j₀) * (x (next j₀) : ℤ) at hst
    rw [hj₀] at hst
    have hnot3 : x j % 3 ≠ 0 := fun h3 => by
      have h3d : (3 : ℤ) ∣ 1 := by
        have hEq : (1 : ℤ) = (2 : ℤ) ^ (a j₀) * (x j : ℤ) - 3 * (x j₀ : ℤ) := by linarith
        rw [hEq]; exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h3)) _) (dvd_mul_right 3 _)
      omega
    have hne1 : x j ≠ 1 := fun hx1 => by
      have hstj := hstep j
      change 3 * (x j : ℤ) + 1 = (2 : ℤ) ^ (a j) * (x (next j) : ℤ) at hstj
      rw [hx1] at hstj
      have hodd_next := hx_odd (next j)
      have hpow_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (a j) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (ha_pos j)
      have : x (next j) = 1 := by
        by_contra hne
        have hge3 : (3 : ℤ) ≤ (x (next j) : ℤ) := by exact_mod_cast (by omega : 3 ≤ x (next j))
        norm_num at hstj; nlinarith
      exact hnext_ne j (hx_inj (this.trans hx1.symm))
    have := hx_odd j; exact ⟨by omega, hnot3⟩
  have hprod_pos : 0 < ∏ j : Fin K, x j := Finset.prod_pos fun j _ => by have := (hx_props j).1; omega
  have hsf_mem : ∀ j : Fin K, sqfreePart (x j) ∈ S16 := fun j => by
    refine sqfreePart_mem_S16 ?_
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    exact hsmooth (Nat.mem_primeFactors.mpr ⟨hp.1, dvd_trans hp.2.1 (Finset.dvd_prod_of_mem x (Finset.mem_univ j)), hprod_pos.ne'⟩)
  have hadm : ∀ j : Fin K, localAdm571113 (sqfreePart (x j)) (sqfreePart (x (next j))) = true := fun j =>
    step_implies_localAdm571113 (hx_odd j) (hx_odd (next j)) (hx_props j).2 (hx_props (next j)).2
      (ha_pos j) (by exact_mod_cast hstep j)
  -- Every vertex in the cycle has a 2-step walk u → v → w, hence sqfreePart (x j) % 4 = 1!
  have h2step := List.all_eq_true.mp localAdm571113_two_step_mod4
  have hdec : ∀ j : Fin K, x (next j) < x j := by
    intro j
    have hxm : sqfreePart (x j) * (sqRootPart (x j)) ^ 2 = x j :=
      sqfree_mul_sqRoot_sq' (N := x j) (by have := (hx_props j).1; omega)
    have hu_odd : sqfreePart (x j) % 2 = 1 := by
      have := hx_odd j
      by_contra hev
      have h2 : 2 ∣ x j := by rw [← hxm]; exact dvd_mul_of_dvd_left (by omega) _
      omega
    have hu_mod4 : sqfreePart (x j) % 4 = 1 := by
      by_contra hne1
      have hu3 : sqfreePart (x j) % 4 = 3 := by omega
      have hcheck := h2step (sqfreePart (x j)) (hsf_mem j)
      simp only [hu3, beq_self_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
      rcases hcheck (sqfreePart (x (next j))) (hsf_mem (next j)) with hbad1 | hcheck2
      · rw [hadm j] at hbad1; exact Bool.noConfusion hbad1
      · have hbad2 := hcheck2 (sqfreePart (x (next (next j)))) (hsf_mem (next (next j)))
        rw [hadm (next j)] at hbad2; exact Bool.noConfusion hbad2
    have hs_odd : sqRootPart (x j) % 2 = 1 := by
      by_contra hev
      have h2 : 2 ∣ x j := by rw [← hxm]; exact dvd_mul_of_dvd_right (dvd_pow (by omega) (by decide : 2 ≠ 0)) _
      have := hx_odd j; omega
    have hs2_mod4 : (sqRootPart (x j)) ^ 2 % 4 = 1 := by
      have : sqRootPart (x j) % 4 = 1 ∨ sqRootPart (x j) % 4 = 3 := by omega
      rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
    have hx_mod4 : x j % 4 = 1 := by rw [← hxm, Nat.mul_mod, hu_mod4, hs2_mod4]
    have hstN : 3 * x j + 1 = 2 ^ (a j) * x (next j) := by exact_mod_cast hstep j
    have ha2 : 2 ≤ a j := by
      by_contra hlt2
      have ha1 : a j = 1 := by have := ha_pos j; omega
      rw [ha1] at hstN; have := hx_odd (next j); omega
    have h4le : 4 ≤ 2 ^ (a j) :=
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (a j) := Nat.pow_le_pow_right (by decide) ha2
    have hx5 := (hx_props j).1
    have hxn5 := (hx_props (next j)).1
    nlinarith
  -- Strict decrease on every step contradicts existence of a minimum element in Fin K!
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ x huniv_ne
  have h1 := hmin (next j₀) (Finset.mem_univ _)
  have h2 := hdec j₀
  omega

/-- **Theorem 5B (`theorem_infinite_height_frozen_cycle_not_on_5_7_11_13`, Frozen `Collatz.iter` Corollary):**
With **ZERO height search and ZERO Eliahou/Hercher bounds**, NO nontrivial periodic orbit
`IsNontrivialFrozenCycle n L` of frozen `Collatz.iter` can have
`frozenCyclePrimeSupport n L ⊆ {5, 7, 11, 13}`! -/
theorem theorem_infinite_height_frozen_cycle_not_on_5_7_11_13 {n L : ℕ}
    (h : IsNontrivialFrozenCycle n L)
    (hsmooth : frozenCyclePrimeSupport n L ⊆ {5, 7, 11, 13}) : False := by
  obtain ⟨_, _, x, _, _, _, hK2, hx_inj, hx_odd, ha_pos, hstep, hsupp_eq⟩ :=
    frozen_cycle_to_syracuse_cycle_pure h
  rw [hsupp_eq] at hsmooth
  exact theorem_infinite_height_no_cycle_on_5_7_11_13 hK2 hx_inj hx_odd ha_pos hstep hsmooth

/-! ## Section 6: Axiom Hygiene Verification -/

#print axioms pellA_mul_pellB
#print axioms pellZ_sub_one_eq_pellA_sq
#print axioms pellZ_add_one_eq_pellB_sq
#print axioms pellA_pellB_coprime
#print axioms lemma_pell_double_ppd
#print axioms lemma_pell_triple_ppd
#print axioms theorem_r1_qr_exclusion_6p
#print axioms theorem_r1_qr_exclusion_3p_mod12
#print axioms theorem_double_ppd_cycle_prime_support
#print axioms theorem_double_ppd_pell_F2_rank_bound
#print axioms theorem_unconditional_frozen_cycle_prime_support_ge_15
#print axioms theorem_infinite_height_no_cycle_on_5_7_11_13
#print axioms theorem_infinite_height_frozen_cycle_not_on_5_7_11_13

end Collatz.Wave246.DoublePPDAndInfiniteHeightPrimeSupport
