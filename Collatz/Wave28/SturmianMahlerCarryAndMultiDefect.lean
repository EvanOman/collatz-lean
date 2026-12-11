import Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling
import Collatz.Theory.EffectiveLinearFormsAndPade
import Collatz.Theory.CobhamTheorem

/-!
# Wave 28B — Exact Sturmian–Mahler Orbit-Top-Bit Rigidity via T13 Irrationality, Benford Leading-Bit Laws & Multi-Defect `2`-Adic Diophantine Locks

This module deepens Test 15 directly on frozen `Collatz.iter` (`Collatz/Statement.lean`) across
two pillars, coupling Wave 24C/26B/27B Mahler-`3/2` carry theory with Theory T13's effective
two-logarithm irrationality measure (`|S log 2 - K log 3| ≥ log(4/3) / K^9`) and T14C's Kronecker
density:

## Pillar 1 — Exact Sturmian–Mahler Orbit-Top-Bit Rigidity, T13 Exponential Windows & Exact Benford Leading-Bit Law
- **`divergent_log_phase_and_msb_carry_iff`:** Exact fractional log-phase identity
  `Int.fract (log₂ x) = log₂ x - (bitLen x - 1)`, exact MSB-carry characterization
  `isMsbCarryStep x = true ↔ (2 - log₂ 3 ≤ Int.fract (log₂ x) ∨ 3 x + 1 = 2^{bitLen x + 1})`
  (with the exact power-of-`2` boundary `3 x + 1 = 2^{bitLen x + 1}` reaching `1` in `bitLen x + 2`
  steps, hence impossible on every divergent orbit!), and exact finite-`c_∞` phase error
  `syrPhaseErr x₀ K = log₂(c_∞ / syrScaled x₀ K) → 0`.
- **`divergent_sturmian_boundary_lock`:** Bit-for-bit equality
  `isMsbCarryStep (syrOdd x₀ K) = sturmianMsb (log₂ c_∞) K` whenever
  `Int.fract (K log₂ 3 + log₂ c_∞)` avoids `[0, ε_K) ∪ [2 - log₂ 3, 2 - log₂ 3 + ε_K)`, plus
  exact mechanical identity, exact `± 1` balance, and exact Sturmian factor complexity `P(L) ≤ L + 1`
  for `sturmianMsb θ`.
- **`divergent_exp_t13_sturmian_windows_and_balance`:** On EVERY exponentially growing divergent
  orbit (`C · β^K ≤ x_K`, automatic under sub-`log₂ 3` drift), `ε_K ≤ C' · β^{-K}` decays
  exponentially; T13's effective two-log bound forces consecutive hits into the same boundary strip
  to separate by `ΔK ≥ c_sep · β^{K₁ / 9}`, producing arbitrarily long exponentially-growing windows
  `[K', K' + W')` (`W' ≥ c_win · β^{K / 9} ≥ c_win · β^{K / 10}`) with **100% bit-for-bit Sturmian
  agreement**, **exact `± 1` balance** on `syrMsbWindow` (collapsing Wave 27B's `2 W₀` to `1`), and
  **exact Sturmian factor complexity `P(L) ≤ L + 1`**!
- **`divergent_benford_leading_prefix_law_and_syndeticity`:** Elementary telescoping equidistribution
  of `K log₂ 3 + θ mod 1` yields **bounded-gap syndeticity** AND the **exact Benford leading-bit
  density `log₂(1 + 1 / w)`** for EVERY `b ≥ 1` and EVERY leading `b`-bit binary prefix
  `w ∈ [2^{b-1}, 2^b)` on EVERY finite-`c_∞` divergent orbit of frozen `Collatz.iter` (including
  arbitrarily long `111...1₂` leading carry chains!).

## Pillar 2 — Multi-Defect `2`-Adic / Archimedean Mahler-`Z` Diophantine Locks & Honest Wall
- **`divergent_mahler_z_exponential_lock`:** Exact Mahler-`Z` exponential approximation law at any
  expanding block run `p^L`:
  `|(D x_K + C) / 2^{L S(p)} - (D · 3^K / 2^{S_K + L S(p)}) c_∞| = |C - D T_{K + L K(p)}| / 3^{L K(p)}`.
- **`multi_defect_two_adic_pinning_and_fp_uniqueness`:** Fixed-point uniqueness
  `defectDisc p e = 0 ↔ p ++ e = e ++ p`, exact affine defect jump across any defect `e`, exact
  `2`-adic valuation pinning `twoVal (D x_K + C) = L₁ S(p) + ν` and quotient congruence across
  `p^{L_1} ++ e ++ p^{L_2}`, instantiated on `p = [1, 2]` with `e = [1]` (`disc = -4`) and
  `e = [1, 1]` (`disc = -20`).
- **`aperSeq_multidefect_mahler_z_and_cantor_rigidity`:** Exact `aperSeq` coupled two-run integer
  recurrence `9^{4m+2} q_m = 2^{12m+17} q_{m+1} + 5` (`q_m % 8 = 5`, `twoVal (x_{K_m} + 5) = 12m + 5`),
  exact two-sided Mahler-`Z` fractional-part lock `5 / (9 · 9^L) < q_m - α_m < 1 / 9^L`, and
  shrinking-Cantor zero-outer-measure rigidity for compatible `c_∞`.
- **`wave28b_honest_wall`:** Exact `3n - 1` `5`-cycle Benford contrast (missing `100₂` and `110₂`
  forever) plus finite-horizon survival witnesses for `aperSeq` satisfying ALL `M` coupled two-run
  recurrences and ALL `M` simultaneous two-sided Mahler-`Z` locks for every `M ≥ 1`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave28.SturmianMahlerCarryAndMultiDefect

open Collatz
open Collatz.Wave14.DilationInvariance (MultIndep)
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave26.GlobalIntegralityAndCarryDivergence
open Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.CobhamTheorem
open Filter Topology
open scoped Classical

/-! ## Section 0: Shared Definitions & Elementary Helpers -/

section SharedDefsAndHelpers

/-- Exact logarithmic phase error `ε_K = log₂(c_∞ / syrScaled x₀ K) = -log₂(1 - R_K / c_∞)`. -/
noncomputable def syrPhaseErr (x₀ K : ℕ) : ℝ :=
  Real.log (syrCInfty x₀ / syrScaled x₀ K) / Real.log 2

/-- Exact irrational Sturmian rotation indicator of slope `log₂ 3` and phase `θ`. -/
noncomputable def sturmianMsb (θ : ℝ) (K : ℕ) : Bool :=
  decide (2 - Real.log 3 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 3 / Real.log 2) + θ))

/-- Boolean test: `x` has at least `b` binary digits and its leading `b`-bit prefix equals `w`. -/
def hasLeadingPrefix (x b w : ℕ) : Bool :=
  decide (b ≤ bitLen x ∧ x / 2 ^ (bitLen x - b) = w)

/-- Number of Syracuse steps `k < N` where `syrOdd x₀ k` has leading `b`-bit prefix `w`. -/
def benfordCount (x₀ b w N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => hasLeadingPrefix (syrOdd x₀ k) b w = true)).card

/-- Number of `3n - 1` Syracuse steps `k < N` where `syrMinusIter k y₀` has leading `b`-bit prefix `w`. -/
def benfordCountMinus (y₀ b w N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => hasLeadingPrefix (syrMinusIter k y₀) b w = true)).card

/-- Exact integer defect discriminant `D(p) C(e) - C(p) D(e)` governing `p^{L₁} ++ e ++ p^{L₂}`. -/
def defectDisc (p e : List ℕ) : ℤ :=
  ((3 ^ p.length - 2 ^ p.sum : ℕ) : ℤ) * (patCarry e : ℤ) -
    (patCarry p : ℤ) * ((3 ^ e.length : ℤ) - (2 ^ e.sum : ℤ))

private theorem log_two_pos_28b : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem log_three_pos_28b : (0 : ℝ) < Real.log 3 :=
  Real.log_pos (by norm_num)

private theorem log2_three_gt_one_28b : (1 : ℝ) < Real.log 3 / Real.log 2 := by
  rw [one_lt_div log_two_pos_28b]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private theorem log2_three_lt_two_28b : Real.log 3 / Real.log 2 < 2 := by
  rw [div_lt_iff₀ log_two_pos_28b]
  have h : Real.log 3 < Real.log (2 ^ 2 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

private theorem twoVal_of_odd_28b {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_28b {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_28b {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_28b hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_28b hodd]
      simpa using hodd

private theorem syr_spec_28b (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_28b (Nat.succ_pos (3 * x))

private theorem three_pow_odd_28b (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem multIndep_three_two_28b : MultIndep 3 2 := by
  refine ⟨by decide, by decide, fun i j hi hj heq => ?_⟩
  have hodd : 3 ^ i % 2 = 1 := three_pow_odd_28b i
  have hev : 2 ^ j % 2 = 0 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ]
    omega
  omega

private theorem syrOdd_odd_28b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syr_spec_28b x).2

private theorem syrOdd_pos_28b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_28b hx k; omega

private theorem syrScaled_pos_28b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    0 < syrScaled x₀ K := by
  have hge := (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
  have hx0 : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  linarith

private theorem syrScaled_log_id_28b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
      (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
        Real.log (syrScaled x₀ K) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos_28b
  have hxk : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_28b hx₀ K
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (syrValSum x₀ K) := by positivity
  have h3 : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hsc : syrScaled x₀ K = (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * (syrOdd x₀ K : ℝ) := rfl
  have hlog_sc : Real.log (syrScaled x₀ K) =
      (syrValSum x₀ K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 + Real.log (syrOdd x₀ K : ℝ) := by
    rw [hsc, Real.log_mul (div_pos h2 h3).ne' hxk.ne', Real.log_div h2.ne' h3.ne',
        Real.log_pow, Real.log_pow]
  field_simp [hlog2.ne']
  linarith

private theorem three_not_dvd_two_pow_28b (m : ℕ) : ¬ (3 ∣ 2 ^ m) := by
  intro h
  have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
  have : 3 ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl 3) h
    rwa [hcop.gcd_eq_one] at this
  omega

private theorem collatz_iter_one_le_four_28b (t : ℕ) : Collatz.iter t 1 ≤ 4 := by
  have hmod : Collatz.iter t 1 =
      if t % 3 = 0 then 1 else if t % 3 = 1 then 4 else 2 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [collatz_iter_succ_right, ih]
      have h1 : Collatz.step 1 = 4 := by decide
      have h4 : Collatz.step 4 = 2 := by decide
      have h2 : Collatz.step 2 = 1 := by decide
      by_cases h0 : t % 3 = 0
      · have : (t + 1) % 3 = 1 := by omega
        simp [h0, this, h1]
      · by_cases h1' : t % 3 = 1
        · have : (t + 1) % 3 = 2 := by omega
          simp [h1', this, h4]
        · have h2' : t % 3 = 2 := by omega
          have : (t + 1) % 3 = 0 := by omega
          simp [h0, h1', this, h2]
  rw [hmod]
  split_ifs <;> omega

private theorem divergent_never_hits_one_28b {x₀ : ℕ} (hdiv : IsDivergentOrbit x₀) (T : ℕ) :
    Collatz.iter T x₀ ≠ 1 := by
  intro h1
  set M : ℕ := max 4 ((Finset.range (T + 1)).sup (fun t => Collatz.iter t x₀))
  obtain ⟨t, ht⟩ := hdiv M
  by_cases hle : t ≤ T
  · have hmem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
    have hsup : Collatz.iter t x₀ ≤ (Finset.range (T + 1)).sup (fun s => Collatz.iter s x₀) :=
      Finset.le_sup (f := fun s => Collatz.iter s x₀) hmem
    have : Collatz.iter t x₀ ≤ M := le_trans hsup (le_max_right _ _)
    omega
  · obtain ⟨d, hd⟩ : ∃ d, t = T + d := ⟨t - T, by omega⟩
    rw [hd, collatz_iter_add, h1] at ht
    have h4 := collatz_iter_one_le_four_28b d
    have : 4 ≤ M := le_max_left _ _
    omega

private theorem fract_sub_int_28b (u : ℝ) (z : ℤ) : Int.fract (u - (z : ℝ)) = Int.fract u := by
  simpa [sub_eq_add_neg, Int.cast_neg] using Int.fract_add_intCast u (-z)

private theorem fract_eq_sub_of_mem_28b {u ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ Int.fract u) :
    Int.fract (u - ε) = Int.fract u - ε := by
  have h1 : 0 ≤ Int.fract u - ε := by linarith
  have h2 : Int.fract u - ε < 1 := by linarith [Int.fract_lt_one u]
  have hrew : u - ε = (Int.fract u - ε) + (⌊u⌋ : ℝ) := by
    unfold Int.fract; ring
  rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1, h2⟩]

private theorem syrTerm_eq_scaled_div_28b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (j : ℕ) :
    syrTerm x₀ j = syrScaled x₀ j / (3 * (syrOdd x₀ j : ℝ)) := by
  have hxj : (0 : ℝ) < (syrOdd x₀ j : ℝ) := by exact_mod_cast syrOdd_pos_28b hx₀ j
  unfold syrTerm syrScaled
  rw [pow_succ]
  field_simp [hxj.ne']

end SharedDefsAndHelpers

/-! ## Section 1: Pillar 1 — Exact Sturmian–Mahler Orbit-Top-Bit Rigidity, T13 Exponential Windows & Exact Benford Leading-Bit Law -/

section Pillar1SturmianMahlerAndBenford

/-- **Pillar 1.1 Flagship — Exact Log-Phase Identity & Exact MSB-Carry Characterization (`divergent_log_phase_and_msb_carry_iff`):**
1. For EVERY odd `x ≥ 1`:
   - `Int.fract (log₂ x) = log₂ x - (bitLen x - 1)`,
   - `isMsbCarryStep x = true ↔ (2 - log₂ 3 ≤ Int.fract (log₂ x) ∨ 3 * x + 1 = 2 ^ (bitLen x + 1))`,
   - And the exact power-of-`2` boundary `3 * x + 1 = 2 ^ (bitLen x + 1)` reaches `1` in `bitLen x + 2`
     steps of frozen `Collatz.iter`;
2. On EVERY odd divergent orbit `x₀`, the boundary `3 * x_K + 1 = 2 ^ (bitLen x_K + 1)` NEVER occurs,
   yielding the **zero-margin exact equivalence**
   `isMsbCarryStep (syrOdd x₀ K) = true ↔ 2 - log₂ 3 ≤ Int.fract (log₂ (syrOdd x₀ K))`;
3. Whenever `c_∞ < ∞` (`Summable (syrTerm x₀)`),
   `log₂ x_K = K * log₂ 3 - S_K + log₂ c_∞ - syrPhaseErr x₀ K` with
   `0 < syrPhaseErr x₀ K ≤ (c_∞ - syrScaled x₀ K) / (syrScaled x₀ K * log 2)`
   (and `≤ 2 * (c_∞ - syrScaled x₀ K) / c_∞` once `c_∞ - syrScaled x₀ K ≤ c_∞ / 4`), and
   `syrPhaseErr x₀ K → 0`! -/
theorem divergent_log_phase_and_msb_carry_iff :
    (∀ x : ℕ, x % 2 = 1 →
      Int.fract (Real.log (x : ℝ) / Real.log 2) =
        Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) ∧
      (isMsbCarryStep x = true ↔
        (2 - Real.log 3 / Real.log 2 ≤ Int.fract (Real.log (x : ℝ) / Real.log 2) ∨
          3 * x + 1 = 2 ^ (bitLen x + 1))) ∧
      (3 * x + 1 = 2 ^ (bitLen x + 1) → Collatz.iter (bitLen x + 2) x = 1)) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ → ∀ K : ℕ,
      3 * syrOdd x₀ K + 1 ≠ 2 ^ (bitLen (syrOdd x₀ K) + 1) ∧
      (isMsbCarryStep (syrOdd x₀ K) = true ↔
        2 - Real.log 3 / Real.log 2 ≤ Int.fract (Real.log (syrOdd x₀ K : ℝ) / Real.log 2))) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → Summable (syrTerm x₀) →
      (∀ K : ℕ,
        Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
          (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
            Real.log (syrCInfty x₀) / Real.log 2 - syrPhaseErr x₀ K ∧
        0 < syrPhaseErr x₀ K ∧
        syrPhaseErr x₀ K ≤
          (syrCInfty x₀ - syrScaled x₀ K) / (syrScaled x₀ K * Real.log 2) ∧
        (syrCInfty x₀ - syrScaled x₀ K ≤ syrCInfty x₀ / 4 →
          syrPhaseErr x₀ K ≤ 2 * ((syrCInfty x₀ - syrScaled x₀ K) / syrCInfty x₀))) ∧
      Tendsto (syrPhaseErr x₀) atTop (nhds 0)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos_28b
  -- Part 1: Every odd x
  have hpart1 : ∀ x : ℕ, x % 2 = 1 →
      Int.fract (Real.log (x : ℝ) / Real.log 2) =
        Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) ∧
      (isMsbCarryStep x = true ↔
        (2 - Real.log 3 / Real.log 2 ≤ Int.fract (Real.log (x : ℝ) / Real.log 2) ∨
          3 * x + 1 = 2 ^ (bitLen x + 1))) ∧
      (3 * x + 1 = 2 ^ (bitLen x + 1) → Collatz.iter (bitLen x + 2) x = 1) := by
    intro x hx
    have hx_pos : 0 < x := by omega
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    have hbl1 : 1 ≤ bitLen x := bitLen_pos hx_pos
    have hlo : (2 : ℝ) ^ (bitLen x - 1) ≤ (x : ℝ) := by exact_mod_cast two_pow_bitLen_sub_one_le hx_pos
    have hhi : (x : ℝ) < (2 : ℝ) ^ (bitLen x) := by exact_mod_cast lt_two_pow_bitLen hx_pos
    have hlog_lo : ((bitLen x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have hl := Real.log_le_log (by positivity) hlo
      rw [Real.log_pow] at hl
      exact hl
    have hlog_hi : Real.log (x : ℝ) / Real.log 2 < (bitLen x : ℝ) := by
      rw [div_lt_iff₀ hlog2]
      have hl := Real.log_lt_log hxR hhi
      rw [Real.log_pow] at hl
      exact hl
    have hbl_cast : ((bitLen x - 1 : ℕ) : ℝ) + 1 = (bitLen x : ℝ) := by
      rw [Nat.cast_sub hbl1, Nat.cast_one]; ring
    have hfract : Int.fract (Real.log (x : ℝ) / Real.log 2) =
        Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) := by
      have h0 : 0 ≤ Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) := by linarith
      have h1 : Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) < 1 := by linarith
      have hrew : Real.log (x : ℝ) / Real.log 2 =
          (Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ)) + (((bitLen x - 1 : ℕ) : ℤ) : ℝ) := by
        push_cast; ring
      conv_lhs => rw [hrew]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0, h1⟩]
    have h3ineq : (2 - Real.log 3 / Real.log 2 ≤ Int.fract (Real.log (x : ℝ) / Real.log 2)) ↔
        2 ^ (bitLen x + 1) ≤ 3 * x := by
      rw [hfract]
      have hbl_add : ((bitLen x + 1 : ℕ) : ℝ) = ((bitLen x - 1 : ℕ) : ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_one]; linarith
      constructor
      · intro h
        have hmul : ((bitLen x + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 3 + Real.log (x : ℝ) := by
          have h1 : ((bitLen x + 1 : ℕ) : ℝ) - Real.log 3 / Real.log 2 ≤
              Real.log (x : ℝ) / Real.log 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hlog2.le
          have hdiv3 : Real.log 3 / Real.log 2 * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ hlog2.ne'
          have hdivx : Real.log (x : ℝ) / Real.log 2 * Real.log 2 = Real.log (x : ℝ) := div_mul_cancel₀ _ hlog2.ne'
          rw [sub_mul, hdiv3, hdivx] at h2
          linarith
        have hl : Real.log ((2 : ℝ) ^ (bitLen x + 1)) ≤ Real.log ((3 : ℝ) * (x : ℝ)) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) hxR.ne']
          exact hmul
        have hR : (2 : ℝ) ^ (bitLen x + 1) ≤ (3 : ℝ) * (x : ℝ) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (bitLen x + 1)),
              ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) * (x : ℝ))]
          exact Real.exp_le_exp.mpr hl
        exact_mod_cast hR
      · intro hnat
        have hR : (2 : ℝ) ^ (bitLen x + 1) ≤ (3 : ℝ) * (x : ℝ) := by exact_mod_cast hnat
        have hl := Real.log_le_log (by positivity) hR
        rw [Real.log_pow, Real.log_mul (by norm_num) hxR.ne'] at hl
        have hdiv := div_le_div_of_nonneg_right hl hlog2.le
        rw [mul_div_cancel_right₀ _ hlog2.ne', add_div] at hdiv
        linarith
    have hmsb_iff : isMsbCarryStep x = true ↔
        (2 - Real.log 3 / Real.log 2 ≤ Int.fract (Real.log (x : ℝ) / Real.log 2) ∨
          3 * x + 1 = 2 ^ (bitLen x + 1)) := by
      rw [isMsbCarryStep_eq_true_iff, h3ineq]
      constructor
      · rintro ⟨_, hle⟩
        omega
      · rintro (hle | heq)
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, by omega⟩
    have hpow2_one : 3 * x + 1 = 2 ^ (bitLen x + 1) → Collatz.iter (bitLen x + 2) x = 1 := by
      intro heq
      have hstep : Collatz.step x = 2 ^ (bitLen x + 1) := by
        unfold Collatz.step
        have hne : x % 2 ≠ 0 := by omega
        simp [hne, heq]
      rw [show bitLen x + 2 = (bitLen x + 1) + 1 by omega]
      change Collatz.iter (bitLen x + 1) (Collatz.step x) = 1
      rw [hstep]
      exact collatz_iter_two_pow (bitLen x + 1)
    exact ⟨hfract, hmsb_iff, hpow2_one⟩
  -- Part 2: Every odd divergent orbit
  have hpart2 : ∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ → ∀ K : ℕ,
      3 * syrOdd x₀ K + 1 ≠ 2 ^ (bitLen (syrOdd x₀ K) + 1) ∧
      (isMsbCarryStep (syrOdd x₀ K) = true ↔
        2 - Real.log 3 / Real.log 2 ≤ Int.fract (Real.log (syrOdd x₀ K : ℝ) / Real.log 2)) := by
    intro x₀ hx₀ hdiv K
    have hodd := syrOdd_odd_28b hx₀ K
    have hp1 := hpart1 (syrOdd x₀ K) hodd
    have hne : 3 * syrOdd x₀ K + 1 ≠ 2 ^ (bitLen (syrOdd x₀ K) + 1) := by
      intro heq
      have h1 := hp1.2.2 heq
      have hanch := (syracuse_affine_identity hx₀ K).2.2
      change syrOdd x₀ K = Collatz.iter (syrValSum x₀ K + K) x₀ at hanch
      have hhit : Collatz.iter (syrValSum x₀ K + K + (bitLen (syrOdd x₀ K) + 2)) x₀ = 1 := by
        rw [collatz_iter_add, ← hanch, h1]
      exact divergent_never_hits_one_28b hdiv _ hhit
    refine ⟨hne, ?_⟩
    rw [hp1.2.1]
    exact ⟨fun h => h.resolve_right hne, Or.inl⟩
  -- Part 3: Finite c_∞ log-phase identity and syrPhaseErr bounds
  have hpart3 : ∀ x₀ : ℕ, x₀ % 2 = 1 → Summable (syrTerm x₀) →
      (∀ K : ℕ,
        Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
          (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
            Real.log (syrCInfty x₀) / Real.log 2 - syrPhaseErr x₀ K ∧
        0 < syrPhaseErr x₀ K ∧
        syrPhaseErr x₀ K ≤
          (syrCInfty x₀ - syrScaled x₀ K) / (syrScaled x₀ K * Real.log 2) ∧
        (syrCInfty x₀ - syrScaled x₀ K ≤ syrCInfty x₀ / 4 →
          syrPhaseErr x₀ K ≤ 2 * ((syrCInfty x₀ - syrScaled x₀ K) / syrCInfty x₀))) ∧
      Tendsto (syrPhaseErr x₀) atTop (nhds 0) := by
    intro x₀ hx₀ hsum
    have hlim := (divergent_c_infty_exists_iff hx₀).2.2.2 hsum
    have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
    have hc_pos : 0 < syrCInfty x₀ := lt_trans hx0_pos hlim.2.1
    refine ⟨fun K => ?_, ?_⟩
    · have hsc_pos : 0 < syrScaled x₀ K := syrScaled_pos_28b hx₀ K
      have hsc_lt : syrScaled x₀ K < syrCInfty x₀ := hlim.2.2 K
      have hid := syrScaled_log_id_28b hx₀ K
      have herr_eq : syrPhaseErr x₀ K =
          Real.log (syrCInfty x₀) / Real.log 2 - Real.log (syrScaled x₀ K) / Real.log 2 := by
        unfold syrPhaseErr
        rw [Real.log_div hc_pos.ne' hsc_pos.ne', sub_div]
      have hphase : Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
          (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
            Real.log (syrCInfty x₀) / Real.log 2 - syrPhaseErr x₀ K := by
        rw [herr_eq]; linarith
      have herr_pos : 0 < syrPhaseErr x₀ K := by
        unfold syrPhaseErr
        exact div_pos (Real.log_pos ((one_lt_div hsc_pos).mpr hsc_lt)) hlog2
      have herr_ub : syrPhaseErr x₀ K ≤
          (syrCInfty x₀ - syrScaled x₀ K) / (syrScaled x₀ K * Real.log 2) := by
        unfold syrPhaseErr
        have hl := Real.log_le_sub_one_of_pos (div_pos hc_pos hsc_pos)
        have hsub : syrCInfty x₀ / syrScaled x₀ K - 1 =
            (syrCInfty x₀ - syrScaled x₀ K) / syrScaled x₀ K := by
          field_simp [hsc_pos.ne']
        rw [hsub] at hl
        have hdiv := div_le_div_of_nonneg_right hl hlog2.le
        rwa [div_div] at hdiv
      have herr_two : syrCInfty x₀ - syrScaled x₀ K ≤ syrCInfty x₀ / 4 →
          syrPhaseErr x₀ K ≤ 2 * ((syrCInfty x₀ - syrScaled x₀ K) / syrCInfty x₀) := by
        intro hq
        have hsc_ge : (3 / 4 : ℝ) * syrCInfty x₀ ≤ syrScaled x₀ K := by linarith
        have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have hden : (1 / 2 : ℝ) * syrCInfty x₀ ≤ syrScaled x₀ K * Real.log 2 := by
          nlinarith
        have hnum_nn : 0 ≤ syrCInfty x₀ - syrScaled x₀ K := by linarith
        have hcmp : (syrCInfty x₀ - syrScaled x₀ K) / (syrScaled x₀ K * Real.log 2) ≤
            (syrCInfty x₀ - syrScaled x₀ K) / ((1 / 2 : ℝ) * syrCInfty x₀) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hden
        have hrew : (syrCInfty x₀ - syrScaled x₀ K) / ((1 / 2 : ℝ) * syrCInfty x₀) =
            2 * ((syrCInfty x₀ - syrScaled x₀ K) / syrCInfty x₀) := by
          field_simp [hc_pos.ne']
        linarith
      exact ⟨hphase, herr_pos, herr_ub, herr_two⟩
    · have htend_div : Tendsto (fun K => syrCInfty x₀ / syrScaled x₀ K) atTop (nhds 1) := by
        have h := tendsto_const_nhds (x := syrCInfty x₀) |>.div hlim.1 hc_pos.ne'
        rwa [div_self hc_pos.ne'] at h
      have htend_log : Tendsto (fun K => Real.log (syrCInfty x₀ / syrScaled x₀ K)) atTop (nhds 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp htend_div
      have htend_err : Tendsto (syrPhaseErr x₀) atTop (nhds (0 / Real.log 2)) :=
        htend_log.div_const (Real.log 2)
      simpa using htend_err
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Mechanical Sturmian step identity: for `β = log₂ 3 - 1 ∈ (0, 1)`,
`sturmianMsb θ j` equals `⌊(j + 1) β + θ⌋ - ⌊j β + θ⌋`. -/
private theorem sturmianMsb_mechanical_eq (θ : ℝ) (j : ℕ) :
    (if sturmianMsb θ j = true then (1 : ℤ) else 0) =
      ⌊((j + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2 - 1) + θ⌋ -
        ⌊(j : ℝ) * (Real.log 3 / Real.log 2 - 1) + θ⌋ := by
  set α : ℝ := Real.log 3 / Real.log 2
  set β : ℝ := α - 1
  have hβ_pos : 0 < β := by dsimp only [β, α]; linarith [log2_three_gt_one_28b]
  have hβ_lt1 : β < 1 := by dsimp only [β, α]; linarith [log2_three_lt_two_28b]
  have hfr_eq : Int.fract ((j : ℝ) * α + θ) = Int.fract ((j : ℝ) * β + θ) := by
    have hrew : (j : ℝ) * α + θ = ((j : ℝ) * β + θ) + ((j : ℤ) : ℝ) := by
      dsimp only [β]; push_cast; ring
    rw [hrew, Int.fract_add_intCast]
  set u : ℝ := (j : ℝ) * β + θ
  have hu_next : ((j + 1 : ℕ) : ℝ) * β + θ = (⌊u⌋ : ℝ) + (Int.fract u + β) := by
    dsimp only [u]; unfold Int.fract; push_cast; ring
  have hfr_nn : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hfr_lt1 : Int.fract u < 1 := Int.fract_lt_one u
  unfold sturmianMsb
  change (if decide (2 - α ≤ Int.fract ((j : ℝ) * α + θ)) = true then (1 : ℤ) else 0) =
    ⌊((j + 1 : ℕ) : ℝ) * β + θ⌋ - ⌊u⌋
  rw [hfr_eq, hu_next, add_comm (⌊u⌋ : ℝ) (Int.fract u + β), Int.floor_add_intCast]
  have h2α : 2 - α = 1 - β := by dsimp only [β]; ring
  rw [h2α]
  by_cases h : 1 - β ≤ Int.fract u
  · have hfl : ⌊Int.fract u + β⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp [h, hfl]
  · push Not at h
    have hfl : ⌊Int.fract u + β⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp [not_le.mpr h, hfl]

private theorem sturmianMsb_sum_telescope (θ : ℝ) (a L : ℕ) :
    (((Finset.range L).filter (fun r => sturmianMsb θ (a + r) = true)).card : ℤ) =
      ⌊((a + L : ℕ) : ℝ) * (Real.log 3 / Real.log 2 - 1) + θ⌋ -
        ⌊(a : ℝ) * (Real.log 3 / Real.log 2 - 1) + θ⌋ := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hstep := sturmianMsb_mechanical_eq θ (a + L)
    rw [show a + L + 1 = a + (L + 1) by omega] at hstep
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one, ih]
      simp only [h, ↓reduceIte] at hstep
      linarith
    · rw [ih]
      simp [h] at hstep
      push_cast at ih ⊢
      linarith

/-- **Pillar 1.2 Flagship — Exact Sturmian Boundary-Lock, `± 1` Balance & Factor Complexity `P(L) ≤ L + 1` (`divergent_sturmian_boundary_lock`):**
1. **Bit-for-Bit Boundary Lock on Frozen `Collatz.iter`:** On EVERY odd divergent orbit `x₀` with
   `Summable (syrTerm x₀)`, setting `θ := log₂ c_∞` and `f_K := Int.fract (K log₂ 3 + θ)`,
   whenever `f_K ∉ [0, syrPhaseErr x₀ K) ∪ [2 - log₂ 3, 2 - log₂ 3 + syrPhaseErr x₀ K)`,
   `isMsbCarryStep (syrOdd x₀ K) = sturmianMsb θ K` BIT-FOR-BIT;
2. **Exact Sturmian Mechanical Law, `± 1` Balance & `P(L) ≤ L + 1` Complexity:** For EVERY `θ : ℝ`:
   - `sturmianMsb θ j` equals `⌊(j + 1)(log₂ 3 - 1) + θ⌋ - ⌊j(log₂ 3 - 1) + θ⌋`,
   - Every length-`L` window sum lies in `{⌊L(log₂ 3 - 1)⌋₊, ⌊L(log₂ 3 - 1)⌋₊ + 1}`, hence any two
     length-`L` window sums differ by at most `1` (exact `± 1` Sturmian balance),
   - Every finite set of length-`L` factors of `sturmianMsb θ` has cardinality `≤ L + 1`! -/
theorem divergent_sturmian_boundary_lock :
    (∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ → Summable (syrTerm x₀) →
      let θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
      ∀ K : ℕ,
        syrPhaseErr x₀ K ≤ Int.fract ((K : ℝ) * (Real.log 3 / Real.log 2) + θ) →
        ¬ (2 - Real.log 3 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
          Int.fract ((K : ℝ) * (Real.log 3 / Real.log 2) + θ) <
            2 - Real.log 3 / Real.log 2 + syrPhaseErr x₀ K) →
        isMsbCarryStep (syrOdd x₀ K) = sturmianMsb θ K) ∧
    (∀ θ : ℝ,
      (∀ j : ℕ, (if sturmianMsb θ j = true then (1 : ℤ) else 0) =
        ⌊((j + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2 - 1) + θ⌋ -
          ⌊(j : ℝ) * (Real.log 3 / Real.log 2 - 1) + θ⌋) ∧
      (∀ a b L : ℕ,
        let cnt := fun m : ℕ =>
          ((Finset.range L).filter (fun r => sturmianMsb θ (m + r) = true)).card
        (cnt a = ⌊(L : ℝ) * (Real.log 3 / Real.log 2 - 1)⌋₊ ∨
          cnt a = ⌊(L : ℝ) * (Real.log 3 / Real.log 2 - 1)⌋₊ + 1) ∧
        |(cnt a : ℤ) - (cnt b : ℤ)| ≤ 1) ∧
      (∀ K W L : ℕ,
        ((Finset.range W).image
          (fun i => List.ofFn (fun r : Fin L => sturmianMsb θ (K + i + r.1)))).card ≤ L + 1)) := by
  constructor
  · intro x₀ hx₀ hdiv hsum
    dsimp only
    set θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
    intro K hnot1 hnot2
    have hmsb := (divergent_log_phase_and_msb_carry_iff.2.1 x₀ hx₀ hdiv K).2
    have hp3 := (divergent_log_phase_and_msb_carry_iff.2.2 x₀ hx₀ hsum).1 K
    have hphase := hp3.1
    have herr_pos := hp3.2.1
    set u : ℝ := (K : ℝ) * (Real.log 3 / Real.log 2) + θ
    have hlog_eq : Real.log (syrOdd x₀ K : ℝ) / Real.log 2 = (u - syrPhaseErr x₀ K) - ((syrValSum x₀ K : ℤ) : ℝ) := by
      dsimp only [u, θ]; push_cast; linarith
    have hfr_xk : Int.fract (Real.log (syrOdd x₀ K : ℝ) / Real.log 2) = Int.fract u - syrPhaseErr x₀ K := by
      rw [hlog_eq, fract_sub_int_28b, fract_eq_sub_of_mem_28b herr_pos.le hnot1]
    apply Bool.eq_iff_iff.mpr
    rw [hmsb, hfr_xk]
    unfold sturmianMsb
    simp only [decide_eq_true_eq]
    constructor
    · intro h; linarith
    · intro h
      by_contra hlt
      push Not at hlt
      exact hnot2 ⟨h, by linarith⟩
  · intro θ
    refine ⟨sturmianMsb_mechanical_eq θ, ?_, ?_⟩
    · intro a b L
      dsimp only
      set β : ℝ := Real.log 3 / Real.log 2 - 1
      have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith [log2_three_gt_one_28b]
      have hval : ∀ m : ℕ,
          ((Finset.range L).filter (fun r => sturmianMsb θ (m + r) = true)).card =
            ⌊(L : ℝ) * β⌋₊ ∨
          ((Finset.range L).filter (fun r => sturmianMsb θ (m + r) = true)).card =
            ⌊(L : ℝ) * β⌋₊ + 1 := by
        intro m
        have htel := sturmianMsb_sum_telescope θ m L
        set c : ℕ := ((Finset.range L).filter (fun r => sturmianMsb θ (m + r) = true)).card
        set fl : ℤ := ⌊(L : ℝ) * β⌋
        have hfl_eq : (⌊(L : ℝ) * β⌋₊ : ℤ) = fl := Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg L) hβ_nn)
        have hadd : ((m + L : ℕ) : ℝ) * β + θ =
            (⌊(m : ℝ) * β + θ⌋ + fl : ℤ) + (Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β)) := by
          unfold Int.fract; dsimp only [fl]; push_cast; ring
        have hsum_nn : 0 ≤ Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β) :=
          add_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _)
        have hsum_lt2 : Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β) < 2 := by
          linarith [Int.fract_lt_one ((m : ℝ) * β + θ), Int.fract_lt_one ((L : ℝ) * β)]
        have hfl_add : ⌊((m + L : ℕ) : ℝ) * β + θ⌋ =
            ⌊(m : ℝ) * β + θ⌋ + fl + ⌊Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β)⌋ := by
          rw [hadd, add_comm ((⌊(m : ℝ) * β + θ⌋ + fl : ℤ) : ℝ), Int.floor_add_intCast]
          ring
        have hcZ : (c : ℤ) = fl + ⌊Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β)⌋ := by
          linarith
        by_cases h1 : 1 ≤ Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β)
        · have hfl1 : ⌊Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β)⌋ = 1 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          right; omega
        · push Not at h1
          have hfl0 : ⌊Int.fract ((m : ℝ) * β + θ) + Int.fract ((L : ℝ) * β)⌋ = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          left; omega
      have ha := hval a
      have hb := hval b
      refine ⟨ha, ?_⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
        rw [abs_le] <;> constructor <;> omega
    · -- Exact Sturmian factor complexity `P(L) ≤ L + 1` via 1-parameter rank factorization!
      intro K W L
      set β : ℝ := Real.log 3 / Real.log 2 - 1
      let phase : ℕ → ℝ := fun i => Int.fract (((K + i : ℕ) : ℝ) * β + θ)
      let cutSet : ℝ → Finset ℕ := fun t =>
        (Finset.Icc 1 L).filter (fun k => 1 - Int.fract ((k : ℝ) * β) ≤ t)
      let rank : ℕ → ℕ := fun i => (cutSet (phase i)).card
      let word : ℕ → List Bool := fun i => List.ofFn (fun r : Fin L => sturmianMsb θ (K + i + r.1))
      -- Helper: for `t ∈ [0, 1)`, `⌊t + k * β⌋` is completely determined by `1 - fract(k * β) ≤ t`
      have hfloor_shift : ∀ (t : ℝ), 0 ≤ t → t < 1 → ∀ k : ℕ,
          ⌊t + (k : ℝ) * β⌋ = ⌊(k : ℝ) * β⌋ +
            if 1 - Int.fract ((k : ℝ) * β) ≤ t then 1 else 0 := by
        intro t ht0 ht1 k
        have hrew : t + (k : ℝ) * β = (t + Int.fract ((k : ℝ) * β)) + (⌊(k : ℝ) * β⌋ : ℝ) := by
          unfold Int.fract; ring
        rw [hrew, Int.floor_add_intCast]
        have hfk0 := Int.fract_nonneg ((k : ℝ) * β)
        have hfk1 := Int.fract_lt_one ((k : ℝ) * β)
        split_ifs with h
        · have : ⌊t + Int.fract ((k : ℝ) * β)⌋ = 1 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          omega
        · push Not at h
          have : ⌊t + Int.fract ((k : ℝ) * β)⌋ = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          omega
      -- Helper: `sturmianMsb θ (K + i + r)` depends ONLY on `⌊phase i + (r+1)*β⌋ - ⌊phase i + r*β⌋`
      have hbit_phase : ∀ i r : ℕ,
          (if sturmianMsb θ (K + i + r) = true then (1 : ℤ) else 0) =
            ⌊phase i + ((r + 1 : ℕ) : ℝ) * β⌋ - ⌊phase i + (r : ℝ) * β⌋ := by
        intro i r
        rw [sturmianMsb_mechanical_eq θ (K + i + r)]
        set z : ℤ := ⌊((K + i : ℕ) : ℝ) * β + θ⌋
        have h1 : (((K + i + r + 1 : ℕ) : ℝ) * β + θ) =
            (phase i + ((r + 1 : ℕ) : ℝ) * β) + (z : ℝ) := by
          dsimp only [phase, z]; unfold Int.fract; push_cast; ring
        have h2 : (((K + i + r : ℕ) : ℝ) * β + θ) =
            (phase i + (r : ℝ) * β) + (z : ℝ) := by
          dsimp only [phase, z]; unfold Int.fract; push_cast; ring
        rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
        ring
      -- Key claim: equal `rank` implies equal `word`!
      have heq_of_rank : ∀ i j : ℕ, rank i = rank j → word i = word j := by
        intro i j hrank
        have hcut_eq : cutSet (phase i) = cutSet (phase j) := by
          rcases le_total (phase i) (phase j) with hle | hle
          · refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by dsimp only [rank] at hrank; omega)
            simp only [cutSet, Finset.mem_filter] at hk ⊢
            exact ⟨hk.1, le_trans hk.2 hle⟩
          · refine (Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by dsimp only [rank] at hrank; omega)).symm
            simp only [cutSet, Finset.mem_filter] at hk ⊢
            exact ⟨hk.1, le_trans hk.2 hle⟩
        have hfl_eq : ∀ k : ℕ, k ≤ L →
            ⌊phase i + (k : ℝ) * β⌋ = ⌊phase j + (k : ℝ) * β⌋ := by
          intro k hk
          cases k with
          | zero =>
            simp only [Nat.cast_zero, zero_mul, add_zero]
            have h0i : ⌊phase i⌋ = 0 := Int.floor_eq_iff.mpr
              ⟨by norm_num; exact Int.fract_nonneg _, by norm_num; exact Int.fract_lt_one _⟩
            have h0j : ⌊phase j⌋ = 0 := Int.floor_eq_iff.mpr
              ⟨by norm_num; exact Int.fract_nonneg _, by norm_num; exact Int.fract_lt_one _⟩
            rw [h0i, h0j]
          | succ k' =>
            rw [hfloor_shift (phase i) (Int.fract_nonneg _) (Int.fract_lt_one _),
                hfloor_shift (phase j) (Int.fract_nonneg _) (Int.fract_lt_one _)]
            have hmem_iff : (1 - Int.fract (((k' + 1 : ℕ) : ℝ) * β) ≤ phase i) ↔
                (1 - Int.fract (((k' + 1 : ℕ) : ℝ) * β) ≤ phase j) := by
              have hmemIcc : k' + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, hk⟩
              have := Finset.ext_iff.mp hcut_eq (k' + 1)
              simp only [cutSet, Finset.mem_filter, hmemIcc, true_and] at this
              exact this
            by_cases h : 1 - Int.fract (((k' + 1 : ℕ) : ℝ) * β) ≤ phase i
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
                  ite_eq_left_iff.mpr (fun hn => absurd (hmem_iff.mp h) hn)]
            · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
                  ite_eq_right_iff.mpr (fun hp => absurd (hmem_iff.mpr hp) h)]
        dsimp only [word]
        refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
        simp only [List.length_ofFn] at hr1
        simp only [List.getElem_ofFn]
        have hb1 := hbit_phase i r
        have hb2 := hbit_phase j r
        have hfe1 := hfl_eq (r + 1) (by omega)
        have hfe2 := hfl_eq r (by omega)
        have hif : (if sturmianMsb θ (K + i + r) = true then (1 : ℤ) else 0) =
            (if sturmianMsb θ (K + j + r) = true then (1 : ℤ) else 0) := by
          rw [hb1, hb2, hfe1, hfe2]
        cases h1 : sturmianMsb θ (K + i + r) <;> cases h2 : sturmianMsb θ (K + j + r) <;>
          simp [h1, h2] at hif ⊢
      -- Now `(Finset.range W).image word` maps injectively into `Finset.range (L + 1)` via `rank`!
      set S := (Finset.range W).image word
      have hcard_le : S.card ≤ (Finset.range (L + 1)).card := by
        have hrank_lt : ∀ i : ℕ, rank i < L + 1 := by
          intro i
          have hsub : (cutSet (phase i)).card ≤ (Finset.Icc 1 L).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hIcc : (Finset.Icc 1 L).card = L := by simp
          dsimp only [rank]; omega
        -- Choose a representative index for each word in `S`
        let rep : List Bool → ℕ := fun w =>
          if h : ∃ i ∈ Finset.range W, word i = w then Classical.choose h else 0
        refine Finset.card_le_card_of_injOn (fun w => rank (rep w)) (fun w _ => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
        · exact Finset.mem_range.mpr (hrank_lt (rep w))
        · have h1 : ∃ i ∈ Finset.range W, word i = w₁ := Finset.mem_image.mp hw₁
          have h2 : ∃ i ∈ Finset.range W, word i = w₂ := Finset.mem_image.mp hw₂
          have hrep1 : word (rep w₁) = w₁ := by
            dsimp only [rep]; simp only [h1, ↓reduceDIte]; exact (Classical.choose_spec h1).2
          have hrep2 : word (rep w₂) = w₂ := by
            dsimp only [rep]; simp only [h2, ↓reduceDIte]; exact (Classical.choose_spec h2).2
          rw [← hrep1, ← hrep2]
          exact heq_of_rank (rep w₁) (rep w₂) heq
      simpa using hcard_le

/-- Elementary 3-gap pigeonhole: removing at most 2 bad points from `[K, K + W)` leaves a contiguous
zero-exception subinterval `[K', K' + W') ⊆ [K, K + W)` of length `W' ≥ (W - 2) / 3`. -/
private theorem exists_clean_subwindow_of_two_bad (K W : ℕ) (P : ℕ → Prop)
    (hcard : ∀ a b c : ℕ, K ≤ a → a < b → b < c → c < K + W → ¬ (P a ∧ P b ∧ P c)) :
    ∃ K' W' : ℕ, K ≤ K' ∧ K' + W' ≤ K + W ∧ (W - 2) / 3 ≤ W' ∧
      ∀ j : ℕ, j < W' → ¬ P (K' + j) := by
  by_cases h0 : ∀ j : ℕ, j < W → ¬ P (K + j)
  · exact ⟨K, W, le_rfl, le_rfl, by omega, h0⟩
  · push Not at h0
    -- Take the smallest bad index `b₁` in `[K, K + W)`
    have hex1 : ∃ j : ℕ, j < W ∧ P (K + j) := h0
    let j₁ := Nat.find hex1
    have hj₁_lt : j₁ < W := (Nat.find_spec hex1).1
    have hj₁_bad : P (K + j₁) := (Nat.find_spec hex1).2
    have hj₁_min : ∀ j : ℕ, j < j₁ → ¬ P (K + j) := fun j hj => by
      intro hp; exact Nat.find_min hex1 hj ⟨lt_trans hj hj₁_lt, hp⟩
    -- Check if there is a second bad index after `j₁`
    by_cases h1 : ∀ j : ℕ, j < W - (j₁ + 1) → ¬ P ((K + j₁ + 1) + j)
    · -- Only 1 bad point `j₁`: pick the larger of `[K, K + j₁)` and `[K + j₁ + 1, K + W)`
      by_cases hcmp : W - (j₁ + 1) ≤ j₁
      · exact ⟨K, j₁, le_rfl, by omega, by omega, hj₁_min⟩
      · exact ⟨K + j₁ + 1, W - (j₁ + 1), by omega, by omega, by omega, h1⟩
    · push Not at h1
      let d₂ := Nat.find h1
      have hd₂_lt : d₂ < W - (j₁ + 1) := (Nat.find_spec h1).1
      have hd₂_bad : P ((K + j₁ + 1) + d₂) := (Nat.find_spec h1).2
      have hd₂_min : ∀ j : ℕ, j < d₂ → ¬ P ((K + j₁ + 1) + j) := fun j hj => by
        intro hp; exact Nat.find_min h1 hj ⟨lt_trans hj hd₂_lt, hp⟩
      -- No third bad point can exist after `(K + j₁ + 1) + d₂`!
      have htail_clean : ∀ j : ℕ, j < W - (j₁ + 1 + d₂ + 1) → ¬ P ((K + j₁ + 1 + d₂ + 1) + j) := by
        intro j hj hp
        exact hcard (K + j₁) ((K + j₁ + 1) + d₂) ((K + j₁ + 1 + d₂ + 1) + j)
          (by omega) (by omega) (by omega) (by omega) ⟨hj₁_bad, hd₂_bad, hp⟩
      -- Pick the largest of the three intervals: lengths `j₁`, `d₂`, `W - (j₁ + d₂ + 2)`
      set l₃ := W - (j₁ + 1 + d₂ + 1)
      by_cases hmax1 : d₂ ≤ j₁ ∧ l₃ ≤ j₁
      · exact ⟨K, j₁, le_rfl, by omega, by omega, hj₁_min⟩
      · by_cases hmax2 : j₁ ≤ d₂ ∧ l₃ ≤ d₂
        · exact ⟨K + j₁ + 1, d₂, by omega, by omega, by omega, hd₂_min⟩
        · exact ⟨K + j₁ + 1 + d₂ + 1, l₃, by omega, by omega, by omega, htail_clean⟩

/-- **Pillar 1.3 Flagship — Landmark T13 Exponential-Window Exact Sturmian Agreement, `± 1` Balance & `P(L) ≤ L + 1` (`divergent_exp_t13_sturmian_windows_and_balance`):**
1. Sub-`log₂ 3` drift (`q * S_K ≤ p * K`, `2^p < 3^q`) automatically implies exponential growth
   `C * β^K ≤ x_K` with `β > 1`;
2. On EVERY exponentially growing odd divergent orbit (`C * β^K ≤ x_K`, `β > 1`, `C > 0`):
   - `Summable (syrTerm x₀)` and `syrPhaseErr x₀ K ≤ C' * (β⁻¹) ^ K` decays exponentially;
   - **T13 Exponential Exception Separation:** Any two steps `K₀ ≤ K₁ < K₂` hitting the SAME boundary
     strip (`[0, ε_K)` or `[2 - log₂ 3, 2 - log₂ 3 + ε_K)`) satisfy
     `c_sep * β ^ (K₁ / 9) ≤ K₂ - K₁` (and `c_sep * β ^ (K₁ / 10) ≤ K₂ - K₁`);
   - **Exponentially Growing Zero-Exception Exact Sturmian Windows on Frozen `Collatz.iter`:**
     For every `K ≥ K₁`, there is a contiguous window `[K', K' + W')` (`K ≤ K'`,
     `W' ≥ c_win * β ^ (K / 9) ≥ c_win * β ^ (K / 10)`) on which:
     (a) `isMsbCarryStep (syrOdd x₀ (K' + j)) = sturmianMsb (log₂ c_∞) (K' + j)` **100% BIT-FOR-BIT**,
     (b) **EXACT `± 1` Sturmian balance** `|(syrMsbWindow x₀ a L : ℤ) - (syrMsbWindow x₀ b L : ℤ)| ≤ 1`
         for all subwindows `[a, a + L), [b, b + L) ⊆ [K', K' + W')`,
     (c) **EXACT Sturmian factor complexity `P(L) ≤ L + 1`** on `[K', K' + W')`! -/
theorem divergent_exp_t13_sturmian_windows_and_balance {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    ((∃ p q K₀ : ℕ, 0 < q ∧ 2 ^ p < 3 ^ q ∧ ∀ K : ℕ, K₀ ≤ K → q * syrValSum x₀ K ≤ p * K) →
      ∃ β C : ℝ, 1 < β ∧ 0 < C ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → C * β ^ K ≤ (syrOdd x₀ K : ℝ)) ∧
    (∀ β C : ℝ, 1 < β → 0 < C → ∀ K₀ : ℕ,
      (∀ K : ℕ, K₀ ≤ K → C * β ^ K ≤ (syrOdd x₀ K : ℝ)) →
      Summable (syrTerm x₀) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ K : ℕ, K₀ ≤ K → syrPhaseErr x₀ K ≤ C' * (β⁻¹) ^ K) ∧
      (let θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
       ∃ c_sep : ℝ, 0 < c_sep ∧
        ∀ K₁ K₂ : ℕ, K₀ ≤ K₁ → K₁ < K₂ →
          ((Int.fract ((K₁ : ℝ) * (Real.log 3 / Real.log 2) + θ) < syrPhaseErr x₀ K₁ ∧
            Int.fract ((K₂ : ℝ) * (Real.log 3 / Real.log 2) + θ) < syrPhaseErr x₀ K₂) ∨
           ((2 - Real.log 3 / Real.log 2 ≤ Int.fract ((K₁ : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
             Int.fract ((K₁ : ℝ) * (Real.log 3 / Real.log 2) + θ) <
               2 - Real.log 3 / Real.log 2 + syrPhaseErr x₀ K₁) ∧
            (2 - Real.log 3 / Real.log 2 ≤ Int.fract ((K₂ : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
             Int.fract ((K₂ : ℝ) * (Real.log 3 / Real.log 2) + θ) <
               2 - Real.log 3 / Real.log 2 + syrPhaseErr x₀ K₂))) →
          c_sep * β ^ ((K₁ : ℝ) / 9) ≤ ((K₂ - K₁ : ℕ) : ℝ) ∧
          c_sep * β ^ ((K₁ : ℝ) / 10) ≤ ((K₂ - K₁ : ℕ) : ℝ)) ∧
      (let θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
       ∃ c_win : ℝ, 0 < c_win ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
        ∃ K' W' : ℕ, K ≤ K' ∧
          c_win * β ^ ((K : ℝ) / 9) ≤ (W' : ℝ) ∧
          c_win * β ^ ((K : ℝ) / 10) ≤ (W' : ℝ) ∧
          (∀ j : ℕ, j < W' → isMsbCarryStep (syrOdd x₀ (K' + j)) = sturmianMsb θ (K' + j)) ∧
          (∀ a b L : ℕ, K' ≤ a → a + L ≤ K' + W' → K' ≤ b → b + L ≤ K' + W' →
            |(syrMsbWindow x₀ a L : ℤ) - (syrMsbWindow x₀ b L : ℤ)| ≤ 1) ∧
          (∀ L : ℕ, L ≤ W' →
            ((Finset.range (W' + 1 - L)).image
              (fun i => List.ofFn (fun r : Fin L =>
                isMsbCarryStep (syrOdd x₀ (K' + i + r.1))))).card ≤ L + 1))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos_28b
  constructor
  · -- Part 1: Sub-log₂ 3 drift ⇒ exponential growth
    rintro ⟨p, q, K₀, hq, h23, hdrift⟩
    set base : ℝ := (3 : ℝ) ^ q / (2 : ℝ) ^ p
    have hbase_gt1 : 1 < base := by
      dsimp only [base]; rw [one_lt_div (by positivity)]; exact_mod_cast h23
    set β : ℝ := base ^ ((1 : ℝ) / (q : ℝ))
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hβ_gt1 : 1 < β := Real.one_lt_rpow hbase_gt1 (by positivity)
    have hβ_pow_q : β ^ q = base := by
      dsimp only [β]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [show (1 : ℝ) / (q : ℝ) * (q : ℝ) = 1 by field_simp [hqR.ne'], Real.rpow_one]
    refine ⟨β, (x₀ : ℝ), hβ_gt1, by exact_mod_cast (by omega : 0 < x₀), K₀, fun K hK => ?_⟩
    have hsc := (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
    unfold syrScaled at hsc
    have h32 : (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) ≥ β ^ K := by
      by_contra hlt
      push Not at hlt
      have hpow_lt := pow_lt_pow_left₀ hlt (by positivity) (by omega : q ≠ 0)
      have hlhs : ((3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K)) ^ q =
          (3 : ℝ) ^ (q * K) / (2 : ℝ) ^ (q * syrValSum x₀ K) := by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm K q, mul_comm (syrValSum x₀ K) q]
      have hrhs : (β ^ K) ^ q = (3 : ℝ) ^ (q * K) / (2 : ℝ) ^ (p * K) := by
        rw [← pow_mul, mul_comm K q, pow_mul, hβ_pow_q]
        dsimp only [base]; rw [div_pow, ← pow_mul, ← pow_mul]
      rw [hlhs, hrhs] at hpow_lt
      have h2le : (2 : ℝ) ^ (q * syrValSum x₀ K) ≤ (2 : ℝ) ^ (p * K) :=
        pow_le_pow_right₀ (by norm_num) (hdrift K hK)
      have hge : (3 : ℝ) ^ (q * K) / (2 : ℝ) ^ (p * K) ≤
          (3 : ℝ) ^ (q * K) / (2 : ℝ) ^ (q * syrValSum x₀ K) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
      linarith
    have hxk_ge : (x₀ : ℝ) * ((3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K)) ≤ (syrOdd x₀ K : ℝ) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ syrValSum x₀ K := by positivity
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
      have h1 : (x₀ : ℝ) * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsc h3pos.le
        have hrew : (2 : ℝ) ^ syrValSum x₀ K / (3 : ℝ) ^ K * (syrOdd x₀ K : ℝ) * (3 : ℝ) ^ K =
            (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ) := by field_simp [h3pos.ne']
        linarith
      rw [← mul_div_assoc, div_le_iff₀ h2pos]
      linarith
    have hx0_nn : (0 : ℝ) ≤ (x₀ : ℝ) := Nat.cast_nonneg x₀
    exact le_trans (mul_le_mul_of_nonneg_left h32 hx0_nn) hxk_ge
  · -- Part 2: Exponential growth ⇒ exponential ε_K decay, T13 separation & exact Sturmian windows
    intro β C hβ hC K₀ hgrow
    have hβ_pos : 0 < β := by linarith
    have hβinv_pos : 0 < β⁻¹ := inv_pos.mpr hβ_pos
    have hβinv_lt1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
    -- Step 1: Summability of 1/x_j and syrTerm x₀
    have hinv_tail : Summable (fun k : ℕ => (1 : ℝ) / (syrOdd x₀ (k + K₀) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
        ((summable_geometric_of_lt_one hβinv_pos.le hβinv_lt1).mul_left ((1 / C) * (β⁻¹) ^ K₀))
      intro k
      have hg := hgrow (k + K₀) (by omega)
      have hden_pos : 0 < C * β ^ (k + K₀) := by positivity
      calc (1 : ℝ) / (syrOdd x₀ (k + K₀) : ℝ)
          ≤ 1 / (C * β ^ (k + K₀)) := one_div_le_one_div_of_le hden_pos hg
        _ = (1 / C) * (β⁻¹) ^ K₀ * (β⁻¹) ^ k := by
            rw [pow_add, inv_pow, inv_pow]; field_simp [hC.ne', hβ_pos.ne']
    have hinv_sum : Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) :=
      (summable_nat_add_iff K₀).mp hinv_tail
    have hsum : Summable (syrTerm x₀) := (divergent_c_infty_exists_iff hx₀).2.2.1.mpr hinv_sum
    have hlim := (divergent_c_infty_exists_iff hx₀).2.2.2 hsum
    have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
    have hc_pos : 0 < syrCInfty x₀ := lt_trans hx0_pos hlim.2.1
    -- Step 2: Exponential decay of syrPhaseErr x₀ K
    set C' : ℝ := syrCInfty x₀ / (3 * C * (x₀ : ℝ) * (1 - β⁻¹) * Real.log 2)
    have h1mβ_pos : 0 < 1 - β⁻¹ := by linarith
    have hC'_pos : 0 < C' := by dsimp only [C']; positivity
    have herr_exp : ∀ K : ℕ, K₀ ≤ K → syrPhaseErr x₀ K ≤ C' * (β⁻¹) ^ K := by
      intro K hK
      have htail_eq : syrCInfty x₀ - syrScaled x₀ K = ∑' r : ℕ, syrTerm x₀ (r + K) := by
        have hsc := (syr_scaled_product_eq_sum hx₀ K).2.2.1
        unfold syrCInfty
        rw [hsc]
        unfold syrPartialSum
        have hsp := hsum.sum_add_tsum_nat_add K
        linarith
      have htail_sum : Summable (fun r : ℕ => syrTerm x₀ (r + K)) :=
        (summable_nat_add_iff K).mpr hsum
      have hmaj_sum : Summable (fun r : ℕ => (syrCInfty x₀ / (3 * C) * (β⁻¹) ^ K) * (β⁻¹) ^ r) :=
        (summable_geometric_of_lt_one hβinv_pos.le hβinv_lt1).mul_left _
      have hterm_le : ∀ r : ℕ, syrTerm x₀ (r + K) ≤
          (syrCInfty x₀ / (3 * C) * (β⁻¹) ^ K) * (β⁻¹) ^ r := by
        intro r
        rw [syrTerm_eq_scaled_div_28b hx₀ (r + K)]
        have hsc_lt := (hlim.2.2 (r + K)).le
        have hxr_ge := hgrow (r + K) (by omega)
        have hxr_pos : (0 : ℝ) < (syrOdd x₀ (r + K) : ℝ) := by exact_mod_cast syrOdd_pos_28b hx₀ (r + K)
        calc syrScaled x₀ (r + K) / (3 * (syrOdd x₀ (r + K) : ℝ))
            ≤ syrCInfty x₀ / (3 * (syrOdd x₀ (r + K) : ℝ)) :=
              div_le_div_of_nonneg_right hsc_lt (by positivity)
          _ ≤ syrCInfty x₀ / (3 * (C * β ^ (r + K))) :=
              div_le_div_of_nonneg_left hc_pos.le (by positivity) (by nlinarith)
          _ = (syrCInfty x₀ / (3 * C) * (β⁻¹) ^ K) * (β⁻¹) ^ r := by
              rw [pow_add, inv_pow, inv_pow]; field_simp [hC.ne', hβ_pos.ne']
      have htail_le : syrCInfty x₀ - syrScaled x₀ K ≤
          syrCInfty x₀ / (3 * C * (1 - β⁻¹)) * (β⁻¹) ^ K := by
        rw [htail_eq]
        have hle := Summable.tsum_le_tsum hterm_le htail_sum hmaj_sum
        rw [tsum_mul_left, tsum_geometric_of_lt_one hβinv_pos.le hβinv_lt1] at hle
        have hrew : syrCInfty x₀ / (3 * C) * (β⁻¹) ^ K * (1 - β⁻¹)⁻¹ =
            syrCInfty x₀ / (3 * C * (1 - β⁻¹)) * (β⁻¹) ^ K := by
          field_simp [hC.ne', h1mβ_pos.ne']
        linarith
      have hub := ((divergent_log_phase_and_msb_carry_iff.2.2 x₀ hx₀ hsum).1 K).2.2.1
      have hsc_ge : (x₀ : ℝ) ≤ syrScaled x₀ K := (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
      have hnum_nn : 0 ≤ syrCInfty x₀ - syrScaled x₀ K := by linarith [hlim.2.2 K]
      calc syrPhaseErr x₀ K
          ≤ (syrCInfty x₀ - syrScaled x₀ K) / (syrScaled x₀ K * Real.log 2) := hub
        _ ≤ (syrCInfty x₀ - syrScaled x₀ K) / ((x₀ : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) (mul_le_mul_of_nonneg_right hsc_ge hlog2.le)
        _ ≤ (syrCInfty x₀ / (3 * C * (1 - β⁻¹)) * (β⁻¹) ^ K) / ((x₀ : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_right htail_le (by positivity)
        _ = C' * (β⁻¹) ^ K := by
            dsimp only [C']; field_simp [hC.ne', hx0_pos.ne', h1mβ_pos.ne', hlog2.ne']
    -- Step 3: T13 Exponential Exception Separation
    set θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
    set c_sep : ℝ := (Real.log (4 / 3) / (C' * Real.log 2)) ^ ((1 : ℝ) / 9)
    have hlog43_pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hc_sep_pos : 0 < c_sep := Real.rpow_pos_of_pos (by positivity) _
    have hsep : ∀ K₁ K₂ : ℕ, K₀ ≤ K₁ → K₁ < K₂ →
        ((Int.fract ((K₁ : ℝ) * (Real.log 3 / Real.log 2) + θ) < syrPhaseErr x₀ K₁ ∧
          Int.fract ((K₂ : ℝ) * (Real.log 3 / Real.log 2) + θ) < syrPhaseErr x₀ K₂) ∨
         ((2 - Real.log 3 / Real.log 2 ≤ Int.fract ((K₁ : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
           Int.fract ((K₁ : ℝ) * (Real.log 3 / Real.log 2) + θ) <
             2 - Real.log 3 / Real.log 2 + syrPhaseErr x₀ K₁) ∧
          (2 - Real.log 3 / Real.log 2 ≤ Int.fract ((K₂ : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
           Int.fract ((K₂ : ℝ) * (Real.log 3 / Real.log 2) + θ) <
             2 - Real.log 3 / Real.log 2 + syrPhaseErr x₀ K₂))) →
        c_sep * β ^ ((K₁ : ℝ) / 9) ≤ ((K₂ - K₁ : ℕ) : ℝ) ∧
        c_sep * β ^ ((K₁ : ℝ) / 10) ≤ ((K₂ - K₁ : ℕ) : ℝ) := by
      intro K₁ K₂ hK₁ hlt hboth
      have he1 : syrPhaseErr x₀ K₁ ≤ C' * (β⁻¹) ^ K₁ := herr_exp K₁ hK₁
      have he2 : syrPhaseErr x₀ K₂ ≤ C' * (β⁻¹) ^ K₁ := by
        have h2 := herr_exp K₂ (by omega)
        have hpow_le : (β⁻¹) ^ K₂ ≤ (β⁻¹) ^ K₁ :=
          pow_le_pow_of_le_one hβinv_pos.le hβinv_lt1.le (by omega)
        exact le_trans h2 (mul_le_mul_of_nonneg_left hpow_le hC'_pos.le)
      set u₁ : ℝ := (K₁ : ℝ) * (Real.log 3 / Real.log 2) + θ
      set u₂ : ℝ := (K₂ : ℝ) * (Real.log 3 / Real.log 2) + θ
      have hdiff_lt : |Int.fract u₂ - Int.fract u₁| < C' * (β⁻¹) ^ K₁ := by
        rw [abs_lt]
        rcases hboth with ⟨h1, h2⟩ | ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        · have hf1 := Int.fract_nonneg u₁
          have hf2 := Int.fract_nonneg u₂
          exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      -- Set ΔK = K₂ - K₁ > 0, ΔS = (⌊u₂⌋ - ⌊u₁⌋).toNat
      set ΔK : ℕ := K₂ - K₁
      have hΔK_pos : 0 < ΔK := by dsimp only [ΔK]; omega
      have hu_lt : u₁ < u₂ := by
        dsimp only [u₁, u₂]
        have hKlt : (K₁ : ℝ) < (K₂ : ℝ) := by exact_mod_cast hlt
        nlinarith [log2_three_gt_one_28b]
      have hfl_le : ⌊u₁⌋ ≤ ⌊u₂⌋ := Int.floor_mono hu_lt.le
      set ΔS : ℕ := (⌊u₂⌋ - ⌊u₁⌋).toNat
      have hΔS_cast : (ΔS : ℝ) = (⌊u₂⌋ : ℝ) - (⌊u₁⌋ : ℝ) := by
        have h1 : (ΔS : ℤ) = ⌊u₂⌋ - ⌊u₁⌋ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hΔK_cast : (ΔK : ℝ) = (K₂ : ℝ) - (K₁ : ℝ) := by
        rw [Nat.cast_sub hlt.le]
      have hlin_eq : |(ΔS : ℝ) * Real.log 2 - (ΔK : ℝ) * Real.log 3| =
          |Int.fract u₂ - Int.fract u₁| * Real.log 2 := by
        have hinner : (ΔS : ℝ) * Real.log 2 - (ΔK : ℝ) * Real.log 3 =
            -(Int.fract u₂ - Int.fract u₁) * Real.log 2 := by
          rw [hΔS_cast, hΔK_cast]
          unfold Int.fract
          dsimp only [u₁, u₂]
          field_simp [hlog2.ne']
          ring
        rw [hinner, abs_mul, abs_neg, abs_of_pos hlog2]
      have ht13 := two_log_power_bound_nine ΔS ΔK hΔK_pos
      have hbound9 : Real.log (4 / 3) / (ΔK : ℝ) ^ 9 ≤ C' * (β⁻¹) ^ K₁ * Real.log 2 := by
        have hmul_lt := mul_lt_mul_of_pos_right hdiff_lt hlog2
        rw [← hlin_eq] at hmul_lt
        linarith
      have hpow9_ge : (Real.log (4 / 3) / (C' * Real.log 2)) * β ^ K₁ ≤ (ΔK : ℝ) ^ 9 := by
        have hΔK9_pos : (0 : ℝ) < (ΔK : ℝ) ^ 9 := by positivity
        have h1 : Real.log (4 / 3) ≤ C' * (β⁻¹) ^ K₁ * Real.log 2 * (ΔK : ℝ) ^ 9 :=
          (div_le_iff₀ hΔK9_pos).mp hbound9
        have h2 : Real.log (4 / 3) * β ^ K₁ ≤ C' * Real.log 2 * (ΔK : ℝ) ^ 9 := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ β ^ K₁)
          have hcancel : (β⁻¹) ^ K₁ * β ^ K₁ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hβ_pos.ne', one_pow]
          have hrew : C' * (β⁻¹) ^ K₁ * Real.log 2 * (ΔK : ℝ) ^ 9 * β ^ K₁ =
              C' * Real.log 2 * (ΔK : ℝ) ^ 9 * ((β⁻¹) ^ K₁ * β ^ K₁) := by ring
          rw [hrew, hcancel, mul_one] at this
          exact this
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      have hge9 : c_sep * β ^ ((K₁ : ℝ) / 9) ≤ (ΔK : ℝ) := by
        have hlhs_pow9 : (c_sep * β ^ ((K₁ : ℝ) / 9)) ^ 9 =
            (Real.log (4 / 3) / (C' * Real.log 2)) * β ^ K₁ := by
          rw [mul_pow]
          have ha : c_sep ^ 9 = Real.log (4 / 3) / (C' * Real.log 2) := by
            dsimp only [c_sep]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          have hb : (β ^ ((K₁ : ℝ) / 9)) ^ 9 = β ^ K₁ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le,
                show ((K₁ : ℝ) / 9) * (9 : ℕ) = (K₁ : ℝ) by push_cast; ring,
                Real.rpow_natCast]
          rw [ha, hb]
        by_contra hlt'
        push Not at hlt'
        have hlt9 := pow_lt_pow_left₀ hlt' (by positivity) (by decide : 9 ≠ 0)
        linarith
      have hge10 : c_sep * β ^ ((K₁ : ℝ) / 10) ≤ (ΔK : ℝ) := by
        have h10_le_9 : β ^ ((K₁ : ℝ) / 10) ≤ β ^ ((K₁ : ℝ) / 9) :=
          Real.rpow_le_rpow_of_exponent_le hβ.le (by
            have hK1_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg K₁
            linarith)
        exact le_trans (mul_le_mul_of_nonneg_left h10_le_9 hc_sep_pos.le) hge9
      exact ⟨hge9, hge10⟩
    -- Step 4: Arbitrarily long exponentially-growing zero-exception Sturmian windows!
    set c_win : ℝ := c_sep / 6
    have hc_win_pos : 0 < c_win := by positivity
    -- Pick `K₁ ≥ K₀` large enough so `c_sep * β^(K/9) ≥ 12` (giving `((⌊W_real⌋₊ - 2)/3 : ℝ) ≥ c_sep/6 * β^(K/9)`)
    have htend_beta : Tendsto (fun K : ℕ => c_sep * β ^ ((K : ℝ) / 9)) atTop atTop := by
      have hbase_gt1 : 1 < β ^ ((1 : ℝ) / 9) := Real.one_lt_rpow hβ (by norm_num)
      have hgeom : Tendsto (fun K : ℕ => (β ^ ((1 : ℝ) / 9)) ^ K) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hbase_gt1
      have hcongr : (fun K : ℕ => c_sep * β ^ ((K : ℝ) / 9)) =
          fun K : ℕ => c_sep * (β ^ ((1 : ℝ) / 9)) ^ K := by
        ext K
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
        congr 2; ring
      rw [hcongr]
      exact Tendsto.const_mul_atTop hc_sep_pos hgeom
    obtain ⟨K_big, hK_big⟩ := (tendsto_atTop_atTop.mp htend_beta) 12
    refine ⟨hsum, ⟨C', hC'_pos, herr_exp⟩, ⟨c_sep, hc_sep_pos, hsep⟩,
      c_win, hc_win_pos, max K₀ K_big, fun K hK => ?_⟩
    have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hK
    have hK_geBig : K_big ≤ K := le_trans (le_max_right _ _) hK
    set W_real : ℝ := c_sep * β ^ ((K : ℝ) / 9)
    have hW_ge12 : 12 ≤ W_real := hK_big K hK_geBig
    set W : ℕ := ⌊W_real⌋₊
    have hW_le : (W : ℝ) ≤ W_real := Nat.floor_le (by linarith)
    have hW_gt : W_real - 1 < (W : ℝ) := by linarith [Nat.lt_floor_add_one W_real]
    let isBad1 : ℕ → Prop := fun j =>
      Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ) < syrPhaseErr x₀ j
    let isBad2 : ℕ → Prop := fun j =>
      2 - Real.log 3 / Real.log 2 ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
      Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ) <
        2 - Real.log 3 / Real.log 2 + syrPhaseErr x₀ j
    let isBad : ℕ → Prop := fun j => isBad1 j ∨ isBad2 j
    -- At most 2 bad points inside `[K, K + W)`!
    have hno3 : ∀ a b c : ℕ, K ≤ a → a < b → b < c → c < K + W → ¬ (isBad a ∧ isBad b ∧ isBad c) := by
      intro a b c hKa hab hbc hcW ⟨ha, hb, hc⟩
      have hpair_bad : ∀ x y : ℕ, K ≤ x → x < y → y < K + W →
          (isBad1 x ∧ isBad1 y) ∨ (isBad2 x ∧ isBad2 y) → False := by
        intro x y hKx hxy hyW hsame
        have hsep_xy := (hsep x y (by omega) hxy hsame).1
        have hmono : β ^ ((K : ℝ) / 9) ≤ β ^ ((x : ℝ) / 9) :=
          Real.rpow_le_rpow_of_exponent_le hβ.le (by
            have : (K : ℝ) ≤ (x : ℝ) := by exact_mod_cast hKx
            linarith)
        have hW_le_diff : W_real ≤ ((y - x : ℕ) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hmono hc_sep_pos.le) hsep_xy
        have hdiff_lt : ((y - x : ℕ) : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : y - x < W)
        linarith
      rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2 <;> rcases hc with hc1 | hc2
      · exact hpair_bad a b hKa hab (by omega) (Or.inl ⟨ha1, hb1⟩)
      · exact hpair_bad a b hKa hab (by omega) (Or.inl ⟨ha1, hb1⟩)
      · exact hpair_bad a c hKa (by omega) hcW (Or.inl ⟨ha1, hc1⟩)
      · exact hpair_bad b c (by omega) hbc hcW (Or.inr ⟨hb2, hc2⟩)
      · exact hpair_bad b c (by omega) hbc hcW (Or.inl ⟨hb1, hc1⟩)
      · exact hpair_bad a c hKa (by omega) hcW (Or.inr ⟨ha2, hc2⟩)
      · exact hpair_bad a b hKa hab (by omega) (Or.inr ⟨ha2, hb2⟩)
      · exact hpair_bad a b hKa hab (by omega) (Or.inr ⟨ha2, hb2⟩)
    obtain ⟨K', W', hKK', _, hW'_ge, hclean⟩ := exists_clean_subwindow_of_two_bad K W isBad hno3
    have hW'_real9 : c_win * β ^ ((K : ℝ) / 9) ≤ (W' : ℝ) := by
      have hdiv_ge : (W : ℝ) - 5 ≤ 3 * (((W - 2) / 3 : ℕ) : ℝ) := by
        have h1 : W - 2 ≤ 3 * ((W - 2) / 3) + 2 := by omega
        have hW2 : 2 ≤ W := by
          have : (11 : ℝ) < (W : ℝ) := by linarith
          exact_mod_cast (by linarith : (2 : ℝ) ≤ (W : ℝ))
        have h1R : ((W - 2 : ℕ) : ℝ) ≤ 3 * (((W - 2) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
        rw [Nat.cast_sub hW2, Nat.cast_ofNat] at h1R
        linarith
      have hW'_cast : (((W - 2) / 3 : ℕ) : ℝ) ≤ (W' : ℝ) := by exact_mod_cast hW'_ge
      dsimp only [c_win, W_real] at hW_ge12 hW_gt ⊢
      linarith
    have hW'_real10 : c_win * β ^ ((K : ℝ) / 10) ≤ (W' : ℝ) := by
      have h10_le_9 : β ^ ((K : ℝ) / 10) ≤ β ^ ((K : ℝ) / 9) :=
        Real.rpow_le_rpow_of_exponent_le hβ.le (by
          have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          linarith)
      exact le_trans (mul_le_mul_of_nonneg_left h10_le_9 hc_win_pos.le) hW'_real9
    have hbit : ∀ j : ℕ, j < W' → isMsbCarryStep (syrOdd x₀ (K' + j)) = sturmianMsb θ (K' + j) := by
      intro j hj
      have hnc := hclean j hj
      dsimp only [isBad, isBad1, isBad2] at hnc
      push Not at hnc
      exact divergent_sturmian_boundary_lock.1 x₀ hx₀ hdiv hsum (K' + j) hnc.1 (fun h => by linarith [hnc.2 h.1, h.2])
    have hbal : ∀ a b L : ℕ, K' ≤ a → a + L ≤ K' + W' → K' ≤ b → b + L ≤ K' + W' →
        |(syrMsbWindow x₀ a L : ℤ) - (syrMsbWindow x₀ b L : ℤ)| ≤ 1 := by
      intro a b L ha1 ha2 hb1 hb2
      have hwin_eq : ∀ m : ℕ, K' ≤ m → m + L ≤ K' + W' →
          syrMsbWindow x₀ m L =
            ((Finset.range L).filter (fun r => sturmianMsb θ (m + r) = true)).card := by
        intro m hm1 hm2
        unfold syrMsbWindow
        congr 1
        refine Finset.filter_congr fun r hr => ?_
        have hr_lt := Finset.mem_range.mp hr
        have hidx : m + r = K' + ((m - K') + r) := by omega
        rw [hidx, hbit ((m - K') + r) (by omega)]
      rw [hwin_eq a ha1 ha2, hwin_eq b hb1 hb2]
      exact ((divergent_sturmian_boundary_lock.2 θ).2.1 a b L).2
    have hcomp : ∀ L : ℕ, L ≤ W' →
        ((Finset.range (W' + 1 - L)).image
          (fun i => List.ofFn (fun r : Fin L =>
            isMsbCarryStep (syrOdd x₀ (K' + i + r.1))))).card ≤ L + 1 := by
      intro L hL
      have himg_eq :
          (Finset.range (W' + 1 - L)).image
            (fun i => List.ofFn (fun r : Fin L => isMsbCarryStep (syrOdd x₀ (K' + i + r.1)))) =
          (Finset.range (W' + 1 - L)).image
            (fun i => List.ofFn (fun r : Fin L => sturmianMsb θ (K' + i + r.1))) := by
        refine Finset.image_congr fun i hi => ?_
        have hi_lt := Finset.mem_range.mp hi
        refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
        simp only [List.length_ofFn] at hr1
        simp only [List.getElem_ofFn]
        rw [show K' + i + r = K' + (i + r) by omega, hbit (i + r) (by omega)]
      rw [himg_eq]
      exact (divergent_sturmian_boundary_lock.2 θ).2.2 K' (W' + 1 - L) L
    exact ⟨K', W', hKK', hW'_real9, hW'_real10, hbit, hbal, hcomp⟩

/-! ### 1.4 Elementary Telescoping Equidistribution & Exact Benford Leading-Bit Law -/

/-- Exact telescoping discrepancy bound for `[1 - γ_m, 1)` where `γ_m = Int.fract (m * α)`. -/
private theorem rotation_tail_interval_count_bound (α ϕ : ℝ) (m N : ℕ) :
    let γ := Int.fract ((m : ℝ) * α)
    |((((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℝ)) -
      (N : ℝ) * γ| ≤ (m : ℝ) := by
  dsimp only
  set γ : ℝ := Int.fract ((m : ℝ) * α)
  -- Step 1: Indicator = `⌊(k + m) α + ϕ⌋ - ⌊k α + ϕ⌋ - ⌊m α⌋`
  have hind : ∀ k : ℕ,
      (if 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ) then (1 : ℤ) else 0) =
        ⌊((k + m : ℕ) : ℝ) * α + ϕ⌋ - ⌊(k : ℝ) * α + ϕ⌋ - ⌊(m : ℝ) * α⌋ := by
    intro k
    set u : ℝ := (k : ℝ) * α + ϕ
    have hu_add : ((k + m : ℕ) : ℝ) * α + ϕ =
        (Int.fract u + γ) + ((⌊u⌋ + ⌊(m : ℝ) * α⌋ : ℤ) : ℝ) := by
      dsimp only [u, γ]; unfold Int.fract; push_cast; ring
    rw [hu_add, Int.floor_add_intCast]
    have h1 := Int.fract_nonneg u
    have h2 := Int.fract_lt_one u
    have h3 := Int.fract_nonneg ((m : ℝ) * α)
    have h4 := Int.fract_lt_one ((m : ℝ) * α)
    by_cases h : 1 - γ ≤ Int.fract u
    · have hfl : ⌊Int.fract u + γ⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), hfl]; ring
    · push Not at h
      have hfl : ⌊Int.fract u + γ⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp (not_le.mpr h)), hfl]; ring
  -- Step 2: Telescoping identity `∑_{k < N} (f (k + m) - f k) = ∑_{j < m} (f (N + j) - f j)`
  have htel : ∀ f : ℕ → ℤ,
      ∑ k ∈ Finset.range N, (f (k + m) - f k) = ∑ j ∈ Finset.range m, (f (N + j) - f j) := by
    intro f
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      cases m with
      | zero => simp
      | succ m' =>
        have hL : ∑ j ∈ Finset.range (m' + 1), (f (N + j) - f j) + (f (N + (m' + 1)) - f N) =
            ∑ j ∈ Finset.range m', (f (N + (j + 1)) - f (j + 1)) +
              (f (N + (m' + 1)) - f 0) := by
          rw [Finset.sum_range_succ']
          simp only [add_zero]
          ring
        have hR : ∑ j ∈ Finset.range (m' + 1), (f (N + 1 + j) - f j) =
            ∑ j ∈ Finset.range m', (f (N + (j + 1)) - f (j + 1)) +
              (f (N + (m' + 1)) - f 0) := by
          rw [Finset.sum_range_succ]
          have hcongr : ∑ j ∈ Finset.range m', (f (N + 1 + j) - f j) =
              (∑ j ∈ Finset.range m', f (N + (j + 1))) - (∑ j ∈ Finset.range m', f j) := by
            rw [Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by congr 1; omega
          have hshift : ∑ j ∈ Finset.range m', f (j + 1) + f 0 =
              (∑ j ∈ Finset.range m', f j) + f m' := by
            have := Finset.sum_range_succ' f m'
            have h2 := Finset.sum_range_succ f m'
            linarith
          have hcongr2 : ∑ j ∈ Finset.range m', (f (N + (j + 1)) - f (j + 1)) =
              (∑ j ∈ Finset.range m', f (N + (j + 1))) - (∑ j ∈ Finset.range m', f (j + 1)) := by
            rw [Finset.sum_sub_distrib]
          rw [hcongr, hcongr2, show N + 1 + m' = N + (m' + 1) by omega]
          linarith
        rw [hL, hR]
  -- Step 3: Sum indicator over `Finset.range N`
  have hsum_card :
      (((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℤ) =
        (∑ j ∈ Finset.range m,
          (⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ - ⌊(j : ℝ) * α + ϕ⌋)) -
          (N : ℤ) * ⌊(m : ℝ) * α⌋ := by
    have hc : (((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℤ) =
        ∑ k ∈ Finset.range N, if 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ) then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
    rw [hc]
    have hcongr : ∑ k ∈ Finset.range N, (if 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ) then (1 : ℤ) else 0) =
        (∑ k ∈ Finset.range N, (⌊((k + m : ℕ) : ℝ) * α + ϕ⌋ - ⌊(k : ℝ) * α + ϕ⌋)) -
          ∑ _k ∈ Finset.range N, ⌊(m : ℝ) * α⌋ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => hind k
    rw [hcongr, htel (fun n => ⌊(n : ℝ) * α + ϕ⌋)]
    simp
  have hcardR :
      (((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℝ) -
        (N : ℝ) * γ =
      ∑ j ∈ Finset.range m,
        (((⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ : ℝ) - (⌊(j : ℝ) * α + ϕ⌋ : ℝ)) - (N : ℝ) * α) := by
    have hcR : (((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℝ) =
        (∑ j ∈ Finset.range m, ((⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ : ℝ) - (⌊(j : ℝ) * α + ϕ⌋ : ℝ))) -
          (N : ℝ) * (⌊(m : ℝ) * α⌋ : ℝ) := by
      exact_mod_cast hsum_card
    rw [hcR]
    have hrhs : ∑ j ∈ Finset.range m,
          (((⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ : ℝ) - (⌊(j : ℝ) * α + ϕ⌋ : ℝ)) - (N : ℝ) * α) =
        (∑ j ∈ Finset.range m, ((⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ : ℝ) - (⌊(j : ℝ) * α + ϕ⌋ : ℝ))) -
          (m : ℝ) * ((N : ℝ) * α) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hrhs]
    dsimp only [γ]; unfold Int.fract; ring
  rw [hcardR]
  have hterm_abs : ∀ j : ℕ,
      |(((⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ : ℝ) - (⌊(j : ℝ) * α + ϕ⌋ : ℝ)) - (N : ℝ) * α)| ≤ 1 := by
    intro j
    have h1 := Int.floor_le (((N + j : ℕ) : ℝ) * α + ϕ)
    have h2 := Int.lt_floor_add_one (((N + j : ℕ) : ℝ) * α + ϕ)
    have h3 := Int.floor_le ((j : ℝ) * α + ϕ)
    have h4 := Int.lt_floor_add_one ((j : ℝ) * α + ϕ)
    have hadd : ((N + j : ℕ) : ℝ) * α + ϕ = (j : ℝ) * α + ϕ + (N : ℝ) * α := by push_cast; ring
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  calc |∑ j ∈ Finset.range m,
          (((⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ : ℝ) - (⌊(j : ℝ) * α + ϕ⌋ : ℝ)) - (N : ℝ) * α)|
      ≤ ∑ j ∈ Finset.range m,
          |(((⌊((N + j : ℕ) : ℝ) * α + ϕ⌋ : ℝ) - (⌊(j : ℝ) * α + ϕ⌋ : ℝ)) - (N : ℝ) * α)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => hterm_abs j
    _ = (m : ℝ) := by simp

/-- Shift equivalence: for `0 ≤ c` and `c + γ ≤ 1`, `fract u ∈ [c, c + γ) ↔ 1 - γ ≤ fract (u + (1 - c - γ))`. -/
private theorem fract_mem_Ico_iff_shift (u c γ : ℝ) (hc : 0 ≤ c) (hγ : 0 ≤ γ) (hcγ : c + γ ≤ 1) :
    (c ≤ Int.fract u ∧ Int.fract u < c + γ) ↔
      1 - γ ≤ Int.fract (u + (1 - c - γ)) := by
  set x : ℝ := Int.fract u
  set s : ℝ := 1 - c - γ
  have hx0 : 0 ≤ x := Int.fract_nonneg u
  have hx1 : x < 1 := Int.fract_lt_one u
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hrew : Int.fract (u + s) = Int.fract (x + s) := by
    have : u + s = (x + s) + (⌊u⌋ : ℝ) := by dsimp only [x]; unfold Int.fract; ring
    rw [this, Int.fract_add_intCast]
  rw [hrew]
  constructor
  · rintro ⟨h1, h2⟩
    have hxs0 : 0 ≤ x + s := by dsimp only [s]; linarith
    have hxs1 : x + s < 1 := by dsimp only [s]; linarith
    rw [Int.fract_eq_self.mpr ⟨hxs0, hxs1⟩]
    dsimp only [s]; linarith
  · intro h
    by_cases hlt1 : x + s < 1
    · rw [Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩] at h
      dsimp only [s] at h hlt1
      exact ⟨by linarith, by linarith⟩
    · push Not at hlt1
      have hxs2 : x + s < 2 := by linarith
      have hfr : Int.fract (x + s) = x + s - 1 := by
        have hrew2 : x + s = (x + s - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [hrew2]
        rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr] at h
      dsimp only [s] at h
      linarith

/-- Kronecker density of `m * log₂ 3 mod 1` in `(0, 1)` directly from T14C `kronecker_small_pos_linear_comb`. -/
private theorem kronecker_fract_log2_three_dense {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ a < Int.fract ((m : ℝ) * (Real.log 3 / Real.log 2)) ∧
      Int.fract ((m : ℝ) * (Real.log 3 / Real.log 2)) < b := by
  obtain ⟨a₀, b₀, ha₀, _, hpos, hlt⟩ :=
    kronecker_small_pos_linear_comb multIndep_three_two_28b (sub_pos.mpr hab)
  norm_num at hpos hlt
  set δ : ℝ := (a₀ : ℝ) * (Real.log 3 / Real.log 2) - (b₀ : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < b - a := by dsimp only [δ]; linarith
  set t : ℕ := ⌊a / δ⌋₊ + 1
  have ht1 : 1 ≤ t := by omega
  have ht_gt : a / δ < (t : ℝ) := by
    simpa [t, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a / δ)
  have ht_le : (t : ℝ) ≤ a / δ + 1 := by
    have hfl := Nat.floor_le (div_nonneg ha hδ_pos.le)
    simpa [t, Nat.cast_add, Nat.cast_one] using add_le_add_right hfl 1
  have htδ_gt : a < (t : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp ht_gt
  have htδ_lt : (t : ℝ) * δ < b := by
    have h1 : (t : ℝ) * δ ≤ a + δ := by
      have := mul_le_mul_of_nonneg_right ht_le hδ_pos.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hδ_pos.ne'] at this
      exact this
    linarith
  have hfr_eq : Int.fract (((t * a₀ : ℕ) : ℝ) * (Real.log 3 / Real.log 2)) = (t : ℝ) * δ := by
    have hrew : ((t * a₀ : ℕ) : ℝ) * (Real.log 3 / Real.log 2) =
        (t : ℝ) * δ + (((t * b₀ : ℕ) : ℤ) : ℝ) := by
      dsimp only [δ]; push_cast; ring
    rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨t * a₀, Nat.mul_pos ht1 ha₀, by rw [hfr_eq]; exact htδ_gt, by rw [hfr_eq]; exact htδ_lt⟩

/-- **Exact Weyl Equidistribution of `k * log₂ 3 + θ mod 1`** for any `[u, v) ⊆ [0, 1)` (pure telescoping!). -/
private theorem log2_three_rotation_equidist (θ u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun k : ℕ =>
        u ≤ Int.fract ((k : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
        Int.fract ((k : ℝ) * (Real.log 3 / Real.log 2) + θ) < v)).card : ℝ) / (N : ℝ))
      atTop (nhds (v - u)) := by
  set α : ℝ := Real.log 3 / Real.log 2
  -- Trivial full-interval case `u = 0 ∧ v = 1`
  by_cases hfull : u = 0 ∧ v = 1
  · rcases hfull with ⟨rfl, rfl⟩
    have hev : ∀ N : ℕ, 1 ≤ N →
        (((Finset.range N).filter (fun k : ℕ =>
          (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < 1)).card : ℝ) / (N : ℝ) =
          1 - 0 := by
      intro N hN
      have hfilt : (Finset.range N).filter (fun k : ℕ =>
          (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < 1) = Finset.range N := by
        rw [Finset.filter_eq_self]
        intro k _; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      rw [hfilt, Finset.card_range, sub_zero]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact div_self hNpos.ne'
    exact tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN using (hev N hN).symm)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower sandwich: pick m₁ with max 0 (v - u - ε/2) < γ₁ < v - u
  set lo_target : ℝ := max 0 (v - u - ε / 2)
  have hlo_lt : lo_target < v - u := max_lt (by linarith) (by linarith)
  obtain ⟨m₁, _, hγ1_gt, hγ1_lt⟩ :=
    kronecker_fract_log2_three_dense (le_max_left 0 _) hlo_lt (by linarith)
  set γ₁ : ℝ := Int.fract ((m₁ : ℝ) * α)
  set ϕ₁ : ℝ := θ + (1 - u - γ₁)
  have hlo_sub : ∀ k : ℕ, 1 - γ₁ ≤ Int.fract ((k : ℝ) * α + ϕ₁) →
      u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v := by
    intro k hk
    have huc : u + γ₁ ≤ 1 := by linarith
    have hmem := (fract_mem_Ico_iff_shift ((k : ℝ) * α + θ) u γ₁ hu (Int.fract_nonneg _) huc).mpr
      (by simpa [ϕ₁, add_assoc] using hk)
    exact ⟨hmem.1, lt_trans hmem.2 (by linarith)⟩
  -- Upper sandwich: handle `v < 1` vs `v = 1 ∧ 0 < u` cleanly
  have hupper_exist : ∃ m₂ : ℕ, ∃ ϕ₂ : ℝ,
      let γ₂ := Int.fract ((m₂ : ℝ) * α)
      γ₂ < v - u + ε / 2 ∧
      ∀ k : ℕ, (u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v) →
        1 - γ₂ ≤ Int.fract ((k : ℝ) * α + ϕ₂) := by
    by_cases hv1 : v < 1
    · set hi_target : ℝ := min (1 - u) (v - u + ε / 2)
      have hhi_gt : v - u < hi_target := lt_min (by linarith) (by linarith)
      obtain ⟨m₂, _, hγ2_gt, hγ2_lt⟩ :=
        kronecker_fract_log2_three_dense (by linarith : 0 ≤ v - u) hhi_gt
          (le_trans (min_le_left _ _) (by linarith))
      set γ₂ : ℝ := Int.fract ((m₂ : ℝ) * α)
      refine ⟨m₂, θ + (1 - u - γ₂), lt_of_lt_of_le hγ2_lt (min_le_right _ _), fun k hk => ?_⟩
      have huc : u + γ₂ ≤ 1 := by
        have := le_trans hγ2_lt.le (min_le_left _ _); linarith
      rw [← add_assoc]
      exact (fract_mem_Ico_iff_shift _ u γ₂ hu (Int.fract_nonneg _) huc).mp
        ⟨hk.1, lt_trans hk.2 (by linarith)⟩
    · have hv_eq : v = 1 := by linarith
      have hu_pos : 0 < u := by
        rcases eq_or_lt_of_le hu with rfl | hpos
        · exact absurd ⟨rfl, hv_eq⟩ hfull
        · exact hpos
      set hi_target : ℝ := min 1 (1 - u + ε / 2)
      have hhi_gt : 1 - u < hi_target := lt_min (by linarith) (by linarith)
      obtain ⟨m₂, _, hγ2_gt, hγ2_lt⟩ :=
        kronecker_fract_log2_three_dense (by linarith : 0 ≤ 1 - u) hhi_gt (min_le_left _ _)
      refine ⟨m₂, θ, by rw [hv_eq]; exact lt_of_lt_of_le hγ2_lt (min_le_right _ _), fun k hk => ?_⟩
      linarith [hk.1]
  obtain ⟨m₂, ϕ₂, hγ2_lt, hhi_sub⟩ := hupper_exist
  set γ₂ : ℝ := Int.fract ((m₂ : ℝ) * α)
  -- Choose N₀ so that max(m₁, m₂) / N < ε / 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max (m₁ : ℝ) (m₂ : ℝ)) / (ε / 2))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt : (max (m₁ : ℝ) (m₂ : ℝ)) / (ε / 2) < (N : ℝ) := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith
  have hm_div : max (m₁ : ℝ) (m₂ : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hN_gt
    linarith
  have hm1_div : (m₁ : ℝ) / (N : ℝ) < ε / 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le) hm_div
  have hm2_div : (m₂ : ℝ) / (N : ℝ) < ε / 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right _ _) hNpos.le) hm_div
  have hcard_lo : (((Finset.range N).filter (fun k : ℕ => 1 - γ₁ ≤ Int.fract ((k : ℝ) * α + ϕ₁))).card : ℝ) ≤
      (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hlo_sub k hk.2⟩
  have hcard_hi : (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) ≤
      (((Finset.range N).filter (fun k : ℕ => 1 - γ₂ ≤ Int.fract ((k : ℝ) * α + ϕ₂))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hhi_sub k hk.2⟩
  have hb1 := rotation_tail_interval_count_bound α ϕ₁ m₁ N
  have hb2 := rotation_tail_interval_count_bound α ϕ₂ m₂ N
  rw [abs_le] at hb1 hb2
  have hlo_bound : γ₁ - (m₁ : ℝ) / (N : ℝ) ≤
      (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) / (N : ℝ) := by
    have h1 : (N : ℝ) * γ₁ - (m₁ : ℝ) ≤
        (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) := by
      linarith [hb1.1]
    have h2 := div_le_div_of_nonneg_right h1 hNpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hNpos.ne'] at h2
    exact h2
  have hhi_bound :
      (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) / (N : ℝ) ≤
      γ₂ + (m₂ : ℝ) / (N : ℝ) := by
    have h1 : (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) ≤
        (N : ℝ) * γ₂ + (m₂ : ℝ) := by
      linarith [hb2.2]
    have h2 := div_le_div_of_nonneg_right h1 hNpos.le
    rw [add_div, mul_div_cancel_left₀ _ hNpos.ne'] at h2
    exact h2
  have hγ1_lo : v - u - ε / 2 < γ₁ := lt_of_le_of_lt (le_max_right _ _) hγ1_gt
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Bounded-gap syndeticity of `k * log₂ 3 + θ mod 1` hitting ANY nonempty open interval `(u, v) ⊆ (0, 1)`. -/
private theorem log2_three_rotation_syndetic (θ u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ G : ℕ, 0 < G ∧ ∀ K : ℕ, ∃ j : ℕ, j < G ∧
      u < Int.fract (((K + j : ℕ) : ℝ) * (Real.log 3 / Real.log 2) + θ) ∧
      Int.fract (((K + j : ℕ) : ℝ) * (Real.log 3 / Real.log 2) + θ) < v := by
  set α : ℝ := Real.log 3 / Real.log 2
  obtain ⟨a, b, ha, _, hδ_pos0, hδ_lt0⟩ :=
    kronecker_small_pos_linear_comb multIndep_three_two_28b (show 0 < (v - u) / 2 by linarith)
  norm_num at hδ_pos0 hδ_lt0
  set δ : ℝ := (a : ℝ) * α - (b : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ, α]; linarith
  have hδ_lt : δ < (v - u) / 2 := by dsimp only [δ, α]; linarith
  set M : ℕ := ⌊1 / δ⌋₊ + 2
  refine ⟨M * a, Nat.mul_pos (by omega) ha, fun K => ?_⟩
  set x₀ : ℝ := Int.fract ((K : ℝ) * α + θ)
  have hx0_nn : 0 ≤ x₀ := Int.fract_nonneg _
  have hx0_lt : x₀ < 1 := Int.fract_lt_one _
  -- Distance forward on the circle `[0, 1)` from `x₀` to `(u + v) / 2`
  set target : ℝ := if x₀ ≤ u then u else u + 1
  have hdist_nn : 0 ≤ target - x₀ := by dsimp only [target]; split_ifs <;> linarith
  have hdist_le1 : target - x₀ ≤ 1 := by dsimp only [target]; split_ifs <;> linarith
  set t : ℕ := ⌊(target - x₀) / δ⌋₊ + 1
  have ht_lt_M : t < M := by
    have hfl_le : (⌊(target - x₀) / δ⌋₊ : ℝ) ≤ (target - x₀) / δ :=
      Nat.floor_le (div_nonneg hdist_nn hδ_pos.le)
    have hdiv_le : (target - x₀) / δ ≤ 1 / δ := div_le_div_of_nonneg_right hdist_le1 hδ_pos.le
    have h1 : (⌊(target - x₀) / δ⌋₊ : ℝ) < (⌊1 / δ⌋₊ : ℝ) + 1 :=
      lt_of_le_of_lt (le_trans hfl_le hdiv_le) (Nat.lt_floor_add_one (1 / δ))
    have hnat : ⌊(target - x₀) / δ⌋₊ < ⌊1 / δ⌋₊ + 1 := by exact_mod_cast h1
    dsimp only [t, M]; omega
  have ht_gt : (target - x₀) / δ < (t : ℝ) := by
    simpa [t, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((target - x₀) / δ)
  have ht_le : (t : ℝ) ≤ (target - x₀) / δ + 1 := by
    have hfl := Nat.floor_le (div_nonneg hdist_nn hδ_pos.le)
    simpa [t, Nat.cast_add, Nat.cast_one] using add_le_add_right hfl 1
  have htδ_gt : target - x₀ < (t : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp ht_gt
  have htδ_lt : (t : ℝ) * δ < target - x₀ + (v - u) / 2 := by
    have h1 : (t : ℝ) * δ ≤ (target - x₀) + δ := by
      have := mul_le_mul_of_nonneg_right ht_le hδ_pos.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hδ_pos.ne'] at this
      exact this
    linarith
  refine ⟨t * a, Nat.mul_lt_mul_of_pos_right ht_lt_M ha, ?_⟩
  have hfr_eq : Int.fract (((K + t * a : ℕ) : ℝ) * α + θ) = Int.fract (x₀ + (t : ℝ) * δ) := by
    have hrew : ((K + t * a : ℕ) : ℝ) * α + θ =
        (x₀ + (t : ℝ) * δ) + ((⌊(K : ℝ) * α + θ⌋ + (t * b : ℕ) : ℤ) : ℝ) := by
      dsimp only [x₀, δ]; unfold Int.fract; push_cast; ring
    rw [hrew, Int.fract_add_intCast]
  rw [hfr_eq]
  dsimp only [target] at htδ_gt htδ_lt
  split_ifs at htδ_gt htδ_lt with hx_le
  · have hlo : u < x₀ + (t : ℝ) * δ := by linarith
    have hhi : x₀ + (t : ℝ) * δ < v := by linarith
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hlo, hhi⟩
  · have hlo : u < x₀ + (t : ℝ) * δ - 1 := by linarith
    have hhi : x₀ + (t : ℝ) * δ - 1 < v := by linarith
    have hrew2 : x₀ + (t : ℝ) * δ = (x₀ + (t : ℝ) * δ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [hrew2, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hlo, hhi⟩

/-- Exact log-phase characterization of leading `b`-bit binary prefix `w ∈ [2^{b-1}, 2^b)`. -/
private theorem hasLeadingPrefix_iff_fract_log2 {x b w : ℕ} (hx : 0 < x) (hb : 1 ≤ b)
    (hw_lo : 2 ^ (b - 1) ≤ w) (_hw_hi : w < 2 ^ b) (hbl : b ≤ bitLen x) :
    hasLeadingPrefix x b w = true ↔
      Real.log ((w : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2 ≤
        Int.fract (Real.log (x : ℝ) / Real.log 2) ∧
      Int.fract (Real.log (x : ℝ) / Real.log 2) <
        Real.log (((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos_28b
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw_lo
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have hbl1 : 1 ≤ bitLen x := bitLen_pos hx
  have hlo_x : (2 : ℝ) ^ (bitLen x - 1) ≤ (x : ℝ) := by exact_mod_cast two_pow_bitLen_sub_one_le hx
  have hhi_x : (x : ℝ) < (2 : ℝ) ^ (bitLen x) := by exact_mod_cast lt_two_pow_bitLen hx
  have hfr_x : Int.fract (Real.log (x : ℝ) / Real.log 2) =
      Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) := by
    have hlog_lo : ((bitLen x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; have := Real.log_le_log (by positivity) hlo_x; rwa [Real.log_pow] at this
    have hlog_hi : Real.log (x : ℝ) / Real.log 2 < (bitLen x : ℝ) := by
      rw [div_lt_iff₀ hlog2]; have := Real.log_lt_log hxR hhi_x; rwa [Real.log_pow] at this
    have hcast : ((bitLen x - 1 : ℕ) : ℝ) + 1 = (bitLen x : ℝ) := by
      rw [Nat.cast_sub hbl1, Nat.cast_one]; ring
    have hrew : Real.log (x : ℝ) / Real.log 2 =
        (Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ)) + (((bitLen x - 1 : ℕ) : ℤ) : ℝ) := by
      push_cast; ring
    conv_lhs => rw [hrew]
    rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  rw [hfr_x]
  unfold hasLeadingPrefix
  simp only [decide_eq_true_eq, hbl, true_and]
  have hpow_pos : 0 < 2 ^ (bitLen x - b) := Nat.two_pow_pos _
  have hdiv_iff : x / 2 ^ (bitLen x - b) = w ↔
      w * 2 ^ (bitLen x - b) ≤ x ∧ x < (w + 1) * 2 ^ (bitLen x - b) := by
    constructor
    · intro heq
      have hdm := Nat.div_add_mod x (2 ^ (bitLen x - b))
      have hmod := Nat.mod_lt x hpow_pos
      rw [heq, mul_comm] at hdm
      exact ⟨by omega, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv_iff]
  have hexp_eq : (bitLen x - 1 : ℕ) = (b - 1) + (bitLen x - b) := by omega
  have h2split : (2 : ℝ) ^ (bitLen x - 1) = (2 : ℝ) ^ (b - 1) * (2 : ℝ) ^ (bitLen x - b) := by
    rw [hexp_eq, pow_add]
  have hcast_exp : ((bitLen x - 1 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) + ((bitLen x - b : ℕ) : ℝ) := by
    exact_mod_cast hexp_eq
  constructor
  · rintro ⟨h1, h2⟩
    have h1R : (w : ℝ) * (2 : ℝ) ^ (bitLen x - b) ≤ (x : ℝ) := by exact_mod_cast h1
    have h2R : (x : ℝ) < ((w + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (bitLen x - b) := by exact_mod_cast h2
    have hl1 := Real.log_le_log (by positivity) h1R
    have hl2 := Real.log_lt_log hxR h2R
    rw [Real.log_mul hwR.ne' (by positivity), Real.log_pow] at hl1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl2
    rw [Real.log_div hwR.ne' (by positivity), Real.log_pow, sub_div, mul_div_cancel_right₀ _ hlog2.ne']
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, sub_div, mul_div_cancel_right₀ _ hlog2.ne']
    have hd1 := div_le_div_of_nonneg_right hl1 hlog2.le
    have hd2 := div_lt_div_of_pos_right hl2 hlog2
    rw [add_div, mul_div_cancel_right₀ _ hlog2.ne'] at hd1 hd2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [Real.log_div hwR.ne' (by positivity), Real.log_pow, sub_div, mul_div_cancel_right₀ _ hlog2.ne'] at h1
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, sub_div, mul_div_cancel_right₀ _ hlog2.ne'] at h2
    have hl1 : Real.log ((w : ℝ) * (2 : ℝ) ^ (bitLen x - b)) ≤ Real.log (x : ℝ) := by
      rw [Real.log_mul hwR.ne' (by positivity), Real.log_pow]
      have hm := mul_le_mul_of_nonneg_right h1 hlog2.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hlog2.ne', div_mul_cancel₀ _ hlog2.ne'] at hm
      nlinarith
    have hl2 : Real.log (x : ℝ) < Real.log (((w + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (bitLen x - b)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hm := mul_lt_mul_of_pos_right h2 hlog2
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hlog2.ne', div_mul_cancel₀ _ hlog2.ne'] at hm
      nlinarith
    have h1R : (w : ℝ) * (2 : ℝ) ^ (bitLen x - b) ≤ (x : ℝ) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (w : ℝ) * (2 : ℝ) ^ (bitLen x - b)),
          ← Real.exp_log hxR]
      exact Real.exp_le_exp.mpr hl1
    have h2R : (x : ℝ) < ((w + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (bitLen x - b) := by
      rw [← Real.exp_log hxR,
          ← Real.exp_log (by positivity : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (bitLen x - b))]
      exact Real.exp_lt_exp.mpr hl2
    exact ⟨by exact_mod_cast h1R, by exact_mod_cast h2R⟩

/-- **Pillar 1.4 Flagship — Exact Benford Leading-Bit Law & Bounded-Gap Syndeticity (`divergent_benford_leading_prefix_law_and_syndeticity`):**
On EVERY odd divergent orbit `x₀` with `c_∞ < ∞` (`Summable (syrTerm x₀)`), for EVERY bit-length
`b ≥ 1` and EVERY leading `b`-bit binary prefix `w ∈ [2^{b-1}, 2^b)`:
1. **Bounded-Gap Syndeticity:** `∃ K₁ G, 0 < G ∧ ∀ K ≥ K₁, ∃ j < G, hasLeadingPrefix (syrOdd x₀ (K + j)) b w = true`;
2. **EXACT Benford Leading-Bit Asymptotic Density `log₂(1 + 1 / w)`:**
   `Tendsto (fun N => (benfordCount x₀ b w N : ℝ) / N) atTop (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))`;
3. **Forced Arbitrarily Long Leading `111...1₂` Carry Chains:** For EVERY `b ≥ 2`, taking `w = 2^b - 1`,
   `syrOdd x₀ K` starts with `b` consecutive leading `1`-bits AND triggers an MSB-carry step with
   `oddCarry ≥ 3` syndetically, with exact Benford density `log₂(1 + 1 / (2^b - 1))`! -/
theorem divergent_benford_leading_prefix_law_and_syndeticity {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) (hsum : Summable (syrTerm x₀)) :
    (∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
      (∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
        hasLeadingPrefix (syrOdd x₀ (K + j)) b w = true) ∧
      Tendsto (fun N : ℕ => (benfordCount x₀ b w N : ℝ) / (N : ℝ)) atTop
        (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) ∧
    (∀ b : ℕ, 2 ≤ b →
      (∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
        hasLeadingPrefix (syrOdd x₀ (K + j)) b (2 ^ b - 1) = true ∧
        isMsbCarryStep (syrOdd x₀ (K + j)) = true ∧
        3 ≤ oddCarry (syrOdd x₀ (K + j))) ∧
      Tendsto (fun N : ℕ => (benfordCount x₀ b (2 ^ b - 1) N : ℝ) / (N : ℝ)) atTop
        (nhds (Real.log (1 + 1 / ((2 ^ b - 1 : ℕ) : ℝ)) / Real.log 2))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos_28b
  set α : ℝ := Real.log 3 / Real.log 2
  set θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
  have hp3 := divergent_log_phase_and_msb_carry_iff.2.2 x₀ hx₀ hsum
  have hescape := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1
  have hmain : ∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
      (∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
        hasLeadingPrefix (syrOdd x₀ (K + j)) b w = true) ∧
      Tendsto (fun N : ℕ => (benfordCount x₀ b w N : ℝ) / (N : ℝ)) atTop
        (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2)) := by
    intro b w hb hw_lo hw_hi
    have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw_lo
    have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    set u : ℝ := Real.log ((w : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2
    set v : ℝ := Real.log (((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2
    have hu_nn : 0 ≤ u := by
      dsimp only [u]
      apply div_nonneg _ hlog2.le
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      exact_mod_cast hw_lo
    have hv_le1 : v ≤ 1 := by
      dsimp only [v]
      rw [div_le_one hlog2]
      have hle : ((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hpow : 2 * 2 ^ (b - 1) = 2 ^ b := by rw [← pow_succ', Nat.sub_add_cancel hb]
        have hnat : w + 1 ≤ 2 * 2 ^ (b - 1) := by omega
        exact_mod_cast hnat
      exact Real.log_le_log (by positivity) hle
    have hvu_eq : v - u = Real.log (1 + 1 / (w : ℝ)) / Real.log 2 := by
      dsimp only [u, v]
      rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2
      push_cast
      field_simp [hwR.ne']
    have huv : u < v := by
      rw [← sub_pos, hvu_eq]
      have hpos_inv : (0 : ℝ) < 1 / (w : ℝ) := by positivity
      exact div_pos (Real.log_pos (by linarith)) hlog2
    -- Eventually `bitLen (syrOdd x₀ K) ≥ b`
    obtain ⟨K_bl, hK_bl⟩ := hescape (2 ^ b)
    have hbl_ge : ∀ K : ℕ, K_bl ≤ K → b ≤ bitLen (syrOdd x₀ K) := by
      intro K hK
      have hgt := hK_bl K hK
      have hlt := lt_two_pow_bitLen (syrOdd_pos_28b hx₀ K)
      have hpow_lt : 2 ^ b < 2 ^ bitLen (syrOdd x₀ K) := lt_trans hgt hlt
      exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt).le
    -- Bridge: for `K ≥ K_bl` with `syrPhaseErr x₀ K < δ`,
    -- `fract(K*α + θ) ∈ [u + δ, v)` ⇒ `hasLeadingPrefix (syrOdd x₀ K) b w = true`
    have hhit_of_inner : ∀ (δ : ℝ) (K : ℕ), K_bl ≤ K → syrPhaseErr x₀ K < δ →
        u + δ ≤ Int.fract ((K : ℝ) * α + θ) → Int.fract ((K : ℝ) * α + θ) < v →
        hasLeadingPrefix (syrOdd x₀ K) b w = true := by
      intro δ K hK herr h1 h2
      rw [hasLeadingPrefix_iff_fract_log2 (syrOdd_pos_28b hx₀ K) hb hw_lo hw_hi (hbl_ge K hK)]
      have hphase := (hp3.1 K).1
      have herr_pos := (hp3.1 K).2.1
      have hlog_eq : Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
          (((K : ℝ) * α + θ) - syrPhaseErr x₀ K) - ((syrValSum x₀ K : ℤ) : ℝ) := by
        dsimp only [α, θ]; push_cast; linarith
      have hfr_eq : Int.fract (Real.log (syrOdd x₀ K : ℝ) / Real.log 2) =
          Int.fract ((K : ℝ) * α + θ) - syrPhaseErr x₀ K := by
        rw [hlog_eq, fract_sub_int_28b, fract_eq_sub_of_mem_28b herr_pos.le (by linarith)]
      rw [hfr_eq]
      exact ⟨by linarith, by linarith⟩
    -- Part 1: Bounded-gap syndeticity!
    have hsynd : ∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
        hasLeadingPrefix (syrOdd x₀ (K + j)) b w = true := by
      set δ : ℝ := (v - u) / 2
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨K_err, hK_err⟩ := (Metric.tendsto_atTop.mp hp3.2) δ hδ_pos
      obtain ⟨G, hG, hsyn⟩ := log2_three_rotation_syndetic θ (u + δ) v (by linarith) (by dsimp only [δ]; linarith) hv_le1
      refine ⟨max K_bl K_err, G, hG, fun K hK => ?_⟩
      obtain ⟨j, hj, h1, h2⟩ := hsyn K
      refine ⟨j, hj, hhit_of_inner δ (K + j) (by have := le_max_left K_bl K_err; omega) ?_ h1.le h2⟩
      have hd := hK_err (K + j) (by have := le_max_right K_bl K_err; omega)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hp3.1 (K + j)).2.1] at hd
      exact hd
    -- Part 2: Exact Benford density `v - u = log₂(1 + 1 / w)`!
    have hben : Tendsto (fun N : ℕ => (benfordCount x₀ b w N : ℝ) / (N : ℝ)) atTop
        (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2)) := by
      rw [← hvu_eq, Metric.tendsto_atTop]
      intro ε hε
      set δ : ℝ := min ((v - u) / 4) (min (ε / 4) (1 / 4))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
      have hδ_le_vu : δ ≤ (v - u) / 4 := min_le_left _ _
      have hδ_le_ε : δ ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_le_q : δ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      obtain ⟨K_err, hK_err⟩ := (Metric.tendsto_atTop.mp hp3.2) δ hδ_pos
      set K₁ : ℕ := max K_bl K_err
      have herr_lt : ∀ K : ℕ, K₁ ≤ K → syrPhaseErr x₀ K < δ := by
        intro K hK
        have hd := hK_err K (le_trans (le_max_right _ _) hK)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hp3.1 K).2.1] at hd
        exact hd
      -- Lower equidistribution on `[u + δ, v)`
      have hlo_eq := log2_three_rotation_equidist θ (u + δ) v (by linarith) (by linarith) hv_le1
      obtain ⟨N_lo, hN_lo⟩ := (Metric.tendsto_atTop.mp hlo_eq) (ε / 4) (by linarith)
      -- Upper equidistribution: cover `[u, min 1 (v + δ))` plus wrap `[0, δ)` (if `v + δ > 1`)
      have hhi_eq1 := log2_three_rotation_equidist θ u (min 1 (v + δ)) hu_nn (lt_min (by linarith) (by linarith)) (min_le_left _ _)
      have hhi_eq2 := log2_three_rotation_equidist θ 0 δ le_rfl hδ_pos (by linarith)
      obtain ⟨N_hi1, hN_hi1⟩ := (Metric.tendsto_atTop.mp hhi_eq1) (ε / 8) (by linarith)
      obtain ⟨N_hi2, hN_hi2⟩ := (Metric.tendsto_atTop.mp hhi_eq2) (ε / 8) (by linarith)
      -- Choose `N` big enough so `K₁ / N < ε / 4`
      obtain ⟨N_k1, hN_k1⟩ := exists_nat_gt ((K₁ : ℝ) / (ε / 4))
      refine ⟨max (max N_lo (max N_hi1 N_hi2)) (max N_k1 1), fun N hN => ?_⟩
      have hN_lo' : N_lo ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
      have hN_hi1' : N_hi1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
      have hN_hi2' : N_hi2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
      have hN_k1' : N_k1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hK1_div : (K₁ : ℝ) / (N : ℝ) < ε / 4 := by
        rw [div_lt_iff₀ hNpos]
        have h1 : (K₁ : ℝ) / (ε / 4) < (N : ℝ) := by
          have : (N_k1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_k1'
          linarith
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 4)).mp h1
        linarith
      -- Lower bound on `benfordCount x₀ b w N`
      have hcard_lo :
          (((Finset.range N).filter (fun k : ℕ =>
            u + δ ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) ≤
          (benfordCount x₀ b w N : ℝ) + (K₁ : ℝ) := by
        have hnat : ((Finset.range N).filter (fun k : ℕ =>
            u + δ ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card ≤
            benfordCount x₀ b w N + K₁ := by
          have hsub : (Finset.range N).filter (fun k : ℕ =>
              u + δ ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v) ⊆
              ((Finset.range N).filter (fun k : ℕ => hasLeadingPrefix (syrOdd x₀ k) b w = true)) ∪
                Finset.range K₁ := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
            by_cases hkk : k < K₁
            · exact Or.inr (Finset.mem_range.mpr hkk)
            · left
              exact ⟨hk.1, hhit_of_inner δ k (by have := le_max_left K_bl K_err; omega)
                (herr_lt k (by omega)) hk.2.1 hk.2.2⟩
          calc _ ≤ (((Finset.range N).filter (fun k : ℕ => hasLeadingPrefix (syrOdd x₀ k) b w = true)) ∪
                  Finset.range K₁).card := Finset.card_le_card hsub
            _ ≤ benfordCount x₀ b w N + (Finset.range K₁).card := Finset.card_union_le _ _
            _ = benfordCount x₀ b w N + K₁ := by rw [Finset.card_range]
        exact_mod_cast hnat
      -- Upper bound on `benfordCount x₀ b w N`
      have hcard_hi :
          (benfordCount x₀ b w N : ℝ) ≤
          (((Finset.range N).filter (fun k : ℕ =>
            u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < min 1 (v + δ))).card : ℝ) +
          (((Finset.range N).filter (fun k : ℕ =>
            (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < δ)).card : ℝ) +
          (K₁ : ℝ) := by
        have hnat : benfordCount x₀ b w N ≤
            ((Finset.range N).filter (fun k : ℕ =>
              u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < min 1 (v + δ))).card +
            ((Finset.range N).filter (fun k : ℕ =>
              (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < δ)).card + K₁ := by
          have hsub : (Finset.range N).filter (fun k : ℕ => hasLeadingPrefix (syrOdd x₀ k) b w = true) ⊆
              (((Finset.range N).filter (fun k : ℕ =>
                u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < min 1 (v + δ))) ∪
               ((Finset.range N).filter (fun k : ℕ =>
                (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < δ))) ∪
              Finset.range K₁ := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
            by_cases hkk : k < K₁
            · exact Or.inr (Finset.mem_range.mpr hkk)
            · left
              have hk1 : K₁ ≤ k := by omega
              have herr := herr_lt k hk1
              have herr_pos := (hp3.1 k).2.1
              have hfr_bounds := (hasLeadingPrefix_iff_fract_log2 (syrOdd_pos_28b hx₀ k) hb hw_lo hw_hi
                (hbl_ge k (le_trans (le_max_left _ _) hk1))).mp hk.2
              have hphase := (hp3.1 k).1
              have hlog_eq : Real.log (syrOdd x₀ k : ℝ) / Real.log 2 =
                  (((k : ℝ) * α + θ) - syrPhaseErr x₀ k) - ((syrValSum x₀ k : ℤ) : ℝ) := by
                dsimp only [α, θ]; push_cast; linarith
              by_cases hwrap : Int.fract ((k : ℝ) * α + θ) < syrPhaseErr x₀ k
              · right
                exact ⟨hk.1, Int.fract_nonneg _, lt_trans hwrap herr⟩
              · push Not at hwrap
                left
                have hfr_eq : Int.fract (Real.log (syrOdd x₀ k : ℝ) / Real.log 2) =
                    Int.fract ((k : ℝ) * α + θ) - syrPhaseErr x₀ k := by
                  rw [hlog_eq, fract_sub_int_28b, fract_eq_sub_of_mem_28b herr_pos.le hwrap]
                rw [hfr_eq] at hfr_bounds
                exact ⟨hk.1, by linarith, lt_min (Int.fract_lt_one _) (by linarith)⟩
          calc benfordCount x₀ b w N
              ≤ ((((Finset.range N).filter (fun k : ℕ =>
                  u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < min 1 (v + δ))) ∪
                 ((Finset.range N).filter (fun k : ℕ =>
                  (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < δ))) ∪
                Finset.range K₁).card := Finset.card_le_card hsub
            _ ≤ (((Finset.range N).filter (fun k : ℕ =>
                  u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < min 1 (v + δ))) ∪
                 ((Finset.range N).filter (fun k : ℕ =>
                  (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < δ))).card +
                (Finset.range K₁).card := Finset.card_union_le _ _
            _ ≤ ((Finset.range N).filter (fun k : ℕ =>
                  u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < min 1 (v + δ))).card +
                ((Finset.range N).filter (fun k : ℕ =>
                  (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < δ)).card + K₁ := by
                  rw [Finset.card_range]; linarith [Finset.card_union_le
                    ((Finset.range N).filter (fun k : ℕ =>
                      u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < min 1 (v + δ)))
                    ((Finset.range N).filter (fun k : ℕ =>
                      (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < δ))]
        exact_mod_cast hnat
      have hd_lo := hN_lo N hN_lo'
      have hd_hi1 := hN_hi1 N hN_hi1'
      have hd_hi2 := hN_hi2 N hN_hi2'
      rw [Real.dist_eq, abs_lt] at hd_lo hd_hi1 hd_hi2
      have hdiv_lo := div_le_div_of_nonneg_right hcard_lo hNpos.le
      rw [add_div] at hdiv_lo
      have hdiv_hi := div_le_div_of_nonneg_right hcard_hi hNpos.le
      rw [add_div, add_div] at hdiv_hi
      have hmin_le : min (1 : ℝ) (v + δ) ≤ v + δ := min_le_right _ _
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact ⟨hsynd, hben⟩
  refine ⟨hmain, fun b hb => ?_⟩
  have h2b_ge : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  have hw_lo : 2 ^ (b - 1) ≤ 2 ^ b - 1 := by
    have : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpos : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
    omega
  have hw_hi : 2 ^ b - 1 < 2 ^ b := by omega
  obtain ⟨⟨K₁, G, hG, hsyn⟩, hben⟩ := hmain b (2 ^ b - 1) (by omega) hw_lo hw_hi
  refine ⟨⟨K₁, G, hG, fun K hK => ?_⟩, hben⟩
  obtain ⟨j, hj, hpref⟩ := hsyn K hK
  refine ⟨j, hj, hpref, ?_, ?_⟩
  · -- Prefix `11...1` (length `b ≥ 2`) starts with `11₂`, so `x ≥ (3/4) * 2^{bitLen x} > (2/3) * 2^{bitLen x}` ⇒ MSB carry!
    set x := syrOdd x₀ (K + j)
    have hx_odd : x % 2 = 1 := syrOdd_odd_28b hx₀ (K + j)
    unfold hasLeadingPrefix at hpref
    simp only [decide_eq_true_eq] at hpref
    rcases hpref with ⟨hbl, hq⟩
    have hmul_le : (2 ^ b - 1) * 2 ^ (bitLen x - b) ≤ x := by
      rw [← hq]; exact Nat.div_mul_le_self x _
    have h3_ge : 3 * 2 ^ (b - 2) ≤ 2 ^ b - 1 := by
      have h4 : 2 ^ b = 4 * 2 ^ (b - 2) := by
        rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num
      have hpos : 1 ≤ 2 ^ (b - 2) := Nat.one_le_two_pow
      omega
    have hpow_comb : 2 ^ (b - 2) * 2 ^ (bitLen x - b) = 2 ^ (bitLen x - 2) := by
      rw [← pow_add, show b - 2 + (bitLen x - b) = bitLen x - 2 by omega]
    have h3x : 3 * 2 ^ (bitLen x - 2) ≤ x := by
      calc 3 * 2 ^ (bitLen x - 2) = (3 * 2 ^ (b - 2)) * 2 ^ (bitLen x - b) := by
            rw [mul_assoc, hpow_comb]
        _ ≤ (2 ^ b - 1) * 2 ^ (bitLen x - b) := Nat.mul_le_mul_right _ h3_ge
        _ ≤ x := hmul_le
    have h2_shift : 2 ^ (bitLen x + 1) = 8 * 2 ^ (bitLen x - 2) := by
      rw [show bitLen x + 1 = 3 + (bitLen x - 2) by omega, pow_add]; norm_num
    rw [isMsbCarryStep_eq_true_iff]
    exact ⟨hx_odd, by omega⟩
  · -- Divergent orbit + MSB carry ⇒ `oddCarry ≥ 3`
    have hmsb : isMsbCarryStep (syrOdd x₀ (K + j)) = true := by
      set x := syrOdd x₀ (K + j)
      have hx_odd : x % 2 = 1 := syrOdd_odd_28b hx₀ (K + j)
      unfold hasLeadingPrefix at hpref
      simp only [decide_eq_true_eq] at hpref
      rcases hpref with ⟨hbl, hq⟩
      have hmul_le : (2 ^ b - 1) * 2 ^ (bitLen x - b) ≤ x := by
        rw [← hq]; exact Nat.div_mul_le_self x _
      have h3_ge : 3 * 2 ^ (b - 2) ≤ 2 ^ b - 1 := by
        have h4 : 2 ^ b = 4 * 2 ^ (b - 2) := by
          rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num
        have hpos : 1 ≤ 2 ^ (b - 2) := Nat.one_le_two_pow
        omega
      have hpow_comb : 2 ^ (b - 2) * 2 ^ (bitLen x - b) = 2 ^ (bitLen x - 2) := by
        rw [← pow_add, show b - 2 + (bitLen x - b) = bitLen x - 2 by omega]
      have h3x : 3 * 2 ^ (bitLen x - 2) ≤ x := by
        calc 3 * 2 ^ (bitLen x - 2) = (3 * 2 ^ (b - 2)) * 2 ^ (bitLen x - b) := by
              rw [mul_assoc, hpow_comb]
          _ ≤ (2 ^ b - 1) * 2 ^ (bitLen x - b) := Nat.mul_le_mul_right _ h3_ge
          _ ≤ x := hmul_le
      have h2_shift : 2 ^ (bitLen x + 1) = 8 * 2 ^ (bitLen x - 2) := by
        rw [show bitLen x + 1 = 3 + (bitLen x - 2) by omega, pow_add]; norm_num
      rw [isMsbCarryStep_eq_true_iff]
      exact ⟨hx_odd, by omega⟩
    have hdiv_all : ∀ B : ℕ, ∃ T : ℕ, B ≤ Collatz.iter T x₀ := fun B => by
      obtain ⟨T, hT⟩ := hdiv B; exact ⟨T, hT.le⟩
    have hanch := (syracuse_affine_identity hx₀ (K + j)).2.2
    change isMsbCarryStep (syrIter (K + j) x₀) = true at hmsb
    change 3 ≤ oddCarry (syrIter (K + j) x₀)
    rw [hanch] at hmsb ⊢
    exact (collatz_divergent_msb_carry_forcing (by omega : 0 < x₀) hdiv_all).2.2.2.1 _ hmsb

end Pillar1SturmianMahlerAndBenford

/-! ## Section 2: Pillar 2 — Multi-Defect `2`-Adic / Archimedean Mahler-`Z` Diophantine Locks & Honest Wall -/

section Pillar2MultiDefectMahlerZAndHonestWall

private theorem twoVal_unique_28b {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hdiv : n / 2 ^ a = y := by
    rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simpa using twoVal_of_odd_28b hy
    | succ k ih =>
      rw [pow_succ', mul_assoc, twoVal_two_mul_28b (by positivity), ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

private theorem twoVal_two_pow_mul_28b {a y : ℕ} (hy : 0 < y) :
    twoVal (2 ^ a * y) = a + twoVal y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, twoVal_two_mul_28b (by positivity), ih]
    omega

private theorem twoVal_mul_odd_28b {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) :
    twoVal (a * b) = twoVal a := by
  have hsp := twoVal_spec_28b ha
  have hodd : (a / 2 ^ twoVal a * b) % 2 = 1 := by
    rw [Nat.mul_mod, hsp.2, hb]
  have hprod : 2 ^ twoVal a * (a / 2 ^ twoVal a * b) = a * b := by
    rw [← mul_assoc, hsp.1]
  exact (twoVal_unique_28b hodd hprod).1

private theorem syrOdd_add_28b (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_28b (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_28b x k 1

private theorem syrValSum_add_28b (x a b : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    change syrVal x + syrValSum (syr x) (a + b) =
      (syrVal x + syrValSum (syr x) a) + syrValSum (syrOdd (syr x) a) b
    rw [ih (syr x)]
    omega

private theorem syrValSum_succ_28b (x k : ℕ) :
    syrValSum x (k + 1) = syrValSum x k + syrVal (syrOdd x k) := by
  simpa [syrValSum, syrCValSum] using syrValSum_add_28b x k 1

private theorem patCarry_spec_28b (p : List ℕ) :
    ∀ x : ℕ, syrValVec x p.length = p →
      2 ^ p.sum * syrOdd x p.length = 3 ^ p.length * x + patCarry p := by
  induction p with
  | nil => intro x _; simp [patCarry, syrOdd, syrIter, syrCIter]
  | cons a rest ih =>
    intro x hvec
    simp only [List.length_cons, syrValVec, syrCValVec, List.cons.injEq] at hvec
    rcases hvec with ⟨ha, hrest⟩
    have hih := ih (syr x) hrest
    have hstep : 2 ^ a * syr x = 3 * x + 1 := by rw [← ha]; exact (syr_spec_28b x).1
    have hiter : syrOdd x (rest.length + 1) = syrOdd (syr x) rest.length := rfl
    rw [List.sum_cons, List.length_cons, pow_add, hiter, mul_assoc, hih, mul_add,
        ← mul_assoc, mul_comm (2 ^ a) (3 ^ rest.length), mul_assoc, hstep, patCarry, pow_succ]
    ring

private theorem patCarry_append_28b (u v : List ℕ) :
    patCarry (u ++ v) = 3 ^ v.length * patCarry u + 2 ^ u.sum * patCarry v := by
  induction u with
  | nil => simp [patCarry]
  | cons a rest ih =>
    simp only [List.cons_append, List.length_append, List.sum_cons, patCarry, ih, pow_add]
    ring

private theorem patCarry_pos_and_odd_28b {p : List ℕ} (hne : p ≠ []) (hpos : ∀ a ∈ p, 1 ≤ a) :
    0 < patCarry p ∧ patCarry p % 2 = 1 := by
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have ha : 1 ≤ a := hpos a (by simp)
    unfold patCarry
    have h3pos : 0 < 3 ^ rest.length := Nat.pow_pos (by decide)
    have h3odd : 3 ^ rest.length % 2 = 1 := three_pow_odd_28b rest.length
    have h2ev : (2 ^ a * patCarry rest) % 2 = 0 := by
      rw [show a = (a - 1) + 1 by omega, pow_succ, mul_assoc]
      have : 2 ^ (a - 1) * (2 * patCarry rest) = 2 * (2 ^ (a - 1) * patCarry rest) := by ring
      rw [this]; exact Nat.mul_mod_right 2 _
    exact ⟨by omega, by omega⟩

private theorem list_len_le_sum_28b {p : List ℕ} (hp : ∀ a ∈ p, 1 ≤ a) : p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hp a (by simp)
    have hr := ih (fun b hb => hp b (by simp [hb]))
    omega

/-- Exact block recurrence for `mahlerTail x₀` across ANY finite valuation pattern `p`. -/
private theorem mahlerTail_block_step_28b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (hsum : Summable (syrTerm x₀))
    (p : List ℕ) :
    ∀ K : ℕ, syrValVec (syrOdd x₀ K) p.length = p →
      (2 : ℝ) ^ p.sum * mahlerTail x₀ (K + p.length) =
        (3 : ℝ) ^ p.length * mahlerTail x₀ K - (patCarry p : ℝ) := by
  induction p with
  | nil => intro K _; simp [patCarry]
  | cons a rest ih =>
    intro K hvec
    simp only [List.length_cons, syrValVec, syrCValVec, List.cons.injEq] at hvec
    rcases hvec with ⟨ha, hrest⟩
    have hrest' : syrValVec (syrOdd x₀ (K + 1)) rest.length = rest := by
      rwa [syrOdd_succ_28b]
    have hih := ih (K + 1) hrest'
    have hrec := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K).2.2.1
    change syrVal (syrOdd x₀ K) = a at ha
    rw [ha] at hrec
    rw [List.sum_cons, List.length_cons, pow_add, pow_succ',
        show K + (rest.length + 1) = (K + 1) + rest.length by omega]
    calc (2 : ℝ) ^ a * (2 : ℝ) ^ rest.sum * mahlerTail x₀ ((K + 1) + rest.length)
        = (2 : ℝ) ^ a * ((2 : ℝ) ^ rest.sum * mahlerTail x₀ ((K + 1) + rest.length)) := by ring
      _ = (2 : ℝ) ^ a * ((3 : ℝ) ^ rest.length * mahlerTail x₀ (K + 1) - (patCarry rest : ℝ)) := by rw [hih]
      _ = (3 : ℝ) ^ rest.length * ((2 : ℝ) ^ a * mahlerTail x₀ (K + 1)) -
            (2 : ℝ) ^ a * (patCarry rest : ℝ) := by ring
      _ = (3 : ℝ) ^ rest.length * (3 * mahlerTail x₀ K - 1) -
            (2 : ℝ) ^ a * (patCarry rest : ℝ) := by rw [hrec]
      _ = 3 * (3 : ℝ) ^ rest.length * mahlerTail x₀ K -
            ((3 ^ rest.length + 2 ^ a * patCarry rest : ℕ) : ℝ) := by push_cast; ring
      _ = 3 * (3 : ℝ) ^ rest.length * mahlerTail x₀ K - (patCarry (a :: rest) : ℝ) := by rfl

/-- **Pillar 2.1 Flagship — Exact Mahler-`Z` Exponential Approximation Law (`divergent_mahler_z_exponential_lock`):**
For EVERY odd `x₀` with `c_∞ < ∞` (`Summable (syrTerm x₀)`), EVERY nonempty expanding block `p`
(`2 ^ p.sum < 3 ^ p.length`, `D = 3^{p.length} - 2^{p.sum}`, `C = patCarry p`), and EVERY `K L : ℕ`
with `HasBlockRun x₀ K p L`:
1. `N_K := (D * syrOdd x₀ K + C) / 2 ^ (L * p.sum)` is an exact even positive integer satisfying
   `2 ^ (L * p.sum) * N_K = D * syrOdd x₀ K + C` and `2 ∣ N_K`;
2. Exact Mahler-tail contraction across `p^L`:
   `mahlerTail x₀ K - (C : ℝ) / D = ((2 : ℝ) ^ p.sum / (3 : ℝ) ^ p.length) ^ L * (mahlerTail x₀ (K + L * p.length) - (C : ℝ) / D)`;
3. **Exact Mahler-`Z` Exponential Approximation Identity (denominator `3^{L * p.length}`!):**
   `|(N_K : ℝ) - ((D : ℝ) * (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K + L * p.sum)) * syrCInfty x₀| = |(C : ℝ) - (D : ℝ) * mahlerTail x₀ (K + L * p.length)| / (3 : ℝ) ^ (L * p.length)`! -/
theorem divergent_mahler_z_exponential_lock {x₀ K L : ℕ} (hx₀ : x₀ % 2 = 1)
    (hsum : Summable (syrTerm x₀))
    {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ a ∈ p, 1 ≤ a) (hp_exp : 2 ^ p.sum < 3 ^ p.length)
    (hrun : HasBlockRun x₀ K p L) :
    let D := 3 ^ p.length - 2 ^ p.sum
    let C := patCarry p
    let N_K := (D * syrOdd x₀ K + C) / 2 ^ (L * p.sum)
    (2 ^ (L * p.sum) * N_K = D * syrOdd x₀ K + C ∧ 2 ∣ N_K ∧ 0 < N_K) ∧
    (mahlerTail x₀ K - (C : ℝ) / (D : ℝ) =
      ((2 : ℝ) ^ p.sum / (3 : ℝ) ^ p.length) ^ L *
        (mahlerTail x₀ (K + L * p.length) - (C : ℝ) / (D : ℝ))) ∧
    (|(N_K : ℝ) -
        ((D : ℝ) * (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K + L * p.sum)) * syrCInfty x₀| =
      |(C : ℝ) - (D : ℝ) * mahlerTail x₀ (K + L * p.length)| / (3 : ℝ) ^ (L * p.length)) := by
  dsimp only
  set D := 3 ^ p.length - 2 ^ p.sum
  set C := patCarry p
  set N_K := (D * syrOdd x₀ K + C) / 2 ^ (L * p.sum)
  have hlb := divergent_expanding_block_run_lower_bound hx₀ hp_ne hp_pos hp_exp hrun
  dsimp only at hlb
  have hD_pos : 0 < D := hlb.1.1
  have hC_pos : 0 < C := hlb.1.2
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hdvd1 : 2 ^ (L * p.sum + 1) ∣ (D * syrOdd x₀ K + C) := hlb.2.2.1.1
  have hdvd0 : 2 ^ (L * p.sum) ∣ (D * syrOdd x₀ K + C) := hlb.2.2.1.2
  have hNK_mul : 2 ^ (L * p.sum) * N_K = D * syrOdd x₀ K + C := Nat.mul_div_cancel' hdvd0
  have hNK_even : 2 ∣ N_K := by
    rcases hdvd1 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : 2 ^ (L * p.sum) * N_K = 2 ^ (L * p.sum) * (2 * q) := by
      rw [hNK_mul, hq, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hmul
  have hNK_pos : 0 < N_K := by
    have h1 : 0 < D * syrOdd x₀ K + C := Nat.add_pos_right _ hC_pos
    have h2 : 0 < 2 ^ (L * p.sum) * N_K := by rwa [hNK_mul]
    exact Nat.pos_of_mul_pos_left h2
  -- Exact Mahler-tail contraction across `p^L`
  have hD_cast : (D : ℝ) = (3 : ℝ) ^ p.length - (2 : ℝ) ^ p.sum := by
    dsimp only [D]; rw [Nat.cast_sub hp_exp.le]; push_cast; rfl
  have htail_iter : ∀ m : ℕ, m ≤ L →
      (2 : ℝ) ^ (m * p.sum) * ((D : ℝ) * mahlerTail x₀ (K + m * p.length) - (C : ℝ)) =
        (3 : ℝ) ^ (m * p.length) * ((D : ℝ) * mahlerTail x₀ K - (C : ℝ)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hih := ih (by omega)
      have hstep := mahlerTail_block_step_28b hx₀ hsum p (K + m * p.length) (hrun m (by omega))
      have hone : (2 : ℝ) ^ p.sum * ((D : ℝ) * mahlerTail x₀ (K + (m + 1) * p.length) - (C : ℝ)) =
          (3 : ℝ) ^ p.length * ((D : ℝ) * mahlerTail x₀ (K + m * p.length) - (C : ℝ)) := by
        rw [show K + (m + 1) * p.length = (K + m * p.length) + p.length by ring]
        calc (2 : ℝ) ^ p.sum * ((D : ℝ) * mahlerTail x₀ ((K + m * p.length) + p.length) - (C : ℝ))
            = (D : ℝ) * ((2 : ℝ) ^ p.sum * mahlerTail x₀ ((K + m * p.length) + p.length)) -
                (2 : ℝ) ^ p.sum * (C : ℝ) := by ring
          _ = (D : ℝ) * ((3 : ℝ) ^ p.length * mahlerTail x₀ (K + m * p.length) - (C : ℝ)) -
                (2 : ℝ) ^ p.sum * (C : ℝ) := by rw [hstep]
          _ = (3 : ℝ) ^ p.length * ((D : ℝ) * mahlerTail x₀ (K + m * p.length)) -
                ((D : ℝ) + (2 : ℝ) ^ p.sum) * (C : ℝ) := by ring
          _ = (3 : ℝ) ^ p.length * ((D : ℝ) * mahlerTail x₀ (K + m * p.length) - (C : ℝ)) := by
              rw [hD_cast]; ring
      rw [Nat.succ_mul, Nat.succ_mul, pow_add, pow_add]
      calc (2 : ℝ) ^ (m * p.sum) * (2 : ℝ) ^ p.sum *
              ((D : ℝ) * mahlerTail x₀ (K + (m * p.length + p.length)) - (C : ℝ))
          = (2 : ℝ) ^ (m * p.sum) * ((2 : ℝ) ^ p.sum *
              ((D : ℝ) * mahlerTail x₀ (K + (m + 1) * p.length) - (C : ℝ))) := by
              rw [show m * p.length + p.length = (m + 1) * p.length by ring]; ring
        _ = (2 : ℝ) ^ (m * p.sum) * ((3 : ℝ) ^ p.length *
              ((D : ℝ) * mahlerTail x₀ (K + m * p.length) - (C : ℝ))) := by rw [hone]
        _ = (3 : ℝ) ^ p.length * ((2 : ℝ) ^ (m * p.sum) *
              ((D : ℝ) * mahlerTail x₀ (K + m * p.length) - (C : ℝ))) := by ring
        _ = (3 : ℝ) ^ p.length * ((3 : ℝ) ^ (m * p.length) *
              ((D : ℝ) * mahlerTail x₀ K - (C : ℝ))) := by rw [hih]
        _ = (3 : ℝ) ^ (m * p.length) * (3 : ℝ) ^ p.length *
              ((D : ℝ) * mahlerTail x₀ K - (C : ℝ)) := by ring
  have htailL := htail_iter L le_rfl
  have hcontract : mahlerTail x₀ K - (C : ℝ) / (D : ℝ) =
      ((2 : ℝ) ^ p.sum / (3 : ℝ) ^ p.length) ^ L *
        (mahlerTail x₀ (K + L * p.length) - (C : ℝ) / (D : ℝ)) := by
    have h3ne : (3 : ℝ) ^ (L * p.length) ≠ 0 := by positivity
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p.sum L, mul_comm p.length L]
    field_simp [hDR.ne', h3ne]
    linarith
  have hdual := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K).2.2.2.2
  have hdiff_eq : (N_K : ℝ) -
      ((D : ℝ) * (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K + L * p.sum)) * syrCInfty x₀ =
      ((C : ℝ) - (D : ℝ) * mahlerTail x₀ (K + L * p.length)) / (3 : ℝ) ^ (L * p.length) := by
    have hNKR : (2 : ℝ) ^ (L * p.sum) * (N_K : ℝ) = (D : ℝ) * (syrOdd x₀ K : ℝ) + (C : ℝ) := by
      exact_mod_cast hNK_mul
    have h2Ls_ne : (2 : ℝ) ^ (L * p.sum) ≠ 0 := by positivity
    have h2S_ne : (2 : ℝ) ^ syrValSum x₀ K ≠ 0 := by positivity
    have h3Lk_ne : (3 : ℝ) ^ (L * p.length) ≠ 0 := by positivity
    have hNKR_div : (N_K : ℝ) = ((D : ℝ) * (syrOdd x₀ K : ℝ) + (C : ℝ)) / (2 : ℝ) ^ (L * p.sum) := by
      rw [eq_div_iff h2Ls_ne, mul_comm]; exact hNKR
    have hscale_eq : ((D : ℝ) * (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K + L * p.sum)) * syrCInfty x₀ =
        ((D : ℝ) * ((syrOdd x₀ K : ℝ) + mahlerTail x₀ K)) / (2 : ℝ) ^ (L * p.sum) := by
      rw [hdual, pow_add]
      field_simp [h2Ls_ne, h2S_ne]
    rw [hNKR_div, hscale_eq]
    have hsub : ((D : ℝ) * (syrOdd x₀ K : ℝ) + (C : ℝ)) / (2 : ℝ) ^ (L * p.sum) -
        ((D : ℝ) * ((syrOdd x₀ K : ℝ) + mahlerTail x₀ K)) / (2 : ℝ) ^ (L * p.sum) =
        ((C : ℝ) - (D : ℝ) * mahlerTail x₀ K) / (2 : ℝ) ^ (L * p.sum) := by ring
    rw [hsub, div_eq_div_iff h2Ls_ne h3Lk_ne]
    linarith
  have habs : |(N_K : ℝ) -
      ((D : ℝ) * (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K + L * p.sum)) * syrCInfty x₀| =
      |(C : ℝ) - (D : ℝ) * mahlerTail x₀ (K + L * p.length)| / (3 : ℝ) ^ (L * p.length) := by
    rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (L * p.length))]
  exact ⟨⟨hNK_mul, hNK_even, hNK_pos⟩, hcontract, habs⟩

/-! ### 2.2 Fixed-Point Uniqueness & General Multi-Defect `2`-Adic Pinning -/

/-- One-step cyclic left rotation of a valuation list. -/
private def rot1 : List ℕ → List ℕ
  | [] => []
  | a :: rest => rest ++ [a]

private def rotN : ℕ → List ℕ → List ℕ
  | 0, u => u
  | n + 1, u => rotN n (rot1 u)

private theorem rot1_props {u : List ℕ} (hne : u ≠ []) (hpos : ∀ a ∈ u, 1 ≤ a) :
    rot1 u ≠ [] ∧ (rot1 u).length = u.length ∧ (rot1 u).sum = u.sum ∧
      (∀ a ∈ rot1 u, 1 ≤ a) := by
  cases u with
  | nil => exact absurd rfl hne
  | cons a rest =>
    refine ⟨by simp [rot1], by simp [rot1], by simp [rot1]; omega, fun b hb => ?_⟩
    simp only [rot1, List.mem_append, List.mem_singleton] at hb
    rcases hb with hr | rfl
    · exact hpos b (by simp [hr])
    · exact hpos b (by simp)

private theorem rot1_carry_identity {a : ℕ} {rest : List ℕ} :
    (3 : ℤ) * (patCarry (a :: rest) : ℤ) -
      ((3 : ℤ) ^ (a :: rest).length - (2 : ℤ) ^ (a :: rest).sum) =
    (2 : ℤ) ^ a * (patCarry (rest ++ [a]) : ℤ) := by
  have happ := patCarry_append_28b rest [a]
  have hpa : patCarry [a] = 1 := by simp [patCarry]
  rw [hpa, mul_one] at happ
  simp only [List.length_cons, List.sum_cons, patCarry, pow_succ, pow_add] at happ ⊢
  have happZ : (patCarry (rest ++ [a]) : ℤ) = 3 * (patCarry rest : ℤ) + (2 : ℤ) ^ rest.sum := by
    exact_mod_cast happ
  push_cast
  rw [happZ]
  ring

private theorem rot1_getD_mod (u : List ℕ) (hne : u ≠ []) (j : ℕ) :
    (rot1 u).getD (j % u.length) 0 = u.getD ((j + 1) % u.length) 0 := by
  cases u with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [rot1, List.length_cons]
    set m := rest.length
    have hpos : 0 < m + 1 := by omega
    set r := j % (m + 1)
    have hr_lt : r < m + 1 := Nat.mod_lt j hpos
    have hmod_next : (j + 1) % (m + 1) = if r < m then r + 1 else 0 := by
      have h1 : (j + 1) % (m + 1) = (r + 1) % (m + 1) := by
        dsimp only [r]; rw [Nat.mod_add_mod]
      rw [h1]
      split_ifs with h
      · exact Nat.mod_eq_of_lt (by omega)
      · have hr_eq : r = m := by omega
        rw [hr_eq, Nat.mod_self]
    rw [hmod_next]
    split_ifs with h
    · have h1 : (rest ++ [a]).getD r 0 = rest.getD r 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      rw [h1]
      simp [List.getD_eq_getElem?_getD]
    · have hr_eq : r = m := by omega
      rw [hr_eq]
      have h1 : (rest ++ [a]).getD m 0 = a := by
        dsimp only [m]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl rest.length),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [h1]
      simp [List.getD_eq_getElem?_getD]

private theorem rotN_succ_eq (i : ℕ) (u : List ℕ) : rotN (i + 1) u = rot1 (rotN i u) := by
  induction i generalizing u with
  | zero => rfl
  | succ k ihk => exact ihk (rot1 u)

private theorem rotN_getD_zero (u : List ℕ) (hne : u ≠ []) (i : ℕ) :
    (rotN i u).getD 0 0 = u.getD (i % u.length) 0 := by
  have hgen : ∀ n : ℕ, ∀ v : List ℕ, v ≠ [] → ∀ j : ℕ,
      (rotN n v).getD (j % v.length) 0 = v.getD ((j + n) % v.length) 0 := by
    intro n
    induction n with
    | zero => intro v _ j; simp [rotN]
    | succ n ih =>
      intro v hv j
      have hrot_ne : rot1 v ≠ [] := by cases v with | nil => exact absurd rfl hv | cons _ _ => simp [rot1]
      have hrot_len : (rot1 v).length = v.length := by
        cases v with | nil => exact absurd rfl hv | cons _ _ => simp [rot1]
      change (rotN n (rot1 v)).getD (j % v.length) 0 = v.getD ((j + (n + 1)) % v.length) 0
      rw [← hrot_len, ih (rot1 v) hrot_ne j, hrot_len, rot1_getD_mod v hv (j + n),
          show j + n + 1 = j + (n + 1) by omega]
  simpa using hgen i u hne 0

/-- **Pillar 2.2 Flagship — Fixed-Point Uniqueness & Exact Multi-Defect `2`-Adic Pinning (`multi_defect_two_adic_pinning_and_fp_uniqueness`):**
1. **Fixed-Point Uniqueness (`defectDisc p e = 0 ↔ p ++ e = e ++ p`):** Two nonempty positive
   valuation blocks `p, e` (with `2^{p.sum} < 3^{p.length}`) share the same `3n - 1` fixed point
   `C(p) / D(p) = C(e) / D(e)` IF AND ONLY IF they commute (`p ++ e = e ++ p`), proving that NO two
   distinct primitive expanding blocks share a fixed point and EVERY genuine defect `e` has
   `defectDisc p e ≠ 0`;
2. **Exact Affine Jump & General Multi-Defect `2`-Adic Pinning (`p^{L_1} ++ e ++ p^{L_2}`):**
   For EVERY expanding block `p`, EVERY genuine defect `e` (`defectDisc p e ≠ 0`,
   `ν := twoVal (defectDisc p e).natAbs < L_2 * p.sum + e.sum + 1`), and EVERY odd `x₀` realizing
   `p^{L_1} ++ e ++ p^{L_2}` at step `K`:
   - Exact jump: `(2 : ℤ)^e.sum * (D x_2 + C) = (3 : ℤ)^e.length * (D x_1 + C) + defectDisc p e`,
   - Exact valuation pinning: `twoVal (D x_1 + C) = ν` AND `twoVal (D x_K + C) = L_1 * p.sum + ν`,
   - Exact quotient congruence: writing `q := (D x_K + C) / 2^{L_1 p.sum + ν}`, `q` is odd and
     `(2 : ℤ)^{L_2 p.sum + e.sum + 1 - ν} ∣ (3^{L_1 p.length + e.length} * q + defectDisc p e / 2^ν)`;
3. **Concrete Instantiations for `p = [1, 2]` with `e = [1]` (`disc = -4`) and `e = [1, 1]` (`disc = -20`):**
   - `e = [1]` (`L_2 ≥ 1`): `twoVal (x_K + 5) = 3 L_1 + 2`, `q % 8 = 3`,
     `x_{after} + 5 = 2 * (3 * 9^{L_1} * q - 1)`, `2^{3 L_2} ∣ (3 * 9^{L_1} * q - 1)`;
   - `e = [1, 1]` (`L_2 ≥ 1`): `twoVal (x_K + 5) = 3 L_1 + 2`, `q % 8 = 5`,
     `x_{after} + 5 = 9^{L_1 + 1} * q - 5`, `2^{3 L_2 + 1} ∣ (9^{L_1 + 1} * q - 5)`! -/
theorem multi_defect_two_adic_pinning_and_fp_uniqueness :
    (∀ p e : List ℕ, p ≠ [] → e ≠ [] → (∀ a ∈ p, 1 ≤ a) → (∀ a ∈ e, 1 ≤ a) →
      2 ^ p.sum < 3 ^ p.length → (defectDisc p e = 0 ↔ p ++ e = e ++ p)) ∧
    (∀ (x₀ K L₁ L₂ : ℕ), x₀ % 2 = 1 →
      ∀ (p e : List ℕ), p ≠ [] → e ≠ [] → (∀ a ∈ p, 1 ≤ a) → (∀ a ∈ e, 1 ≤ a) →
        2 ^ p.sum < 3 ^ p.length →
        HasBlockRun x₀ K p L₁ →
        syrValVec (syrOdd x₀ (K + L₁ * p.length)) e.length = e →
        HasBlockRun x₀ (K + L₁ * p.length + e.length) p L₂ →
        let D := 3 ^ p.length - 2 ^ p.sum
        let C := patCarry p
        let x₁ := syrOdd x₀ (K + L₁ * p.length)
        let x₂ := syrOdd x₀ (K + L₁ * p.length + e.length)
        ((2 : ℤ) ^ e.sum * ((D * x₂ + C : ℕ) : ℤ) =
          (3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) + defectDisc p e) ∧
        (defectDisc p e ≠ 0 →
          let ν := twoVal (defectDisc p e).natAbs
          ν < L₂ * p.sum + e.sum + 1 →
          let q := (D * syrOdd x₀ K + C) / 2 ^ (L₁ * p.sum + ν)
          twoVal (D * x₁ + C) = ν ∧
          twoVal (D * syrOdd x₀ K + C) = L₁ * p.sum + ν ∧
          2 ^ (L₁ * p.sum + ν) * q = D * syrOdd x₀ K + C ∧
          q % 2 = 1 ∧
          (2 : ℤ) ^ (L₂ * p.sum + e.sum + 1 - ν) ∣
            ((3 : ℤ) ^ (L₁ * p.length + e.length) * (q : ℤ) + defectDisc p e / (2 : ℤ) ^ ν))) ∧
    ((defectDisc [1, 2] [1] = -4 ∧ defectDisc [1, 2] [1, 1] = -20) ∧
      (∀ x₀ K L₁ L₂ : ℕ, x₀ % 2 = 1 → 1 ≤ L₂ →
        HasBlockRun x₀ K [1, 2] L₁ →
        syrValVec (syrOdd x₀ (K + 2 * L₁)) 1 = [1] →
        HasBlockRun x₀ (K + 2 * L₁ + 1) [1, 2] L₂ →
        let q := (syrOdd x₀ K + 5) / 2 ^ (3 * L₁ + 2)
        twoVal (syrOdd x₀ K + 5) = 3 * L₁ + 2 ∧
        2 ^ (3 * L₁ + 2) * q = syrOdd x₀ K + 5 ∧
        q % 8 = 3 ∧
        syrOdd x₀ (K + 2 * L₁ + 1) + 5 = 2 * (3 * 9 ^ L₁ * q - 1) ∧
        2 ^ (3 * L₂) ∣ (3 * 9 ^ L₁ * q - 1)) ∧
      (∀ x₀ K L₁ L₂ : ℕ, x₀ % 2 = 1 → 1 ≤ L₂ →
        HasBlockRun x₀ K [1, 2] L₁ →
        syrValVec (syrOdd x₀ (K + 2 * L₁)) 2 = [1, 1] →
        HasBlockRun x₀ (K + 2 * L₁ + 2) [1, 2] L₂ →
        let q := (syrOdd x₀ K + 5) / 2 ^ (3 * L₁ + 2)
        twoVal (syrOdd x₀ K + 5) = 3 * L₁ + 2 ∧
        2 ^ (3 * L₁ + 2) * q = syrOdd x₀ K + 5 ∧
        q % 8 = 5 ∧
        syrOdd x₀ (K + 2 * L₁ + 2) + 5 = 9 ^ (L₁ + 1) * q - 5 ∧
        2 ^ (3 * L₂ + 1) ∣ (9 ^ (L₁ + 1) * q - 5))) := by
  -- Part 1: Fixed-point uniqueness `defectDisc p e = 0 ↔ p ++ e = e ++ p`
  have hfp : ∀ p e : List ℕ, p ≠ [] → e ≠ [] → (∀ a ∈ p, 1 ≤ a) → (∀ a ∈ e, 1 ≤ a) →
      2 ^ p.sum < 3 ^ p.length → (defectDisc p e = 0 ↔ p ++ e = e ++ p) := by
    intro p e hp_ne he_ne hp_pos he_pos hp_exp
    constructor
    · intro hdisc0
      -- Step 1: One rotation step preserves `defectDisc = 0` and forces heads equal!
      have hrot_step : ∀ u v : List ℕ, u ≠ [] → v ≠ [] →
          (∀ a ∈ u, 1 ≤ a) → (∀ a ∈ v, 1 ≤ a) → 2 ^ u.sum < 3 ^ u.length →
          defectDisc u v = 0 →
          u.getD 0 0 = v.getD 0 0 ∧ defectDisc (rot1 u) (rot1 v) = 0 := by
        intro u v hu hv hup hvp hu_exp hduv
        cases u with
        | nil => exact absurd rfl hu
        | cons a ru =>
          cases v with
          | nil => exact absurd rfl hv
          | cons b rv =>
            unfold defectDisc at hduv
            have hDu_pos : 0 < 3 ^ (a :: ru).length - 2 ^ (a :: ru).sum := by omega
            have hCu_spec := patCarry_pos_and_odd_28b hu hup
            have hCv_spec := patCarry_pos_and_odd_28b hv hvp
            have hDv_pos : (0 : ℤ) < (3 : ℤ) ^ (b :: rv).length - (2 : ℤ) ^ (b :: rv).sum := by
              have hprod : ((3 ^ (a :: ru).length - 2 ^ (a :: ru).sum : ℕ) : ℤ) * (patCarry (b :: rv) : ℤ) =
                  (patCarry (a :: ru) : ℤ) * ((3 : ℤ) ^ (b :: rv).length - (2 : ℤ) ^ (b :: rv).sum) := by
                linarith
              have hDuZ : (0 : ℤ) < ((3 ^ (a :: ru).length - 2 ^ (a :: ru).sum : ℕ) : ℤ) := by
                exact_mod_cast hDu_pos
              have hCvZ : (0 : ℤ) < (patCarry (b :: rv) : ℤ) := by exact_mod_cast hCv_spec.1
              have hposL : (0 : ℤ) < ((3 ^ (a :: ru).length - 2 ^ (a :: ru).sum : ℕ) : ℤ) * (patCarry (b :: rv) : ℤ) :=
                mul_pos hDuZ hCvZ
              have hCuZ : (0 : ℤ) < (patCarry (a :: ru) : ℤ) := by exact_mod_cast hCu_spec.1
              nlinarith
            have hv_exp : 2 ^ (b :: rv).sum < 3 ^ (b :: rv).length := by exact_mod_cast (by linarith : (2 : ℤ) ^ (b :: rv).sum < (3 : ℤ) ^ (b :: rv).length)
            set Du : ℕ := 3 ^ (a :: ru).length - 2 ^ (a :: ru).sum
            set Dv : ℕ := 3 ^ (b :: rv).length - 2 ^ (b :: rv).sum
            have hDu_Z : (Du : ℤ) = (3 : ℤ) ^ (a :: ru).length - (2 : ℤ) ^ (a :: ru).sum := by
              dsimp only [Du]; rw [Nat.cast_sub hu_exp.le]; push_cast; rfl
            have hDv_Z : (Dv : ℤ) = (3 : ℤ) ^ (b :: rv).length - (2 : ℤ) ^ (b :: rv).sum := by
              dsimp only [Dv]; rw [Nat.cast_sub hv_exp.le]; push_cast; rfl
            have hcross : (Du : ℤ) * (patCarry (b :: rv) : ℤ) = (patCarry (a :: ru) : ℤ) * (Dv : ℤ) := by
              rw [hDv_Z]; linarith
            have hid_u := rot1_carry_identity (a := a) (rest := ru)
            have hid_v := rot1_carry_identity (a := b) (rest := rv)
            rw [← hDu_Z] at hid_u
            rw [← hDv_Z] at hid_v
            have heq_rotZ : (2 : ℤ) ^ a * ((Dv : ℤ) * (patCarry (ru ++ [a]) : ℤ)) =
                (2 : ℤ) ^ b * ((Du : ℤ) * (patCarry (rv ++ [b]) : ℤ)) := by
              calc (2 : ℤ) ^ a * ((Dv : ℤ) * (patCarry (ru ++ [a]) : ℤ))
                  = (Dv : ℤ) * ((2 : ℤ) ^ a * (patCarry (ru ++ [a]) : ℤ)) := by ring
                _ = (Dv : ℤ) * (3 * (patCarry (a :: ru) : ℤ) - (Du : ℤ)) := by rw [← hid_u]
                _ = 3 * ((patCarry (a :: ru) : ℤ) * (Dv : ℤ)) - (Du : ℤ) * (Dv : ℤ) := by ring
                _ = 3 * ((Du : ℤ) * (patCarry (b :: rv) : ℤ)) - (Du : ℤ) * (Dv : ℤ) := by rw [← hcross]
                _ = (Du : ℤ) * (3 * (patCarry (b :: rv) : ℤ) - (Dv : ℤ)) := by ring
                _ = (Du : ℤ) * ((2 : ℤ) ^ b * (patCarry (rv ++ [b]) : ℤ)) := by rw [hid_v]
                _ = (2 : ℤ) ^ b * ((Du : ℤ) * (patCarry (rv ++ [b]) : ℤ)) := by ring
            have heq_rotN : 2 ^ a * (Dv * patCarry (ru ++ [a])) =
                2 ^ b * (Du * patCarry (rv ++ [b])) := by exact_mod_cast heq_rotZ
            have hDu_odd : Du % 2 = 1 := by
              have h3o := three_pow_odd_28b (a :: ru).length
              have hs1 : 1 ≤ (a :: ru).sum := le_trans (by simp) (list_len_le_sum_28b hup)
              have h2e : 2 ^ (a :: ru).sum % 2 = 0 := by
                rw [show (a :: ru).sum = ((a :: ru).sum - 1) + 1 by omega, pow_succ]; omega
              dsimp only [Du]; omega
            have hDv_odd : Dv % 2 = 1 := by
              have h3o := three_pow_odd_28b (b :: rv).length
              have hs1 : 1 ≤ (b :: rv).sum := le_trans (by simp) (list_len_le_sum_28b hvp)
              have h2e : 2 ^ (b :: rv).sum % 2 = 0 := by
                rw [show (b :: rv).sum = ((b :: rv).sum - 1) + 1 by omega, pow_succ]; omega
              dsimp only [Dv]; omega
            have hru_props := rot1_props hu hup
            have hrv_props := rot1_props hv hvp
            have hCru_odd : patCarry (ru ++ [a]) % 2 = 1 := (patCarry_pos_and_odd_28b hru_props.1 hru_props.2.2.2).2
            have hCrv_odd : patCarry (rv ++ [b]) % 2 = 1 := (patCarry_pos_and_odd_28b hrv_props.1 hrv_props.2.2.2).2
            have hL_odd : (Dv * patCarry (ru ++ [a])) % 2 = 1 := by rw [Nat.mul_mod, hDv_odd, hCru_odd]
            have hR_odd : (Du * patCarry (rv ++ [b])) % 2 = 1 := by rw [Nat.mul_mod, hDu_odd, hCrv_odd]
            have huniq1 := twoVal_unique_28b (a := a) hL_odd rfl
            have huniq2 := twoVal_unique_28b (a := b) hR_odd heq_rotN.symm
            have hab : a = b := by rw [← huniq1.1, huniq2.1]
            have hmul_eq : Dv * patCarry (ru ++ [a]) = Du * patCarry (rv ++ [b]) := by
              rw [hab]
              exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (by rwa [hab] at heq_rotN)
            refine ⟨by simp [hab], ?_⟩
            unfold defectDisc
            rw [hru_props.2.1, hru_props.2.2.1, hrv_props.2.1, hrv_props.2.2.1]
            have hmulZ : (Dv : ℤ) * (patCarry (ru ++ [a]) : ℤ) = (Du : ℤ) * (patCarry (rv ++ [b]) : ℤ) := by
              exact_mod_cast hmul_eq
            rw [← hDv_Z]
            change (Du : ℤ) * (patCarry (rv ++ [b]) : ℤ) - (patCarry (ru ++ [a]) : ℤ) * (Dv : ℤ) = 0
            linarith
      -- Step 2: By induction on `i`, all rotations preserve invariants and have equal heads
      have hrot_all : ∀ i : ℕ,
          rotN i p ≠ [] ∧ rotN i e ≠ [] ∧
          (∀ a ∈ rotN i p, 1 ≤ a) ∧ (∀ a ∈ rotN i e, 1 ≤ a) ∧
          2 ^ (rotN i p).sum < 3 ^ (rotN i p).length ∧
          defectDisc (rotN i p) (rotN i e) = 0 := by
        intro i
        induction i with
        | zero => exact ⟨hp_ne, he_ne, hp_pos, he_pos, hp_exp, hdisc0⟩
        | succ i ih =>
          rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
          have hrp := rot1_props h1 h3
          have hre := rot1_props h2 h4
          have hst := hrot_step (rotN i p) (rotN i e) h1 h2 h3 h4 h5 h6
          rw [rotN_succ_eq i p, rotN_succ_eq i e]
          exact ⟨hrp.1, hre.1, hrp.2.2.2, hre.2.2.2, by rw [hrp.2.1, hrp.2.2.1]; exact h5, hst.2⟩
      have hcyc_eq : ∀ i : ℕ, p.getD (i % p.length) 0 = e.getD (i % e.length) 0 := by
        intro i
        rcases hrot_all i with ⟨h1, h2, h3, h4, h5, h6⟩
        have hhd := (hrot_step (rotN i p) (rotN i e) h1 h2 h3 h4 h5 h6).1
        rw [rotN_getD_zero p hp_ne i, rotN_getD_zero e he_ne i] at hhd
        exact hhd
      -- Step 3: Conclude `p ++ e = e ++ p` elementwise!
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      have hget_pe : (p ++ e)[i]'hi1 = p.getD (i % p.length) 0 := by
        by_cases hip : i < p.length
        · rw [List.getElem_append_left hip, Nat.mod_eq_of_lt hip]
          simp [List.getD_eq_getElem?_getD, hip]
        · push Not at hip
          have hie : i - p.length < e.length := by simp at hi1; omega
          rw [List.getElem_append_right hip]
          have h1 : e[i - p.length]'hie = e.getD ((i - p.length) % e.length) 0 := by
            rw [Nat.mod_eq_of_lt hie]; simp [List.getD_eq_getElem?_getD, hie]
          rw [h1, ← hcyc_eq (i - p.length)]
          have hmod_add : (i - p.length) % p.length = i % p.length := by
            conv_rhs => rw [show i = (i - p.length) + p.length by omega]
            rw [Nat.add_mod_right]
          rw [hmod_add]
      have hget_ep : (e ++ p)[i]'hi2 = e.getD (i % e.length) 0 := by
        by_cases hie : i < e.length
        · rw [List.getElem_append_left hie, Nat.mod_eq_of_lt hie]
          simp [List.getD_eq_getElem?_getD, hie]
        · push Not at hie
          have hip : i - e.length < p.length := by simp at hi2; omega
          rw [List.getElem_append_right hie]
          have h1 : p[i - e.length]'hip = p.getD ((i - e.length) % p.length) 0 := by
            rw [Nat.mod_eq_of_lt hip]; simp [List.getD_eq_getElem?_getD, hip]
          rw [h1, hcyc_eq (i - e.length)]
          have hmod_add : (i - e.length) % e.length = i % e.length := by
            conv_rhs => rw [show i = (i - e.length) + e.length by omega]
            rw [Nat.add_mod_right]
          rw [hmod_add]
      rw [hget_pe, hget_ep, hcyc_eq i]
    · -- Reverse direction: `p ++ e = e ++ p → defectDisc p e = 0` in 3 lines!
      intro hcomm
      have hcp := congrArg patCarry hcomm
      rw [patCarry_append_28b, patCarry_append_28b] at hcp
      have hcpZ : (3 : ℤ) ^ e.length * (patCarry p : ℤ) + (2 : ℤ) ^ p.sum * (patCarry e : ℤ) =
          (3 : ℤ) ^ p.length * (patCarry e : ℤ) + (2 : ℤ) ^ e.sum * (patCarry p : ℤ) := by
        exact_mod_cast hcp
      unfold defectDisc
      rw [Nat.cast_sub hp_exp.le]; push_cast
      linarith
  -- Part 2: Exact affine jump & general multi-defect `2`-adic pinning
  have hgen : ∀ (x₀ K L₁ L₂ : ℕ), x₀ % 2 = 1 →
      ∀ (p e : List ℕ), p ≠ [] → e ≠ [] → (∀ a ∈ p, 1 ≤ a) → (∀ a ∈ e, 1 ≤ a) →
        2 ^ p.sum < 3 ^ p.length →
        HasBlockRun x₀ K p L₁ →
        syrValVec (syrOdd x₀ (K + L₁ * p.length)) e.length = e →
        HasBlockRun x₀ (K + L₁ * p.length + e.length) p L₂ →
        let D := 3 ^ p.length - 2 ^ p.sum
        let C := patCarry p
        let x₁ := syrOdd x₀ (K + L₁ * p.length)
        let x₂ := syrOdd x₀ (K + L₁ * p.length + e.length)
        ((2 : ℤ) ^ e.sum * ((D * x₂ + C : ℕ) : ℤ) =
          (3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) + defectDisc p e) ∧
        (defectDisc p e ≠ 0 →
          let ν := twoVal (defectDisc p e).natAbs
          ν < L₂ * p.sum + e.sum + 1 →
          let q := (D * syrOdd x₀ K + C) / 2 ^ (L₁ * p.sum + ν)
          twoVal (D * x₁ + C) = ν ∧
          twoVal (D * syrOdd x₀ K + C) = L₁ * p.sum + ν ∧
          2 ^ (L₁ * p.sum + ν) * q = D * syrOdd x₀ K + C ∧
          q % 2 = 1 ∧
          (2 : ℤ) ^ (L₂ * p.sum + e.sum + 1 - ν) ∣
            ((3 : ℤ) ^ (L₁ * p.length + e.length) * (q : ℤ) + defectDisc p e / (2 : ℤ) ^ ν)) := by
    intro x₀ K L₁ L₂ hx₀ p e hp_ne he_ne hp_pos he_pos hp_exp hrun1 hdef hrun2
    dsimp only
    set D := 3 ^ p.length - 2 ^ p.sum
    set C := patCarry p
    set x₁ := syrOdd x₀ (K + L₁ * p.length)
    set x₂ := syrOdd x₀ (K + L₁ * p.length + e.length)
    have hspec_e : 2 ^ e.sum * x₂ = 3 ^ e.length * x₁ + patCarry e := by
      have h := patCarry_spec_28b e x₁ hdef
      have hx2_eq : syrOdd x₁ e.length = x₂ := (syrOdd_add_28b x₀ (K + L₁ * p.length) e.length).symm
      rwa [hx2_eq] at h
    have hjump : (2 : ℤ) ^ e.sum * ((D * x₂ + C : ℕ) : ℤ) =
        (3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) + defectDisc p e := by
      have hspecZ : (2 : ℤ) ^ e.sum * (x₂ : ℤ) = (3 : ℤ) ^ e.length * (x₁ : ℤ) + (patCarry e : ℤ) := by
        exact_mod_cast hspec_e
      unfold defectDisc
      push_cast
      calc (2 : ℤ) ^ e.sum * ((D : ℤ) * (x₂ : ℤ) + (C : ℤ))
          = (D : ℤ) * ((2 : ℤ) ^ e.sum * (x₂ : ℤ)) + (2 : ℤ) ^ e.sum * (C : ℤ) := by ring
        _ = (D : ℤ) * ((3 : ℤ) ^ e.length * (x₁ : ℤ) + (patCarry e : ℤ)) + (2 : ℤ) ^ e.sum * (C : ℤ) := by rw [hspecZ]
        _ = (3 : ℤ) ^ e.length * ((D : ℤ) * (x₁ : ℤ) + (C : ℤ)) +
              ((D : ℤ) * (patCarry e : ℤ) - (C : ℤ) * ((3 : ℤ) ^ e.length - (2 : ℤ) ^ e.sum)) := by ring
    refine ⟨hjump, fun hdisc_ne hν_lt => ?_⟩
    set ν := twoVal (defectDisc p e).natAbs
    have hdisc_pos : 0 < (defectDisc p e).natAbs := Int.natAbs_pos.mpr hdisc_ne
    have hdisc_spec := twoVal_spec_28b hdisc_pos
    set δ : ℤ := defectDisc p e / (2 : ℤ) ^ ν
    have h2ν_dvd_disc : (2 : ℤ) ^ ν ∣ defectDisc p e := by
      have hnat : 2 ^ ν ∣ (defectDisc p e).natAbs := ⟨(defectDisc p e).natAbs / 2 ^ ν, hdisc_spec.1.symm⟩
      exact Int.natCast_dvd.mpr hnat
    have hdisc_fac : defectDisc p e = (2 : ℤ) ^ ν * δ := (Int.mul_ediv_cancel' h2ν_dvd_disc).symm
    have hδ_odd : ¬ ((2 : ℤ) ∣ δ) := by
      intro ⟨t, ht⟩
      have hnat_dvd : 2 ^ (ν + 1) ∣ (defectDisc p e).natAbs := by
        have h1 : (2 : ℤ) ^ (ν + 1) ∣ defectDisc p e := by
          refine ⟨t, ?_⟩; rw [hdisc_fac, ht, pow_succ]; ring
        exact Int.natCast_dvd.mp (by simpa using h1)
      have hq : 2 ∣ (defectDisc p e).natAbs / 2 ^ ν := by
        rcases hnat_dvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hmul : 2 ^ ν * ((defectDisc p e).natAbs / 2 ^ ν) = 2 ^ ν * (2 * m) := by
          rw [hdisc_spec.1, hm, pow_succ]; ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos ν) hmul
      have hodd_d : ((defectDisc p e).natAbs / 2 ^ ν) % 2 = 1 := hdisc_spec.2
      omega
    -- Divisibility of `D * x₂ + C` from `hrun2`
    have hlb2 := divergent_expanding_block_run_lower_bound hx₀ hp_ne hp_pos hp_exp hrun2
    dsimp only at hlb2
    have hD_pos : 0 < D := hlb2.1.1
    have hC_pos : 0 < C := hlb2.1.2
    have hdvd_x2 : 2 ^ (L₂ * p.sum + 1) ∣ (D * x₂ + C) := hlb2.2.2.1.1
    have hdvd_lhs : (2 : ℤ) ^ (L₂ * p.sum + e.sum + 1) ∣
        ((3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) + defectDisc p e) := by
      rw [← hjump]
      rcases hdvd_x2 with ⟨m, hm⟩
      refine ⟨(m : ℤ), ?_⟩
      have hmZ : ((D * x₂ + C : ℕ) : ℤ) = (2 : ℤ) ^ (L₂ * p.sum + 1) * (m : ℤ) := by exact_mod_cast hm
      rw [hmZ, show L₂ * p.sum + e.sum + 1 = e.sum + (L₂ * p.sum + 1) by omega, pow_add]
      ring
    -- Exact valuation `twoVal (D * x₁ + C) = ν`
    have hx1_pos : 0 < D * x₁ + C := by omega
    have hx1_spec := twoVal_spec_28b hx1_pos
    set v := twoVal (D * x₁ + C)
    set m₁ := (D * x₁ + C) / 2 ^ v
    have hv_eq_ν : v = ν := by
      have hdvd_ν1 : (2 : ℤ) ^ (ν + 1) ∣ ((3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) + defectDisc p e) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdvd_lhs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `v < ν`: `2^(v+1)` divides both `defectDisc` and the sum ⇒ `2^(v+1) ∣ 3^|e| * 2^v * m₁`!
        have h1 : (2 : ℤ) ^ (v + 1) ∣ ((3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) + defectDisc p e) :=
          dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdvd_ν1
        have h2 : (2 : ℤ) ^ (v + 1) ∣ defectDisc p e :=
          dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h2ν_dvd_disc
        have h3 : (2 : ℤ) ^ (v + 1) ∣ (3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) := by
          have := dvd_sub h1 h2; simpa using this
        have hnat : 2 ^ (v + 1) ∣ 3 ^ e.length * (D * x₁ + C) := by exact_mod_cast h3
        rw [← hx1_spec.1] at hnat
        have h2dvd : 2 ∣ 3 ^ e.length * m₁ := by
          rcases hnat with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have hmul : 2 ^ v * (3 ^ e.length * m₁) = 2 ^ v * (2 * t) := by
            calc 2 ^ v * (3 ^ e.length * m₁) = 3 ^ e.length * (2 ^ v * m₁) := by ring
              _ = 2 ^ (v + 1) * t := ht
              _ = 2 ^ v * (2 * t) := by rw [pow_succ]; ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hmul
        have hodd : (3 ^ e.length * m₁) % 2 = 1 := by
          rw [Nat.mul_mod, three_pow_odd_28b, hx1_spec.2]
        omega
      · -- `ν < v`: `2^(ν+1)` divides `D*x₁ + C` and the sum ⇒ `2^(ν+1) ∣ 2^ν * δ`!
        have h2 : (2 : ℤ) ^ (ν + 1) ∣ (3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) := by
          have hnat : 2 ^ (ν + 1) ∣ D * x₁ + C :=
            dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ⟨m₁, hx1_spec.1.symm⟩
          have hZ : (2 : ℤ) ^ (ν + 1) ∣ ((D * x₁ + C : ℕ) : ℤ) := by exact_mod_cast hnat
          exact dvd_mul_of_dvd_right hZ _
        have h3 : (2 : ℤ) ^ (ν + 1) ∣ defectDisc p e := by
          have := dvd_sub hdvd_ν1 h2; simpa using this
        rw [hdisc_fac, pow_succ] at h3
        rcases h3 with ⟨t, ht⟩
        have hδ_ev : (2 : ℤ) ∣ δ := by
          refine ⟨t, ?_⟩
          have h2ν_ne : (2 : ℤ) ^ ν ≠ 0 := by positivity
          have : (2 : ℤ) ^ ν * δ = (2 : ℤ) ^ ν * (2 * t) := by linarith
          exact mul_left_cancel₀ h2ν_ne this
        exact hδ_odd hδ_ev
    -- Pull valuation back to `D * x_K + C` via `hrun1`
    have hlb1 := divergent_expanding_block_run_lower_bound hx₀ hp_ne hp_pos hp_exp hrun1
    dsimp only at hlb1
    have haff1 : 2 ^ (L₁ * p.sum) * (D * x₁ + C) = 3 ^ (L₁ * p.length) * (D * syrOdd x₀ K + C) := hlb1.2.1
    have hxk_pos : 0 < D * syrOdd x₀ K + C := by omega
    have hvK : twoVal (D * syrOdd x₀ K + C) = L₁ * p.sum + ν := by
      have h1 := congrArg twoVal haff1
      rw [twoVal_two_pow_mul_28b hx1_pos, mul_comm (3 ^ (L₁ * p.length)),
          twoVal_mul_odd_28b hxk_pos (three_pow_odd_28b _)] at h1
      rw [← h1]
      exact congrArg (L₁ * p.sum + ·) hv_eq_ν
    have hxk_spec := twoVal_spec_28b hxk_pos
    rw [hvK] at hxk_spec
    set q := (D * syrOdd x₀ K + C) / 2 ^ (L₁ * p.sum + ν)
    -- Exact quotient congruence
    have hcong : (2 : ℤ) ^ (L₂ * p.sum + e.sum + 1 - ν) ∣
        ((3 : ℤ) ^ (L₁ * p.length + e.length) * (q : ℤ) + δ) := by
      have hcomb : (2 : ℤ) ^ (L₁ * p.sum + e.sum) * ((D * x₂ + C : ℕ) : ℤ) =
          (3 : ℤ) ^ (L₁ * p.length + e.length) * ((D * syrOdd x₀ K + C : ℕ) : ℤ) +
            (2 : ℤ) ^ (L₁ * p.sum) * defectDisc p e := by
        have haff1Z : (2 : ℤ) ^ (L₁ * p.sum) * ((D * x₁ + C : ℕ) : ℤ) =
            (3 : ℤ) ^ (L₁ * p.length) * ((D * syrOdd x₀ K + C : ℕ) : ℤ) := by exact_mod_cast haff1
        rw [pow_add, pow_add]
        calc (2 : ℤ) ^ (L₁ * p.sum) * (2 : ℤ) ^ e.sum * ((D * x₂ + C : ℕ) : ℤ)
            = (2 : ℤ) ^ (L₁ * p.sum) * ((2 : ℤ) ^ e.sum * ((D * x₂ + C : ℕ) : ℤ)) := by ring
          _ = (2 : ℤ) ^ (L₁ * p.sum) * ((3 : ℤ) ^ e.length * ((D * x₁ + C : ℕ) : ℤ) + defectDisc p e) := by rw [hjump]
          _ = (3 : ℤ) ^ e.length * ((2 : ℤ) ^ (L₁ * p.sum) * ((D * x₁ + C : ℕ) : ℤ)) +
                (2 : ℤ) ^ (L₁ * p.sum) * defectDisc p e := by ring
          _ = (3 : ℤ) ^ e.length * ((3 : ℤ) ^ (L₁ * p.length) * ((D * syrOdd x₀ K + C : ℕ) : ℤ)) +
                (2 : ℤ) ^ (L₁ * p.sum) * defectDisc p e := by rw [haff1Z]
          _ = _ := by ring
      have hqZ : ((D * syrOdd x₀ K + C : ℕ) : ℤ) = (2 : ℤ) ^ (L₁ * p.sum + ν) * (q : ℤ) := by
        exact_mod_cast hxk_spec.1.symm
      rcases hdvd_x2 with ⟨m₂, hm₂⟩
      have hm₂Z : ((D * x₂ + C : ℕ) : ℤ) = (2 : ℤ) ^ (L₂ * p.sum + 1) * (m₂ : ℤ) := by exact_mod_cast hm₂
      refine ⟨(m₂ : ℤ), ?_⟩
      have hmul_eq : (2 : ℤ) ^ (L₁ * p.sum + ν) * ((3 : ℤ) ^ (L₁ * p.length + e.length) * (q : ℤ) + δ) =
          (2 : ℤ) ^ (L₁ * p.sum + ν) * ((2 : ℤ) ^ (L₂ * p.sum + e.sum + 1 - ν) * (m₂ : ℤ)) := by
        calc (2 : ℤ) ^ (L₁ * p.sum + ν) * ((3 : ℤ) ^ (L₁ * p.length + e.length) * (q : ℤ) + δ)
            = (3 : ℤ) ^ (L₁ * p.length + e.length) * ((2 : ℤ) ^ (L₁ * p.sum + ν) * (q : ℤ)) +
                (2 : ℤ) ^ (L₁ * p.sum) * ((2 : ℤ) ^ ν * δ) := by rw [pow_add]; ring
          _ = (3 : ℤ) ^ (L₁ * p.length + e.length) * ((D * syrOdd x₀ K + C : ℕ) : ℤ) +
                (2 : ℤ) ^ (L₁ * p.sum) * defectDisc p e := by rw [← hqZ, ← hdisc_fac]
          _ = (2 : ℤ) ^ (L₁ * p.sum + e.sum) * ((D * x₂ + C : ℕ) : ℤ) := hcomb.symm
          _ = (2 : ℤ) ^ (L₁ * p.sum + e.sum) * ((2 : ℤ) ^ (L₂ * p.sum + 1) * (m₂ : ℤ)) := by rw [hm₂Z]
          _ = (2 : ℤ) ^ (L₁ * p.sum + ν) * ((2 : ℤ) ^ (L₂ * p.sum + e.sum + 1 - ν) * (m₂ : ℤ)) := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
              congr 2; omega
      exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (L₁ * p.sum + ν) ≠ 0) hmul_eq
    exact ⟨hv_eq_ν, hvK, hxk_spec.1, hxk_spec.2, hcong⟩
  -- Part 3: Concrete instantiations for `p = [1, 2]` with `e = [1]` and `e = [1, 1]`
  have hdisc1 : defectDisc [1, 2] [1] = -4 := by decide
  have hdisc11 : defectDisc [1, 2] [1, 1] = -20 := by decide
  have h9_mod8 : ∀ n : ℕ, 9 ^ n % 8 = 1 := by
    intro n; induction n with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hinst1 : ∀ x₀ K L₁ L₂ : ℕ, x₀ % 2 = 1 → 1 ≤ L₂ →
      HasBlockRun x₀ K [1, 2] L₁ →
      syrValVec (syrOdd x₀ (K + 2 * L₁)) 1 = [1] →
      HasBlockRun x₀ (K + 2 * L₁ + 1) [1, 2] L₂ →
      let q := (syrOdd x₀ K + 5) / 2 ^ (3 * L₁ + 2)
      twoVal (syrOdd x₀ K + 5) = 3 * L₁ + 2 ∧
      2 ^ (3 * L₁ + 2) * q = syrOdd x₀ K + 5 ∧
      q % 8 = 3 ∧
      syrOdd x₀ (K + 2 * L₁ + 1) + 5 = 2 * (3 * 9 ^ L₁ * q - 1) ∧
      2 ^ (3 * L₂) ∣ (3 * 9 ^ L₁ * q - 1) := by
    intro x₀ K L₁ L₂ hx₀ hL₂ hrun1 hdef hrun2
    dsimp only
    have hg := hgen x₀ K L₁ L₂ hx₀ [1, 2] [1] (by decide) (by decide) (by simp) (by simp) (by decide)
      hrun1 (by simpa [show L₁ * 2 = 2 * L₁ by ring] using hdef)
      (by simpa [show L₁ * 2 = 2 * L₁ by ring] using hrun2)
    dsimp only at hg
    have hD : 3 ^ ([1, 2] : List ℕ).length - 2 ^ ([1, 2] : List ℕ).sum = 1 := by decide
    have hC : patCarry [1, 2] = 5 := by decide
    have hν : twoVal (defectDisc [1, 2] [1]).natAbs = 2 := by
      rw [hdisc1]; show twoVal 4 = 2
      rw [show (4 : ℕ) = 2 * 2 by decide, twoVal_two_mul_28b (by decide),
          show (2 : ℕ) = 2 * 1 by decide, twoVal_two_mul_28b (by decide), twoVal_of_odd_28b (by decide)]
    have hpin := hg.2 (by rw [hdisc1]; decide)
      (by rw [hν]; simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
    rw [hD, hC, hν] at hpin
    simp only [one_mul, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      Nat.zero_add, Nat.add_zero] at hpin
    have hmul3 : L₁ * 3 = 3 * L₁ := by ring
    have hmul32 : L₂ * 3 = 3 * L₂ := by ring
    rw [hmul3, hmul32] at hpin
    set q := (syrOdd x₀ K + 5) / 2 ^ (3 * L₁ + 2)
    have hq_odd : q % 2 = 1 := hpin.2.2.2.1
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h => by rw [h] at hq_odd; norm_num at hq_odd
    have h39 : 3 ^ (L₁ * 2 + 1) = 3 * 9 ^ L₁ := by
      rw [pow_succ, mul_comm L₁ 2, pow_mul]; norm_num; ring
    have hjump_eq : syrOdd x₀ (K + 2 * L₁ + 1) + 5 = 2 * (3 * 9 ^ L₁ * q - 1) := by
      have hj := hg.1
      rw [hD, hC, hdisc1] at hj
      have hlb1 := (divergent_expanding_block_run_lower_bound hx₀ (p := [1, 2]) (by decide)
        (by simp) (by decide) hrun1).2.1
      rw [hD, hC] at hlb1
      simp only [one_mul, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
        Nat.zero_add, Nat.add_zero] at hlb1 hj
      rw [show L₁ * 2 = 2 * L₁ by ring] at hlb1 hj
      rw [show L₁ * 3 = 3 * L₁ by ring] at hlb1
      have hlb1Z : (2 : ℤ) ^ (3 * L₁) * ((syrOdd x₀ (K + 2 * L₁) + 5 : ℕ) : ℤ) =
          (3 : ℤ) ^ (2 * L₁) * ((syrOdd x₀ K + 5 : ℕ) : ℤ) := by exact_mod_cast hlb1
      have hqZ : ((syrOdd x₀ K + 5 : ℕ) : ℤ) = (2 : ℤ) ^ (3 * L₁ + 2) * (q : ℤ) := by
        exact_mod_cast hpin.2.2.1.symm
      have hmulZ : (2 : ℤ) ^ (3 * L₁ + 1) * ((syrOdd x₀ (K + 2 * L₁ + 1) + 5 : ℕ) : ℤ) =
          (2 : ℤ) ^ (3 * L₁ + 1) * (2 * (3 * (9 : ℤ) ^ L₁ * (q : ℤ) - 1)) := by
        have h9 : (3 : ℤ) ^ (2 * L₁) = (9 : ℤ) ^ L₁ := by rw [pow_mul]; norm_num
        calc (2 : ℤ) ^ (3 * L₁ + 1) * ((syrOdd x₀ (K + 2 * L₁ + 1) + 5 : ℕ) : ℤ)
            = (2 : ℤ) ^ (3 * L₁) * (2 ^ 1 * ((syrOdd x₀ (K + 2 * L₁ + 1) + 5 : ℕ) : ℤ)) := by
                rw [pow_succ]; ring
          _ = (2 : ℤ) ^ (3 * L₁) * (3 ^ 1 * ((syrOdd x₀ (K + 2 * L₁) + 5 : ℕ) : ℤ) + -4) := by rw [hj]
          _ = 3 * ((2 : ℤ) ^ (3 * L₁) * ((syrOdd x₀ (K + 2 * L₁) + 5 : ℕ) : ℤ)) - 4 * (2 : ℤ) ^ (3 * L₁) := by ring
          _ = 3 * ((9 : ℤ) ^ L₁ * ((2 : ℤ) ^ (3 * L₁ + 2) * (q : ℤ))) - 4 * (2 : ℤ) ^ (3 * L₁) := by
              rw [hlb1Z, h9, hqZ]
          _ = (2 : ℤ) ^ (3 * L₁ + 1) * (2 * (3 * (9 : ℤ) ^ L₁ * (q : ℤ) - 1)) := by
              rw [pow_add, pow_succ]; ring
      have heqZ := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (3 * L₁ + 1) ≠ 0) hmulZ
      have hge1 : 1 ≤ 3 * 9 ^ L₁ * q := by
        have : 1 ≤ 9 ^ L₁ := Nat.one_le_pow _ _ (by decide); nlinarith
      have hcast_sub : ((3 * 9 ^ L₁ * q - 1 : ℕ) : ℤ) = 3 * (9 : ℤ) ^ L₁ * (q : ℤ) - 1 := by
        rw [Nat.cast_sub hge1]; push_cast; rfl
      rw [← hcast_sub] at heqZ
      exact_mod_cast heqZ
    have hdvd_nat : 2 ^ (3 * L₂) ∣ (3 * 9 ^ L₁ * q - 1) := by
      have hc := hpin.2.2.2.2
      rw [hdisc1, show (-4 : ℤ) / (2 : ℤ) ^ 2 = -1 by decide,
          show 3 * L₂ + 1 + 1 - 2 = 3 * L₂ by omega] at hc
      have h39Z : (3 : ℤ) ^ (L₁ * 2 + 1) = 3 * (9 : ℤ) ^ L₁ := by exact_mod_cast h39
      rw [h39Z] at hc
      have hge1 : 1 ≤ 3 * 9 ^ L₁ * q := by
        have : 1 ≤ 9 ^ L₁ := Nat.one_le_pow _ _ (by decide); nlinarith
      have hcast_sub : ((3 * 9 ^ L₁ * q - 1 : ℕ) : ℤ) = 3 * (9 : ℤ) ^ L₁ * (q : ℤ) + -1 := by
        rw [Nat.cast_sub hge1]; push_cast; ring
      rw [← hcast_sub] at hc
      exact_mod_cast hc
    have hq_mod8 : q % 8 = 3 := by
      have h8dvd : 8 ∣ (3 * 9 ^ L₁ * q - 1) :=
        dvd_trans (show 8 ∣ 2 ^ (3 * L₂) by
          have : 3 ≤ 3 * L₂ := by omega
          simpa using Nat.pow_dvd_pow 2 this) hdvd_nat
      have hge1 : 1 ≤ 3 * 9 ^ L₁ * q := by
        have : 1 ≤ 9 ^ L₁ := Nat.one_le_pow _ _ (by decide); nlinarith
      have hm1 : (3 * 9 ^ L₁ * q) % 8 = 1 := by omega
      have h9m := h9_mod8 L₁
      have hm2 : (3 * 9 ^ L₁ * q) % 8 = (3 * (q % 8)) % 8 := by
        rw [Nat.mul_mod, Nat.mul_mod 3, h9m]
      rw [hm2] at hm1
      omega
    exact ⟨hpin.2.1, hpin.2.2.1, hq_mod8, hjump_eq, hdvd_nat⟩
  have hinst11 : ∀ x₀ K L₁ L₂ : ℕ, x₀ % 2 = 1 → 1 ≤ L₂ →
      HasBlockRun x₀ K [1, 2] L₁ →
      syrValVec (syrOdd x₀ (K + 2 * L₁)) 2 = [1, 1] →
      HasBlockRun x₀ (K + 2 * L₁ + 2) [1, 2] L₂ →
      let q := (syrOdd x₀ K + 5) / 2 ^ (3 * L₁ + 2)
      twoVal (syrOdd x₀ K + 5) = 3 * L₁ + 2 ∧
      2 ^ (3 * L₁ + 2) * q = syrOdd x₀ K + 5 ∧
      q % 8 = 5 ∧
      syrOdd x₀ (K + 2 * L₁ + 2) + 5 = 9 ^ (L₁ + 1) * q - 5 ∧
      2 ^ (3 * L₂ + 1) ∣ (9 ^ (L₁ + 1) * q - 5) := by
    intro x₀ K L₁ L₂ hx₀ hL₂ hrun1 hdef hrun2
    dsimp only
    have hg := hgen x₀ K L₁ L₂ hx₀ [1, 2] [1, 1] (by decide) (by decide) (by simp) (by simp) (by decide)
      hrun1 (by simpa [show L₁ * 2 = 2 * L₁ by ring] using hdef)
      (by simpa [show L₁ * 2 = 2 * L₁ by ring] using hrun2)
    dsimp only at hg
    have hD : 3 ^ ([1, 2] : List ℕ).length - 2 ^ ([1, 2] : List ℕ).sum = 1 := by decide
    have hC : patCarry [1, 2] = 5 := by decide
    have hν : twoVal (defectDisc [1, 2] [1, 1]).natAbs = 2 := by
      rw [hdisc11]; show twoVal 20 = 2
      rw [show (20 : ℕ) = 2 * 10 by decide, twoVal_two_mul_28b (by decide),
          show (10 : ℕ) = 2 * 5 by decide, twoVal_two_mul_28b (by decide), twoVal_of_odd_28b (by decide)]
    have hpin := hg.2 (by rw [hdisc11]; decide)
      (by rw [hν]; simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
    rw [hD, hC, hν] at hpin
    simp only [one_mul, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      Nat.zero_add, Nat.add_zero] at hpin
    have hmul3 : L₁ * 3 = 3 * L₁ := by ring
    have hmul32 : L₂ * 3 = 3 * L₂ := by ring
    rw [hmul3, hmul32] at hpin
    set q := (syrOdd x₀ K + 5) / 2 ^ (3 * L₁ + 2)
    have hq_odd : q % 2 = 1 := hpin.2.2.2.1
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h => by rw [h] at hq_odd; norm_num at hq_odd
    have h9p : 3 ^ (L₁ * 2 + 2) = 9 ^ (L₁ + 1) := by
      rw [show L₁ * 2 + 2 = 2 * (L₁ + 1) by ring, pow_mul]; norm_num
    have hge5 : 5 ≤ 9 ^ (L₁ + 1) * q := by
      have : 9 ≤ 9 ^ (L₁ + 1) := by
        calc 9 = 9 ^ 1 := by norm_num
          _ ≤ 9 ^ (L₁ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hjump_eq : syrOdd x₀ (K + 2 * L₁ + 2) + 5 = 9 ^ (L₁ + 1) * q - 5 := by
      have hj := hg.1
      rw [hD, hC, hdisc11] at hj
      have hlb1 := (divergent_expanding_block_run_lower_bound hx₀ (p := [1, 2]) (by decide)
        (by simp) (by decide) hrun1).2.1
      rw [hD, hC] at hlb1
      simp only [one_mul, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
        Nat.zero_add, Nat.add_zero] at hlb1 hj
      rw [show L₁ * 2 = 2 * L₁ by ring] at hlb1 hj
      rw [show L₁ * 3 = 3 * L₁ by ring] at hlb1
      have hlb1Z : (2 : ℤ) ^ (3 * L₁) * ((syrOdd x₀ (K + 2 * L₁) + 5 : ℕ) : ℤ) =
          (3 : ℤ) ^ (2 * L₁) * ((syrOdd x₀ K + 5 : ℕ) : ℤ) := by exact_mod_cast hlb1
      have hqZ : ((syrOdd x₀ K + 5 : ℕ) : ℤ) = (2 : ℤ) ^ (3 * L₁ + 2) * (q : ℤ) := by
        exact_mod_cast hpin.2.2.1.symm
      have hmulZ : (2 : ℤ) ^ (3 * L₁ + 2) * ((syrOdd x₀ (K + 2 * L₁ + 2) + 5 : ℕ) : ℤ) =
          (2 : ℤ) ^ (3 * L₁ + 2) * ((9 : ℤ) ^ (L₁ + 1) * (q : ℤ) - 5) := by
        have h9 : (3 : ℤ) ^ (2 * L₁) = (9 : ℤ) ^ L₁ := by rw [pow_mul]; norm_num
        calc (2 : ℤ) ^ (3 * L₁ + 2) * ((syrOdd x₀ (K + 2 * L₁ + 2) + 5 : ℕ) : ℤ)
            = (2 : ℤ) ^ (3 * L₁) * (2 ^ 2 * ((syrOdd x₀ (K + 2 * L₁ + 2) + 5 : ℕ) : ℤ)) := by
                rw [pow_add]; ring
          _ = (2 : ℤ) ^ (3 * L₁) * (3 ^ 2 * ((syrOdd x₀ (K + 2 * L₁) + 5 : ℕ) : ℤ) + -20) := by rw [hj]
          _ = 9 * ((2 : ℤ) ^ (3 * L₁) * ((syrOdd x₀ (K + 2 * L₁) + 5 : ℕ) : ℤ)) - 20 * (2 : ℤ) ^ (3 * L₁) := by ring
          _ = 9 * ((9 : ℤ) ^ L₁ * ((2 : ℤ) ^ (3 * L₁ + 2) * (q : ℤ))) - 20 * (2 : ℤ) ^ (3 * L₁) := by
              rw [hlb1Z, h9, hqZ]
          _ = (2 : ℤ) ^ (3 * L₁ + 2) * ((9 : ℤ) ^ (L₁ + 1) * (q : ℤ) - 5) := by
              rw [pow_succ, pow_add]; ring
      have heqZ := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (3 * L₁ + 2) ≠ 0) hmulZ
      have hcast_sub : ((9 ^ (L₁ + 1) * q - 5 : ℕ) : ℤ) = (9 : ℤ) ^ (L₁ + 1) * (q : ℤ) - 5 := by
        rw [Nat.cast_sub hge5]; push_cast; rfl
      rw [← hcast_sub] at heqZ
      exact_mod_cast heqZ
    have hdvd_nat : 2 ^ (3 * L₂ + 1) ∣ (9 ^ (L₁ + 1) * q - 5) := by
      have hc := hpin.2.2.2.2
      rw [hdisc11, show (-20 : ℤ) / (2 : ℤ) ^ 2 = -5 by decide,
          show 3 * L₂ + 2 + 1 - 2 = 3 * L₂ + 1 by omega] at hc
      have h9pZ : (3 : ℤ) ^ (L₁ * 2 + 2) = (9 : ℤ) ^ (L₁ + 1) := by exact_mod_cast h9p
      rw [h9pZ] at hc
      have hcast_sub : ((9 ^ (L₁ + 1) * q - 5 : ℕ) : ℤ) = (9 : ℤ) ^ (L₁ + 1) * (q : ℤ) + -5 := by
        rw [Nat.cast_sub hge5]; push_cast; ring
      rw [← hcast_sub] at hc
      exact_mod_cast hc
    have hq_mod8 : q % 8 = 5 := by
      have h8dvd : 8 ∣ (9 ^ (L₁ + 1) * q - 5) :=
        dvd_trans (show 8 ∣ 2 ^ (3 * L₂ + 1) by
          have : 3 ≤ 3 * L₂ + 1 := by omega
          simpa using Nat.pow_dvd_pow 2 this) hdvd_nat
      have hm1 : (9 ^ (L₁ + 1) * q) % 8 = 5 := by omega
      have h9m := h9_mod8 (L₁ + 1)
      have hm2 : (9 ^ (L₁ + 1) * q) % 8 = q % 8 := by rw [Nat.mul_mod, h9m]; simp
      omega
    exact ⟨hpin.2.1, hpin.2.2.1, hq_mod8, hjump_eq, hdvd_nat⟩
  exact ⟨hfp, hgen, ⟨hdisc1, hdisc11⟩, hinst1, hinst11⟩

/-! ### 2.3 Exact `aperSeq` Multi-Defect Recurrence, Two-Scale Mahler-`Z` Lock & Shrinking-Cantor Zero-Outer-Measure Rigidity -/

private def p12Sum (r : ℕ) : ℕ := 3 * (r / 2) + r % 2

private theorem aperTail_lt_five_of_odd {K : ℕ} (hK : K % 2 = 1) : aperTail K < 5 := by
  -- Term-by-term comparison against the periodic `[1, 2]` tail series whose sum is exact `5`!
  have hvals := wave24c_honest_wall.1
  have hsum_add : ∀ a r : ℕ, aperSum (a + r) = aperSum a + ∑ j ∈ Finset.range r, aperSeq (a + j) := by
    intro a r
    induction r with
    | zero => simp [aperSum]
    | succ r ih =>
      unfold aperSum at ih ⊢
      rw [show a + (r + 1) = (a + r) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hdiff_eq : ∀ a r : ℕ, aperSum (a + r) - aperSum a = ∑ j ∈ Finset.range r, aperSeq (a + j) := by
    intro a r; rw [hsum_add a r]; omega
  have hodd_one : ∀ n : ℕ, n % 2 = 1 → aperSeq n = 1 := by
    intro n hn; unfold aperSeq
    simp only [show ¬ (n % 2 = 0) by omega, false_and, ↓reduceIte]
  have hle_p12 : ∀ r : ℕ, aperSum (K + r) - aperSum K ≤ p12Sum r := by
    intro r
    rw [hdiff_eq K r]
    induction r with
    | zero => simp [p12Sum]
    | succ r ih =>
      rw [Finset.sum_range_succ]
      unfold p12Sum at ih ⊢
      by_cases hr : r % 2 = 0
      · have h1 : aperSeq (K + r) = 1 := hodd_one (K + r) (by omega)
        omega
      · have h2 : aperSeq (K + r) ≤ 2 := by have := hvals (K + r); omega
        omega
  -- Strict drop at the next even square `target = (2 * (K + 1))^2 > K`
  set m := K + 1
  set target := (2 * m) * (2 * m)
  have hK_lt : K < target := by dsimp only [target, m]; nlinarith
  set r0 := target - K
  have hr0_eq : K + r0 = target := Nat.add_sub_cancel' hK_lt.le
  have htev : target % 2 = 0 := by
    dsimp only [target]; rw [show (2 * m) * (2 * m) = 2 * (2 * m * m) by ring]; exact Nat.mul_mod_right 2 _
  have hr0_odd : r0 % 2 = 1 := by omega
  have ha_sq : aperSeq (K + r0) = 1 := by
    rw [hr0_eq]; unfold aperSeq
    have hsq : Nat.sqrt target = 2 * m := Nat.sqrt_eq (2 * m)
    simp only [hsq, show (2 * m) * (2 * m) = target from rfl, ne_eq, not_true_eq_false,
      and_false, ↓reduceIte]
  have hlt_at : aperSum (K + (r0 + 1)) - aperSum K < p12Sum (r0 + 1) := by
    rw [hdiff_eq K (r0 + 1), Finset.sum_range_succ, ha_sq]
    have hpre := hle_p12 r0
    rw [hdiff_eq K r0] at hpre
    unfold p12Sum at hpre ⊢
    omega
  -- Exact sum of `∑' r, 2^(p12Sum r) / 3^(r + 1) = 5`
  have hpair_term : ∀ j : ℕ,
      (2 : ℝ) ^ p12Sum (2 * j) / (3 : ℝ) ^ (2 * j + 1) +
        (2 : ℝ) ^ p12Sum (2 * j + 1) / (3 : ℝ) ^ (2 * j + 2) =
      (5 / 9 : ℝ) * (8 / 9 : ℝ) ^ j := by
    intro j
    have h1 : p12Sum (2 * j) = 3 * j := by unfold p12Sum; omega
    have h2 : p12Sum (2 * j + 1) = 3 * j + 1 := by unfold p12Sum; omega
    have h23 : (2 : ℝ) ^ (3 * j) = (8 : ℝ) ^ j := by rw [pow_mul]; norm_num
    have h32 : (3 : ℝ) ^ (2 * j) = (9 : ℝ) ^ j := by rw [pow_mul]; norm_num
    have h21 : (2 : ℝ) ^ (3 * j + 1) = 2 * (8 : ℝ) ^ j := by rw [pow_succ, h23]; ring
    have h31 : (3 : ℝ) ^ (2 * j + 1) = 3 * (9 : ℝ) ^ j := by rw [pow_succ, h32]; ring
    have h32' : (3 : ℝ) ^ (2 * j + 2) = 9 * (9 : ℝ) ^ j := by rw [pow_add, h32]; norm_num; ring
    rw [h1, h2, h23, h21, h31, h32', div_pow]
    ring
  have hp12_sum : Summable (fun r : ℕ => (2 : ℝ) ^ p12Sum r / (3 : ℝ) ^ (r + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_)
      ((summable_geometric_of_lt_one (r := (29 / 30 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 / 3))
    have h2p : 2 * p12Sum r ≤ 3 * r + 1 := by unfold p12Sum; omega
    have hsq : ((2 : ℝ) ^ p12Sum r) ^ 2 ≤ (2 * (29 / 10 : ℝ) ^ r) ^ 2 := by
      have h1 : ((2 : ℝ) ^ p12Sum r) ^ 2 = (2 : ℝ) ^ (2 * p12Sum r) := by rw [← pow_mul, mul_comm]
      have h2 : (2 : ℝ) ^ (2 * p12Sum r) ≤ (2 : ℝ) ^ (3 * r + 1) := pow_le_pow_right₀ (by norm_num) h2p
      have h3 : (2 : ℝ) ^ (3 * r + 1) = 2 * (8 : ℝ) ^ r := by rw [pow_succ, pow_mul]; norm_num; ring
      have h4 : (2 * (29 / 10 : ℝ) ^ r) ^ 2 = 4 * (841 / 100 : ℝ) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have h5 : (8 : ℝ) ^ r ≤ (841 / 100 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
      rw [h1, h4]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 841 / 100) r]
    have hpow2 : (2 : ℝ) ^ p12Sum r ≤ 2 * (29 / 10 : ℝ) ^ r := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p12Sum r),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 10) r]
    rw [pow_succ]
    calc (2 : ℝ) ^ p12Sum r / ((3 : ℝ) ^ r * 3)
        ≤ (2 * (29 / 10 : ℝ) ^ r) / ((3 : ℝ) ^ r * 3) := div_le_div_of_nonneg_right hpow2 (by positivity)
      _ = (2 / 3 : ℝ) * ((29 / 10 : ℝ) ^ r / (3 : ℝ) ^ r) := by ring
      _ = (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r := by rw [← div_pow]; norm_num
  have hp12_val : (∑' r : ℕ, (2 : ℝ) ^ p12Sum r / (3 : ℝ) ^ (r + 1)) = 5 := by
    have hpart_even : ∀ N : ℕ,
        ∑ r ∈ Finset.range (2 * N), (2 : ℝ) ^ p12Sum r / (3 : ℝ) ^ (r + 1) =
        ∑ j ∈ Finset.range N, (5 / 9 : ℝ) * (8 / 9 : ℝ) ^ j := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, add_assoc, hpair_term N]
    have hlim1 : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (2 * N), (2 : ℝ) ^ p12Sum r / (3 : ℝ) ^ (r + 1))
        atTop (nhds (∑' r : ℕ, (2 : ℝ) ^ p12Sum r / (3 : ℝ) ^ (r + 1))) :=
      hp12_sum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have hgeom : Summable (fun j : ℕ => (5 / 9 : ℝ) * (8 / 9 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 / 9)
    have hlim2 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (5 / 9 : ℝ) * (8 / 9 : ℝ) ^ j)
        atTop (nhds 5) := by
      have h := hgeom.hasSum.tendsto_sum_nat
      have hts : (∑' j : ℕ, (5 / 9 : ℝ) * (8 / 9 : ℝ) ^ j) = 5 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rwa [hts] at h
    exact tendsto_nhds_unique hlim1 (by simpa only [← hpart_even] using hlim2)
  have haper_sum : Summable (fun r : ℕ => (2 : ℝ) ^ (aperSum (K + r) - aperSum K) / (3 : ℝ) ^ (r + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun r => div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hle_p12 r)) (by positivity))
      hp12_sum
  unfold aperTail
  rw [← hp12_val]
  exact Summable.tsum_lt_tsum (i := r0 + 1)
    (fun r => div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hle_p12 r)) (by positivity))
    (div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hlt_at) (by positivity))
    haper_sum hp12_sum

private theorem aperSeq_defect_one_one (m : ℕ) :
    aperSeq (4 * m * m + 1 + 2 * (4 * m + 1)) = 1 ∧
    aperSeq (4 * m * m + 1 + 2 * (4 * m + 1) + 1) = 1 := by
  refine ⟨?_, ?_⟩
  · unfold aperSeq
    have hodd : ¬ ((4 * m * m + 1 + 2 * (4 * m + 1)) % 2 = 0) := by
      rw [show 4 * m * m + 1 + 2 * (4 * m + 1) = 2 * (2 * m * m + 4 * m + 1) + 1 by ring]
      omega
    simp only [hodd, false_and, ↓reduceIte]
  · have heq : 4 * m * m + 1 + 2 * (4 * m + 1) + 1 = (2 * (m + 1)) * (2 * (m + 1)) := by ring
    rw [heq]
    unfold aperSeq
    have hsq : Nat.sqrt ((2 * (m + 1)) * (2 * (m + 1))) = 2 * (m + 1) := Nat.sqrt_eq (2 * (m + 1))
    simp only [hsq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]

private theorem aperTail_end_bounds (m : ℕ) (_hm : 1 ≤ m) :
    aperTail (4 * m * m + 1) < 5 ∧
    (20 / 9 : ℝ) < 5 - aperTail (4 * m * m + 1 + 2 * (4 * m + 1)) ∧
    5 - aperTail (4 * m * m + 1 + 2 * (4 * m + 1)) < 4 := by
  have hodd_m : (4 * m * m + 1) % 2 = 1 := by
    rw [show 4 * m * m + 1 = 2 * (2 * m * m) + 1 by ring]; omega
  have hodd_m1 : (4 * (m + 1) * (m + 1) + 1) % 2 = 1 := by
    rw [show 4 * (m + 1) * (m + 1) + 1 = 2 * (2 * (m + 1) * (m + 1)) + 1 by ring]; omega
  have hlt1 : aperTail (4 * m * m + 1) < 5 := aperTail_lt_five_of_odd hodd_m
  have hlt2 : aperTail (4 * (m + 1) * (m + 1) + 1) < 5 := aperTail_lt_five_of_odd hodd_m1
  set e0 := 4 * m * m + 1 + 2 * (4 * m + 1)
  have hdef := aperSeq_defect_one_one m
  have hr1 := (wave24c_honest_wall.2.2.2.1 e0).2.2
  have hr2 := (wave24c_honest_wall.2.2.2.1 (e0 + 1)).2.2
  rw [hdef.1] at hr1
  rw [hdef.2] at hr2
  have hnext : e0 + 1 + 1 = 4 * (m + 1) * (m + 1) + 1 := by dsimp only [e0]; ring
  rw [hnext] at hr2
  have hcomb : 4 * aperTail (4 * (m + 1) * (m + 1) + 1) = 9 * aperTail e0 - 5 := by
    norm_num at hr1 hr2; linarith
  have hgt1 := (wave24c_honest_wall.2.2.2.1 (4 * (m + 1) * (m + 1) + 1)).1
  exact ⟨hlt1, by linarith, by linarith⟩

/-- **Pillar 2.3 Flagship — Exact `aperSeq` Multi-Defect Recurrence, Two-Scale Mahler-`Z` Lock & Shrinking-Cantor Zero-Outer-Measure Rigidity (`aperSeq_multidefect_mahler_z_and_cantor_rigidity`):**
1. Exact `aperSeq` tail envelope: for every `m ≥ 1`, `aperTail (4m² + 1) < 5` and
   `20 / 9 < 5 - aperTail (4m² + 8m + 3) < 4`;
2. On EVERY odd orbit `x₀` realizing `aperSeq` from ANY shift `K₀`:
   - `Summable (syrTerm x₀)` AND `∀ k, mahlerTail x₀ (K₀ + k) = aperTail k`,
   - For EVERY `m ≥ 1`, letting `K_m := K₀ + 4m² + 1`, `L_m := 4m + 1`, `q_m := (x_{K_m} + 5) / 2^{3 L_m + 2}`:
     - **Exact valuation & residue:** `twoVal (x_{K_m} + 5) = 3 L_m + 2 = 12m + 5` AND `q_m % 8 = 5`,
     - **Exact coupled two-run Diophantine equation:** `9^{L_m + 1} * q_m = 2^{3(L_m + 4) + 2} * q_{m + 1} + 5`,
     - **Exact two-scale Mahler-`Z` exponential fractional-part lock:**
       `5 / (9 · 9^{L_m}) < q_m - α_m < 1 / 9^{L_m}`,
       `∀ n : ℤ, 5 / (9 · 9^{L_m}) < |α_m - n|`, and
       `20 / (9 · 9^{L_m}) < 4 q_m - α'_m < 4 / 9^{L_m}`;
3. **Shrinking-Cantor Zero-Outer-Measure Rigidity:** For ANY `K₀ s₀ : ℕ`, ANY bounded interval
   `[A, B]` (`0 ≤ A < B`), and ANY `ε > 0`, there exist `m ≥ 1` and a finite list of real intervals
   of **total length `< ε`** covering EVERY `c ∈ [A, B]` satisfying the level-`m` `aperSeq` Mahler-`Z` lock! -/
theorem aperSeq_multidefect_mahler_z_and_cantor_rigidity :
    (∀ m : ℕ, 1 ≤ m →
      aperTail (4 * m * m + 1) < 5 ∧
      (20 / 9 : ℝ) < 5 - aperTail (4 * m * m + 1 + 2 * (4 * m + 1)) ∧
      5 - aperTail (4 * m * m + 1 + 2 * (4 * m + 1)) < 4) ∧
    (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 → (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k) →
      Summable (syrTerm x₀) ∧
      (∀ k : ℕ, mahlerTail x₀ (K₀ + k) = aperTail k) ∧
      (∀ m : ℕ, 1 ≤ m →
        let K_m := K₀ + 4 * m * m + 1
        let L_m := 4 * m + 1
        let q_m := (syrOdd x₀ K_m + 5) / 2 ^ (3 * L_m + 2)
        let K_m1 := K₀ + 4 * (m + 1) * (m + 1) + 1
        let L_m1 := 4 * (m + 1) + 1
        let q_m1 := (syrOdd x₀ K_m1 + 5) / 2 ^ (3 * L_m1 + 2)
        let α_m := ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (syrValSum x₀ K_m + 3 * L_m + 2)) * syrCInfty x₀
        let α'_m := ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (syrValSum x₀ K_m + 3 * L_m)) * syrCInfty x₀
        twoVal (syrOdd x₀ K_m + 5) = 3 * L_m + 2 ∧
        2 ^ (3 * L_m + 2) * q_m = syrOdd x₀ K_m + 5 ∧
        q_m % 8 = 5 ∧
        9 ^ (L_m + 1) * q_m = 2 ^ (3 * L_m1 + 2) * q_m1 + 5 ∧
        5 / (9 * (9 : ℝ) ^ L_m) < (q_m : ℝ) - α_m ∧
        (q_m : ℝ) - α_m < 1 / (9 : ℝ) ^ L_m ∧
        (∀ n : ℤ, 5 / (9 * (9 : ℝ) ^ L_m) < |α_m - (n : ℝ)|) ∧
        20 / (9 * (9 : ℝ) ^ L_m) < (4 * q_m : ℝ) - α'_m ∧
        (4 * q_m : ℝ) - α'_m < 4 / (9 : ℝ) ^ L_m)) ∧
    (∀ (K₀ s₀ : ℕ) (A B ε : ℝ), 0 ≤ A → A < B → 0 < ε →
      ∃ (m : ℕ) (I : List (ℝ × ℝ)), 1 ≤ m ∧
        (I.map fun p => p.2 - p.1).sum < ε ∧
        ∀ c : ℝ, A ≤ c → c ≤ B →
          (∃ q : ℤ,
            |((3 : ℝ) ^ (K₀ + 4 * m * m + 1) /
                (2 : ℝ) ^ (s₀ + aperSum (4 * m * m + 1) + 3 * (4 * m + 1) + 2)) * c - (q : ℝ)| ≤
              1 / (9 : ℝ) ^ (4 * m + 1)) →
          ∃ p ∈ I, p.1 ≤ c ∧ c ≤ p.2) := by
  refine ⟨aperTail_end_bounds, ?_, ?_⟩
  · -- Part 2: Every odd orbit realizing `aperSeq` from any shift `K₀`
    intro x₀ K₀ hx₀ hmatch
    have hvalsum_shift : ∀ k r : ℕ,
        syrValSum x₀ (K₀ + k + r) - syrValSum x₀ (K₀ + k) = aperSum (k + r) - aperSum k := by
      intro k r
      have ha : aperSum (k + r) = aperSum k + ∑ j ∈ Finset.range r, aperSeq (k + j) := by
        induction r with
        | zero => simp [aperSum]
        | succ r ih =>
          unfold aperSum at ih ⊢
          rw [show k + (r + 1) = (k + r) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
          ring
      have hs : syrValSum x₀ (K₀ + k + r) =
          syrValSum x₀ (K₀ + k) + ∑ j ∈ Finset.range r, aperSeq (k + j) := by
        clear ha
        induction r with
        | zero => simp
        | succ r ih =>
          rw [show K₀ + k + (r + 1) = (K₀ + k + r) + 1 by omega, syrValSum_succ_28b, ih,
              Finset.sum_range_succ]
          have hm := hmatch (k + r)
          rw [show K₀ + (k + r) = K₀ + k + r by omega] at hm
          rw [hm]; ring
      omega
    -- Automatic finite `c_∞`: `2 * S_j ≤ 3 * j + C` ⇒ `31 * S_j ≤ 48 * j` eventually (`2^48 < 3^31`!)
    have hsum : Summable (syrTerm x₀) := by
      have h48_31 : (2 : ℕ) ^ 48 < 3 ^ 31 := by decide
      refine ((divergent_poly_growth_has_finite_c_infty hx₀).2
        ⟨48, 31, K₀ + 31 * syrValSum x₀ K₀ + 16, by decide, h48_31, fun j hj => ?_⟩).1
      have hshift := hvalsum_shift 0 (j - K₀)
      simp only [add_zero, zero_add, aperSum, Finset.range_zero, Finset.sum_empty, Nat.sub_zero] at hshift
      have hj_eq : K₀ + (j - K₀) = j := by omega
      rw [hj_eq] at hshift
      have hdrift := wave24c_honest_wall.2.2.1 0 (j - K₀)
      simp only [zero_add, aperSum, Finset.range_zero, Finset.sum_empty, Nat.sub_zero] at hdrift
      have hle_j : syrValSum x₀ K₀ ≤ syrValSum x₀ j := by
        rw [← hj_eq, syrValSum_add_28b]; omega
      omega
    have htail_eq : ∀ k : ℕ, mahlerTail x₀ (K₀ + k) = aperTail k := by
      intro k
      have hser := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum (K₀ + k)).2.1
      rw [hser]
      unfold aperTail
      refine tsum_congr fun r => ?_
      rw [hvalsum_shift k r]
    -- Helper: `HasBlockRun x₀ (K₀ + 4 m² + 1) [1, 2] (4 m + 1)` and `[1, 1]` defect
    have hrun_m : ∀ m : ℕ, 1 ≤ m → HasBlockRun x₀ (K₀ + 4 * m * m + 1) [1, 2] (4 * m + 1) := by
      intro m hm j hj
      have ha := aperSeq_impossible_for_subexponential_orbit.1 m hm j hj
      have hv0 : syrVal (syrOdd x₀ (K₀ + 4 * m * m + 1 + j * 2)) = 1 := by
        have h1 := hmatch (4 * m * m + 1 + 2 * j)
        rw [show K₀ + (4 * m * m + 1 + 2 * j) = K₀ + 4 * m * m + 1 + j * 2 by omega] at h1
        rw [h1, ha.1]
      have hv1 : syrVal (syr (syrOdd x₀ (K₀ + 4 * m * m + 1 + j * 2))) = 2 := by
        have h1 := hmatch (4 * m * m + 1 + 2 * j + 1)
        have h2 : syrOdd x₀ (K₀ + (4 * m * m + 1 + 2 * j + 1)) =
            syr (syrOdd x₀ (K₀ + 4 * m * m + 1 + j * 2)) := by
          rw [show K₀ + (4 * m * m + 1 + 2 * j + 1) = (K₀ + 4 * m * m + 1 + j * 2) + 1 by omega]
          exact syrOdd_succ_28b x₀ _
        rw [h2] at h1; rw [h1, ha.2]
      change syrValVec (syrOdd x₀ (K₀ + 4 * m * m + 1 + j * 2)) 2 = [1, 2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    have hdef_m : ∀ m : ℕ,
        syrValVec (syrOdd x₀ (K₀ + 4 * m * m + 1 + 2 * (4 * m + 1))) 2 = [1, 1] := by
      intro m
      have hd := aperSeq_defect_one_one m
      have hv0 : syrVal (syrOdd x₀ (K₀ + 4 * m * m + 1 + 2 * (4 * m + 1))) = 1 := by
        have h1 := hmatch (4 * m * m + 1 + 2 * (4 * m + 1))
        rw [show K₀ + (4 * m * m + 1 + 2 * (4 * m + 1)) = K₀ + 4 * m * m + 1 + 2 * (4 * m + 1) by omega] at h1
        rw [h1, hd.1]
      have hv1 : syrVal (syr (syrOdd x₀ (K₀ + 4 * m * m + 1 + 2 * (4 * m + 1)))) = 1 := by
        have h1 := hmatch (4 * m * m + 1 + 2 * (4 * m + 1) + 1)
        have h2 : syrOdd x₀ (K₀ + (4 * m * m + 1 + 2 * (4 * m + 1) + 1)) =
            syr (syrOdd x₀ (K₀ + 4 * m * m + 1 + 2 * (4 * m + 1))) := by
          rw [show K₀ + (4 * m * m + 1 + 2 * (4 * m + 1) + 1) =
              (K₀ + 4 * m * m + 1 + 2 * (4 * m + 1)) + 1 by omega]
          exact syrOdd_succ_28b x₀ _
        rw [h2] at h1; rw [h1, hd.2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    refine ⟨hsum, htail_eq, fun m hm => ?_⟩
    dsimp only
    set K_m := K₀ + 4 * m * m + 1
    set L_m := 4 * m + 1
    set K_m1 := K₀ + 4 * (m + 1) * (m + 1) + 1
    set L_m1 := 4 * (m + 1) + 1
    have hK_next : K_m + 2 * L_m + 2 = K_m1 := by dsimp only [K_m, L_m, K_m1]; ring
    have hpin := multi_defect_two_adic_pinning_and_fp_uniqueness.2.2.2.2
      x₀ K_m L_m L_m1 hx₀ (by dsimp only [L_m1]; omega)
      (hrun_m m hm) (hdef_m m) (by rw [hK_next]; exact hrun_m (m + 1) (by omega))
    dsimp only at hpin
    have hpin1 := multi_defect_two_adic_pinning_and_fp_uniqueness.2.2.2.2
      x₀ K_m1 L_m1 (4 * (m + 2) + 1) hx₀ (by omega)
      (hrun_m (m + 1) (by omega)) (hdef_m (m + 1))
      (by rw [show K_m1 + 2 * L_m1 + 2 = K₀ + 4 * (m + 2) * (m + 2) + 1 by dsimp only [K_m1, L_m1]; ring]
          exact hrun_m (m + 2) (by omega))
    dsimp only at hpin1
    set q_m := (syrOdd x₀ K_m + 5) / 2 ^ (3 * L_m + 2)
    set q_m1 := (syrOdd x₀ K_m1 + 5) / 2 ^ (3 * L_m1 + 2)
    have hrec_q : 9 ^ (L_m + 1) * q_m = 2 ^ (3 * L_m1 + 2) * q_m1 + 5 := by
      have h1 : syrOdd x₀ K_m1 + 5 = 9 ^ (L_m + 1) * q_m - 5 := by
        have h := hpin.2.2.2.1; rw [hK_next] at h; exact h
      have h2 : 2 ^ (3 * L_m1 + 2) * q_m1 = syrOdd x₀ K_m1 + 5 := hpin1.2.1
      rw [← h2] at h1
      have hge5 : 5 ≤ 9 ^ (L_m + 1) * q_m := by
        have hq5 : q_m % 8 = 5 := hpin.2.2.1
        have hq1 : 1 ≤ q_m := Nat.pos_of_ne_zero fun h => by rw [h] at hq5; norm_num at hq5
        have h9 : 9 ≤ 9 ^ (L_m + 1) := by
          calc 9 = 9 ^ 1 := by norm_num
            _ ≤ 9 ^ (L_m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      omega
    -- Exact two-scale Mahler-`Z` fractional-part lock!
    have hmz := divergent_mahler_z_exponential_lock hx₀ hsum (p := [1, 2])
      (by decide) (by simp) (by decide) (hrun_m m hm)
    dsimp only at hmz
    have hD : 3 ^ ([1, 2] : List ℕ).length - 2 ^ ([1, 2] : List ℕ).sum = 1 := by decide
    have hC : patCarry [1, 2] = 5 := by decide
    rw [hD, hC] at hmz
    simp only [one_mul, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      Nat.zero_add, Nat.add_zero] at hmz
    have hNK_eq : (syrOdd x₀ K_m + 5) / 2 ^ (L_m * 3) = 4 * q_m := by
      have h1 : 2 ^ (3 * L_m) * (4 * q_m) = syrOdd x₀ K_m + 5 := by
        have := hpin.2.1; rw [pow_add] at this; linarith
      rw [show L_m * 3 = 3 * L_m by ring, ← h1, Nat.mul_div_right _ (Nat.two_pow_pos _)]
    have hdual := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K_m).2.2.2.2
    have hcontract : mahlerTail x₀ K_m - 5 =
        (8 : ℝ) ^ L_m / (9 : ℝ) ^ L_m * (mahlerTail x₀ (K_m + L_m * 2) - 5) := by
      have h := hmz.2.1
      norm_num at h
      rwa [div_pow] at h
    set end_idx := 4 * m * m + 1 + 2 * (4 * m + 1)
    have ht_end : mahlerTail x₀ (K_m + L_m * 2) = aperTail end_idx := by
      rw [show K_m + L_m * 2 = K₀ + end_idx by dsimp only [K_m, L_m, end_idx]; omega]
      exact htail_eq end_idx
    have hend_b := aperTail_end_bounds m hm
    set α_m := ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (syrValSum x₀ K_m + 3 * L_m + 2)) * syrCInfty x₀
    set α'_m := ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (syrValSum x₀ K_m + 3 * L_m)) * syrCInfty x₀
    have hdiff_α : (q_m : ℝ) - α_m = (5 - aperTail end_idx) / (4 * (9 : ℝ) ^ L_m) := by
      have hqR : (2 : ℝ) ^ (3 * L_m + 2) * (q_m : ℝ) = (syrOdd x₀ K_m : ℝ) + 5 := by
        exact_mod_cast hpin.2.1
      have h8 : (2 : ℝ) ^ (3 * L_m) = (8 : ℝ) ^ L_m := by rw [pow_mul]; norm_num
      have h2ne : (2 : ℝ) ^ (3 * L_m + 2) ≠ 0 := by positivity
      have h2Sne : (2 : ℝ) ^ syrValSum x₀ K_m ≠ 0 := by positivity
      have h9ne : (9 : ℝ) ^ L_m ≠ 0 := by positivity
      have hα_rew : α_m = ((syrOdd x₀ K_m : ℝ) + mahlerTail x₀ K_m) / (2 : ℝ) ^ (3 * L_m + 2) := by
        dsimp only [α_m]
        rw [hdual, show syrValSum x₀ K_m + 3 * L_m + 2 = syrValSum x₀ K_m + (3 * L_m + 2) by omega,
            pow_add (2 : ℝ) (syrValSum x₀ K_m) (3 * L_m + 2)]
        field_simp [h2ne, h2Sne]
      have hq_rew : (q_m : ℝ) = ((syrOdd x₀ K_m : ℝ) + 5) / (2 : ℝ) ^ (3 * L_m + 2) := by
        rw [eq_div_iff h2ne, mul_comm]; exact hqR
      rw [hq_rew, hα_rew, ← sub_div]
      have hnum : (syrOdd x₀ K_m : ℝ) + 5 - ((syrOdd x₀ K_m : ℝ) + mahlerTail x₀ K_m) =
          (8 : ℝ) ^ L_m / (9 : ℝ) ^ L_m * (5 - aperTail end_idx) := by
        rw [← ht_end]; linarith
      rw [hnum, pow_add (2 : ℝ) (3 * L_m) 2, h8]
      field_simp [h9ne]
      norm_num
    have h9pos : (0 : ℝ) < (9 : ℝ) ^ L_m := by positivity
    have hlo_α : 5 / (9 * (9 : ℝ) ^ L_m) < (q_m : ℝ) - α_m := by
      rw [hdiff_α, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hend_b.2.1]
    have hhi_α : (q_m : ℝ) - α_m < 1 / (9 : ℝ) ^ L_m := by
      rw [hdiff_α, div_lt_div_iff₀ (by positivity) h9pos]
      nlinarith [hend_b.2.2]
    have hdist_all : ∀ n : ℤ, 5 / (9 * (9 : ℝ) ^ L_m) < |α_m - (n : ℝ)| := by
      intro n
      by_cases hnq : n = (q_m : ℤ)
      · rw [hnq, Int.cast_natCast, abs_sub_comm, abs_of_pos (by linarith [hlo_α, show (0 : ℝ) < 5 / (9 * (9 : ℝ) ^ L_m) by positivity])]
        exact hlo_α
      · have h9ge9 : (9 : ℝ) ≤ (9 : ℝ) ^ L_m := by
          have : 1 ≤ L_m := by dsimp only [L_m]; omega
          calc (9 : ℝ) = (9 : ℝ) ^ 1 := by norm_num
            _ ≤ (9 : ℝ) ^ L_m := pow_le_pow_right₀ (by norm_num) this
        have h19_lt : 1 / (9 : ℝ) ^ L_m ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) h9ge9
        have hgap : (1 : ℝ) ≤ |(q_m : ℝ) - (n : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |(q_m : ℤ) - n| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hnq))
          exact_mod_cast h1
        have htri : |(q_m : ℝ) - (n : ℝ)| ≤ |(q_m : ℝ) - α_m| + |α_m - (n : ℝ)| := by
          have := abs_add_le ((q_m : ℝ) - α_m) (α_m - (n : ℝ))
          simpa using this
        have hqa_pos : 0 < (q_m : ℝ) - α_m := by linarith [hlo_α, show (0 : ℝ) < 5 / (9 * (9 : ℝ) ^ L_m) by positivity]
        rw [abs_of_pos hqa_pos] at htri
        linarith
    have hα'_eq : α'_m = 4 * α_m := by
      dsimp only [α'_m, α_m]
      rw [show syrValSum x₀ K_m + 3 * L_m + 2 = (syrValSum x₀ K_m + 3 * L_m) + 2 by omega, pow_add]
      norm_num; ring
    have h4lo : 20 / (9 * (9 : ℝ) ^ L_m) < (4 * q_m : ℝ) - α'_m := by
      have h20 : 20 / (9 * (9 : ℝ) ^ L_m) = 4 * (5 / (9 * (9 : ℝ) ^ L_m)) := by ring
      rw [hα'_eq, h20]; linarith
    have h4hi : (4 * q_m : ℝ) - α'_m < 4 / (9 : ℝ) ^ L_m := by
      have h4 : 4 / (9 : ℝ) ^ L_m = 4 * (1 / (9 : ℝ) ^ L_m) := by ring
      rw [hα'_eq, h4]; linarith
    exact ⟨hpin.1, hpin.2.1, hpin.2.2.1, hrec_q, hlo_α, hhi_α, hdist_all, h4lo, h4hi⟩
  · -- Part 3: Shrinking-Cantor Zero-Outer-Measure Rigidity for `c_∞`!
    intro K₀ s₀ A B ε hA hAB hε
    -- First show `1 ≤ β_m` for all sufficiently large `m` (`β_m = 3^(K₀ + 4m² + 1) / 2^(s₀ + aperSum(4m²+1) + 12m + 5)`):
    -- Using `2 * 8^6 < 9^6` (so `9^{2m²} > 2^{m²/3} * 8^{2m²}`) and `2 * aperSum(4m²+1) ≤ 12m² + 4`!
    have hbeta_ge1 : ∀ m : ℕ, 6 * (s₀ + 40) ≤ m →
        (1 : ℝ) ≤ (3 : ℝ) ^ (K₀ + 4 * m * m + 1) /
          (2 : ℝ) ^ (s₀ + aperSum (4 * m * m + 1) + 3 * (4 * m + 1) + 2) := by
      intro m hm
      rw [one_le_div (by positivity)]
      suffices hnat : 2 ^ (s₀ + aperSum (4 * m * m + 1) + 3 * (4 * m + 1) + 2) ≤ 3 ^ (4 * m * m + 1) by
        have hle3 : 3 ^ (4 * m * m + 1) ≤ 3 ^ (K₀ + 4 * m * m + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast le_trans hnat hle3
      have hdrift := wave24c_honest_wall.2.2.1 0 (4 * m * m + 1)
      simp only [zero_add, aperSum, Finset.range_zero, Finset.sum_empty, Nat.sub_zero] at hdrift
      -- Square both sides: need `2 * (s₀ + aperSum(4m²+1) + 12m + 5) ≤ (4m² + 1) * log₂ 9`
      -- Since `2 * 8^6 < 9^6`, `2^q * 8^(6q) ≤ 9^(6q)` for `q = (4m²)/6`!
      set q := 4 * m * m / 6
      have hq_ge : 2 * s₀ + 24 * m + 14 ≤ q := by
        dsimp only [q]
        rw [Nat.le_div_iff_mul_le (by decide : 0 < 6)]
        nlinarith
      have h96 : 2 * 8 ^ 6 < 9 ^ 6 := by decide
      have hsq : (2 ^ (s₀ + aperSum (4 * m * m + 1) + 3 * (4 * m + 1) + 2)) ^ 2 ≤ (3 ^ (4 * m * m + 1)) ^ 2 := by
        have h1 : (2 ^ (s₀ + aperSum (4 * m * m + 1) + 3 * (4 * m + 1) + 2)) ^ 2 =
            2 ^ (2 * s₀ + 2 * aperSum (4 * m * m + 1) + 24 * m + 10) := by
          rw [← pow_mul]; congr 1; ring
        have h2 : 2 ^ (2 * s₀ + 2 * aperSum (4 * m * m + 1) + 24 * m + 10) ≤
            2 ^ q * 8 ^ (4 * m * m) := by
          have hdrift' : 2 * aperSum (4 * m * m + 1) ≤ 3 * (4 * m * m + 1) + 1 := hdrift
          have h12 : 3 * (4 * m * m + 1) = 12 * m * m + 3 := by ring
          have hexp : 2 * s₀ + 2 * aperSum (4 * m * m + 1) + 24 * m + 10 ≤ q + 12 * m * m := by omega
          calc _ ≤ 2 ^ (q + 12 * m * m) := Nat.pow_le_pow_right (by decide) hexp
            _ = 2 ^ q * 2 ^ (3 * (4 * m * m)) := by rw [pow_add]; congr 2; ring
            _ = 2 ^ q * 8 ^ (4 * m * m) := by rw [pow_mul]; norm_num
        have h3 : 2 ^ q * 8 ^ (4 * m * m) ≤ 9 ^ (4 * m * m) := by
          set r := 4 * m * m % 6
          have hdecomp : 4 * m * m = 6 * q + r := by dsimp only [q, r]; omega
          rw [hdecomp, pow_add, pow_add]
          have hq_le : 2 ^ q * 8 ^ (6 * q) ≤ 9 ^ (6 * q) := by
            calc 2 ^ q * 8 ^ (6 * q) = (2 * 8 ^ 6) ^ q := by rw [pow_mul, ← mul_pow]
              _ ≤ (9 ^ 6) ^ q := Nat.pow_le_pow_left h96.le q
              _ = 9 ^ (6 * q) := by rw [← pow_mul]
          calc 2 ^ q * (8 ^ (6 * q) * 8 ^ r) = (2 ^ q * 8 ^ (6 * q)) * 8 ^ r := by ring
            _ ≤ 9 ^ (6 * q) * 8 ^ r := Nat.mul_le_mul_right _ hq_le
            _ ≤ 9 ^ (6 * q) * 9 ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r)
        have h4 : 9 ^ (4 * m * m) ≤ (3 ^ (4 * m * m + 1)) ^ 2 := by
          have heq : (3 ^ (4 * m * m + 1)) ^ 2 = 9 ^ (4 * m * m + 1) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [heq]
          exact Nat.pow_le_pow_right (by decide : 0 < 9) (by omega)
        rw [h1]; exact le_trans h2 (le_trans h3 h4)
      by_contra hlt; push Not at hlt
      have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
    -- Choose `m ≥ max 1 (6 * (s₀ + 40))` so `(2 * (B - A) + 10) / 9^(4m + 1) < ε`
    obtain ⟨m0, hm0⟩ := exists_nat_gt ((2 * (B - A) + 10) / ε)
    set m : ℕ := max (max 1 (6 * (s₀ + 40))) m0
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hms : 6 * (s₀ + 40) ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm_gt : (2 * (B - A) + 10) / ε < (m : ℝ) := by
      have : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    set β : ℝ := (3 : ℝ) ^ (K₀ + 4 * m * m + 1) /
      (2 : ℝ) ^ (s₀ + aperSum (4 * m * m + 1) + 3 * (4 * m + 1) + 2)
    have hβ_ge1 : 1 ≤ β := hbeta_ge1 m hms
    have hβ_pos : 0 < β := by linarith
    set δ : ℝ := 1 / (9 : ℝ) ^ (4 * m + 1)
    have hδ_pos : 0 < δ := by positivity
    have h9_ge : (m : ℝ) < (9 : ℝ) ^ (4 * m + 1) := by
      have hm_ne : m ≠ 0 := by omega
      have hnat : m < 9 ^ (4 * m + 1) :=
        lt_of_lt_of_le (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_left (by decide : 2 < 9) hm_ne))
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast hnat
    have htot_lt : (2 * (B - A) + 10) * δ < ε := by
      have h1 : 2 * (B - A) + 10 < ε * (m : ℝ) := by linarith [(div_lt_iff₀ hε).mp hm_gt]
      have h2 : 2 * (B - A) + 10 < ε * (9 : ℝ) ^ (4 * m + 1) := lt_trans h1 (mul_lt_mul_of_pos_left h9_ge hε)
      dsimp only [δ]
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    -- Construct the finite interval cover over `q ∈ [q_lo, q_hi]` (in `ℕ`, since `β * A ≥ 0`)
    set q_lo : ℕ := ⌊β * A⌋₊ - 1
    set q_hi : ℕ := ⌊β * B⌋₊ + 2
    set N : ℕ := q_hi - q_lo + 1
    let I : List (ℝ × ℝ) :=
      List.ofFn (fun idx : Fin N =>
        ((((q_lo + idx.1 : ℕ) : ℝ) - δ) / β, (((q_lo + idx.1 : ℕ) : ℝ) + δ) / β))
    refine ⟨m, I, hm1, ?_, ?_⟩
    · -- Total length of intervals in `I` is `N * (2 * δ / β) < ε`
      have hmap : (I.map fun p => p.2 - p.1) = List.replicate N (2 * δ / β) := by
        refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn, List.length_replicate, I])
          fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate, I]
        field_simp [hβ_pos.ne']; ring
      rw [hmap, List.sum_replicate, nsmul_eq_mul]
      have hB_nn : 0 ≤ B := by linarith
      have hN_le : (N : ℝ) ≤ β * (B - A) + 5 := by
        have hfl_A : β * A - 1 < (⌊β * A⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (β * A)]
        have hfl_B : (⌊β * B⌋₊ : ℝ) ≤ β * B := Nat.floor_le (mul_nonneg hβ_pos.le hB_nn)
        have hfl_le : ⌊β * A⌋₊ ≤ ⌊β * B⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hAB.le hβ_pos.le)
        have hN_add : N + ⌊β * A⌋₊ ≤ ⌊β * B⌋₊ + 4 := by dsimp only [N, q_lo, q_hi]; omega
        have hN_addR : (N : ℝ) + (⌊β * A⌋₊ : ℝ) ≤ (⌊β * B⌋₊ : ℝ) + 4 := by exact_mod_cast hN_add
        linarith
      calc (N : ℝ) * (2 * δ / β)
          ≤ (β * (B - A) + 5) * (2 * δ / β) := mul_le_mul_of_nonneg_right hN_le (by positivity)
        _ = 2 * (B - A) * δ + (10 / β) * δ := by field_simp [hβ_pos.ne']; ring
        _ ≤ 2 * (B - A) * δ + 10 * δ := by
            have h10β : 10 / β ≤ 10 := by rw [div_le_iff₀ hβ_pos]; linarith
            nlinarith
        _ = (2 * (B - A) + 10) * δ := by ring
        _ < ε := htot_lt
    · -- Every `c ∈ [A, B]` satisfying the level-`m` lock lies in one of the intervals of `I`
      intro c hcA hcB ⟨q, hq⟩
      rw [abs_le] at hq
      change -δ ≤ β * c - (q : ℝ) ∧ β * c - (q : ℝ) ≤ δ at hq
      have hδ_lt1 : δ < 1 := by
        dsimp only [δ]; rw [div_lt_one (by positivity)]
        exact one_lt_pow₀ (by norm_num) (by omega)
      have hδ_le1 : δ ≤ 1 := hδ_lt1.le
      have hq_nn : 0 ≤ q := by
        have h1 : -(1 : ℝ) < (q : ℝ) := by
          have hβc : 0 ≤ β * c := by nlinarith
          linarith
        have h2 : (-1 : ℤ) < q := by exact_mod_cast h1
        omega
      set qn : ℕ := q.toNat
      have hqn_cast : (qn : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq_nn
      have hqn_ge : q_lo ≤ qn := by
        have h1 : β * A - 1 ≤ (qn : ℝ) := by nlinarith
        have h2 : (⌊β * A⌋₊ : ℝ) ≤ β * A := Nat.floor_le (by positivity)
        have h3 : (⌊β * A⌋₊ : ℝ) - 1 ≤ (qn : ℝ) := by linarith
        have h4 : ⌊β * A⌋₊ ≤ qn + 1 := by
          have : (⌊β * A⌋₊ : ℝ) ≤ ((qn + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        dsimp only [q_lo]; omega
      have hqn_le : qn ≤ q_hi := by
        have h1 : (qn : ℝ) ≤ β * B + 1 := by nlinarith
        have h2 : β * B < (⌊β * B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (β * B)
        have h3 : (qn : ℝ) < ((⌊β * B⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
        have h4 : qn < ⌊β * B⌋₊ + 2 := by exact_mod_cast h3
        dsimp only [q_hi]; omega
      set idx : ℕ := qn - q_lo
      have hidx_lt : idx < N := by dsimp only [idx, N]; omega
      refine ⟨((((q_lo + idx : ℕ) : ℝ) - δ) / β, (((q_lo + idx : ℕ) : ℝ) + δ) / β), ?_, ?_, ?_⟩
      · dsimp only [I]
        rw [List.mem_ofFn]
        exact ⟨⟨idx, hidx_lt⟩, rfl⟩
      · rw [div_le_iff₀ hβ_pos, show q_lo + idx = qn by dsimp only [idx]; omega, hqn_cast]
        linarith
      · rw [le_div_iff₀ hβ_pos, show q_lo + idx = qn by dsimp only [idx]; omega, hqn_cast]
        linarith

/-! ### 2.4 Honest Wall — `3n - 1` `5`-Cycle Benford Contrast & Finite-Horizon Multi-Defect / Mahler-`Z` Survival of `aperSeq` -/

private theorem syrMinusIter_five_cycle_28b (j : ℕ) :
    syrMinusIter j 5 = if j % 2 = 0 then 5 else 7 := by
  have h57 := wave27b_honest_wall.1.1
  have hsucc : ∀ n y : ℕ, syrMinusIter (n + 1) y = syrMinus (syrMinusIter n y) := by
    intro n; induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; exact ih (syrMinus y)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hsucc j 5, ih]
    by_cases hj : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      simp [hj, hodd, h57.1]
    · have hev : (j + 1) % 2 = 0 := by omega
      simp [hj, hev, h57.2.1]

/-- **Pillar 2.4 Flagship — Honest Wall (`wave28b_honest_wall`):**
1. **Exact `3n - 1` `5`-Cycle Benford Contrast:** Along `5 → 7 → 5` (`101₂ → 111₂ → 101₂`),
   - 3-bit leading prefixes `4 (100₂)` and `6 (110₂)` NEVER occur (`benfordCountMinus 5 3 4 N = 0`,
     `benfordCountMinus 5 3 6 N = 0` for all `N`),
   - Prefixes `5 (101₂)` and `7 (111₂)` occur with counts `(N + 1) / 2` and `N / 2` and exact density
     `1 / 2 ≠ log₂(1 + 1 / 5)` (in sharp contrast to `divergent_benford_leading_prefix_law_and_syndeticity`);
2. **Finite-Horizon Multi-Defect & Mahler-`Z` Survival Wall on `aperSeq`:**
   For EVERY finite `M ≥ 1`, there exists an exact positive odd integer `x₀` and positive real
   `c_M := (x₀ : ℝ) + aperTail 0` realizing `aperSeq` through horizon `4(M + 1)² + 3` such that:
   - ALL `M` exact `2`-adic valuation locks `twoVal (syrOdd x₀ K_m + 5) = 3 L_m + 2` and `q_m % 8 = 5`,
   - ALL `M - 1` coupled two-run Diophantine recurrences `9^{L_m + 1} q_m = 2^{3 L_{m + 1} + 2} q_{m + 1} + 5`,
   - ALL `M` simultaneous two-sided Mahler-`Z` exponential fractional-part locks
     `5 / (9 · 9^{L_m}) < q_m - (3^{K_m} / 2^{aperSum K_m + 3 L_m + 2}) c_M < 1 / 9^{L_m}`
   hold simultaneously! Thus NO finite-horizon subset of multi-defect or Mahler-`Z` Cantor locks can
   refute `aperSeq` — isolating global infinite-horizon `2`-adic/Archimedean coupling as the exact wall. -/
theorem wave28b_honest_wall :
    ((∀ N : ℕ, benfordCountMinus 5 3 4 N = 0 ∧ benfordCountMinus 5 3 6 N = 0) ∧
      (∀ N : ℕ, benfordCountMinus 5 3 5 N = (N + 1) / 2 ∧ benfordCountMinus 5 3 7 N = N / 2) ∧
      Tendsto (fun N : ℕ => (benfordCountMinus 5 3 5 N : ℝ) / (N : ℝ)) atTop (nhds (1 / 2 : ℝ)) ∧
      Real.log (1 + 1 / (5 : ℝ)) / Real.log 2 ≠ (1 / 2 : ℝ)) ∧
    (∀ M : ℕ, 1 ≤ M →
      ∃ x₀ : ℕ, x₀ % 2 = 1 ∧
        let c_M : ℝ := (x₀ : ℝ) + aperTail 0
        (∀ k : ℕ, k < 4 * (M + 1) * (M + 1) + 3 → syrVal (syrOdd x₀ k) = aperSeq k) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ M →
          let K_m := 4 * m * m + 1
          let L_m := 4 * m + 1
          let q_m := (syrOdd x₀ K_m + 5) / 2 ^ (3 * L_m + 2)
          twoVal (syrOdd x₀ K_m + 5) = 3 * L_m + 2 ∧
          q_m % 8 = 5 ∧
          (m < M →
            let K_m1 := 4 * (m + 1) * (m + 1) + 1
            let L_m1 := 4 * (m + 1) + 1
            let q_m1 := (syrOdd x₀ K_m1 + 5) / 2 ^ (3 * L_m1 + 2)
            9 ^ (L_m + 1) * q_m = 2 ^ (3 * L_m1 + 2) * q_m1 + 5) ∧
          5 / (9 * (9 : ℝ) ^ L_m) <
            (q_m : ℝ) - ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * c_M ∧
          (q_m : ℝ) - ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * c_M <
            1 / (9 : ℝ) ^ L_m)) := by
  -- Part 1: `3n - 1` `5`-cycle Benford contrast
  have h5_4 : hasLeadingPrefix 5 3 4 = false := by decide
  have h7_4 : hasLeadingPrefix 7 3 4 = false := by decide
  have h5_6 : hasLeadingPrefix 5 3 6 = false := by decide
  have h7_6 : hasLeadingPrefix 7 3 6 = false := by decide
  have h5_5 : hasLeadingPrefix 5 3 5 = true := by decide
  have h7_5 : hasLeadingPrefix 7 3 5 = false := by decide
  have h5_7 : hasLeadingPrefix 5 3 7 = false := by decide
  have h7_7 : hasLeadingPrefix 7 3 7 = true := by decide
  have hmiss : ∀ N : ℕ, benfordCountMinus 5 3 4 N = 0 ∧ benfordCountMinus 5 3 6 N = 0 := by
    intro N
    refine ⟨?_, ?_⟩
    · unfold benfordCountMinus
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      rw [syrMinusIter_five_cycle_28b k]
      split_ifs <;> simp [h5_4, h7_4]
    · unfold benfordCountMinus
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      rw [syrMinusIter_five_cycle_28b k]
      split_ifs <;> simp [h5_6, h7_6]
  have hcnt : ∀ N : ℕ, benfordCountMinus 5 3 5 N = (N + 1) / 2 ∧ benfordCountMinus 5 3 7 N = N / 2 := by
    intro N
    induction N with
    | zero => simp [benfordCountMinus]
    | succ N ih =>
      refine ⟨?_, ?_⟩
      · unfold benfordCountMinus at ih ⊢
        rw [Finset.range_add_one, Finset.filter_insert, syrMinusIter_five_cycle_28b N]
        by_cases hN : N % 2 = 0
        · simp only [hN, ↓reduceIte, h5_5]
          rw [Finset.card_insert_of_notMem (by simp), ih.1]; omega
        · simp only [hN, ↓reduceIte, h7_5, Bool.false_eq_true]
          rw [ih.1]; omega
      · unfold benfordCountMinus at ih ⊢
        rw [Finset.range_add_one, Finset.filter_insert, syrMinusIter_five_cycle_28b N]
        by_cases hN : N % 2 = 0
        · simp only [hN, ↓reduceIte, h5_7, Bool.false_eq_true]
          rw [ih.2]; omega
        · simp only [hN, ↓reduceIte, h7_7]
          rw [Finset.card_insert_of_notMem (by simp), ih.2]; omega
  have hdens5 : Tendsto (fun N : ℕ => (benfordCountMinus 5 3 5 N : ℝ) / (N : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [(hcnt N).1, Real.dist_eq]
    have hlo : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
    have hhi : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((N + 1) / 2) ≤ N + 1)
    have hN_gt : 1 / ε < (N : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
      linarith
    have hinv_lt : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]; have := (div_lt_iff₀ hε).mp hN_gt; linarith
    have hdiff_nn : 0 ≤ (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 := by
      have := div_le_div_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
      have h1 : (N : ℝ) / (2 * (N : ℝ)) = 1 / 2 := by field_simp [hNpos.ne']
      have h2 : (2 * (((N + 1) / 2 : ℕ) : ℝ)) / (2 * (N : ℝ)) = (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) := by
        field_simp [hNpos.ne']
      linarith
    have hdiff_le : (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 ≤ 1 / (2 * (N : ℝ)) := by
      have := div_le_div_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
      have h1 : ((N : ℝ) + 1) / (2 * (N : ℝ)) = 1 / 2 + 1 / (2 * (N : ℝ)) := by field_simp [hNpos.ne']
      have h2 : (2 * (((N + 1) / 2 : ℕ) : ℝ)) / (2 * (N : ℝ)) = (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) := by
        field_simp [hNpos.ne']
      linarith
    rw [abs_of_nonneg hdiff_nn]
    have : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
      apply one_div_le_one_div_of_le hNpos; linarith
    linarith
  have hne_ben : Real.log (1 + 1 / (5 : ℝ)) / Real.log 2 ≠ (1 / 2 : ℝ) := by
    intro heq
    have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos_28b
    have hmul : 2 * Real.log (6 / 5 : ℝ) = Real.log 2 := by
      have h1 : (1 + 1 / (5 : ℝ)) = 6 / 5 := by norm_num
      rw [h1, div_eq_iff hlog2.ne'] at heq
      linarith
    have hsq : Real.log ((6 / 5 : ℝ) ^ 2) = Real.log 2 := by
      rw [Real.log_pow]; push_cast; exact hmul
    have h36 : (6 / 5 : ℝ) ^ 2 = 2 := Real.log_injOn_pos (by norm_num) (by norm_num) hsq
    norm_num at h36
  -- Part 2: Finite-horizon multi-defect & Mahler-`Z` survival witness on `aperSeq`!
  have hsurv : ∀ M : ℕ, 1 ≤ M →
      ∃ x₀ : ℕ, x₀ % 2 = 1 ∧
        let c_M : ℝ := (x₀ : ℝ) + aperTail 0
        (∀ k : ℕ, k < 4 * (M + 1) * (M + 1) + 3 → syrVal (syrOdd x₀ k) = aperSeq k) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ M →
          let K_m := 4 * m * m + 1
          let L_m := 4 * m + 1
          let q_m := (syrOdd x₀ K_m + 5) / 2 ^ (3 * L_m + 2)
          twoVal (syrOdd x₀ K_m + 5) = 3 * L_m + 2 ∧
          q_m % 8 = 5 ∧
          (m < M →
            let K_m1 := 4 * (m + 1) * (m + 1) + 1
            let L_m1 := 4 * (m + 1) + 1
            let q_m1 := (syrOdd x₀ K_m1 + 5) / 2 ^ (3 * L_m1 + 2)
            9 ^ (L_m + 1) * q_m = 2 ^ (3 * L_m1 + 2) * q_m1 + 5) ∧
          5 / (9 * (9 : ℝ) ^ L_m) <
            (q_m : ℝ) - ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * c_M ∧
          (q_m : ℝ) - ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * c_M <
            1 / (9 : ℝ) ^ L_m) := by
    intro M hM
    set H : ℕ := 4 * (M + 1) * (M + 1) + 3
    obtain ⟨r, ⟨hr_lt, hr_odd, hr_spec⟩, _⟩ := wave24c_honest_wall.2.2.2.2 H
    have hvecH : syrValVec r H = List.ofFn (fun i : Fin H => aperSeq i.1) :=
      (hr_spec r hr_odd).mpr (Nat.mod_eq_of_lt hr_lt)
    -- Extract pointwise valuation agreement `∀ k < H, syrVal (syrOdd r k) = aperSeq k`
    have hval_k : ∀ k : ℕ, k < H → syrVal (syrOdd r k) = aperSeq k := by
      have hgen_get : ∀ (n : ℕ) (x : ℕ) (k : ℕ), k < n →
          (syrValVec x n).getD k 0 = syrVal (syrOdd x k) := by
        intro n
        induction n with
        | zero => intro _ _ hk; omega
        | succ n ih =>
          intro x k hk
          cases k with
          | zero => simp [syrValVec, syrCValVec, syrOdd, syrIter, syrCIter]
          | succ k' =>
            change (syrVal x :: syrValVec (syr x) n).getD (k' + 1) 0 = syrVal (syrOdd (syr x) k')
            simpa [List.getD_cons_succ] using ih (syr x) k' (by omega)
      intro k hk
      have h1 := congrArg (fun l => l.getD k 0) hvecH
      rw [hgen_get H r k hk] at h1
      have h2 : (List.ofFn (fun i : Fin H => aperSeq i.1)).getD k 0 = aperSeq k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hk]
      rw [h1, h2]
    -- Exact `aperSum` and `aperTail` affine identity up to `H`:
    -- `(3 : ℝ) ^ K * aperTail 0 = (syrCarry r K : ℝ) + (2 : ℝ) ^ aperSum K * aperTail K`!
    have hsum_eq : ∀ K : ℕ, K ≤ H → syrValSum r K = aperSum K := by
      intro K hK
      induction K with
      | zero => simp [syrValSum, syrCValSum, aperSum]
      | succ K ih =>
        rw [syrValSum_succ_28b, ih (by omega), hval_k K (by omega)]
        unfold aperSum; rw [Finset.sum_range_succ]
    have htail_aff : ∀ K : ℕ, K ≤ H →
        (3 : ℝ) ^ K * ((r : ℝ) + aperTail 0) =
          (2 : ℝ) ^ aperSum K * ((syrOdd r K : ℝ) + aperTail K) := by
      intro K hK
      induction K with
      | zero => simp [aperSum, syrOdd, syrIter, syrCIter]
      | succ K ih =>
        have hih := ih (by omega)
        have hstep_x : (2 : ℝ) ^ aperSeq K * (syrOdd r (K + 1) : ℝ) =
            3 * (syrOdd r K : ℝ) + 1 := by
          rw [syrOdd_succ_28b, ← hval_k K (by omega)]
          exact_mod_cast (syr_spec_28b (syrOdd r K)).1
        have hstep_t := (wave24c_honest_wall.2.2.2.1 K).2.2
        have hsum_succ : aperSum (K + 1) = aperSum K + aperSeq K := by
          unfold aperSum; rw [Finset.sum_range_succ]
        rw [pow_succ, hsum_succ, pow_add]
        calc (3 : ℝ) ^ K * 3 * ((r : ℝ) + aperTail 0)
            = 3 * ((3 : ℝ) ^ K * ((r : ℝ) + aperTail 0)) := by ring
          _ = 3 * ((2 : ℝ) ^ aperSum K * ((syrOdd r K : ℝ) + aperTail K)) := by rw [hih]
          _ = (2 : ℝ) ^ aperSum K * ((3 * (syrOdd r K : ℝ) + 1) + (3 * aperTail K - 1)) := by ring
          _ = (2 : ℝ) ^ aperSum K * ((2 : ℝ) ^ aperSeq K * (syrOdd r (K + 1) : ℝ) +
                (2 : ℝ) ^ aperSeq K * aperTail (K + 1)) := by rw [hstep_x, hstep_t]
          _ = (2 : ℝ) ^ aperSum K * (2 : ℝ) ^ aperSeq K * ((syrOdd r (K + 1) : ℝ) + aperTail (K + 1)) := by ring
    -- Exact contraction of `aperTail` across `[1, 2]^L`
    have haper_contract : ∀ m : ℕ, 1 ≤ m →
        5 - aperTail (4 * m * m + 1) =
          (8 : ℝ) ^ (4 * m + 1) / (9 : ℝ) ^ (4 * m + 1) *
            (5 - aperTail (4 * m * m + 1 + 2 * (4 * m + 1))) := by
      intro m hm
      have hiter : ∀ j : ℕ, j ≤ 4 * m + 1 →
          (8 : ℝ) ^ j * (5 - aperTail (4 * m * m + 1 + 2 * j)) =
            (9 : ℝ) ^ j * (5 - aperTail (4 * m * m + 1)) := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have hih := ih (by omega)
          have ha := aperSeq_impossible_for_subexponential_orbit.1 m hm j (by omega)
          have hr1 := (wave24c_honest_wall.2.2.2.1 (4 * m * m + 1 + 2 * j)).2.2
          have hr2 := (wave24c_honest_wall.2.2.2.1 (4 * m * m + 1 + 2 * j + 1)).2.2
          rw [ha.1] at hr1; rw [ha.2] at hr2
          rw [show 4 * m * m + 1 + 2 * j + 1 + 1 = 4 * m * m + 1 + 2 * (j + 1) by omega] at hr2
          have hone : 8 * (5 - aperTail (4 * m * m + 1 + 2 * (j + 1))) =
              9 * (5 - aperTail (4 * m * m + 1 + 2 * j)) := by
            norm_num at hr1 hr2; linarith
          rw [pow_succ, pow_succ]
          calc (8 : ℝ) ^ j * 8 * (5 - aperTail (4 * m * m + 1 + 2 * (j + 1)))
              = (8 : ℝ) ^ j * (8 * (5 - aperTail (4 * m * m + 1 + 2 * (j + 1)))) := by ring
            _ = (8 : ℝ) ^ j * (9 * (5 - aperTail (4 * m * m + 1 + 2 * j))) := by rw [hone]
            _ = 9 * ((8 : ℝ) ^ j * (5 - aperTail (4 * m * m + 1 + 2 * j))) := by ring
            _ = 9 * ((9 : ℝ) ^ j * (5 - aperTail (4 * m * m + 1))) := by rw [hih]
            _ = (9 : ℝ) ^ j * 9 * (5 - aperTail (4 * m * m + 1)) := by ring
      have hL := hiter (4 * m + 1) le_rfl
      have h9ne : (9 : ℝ) ^ (4 * m + 1) ≠ 0 := by positivity
      field_simp [h9ne]
      linarith
    -- Build `HasBlockRun` and `[1, 1]` defect inside `H`
    have hrun_in : ∀ m : ℕ, 1 ≤ m → m ≤ M → HasBlockRun r (4 * m * m + 1) [1, 2] (4 * m + 1) := by
      intro m hm hmM j hj
      have ha := aperSeq_impossible_for_subexponential_orbit.1 m hm j hj
      have hlt1 : 4 * m * m + 1 + j * 2 < H := by dsimp only [H]; nlinarith
      have hlt2 : 4 * m * m + 1 + j * 2 + 1 < H := by dsimp only [H]; nlinarith
      have hv0 : syrVal (syrOdd r (4 * m * m + 1 + j * 2)) = 1 := by
        rw [hval_k _ hlt1, show 4 * m * m + 1 + j * 2 = 4 * m * m + 1 + 2 * j by omega, ha.1]
      have hv1 : syrVal (syr (syrOdd r (4 * m * m + 1 + j * 2))) = 2 := by
        rw [← syrOdd_succ_28b, hval_k _ hlt2, show 4 * m * m + 1 + j * 2 + 1 = 4 * m * m + 1 + 2 * j + 1 by omega, ha.2]
      change syrValVec (syrOdd r (4 * m * m + 1 + j * 2)) 2 = [1, 2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    have hrun1_after : ∀ m : ℕ, 1 ≤ m → m ≤ M → HasBlockRun r (4 * (m + 1) * (m + 1) + 1) [1, 2] 1 := by
      intro m hm hmM j hj
      have hj0 : j = 0 := by omega
      subst hj0
      have ha := aperSeq_impossible_for_subexponential_orbit.1 (m + 1) (by omega) 0 (by omega)
      have hlt1 : 4 * (m + 1) * (m + 1) + 1 < H := by dsimp only [H]; nlinarith
      have hlt2 : 4 * (m + 1) * (m + 1) + 2 < H := by dsimp only [H]; nlinarith
      have hv0 : syrVal (syrOdd r (4 * (m + 1) * (m + 1) + 1)) = 1 := by
        rw [hval_k _ hlt1]; simpa using ha.1
      have hv1 : syrVal (syr (syrOdd r (4 * (m + 1) * (m + 1) + 1))) = 2 := by
        rw [← syrOdd_succ_28b, hval_k _ hlt2]; simpa using ha.2
      change syrValVec (syrOdd r (4 * (m + 1) * (m + 1) + 1 + 0 * 2)) 2 = [1, 2]
      simp only [zero_mul, add_zero, syrValVec, syrCValVec, hv0, hv1]
    have hdef_in : ∀ m : ℕ, 1 ≤ m → m ≤ M →
        syrValVec (syrOdd r (4 * m * m + 1 + 2 * (4 * m + 1))) 2 = [1, 1] := by
      intro m hm hmM
      have hd := aperSeq_defect_one_one m
      have hlt1 : 4 * m * m + 1 + 2 * (4 * m + 1) < H := by dsimp only [H]; nlinarith
      have hlt2 : 4 * m * m + 1 + 2 * (4 * m + 1) + 1 < H := by dsimp only [H]; nlinarith
      have hv0 : syrVal (syrOdd r (4 * m * m + 1 + 2 * (4 * m + 1))) = 1 := by rw [hval_k _ hlt1, hd.1]
      have hv1 : syrVal (syr (syrOdd r (4 * m * m + 1 + 2 * (4 * m + 1)))) = 1 := by
        rw [← syrOdd_succ_28b, hval_k _ hlt2, hd.2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    refine ⟨r, hr_odd, hval_k, fun m hm hmM => ?_⟩
    dsimp only
    set K_m := 4 * m * m + 1
    set L_m := 4 * m + 1
    have hK_next : K_m + 2 * L_m + 2 = 4 * (m + 1) * (m + 1) + 1 := by dsimp only [K_m, L_m]; ring
    have hpin := multi_defect_two_adic_pinning_and_fp_uniqueness.2.2.2.2
      r K_m L_m 1 hr_odd (by decide) (hrun_in m hm hmM) (hdef_in m hm hmM)
      (by rw [hK_next]; exact hrun1_after m hm hmM)
    dsimp only at hpin
    set q_m := (syrOdd r K_m + 5) / 2 ^ (3 * L_m + 2)
    have hrec_lt : m < M →
        let K_m1 := 4 * (m + 1) * (m + 1) + 1
        let L_m1 := 4 * (m + 1) + 1
        let q_m1 := (syrOdd r K_m1 + 5) / 2 ^ (3 * L_m1 + 2)
        9 ^ (L_m + 1) * q_m = 2 ^ (3 * L_m1 + 2) * q_m1 + 5 := by
      intro hm_lt
      dsimp only
      have hpin1 := multi_defect_two_adic_pinning_and_fp_uniqueness.2.2.2.2
        r (4 * (m + 1) * (m + 1) + 1) (4 * (m + 1) + 1) 1 hr_odd (by decide)
        (hrun_in (m + 1) (by omega) (by omega)) (hdef_in (m + 1) (by omega) (by omega))
        (by rw [show 4 * (m + 1) * (m + 1) + 1 + 2 * (4 * (m + 1) + 1) + 2 = 4 * (m + 2) * (m + 2) + 1 by ring]
            exact hrun1_after (m + 1) (by omega) (by omega))
      dsimp only at hpin1
      have h1 : syrOdd r (4 * (m + 1) * (m + 1) + 1) + 5 = 9 ^ (L_m + 1) * q_m - 5 := by
        have h := hpin.2.2.2.1; rw [hK_next] at h; exact h
      have h2 : 2 ^ (3 * (4 * (m + 1) + 1) + 2) *
          ((syrOdd r (4 * (m + 1) * (m + 1) + 1) + 5) / 2 ^ (3 * (4 * (m + 1) + 1) + 2)) =
          syrOdd r (4 * (m + 1) * (m + 1) + 1) + 5 := hpin1.2.1
      rw [← h2] at h1
      have hge5 : 5 ≤ 9 ^ (L_m + 1) * q_m := by
        have hq5 : q_m % 8 = 5 := hpin.2.2.1
        have hq1 : 1 ≤ q_m := Nat.pos_of_ne_zero fun h => by rw [h] at hq5; norm_num at hq5
        have h9 : 9 ≤ 9 ^ (L_m + 1) := by
          calc 9 = 9 ^ 1 := by norm_num
            _ ≤ 9 ^ (L_m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      omega
    -- Exact two-sided Mahler-`Z` lock on `c_M = r + aperTail 0`!
    have hKm_leH : K_m ≤ H := by dsimp only [K_m, H]; nlinarith
    have haff_c := htail_aff K_m hKm_leH
    have hqR : (2 : ℝ) ^ (3 * L_m + 2) * (q_m : ℝ) = (syrOdd r K_m : ℝ) + 5 := by
      exact_mod_cast hpin.2.1
    have h2ne : (2 : ℝ) ^ (3 * L_m + 2) ≠ 0 := by positivity
    have h2Sne : (2 : ℝ) ^ aperSum K_m ≠ 0 := by positivity
    have h9ne : (9 : ℝ) ^ L_m ≠ 0 := by positivity
    have h8 : (2 : ℝ) ^ (3 * L_m) = (8 : ℝ) ^ L_m := by rw [pow_mul]; norm_num
    have hdiff_c : (q_m : ℝ) - ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * ((r : ℝ) + aperTail 0) =
        (5 - aperTail (K_m + 2 * L_m)) / (4 * (9 : ℝ) ^ L_m) := by
      have hc_rew : ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * ((r : ℝ) + aperTail 0) =
          ((syrOdd r K_m : ℝ) + aperTail K_m) / (2 : ℝ) ^ (3 * L_m + 2) := by
        rw [show aperSum K_m + 3 * L_m + 2 = aperSum K_m + (3 * L_m + 2) by omega,
            pow_add (2 : ℝ) (aperSum K_m) (3 * L_m + 2)]
        calc ((3 : ℝ) ^ K_m / ((2 : ℝ) ^ aperSum K_m * (2 : ℝ) ^ (3 * L_m + 2))) * ((r : ℝ) + aperTail 0)
            = ((3 : ℝ) ^ K_m * ((r : ℝ) + aperTail 0)) /
                ((2 : ℝ) ^ aperSum K_m * (2 : ℝ) ^ (3 * L_m + 2)) := by ring
          _ = ((2 : ℝ) ^ aperSum K_m * ((syrOdd r K_m : ℝ) + aperTail K_m)) /
                ((2 : ℝ) ^ aperSum K_m * (2 : ℝ) ^ (3 * L_m + 2)) := by rw [haff_c]
          _ = ((syrOdd r K_m : ℝ) + aperTail K_m) / (2 : ℝ) ^ (3 * L_m + 2) := by
              field_simp [h2ne, h2Sne]
      have hq_rew : (q_m : ℝ) = ((syrOdd r K_m : ℝ) + 5) / (2 : ℝ) ^ (3 * L_m + 2) := by
        rw [eq_div_iff h2ne, mul_comm]; exact hqR
      have hac : 5 - aperTail K_m =
          (8 : ℝ) ^ L_m / (9 : ℝ) ^ L_m * (5 - aperTail (K_m + 2 * L_m)) := haper_contract m hm
      rw [hq_rew, hc_rew, ← sub_div,
          show (syrOdd r K_m : ℝ) + 5 - ((syrOdd r K_m : ℝ) + aperTail K_m) = 5 - aperTail K_m by ring,
          hac, pow_add (2 : ℝ) (3 * L_m) 2, h8]
      field_simp [h9ne]
      norm_num
    have hend_b : aperTail K_m < 5 ∧ (20 / 9 : ℝ) < 5 - aperTail (K_m + 2 * L_m) ∧
        5 - aperTail (K_m + 2 * L_m) < 4 := aperTail_end_bounds m hm
    have h9pos : (0 : ℝ) < (9 : ℝ) ^ L_m := by positivity
    have hlo_c : 5 / (9 * (9 : ℝ) ^ L_m) <
        (q_m : ℝ) - ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * ((r : ℝ) + aperTail 0) := by
      rw [hdiff_c, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hend_b.2.1, h9pos]
    have hhi_c : (q_m : ℝ) - ((3 : ℝ) ^ K_m / (2 : ℝ) ^ (aperSum K_m + 3 * L_m + 2)) * ((r : ℝ) + aperTail 0) <
        1 / (9 : ℝ) ^ L_m := by
      rw [hdiff_c, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hend_b.2.2, h9pos]
    exact ⟨hpin.1, hpin.2.2.1, hrec_lt, hlo_c, hhi_c⟩
  exact ⟨⟨hmiss, hcnt, hdens5, hne_ben⟩, hsurv⟩

end Pillar2MultiDefectMahlerZAndHonestWall

end Collatz.Wave28.SturmianMahlerCarryAndMultiDefect

/-! ## Complete Public-Theorem Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.divergent_log_phase_and_msb_carry_iff
#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.divergent_sturmian_boundary_lock
#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.divergent_exp_t13_sturmian_windows_and_balance
#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.divergent_benford_leading_prefix_law_and_syndeticity
#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.divergent_mahler_z_exponential_lock
#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.multi_defect_two_adic_pinning_and_fp_uniqueness
#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.aperSeq_multidefect_mahler_z_and_cantor_rigidity
#print axioms Collatz.Wave28.SturmianMahlerCarryAndMultiDefect.wave28b_honest_wall


