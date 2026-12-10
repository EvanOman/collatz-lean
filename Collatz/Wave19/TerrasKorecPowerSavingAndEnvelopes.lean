import Collatz.Wave18.SeventyFourPinningAndEscapeDecay

/-!
# Wave 19A — Full Terras (1976) & Korec (1994) Power-Saving Almost-All Theorems, Universal All-Words Two-Circuit Envelopes & Finite-`N` `3n + 1` vs. `5n + 1` Separation

This module delivers three orthogonal kernel-verified pillars on top of Wave 18D
(`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`), with strictly targeted imports (zero
monolithic `import Mathlib`), zero `sorry` / `admit` / `native_decide` / custom `axiom`,
zero measure theory, and zero warnings:

## Pillar 1 — Full Terras (1976) & Korec (1994) Almost-All Theorems with Explicit Power-Saving `O(N^{1 - η})` Directly on Frozen `Collatz.iter`
- **`syracuse_affine_identity` & `syracuse_carry_upper_bound`:** Exact Syracuse affine carry
  decomposition `2^(syrValSum n K) * syrIter K n = 3^K * n + syrCarry n K`, uniform carry bound
  `syrCarry n K ≤ 2^(syrValSum n K - K) * (3^K - 2^K)`, and exact frozen `Collatz.iter` bridge
  `syrIter K n = Collatz.iter (syrValSum n K + K) n`.
- **`syracuse_short_sum_general_chernoff`:** General rational-slope binomial Chernoff decay
  `(syrShortCount c K M : ℝ) / 2^M ≤ ρ^K` (`0 < ρ < 1`) for EVERY rational slope `a / b < 2`,
  plus the sharp analytical family `a = 2 * b - 1` (`exp(-(2b-3)/(4(b-1)(2b-1)))`), concrete
  Terras certificate at `θ = 8 / 5` (`(65536 / 84375)^3 < 1 / 2`), and concrete Korec `4/5`
  certificate at `θ = 127 / 64` (`exp(-125 / 32004)`).
- **`terras_explicit_power_saving` & `terras_almost_all_finite_stopping_time`:** For ALL `N ≥ 1`
  (covering BOTH even and odd integers `n ∈ Icc 1 N`),
  `(terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24)` and
  `(terrasBadCount N) ^ 24 ≤ 3 ^ 24 * N ^ 23`, yielding natural density `0`.
- **`korec_four_fifths_power_saving`:** For ALL `N ≥ 1` (even and odd),
  `(korecBadCount 4 5 N : ℝ) ≤ 8 * (N : ℝ) ^ ((24999 : ℝ) / 25000)`.
- **`korec_general_power_saving` & `korec_almost_all_drop_below_power`:** Full Korec (1994)
  theorem: for EVERY `p q : ℕ` with `0 < q` and `3 ^ q < 2 ^ (2 * p)` (i.e. `p / q > log₂ 3 / 2`),
  there exist `η > 0` and `C > 0` with `(korecBadCount p q N : ℝ) ≤ C * (N : ℝ) ^ (1 - η)` for
  all `N ≥ 1`, and hence natural density `0`.
- **`cycle_min_and_escaping_tail_in_korec_exceptional`:** Every minimal valley of a nontrivial
  Collatz cycle and arbitrarily large tail minima of every escaping orbit fail both
  `HasFiniteStoppingTime` and `DropsBelowPower p q` (`p ≤ q`), living inside the `O(N^{1 - η})`
  exceptional set.

## Pillar 2 — Universal All-Words Two-Circuit Rearrangement Envelopes & Exact Algebraic Reduction on `{A, B}^m`
- **`two_circuit_all_words_num_envelope`:** For ANY two circuits `A, B` with `0 ≤ cocycleDet [A] [B]`
  and EVERY word `w` with `a` copies of `A` and `b` copies of `B` (ALL `binom(a + b, a)` words),
  `cycleNum (A^a ++ B^b) ≤ cycleNum w ≤ cycleNum (B^b ++ A^a)`.
- **`two_circuit_all_words_cocycle_identity` & `two_circuit_smooth_det_all_words_divisibility`:**
  Exact algebraic identity on ALL `2^m` words `w ∈ {A, B}^m`:
  `cutDenZ [A] * cycleNum w = cycleNum [A] * cutDenZ w - cocycleDet [A] [B] * wordOtherWeight A w`,
  forcing `cutDen w ∣ wordOtherWeight A w` and `cutDen w ∣ wordOtherWeight B w` for ALL
  `binom(a + b, a)` words whenever `|cocycleDet [A] [B]|` is `{2, 3}`-smooth.
- **`two_circuit_all_words_excluded_of_envelope` & `two_circuit_all_words_concrete_infinite_families`:**
  Unconditional all-words exclusion whenever `cycleNum (B^b ++ A^a) < 6,174,023,680 * cutDen (B^b ++ A^a)`,
  instantiated on infinite families over both flat `{⟨2, 1⟩, ⟨1, 1⟩}` (`a = 1`, all `b ≥ 1`; and
  all `1 ≤ a ≤ 170` with `2 * 9^a * 3^b ≤ 8^a * 4^b`) and non-flat `{⟨4, 2⟩, ⟨3, 2⟩}` (`a = 1`,
  all `b ≥ 1`; and all `1 ≤ a ≤ 84` with `2 * 81^a * 27^b ≤ 64^a * 32^b`).

## Pillar 3 — Sharp Finite-`N` `3n + 1` vs. `5n + 1` Natural-Density Separation (`0` vs. `> 1/2` on `{1, ..., N}`)
- **`five_n_plus_one_finite_N_growth_density`:** For EVERY `K ≥ 1` and EVERY
  `N ≥ (2 * K + 1) * 2 ^ (2 * K + 1)` (as well as every exact block multiple `m * 2 ^ (2 * K + 1)`),
  strictly `> 1 / 2` of all odd integers `n ∈ Icc 1 N` satisfy exponential growth
  `5 ^ K * n < 4 ^ K * syr5Iter K n`.
- **`terras_korec_vs_five_n_plus_one_finite_N`:** Combines Pillar 1's explicit `O(N^{1 - η})`
  power-saving drop on `3n + 1` with Pillar 3's `> 1 / 2` finite-`N` exponential growth on `5n + 1`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes

open Collatz Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Theory (Circuit CircuitPath circuitOdds circuitSteps circuitOffset circuitValleys)
open Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave13A Collatz.Wave14A
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (cutDenZ cutDenZ_append)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave17.MultiSwapCorridorAndEscapeDensity
open Collatz.Wave18.EscapeDriftAndUniversalMultiSwap
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay

/-! ## Section 0: Shared Self-Contained Elementary Helpers -/

section SharedHelpers

private theorem iter_add_19a (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private theorem iter_halve_19a (a y : ℕ) :
    Collatz.iter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hstep : Collatz.step (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold Collatz.step
      have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show Collatz.iter a (Collatz.step (2 ^ (a + 1) * y)) = y
    rw [hstep]
    exact ih

private theorem twoVal_of_odd_19a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_19a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_19a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · set m := n / 2
      have hm_pos : 0 < m := by omega
      have hn_eq : n = 2 * m := by omega
      have htv : twoVal n = twoVal m + 1 := by rw [hn_eq]; exact twoVal_two_mul_19a hm_pos
      have ⟨h1, h2⟩ := ih m (by omega) hm_pos
      have hdiv : n / 2 ^ twoVal n = m / 2 ^ twoVal m := by
        rw [htv, pow_succ', hn_eq, Nat.mul_div_mul_left _ _ (by decide)]
      refine ⟨?_, ?_⟩
      · rw [hdiv, htv, pow_succ', mul_assoc, h1, hn_eq]
      · rwa [hdiv]
    · rw [twoVal_of_odd_19a hodd, pow_zero, one_mul, Nat.div_one]
      exact ⟨rfl, hodd⟩

private theorem syrC_spec_19a {c x : ℕ} :
    2 ^ syrCVal c x * syrC c x = c * x + 1 ∧ (syrC c x) % 2 = 1 :=
  twoVal_spec_19a (Nat.succ_pos (c * x))

private theorem syrCVal_pos_19a {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    1 ≤ syrCVal c x := by
  have hev : (c * x + 1) % 2 = 0 := by
    have : (c * x) % 2 = 1 := by rw [Nat.mul_mod, hc, hx]
    omega
  obtain ⟨m, hm⟩ : ∃ m, c * x + 1 = 2 * m := ⟨(c * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  unfold syrCVal
  rw [hm, twoVal_two_mul_19a hm_pos]
  omega

private theorem syrCIter_odd_19a {c x : ℕ} (hx : x % 2 = 1) : ∀ k, syrCIter c k x % 2 = 1
  | 0 => hx
  | k + 1 => syrCIter_odd_19a syrC_spec_19a.2 k

private theorem syrCIter_add_19a (c a b x : ℕ) :
    syrCIter c (a + b) x = syrCIter c b (syrCIter c a x) := by
  induction a generalizing x with
  | zero => simp [syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syrC c x)

private theorem syrCValSum_add_19a (c a b x : ℕ) :
    syrCValSum c x (a + b) = syrCValSum c x a + syrCValSum c (syrCIter c a x) b := by
  induction a generalizing x with
  | zero => simp [syrCValSum, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrCValSum, syrCIter, ih (syrC c x), Nat.add_assoc]

private theorem syrCValSum_eq_vec_sum_19a (c x K : ℕ) :
    syrCValSum c x K = (syrCValVec c x K).sum := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValSum, syrCValVec, ih]

private theorem syrCValVec_length_19a (c x K : ℕ) : (syrCValVec c x K).length = K := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValVec, ih]

private theorem syrCValVec_pos_19a {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (K : ℕ) :
    ∀ b ∈ syrCValVec c x K, 1 ≤ b := by
  induction K generalizing x with
  | zero => intro b hb; cases hb
  | succ k ih =>
    intro b hb
    simp only [syrCValVec, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · exact syrCVal_pos_19a hc hx
    · exact ih syrC_spec_19a.2 b hb'

private theorem syrCValSum_ge_K_19a {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (K : ℕ) :
    K ≤ syrCValSum c x K := by
  induction K generalizing x with
  | zero => simp [syrCValSum]
  | succ k ih =>
    simp only [syrCValSum]
    have h1 := syrCVal_pos_19a hc hx
    have h2 := ih (x := syrC c x) syrC_spec_19a.2
    omega

private theorem syrShortCount_eq_zero_of_lt_19a {c K M : ℕ} (hc : c % 2 = 1) (hMK : M < K) :
    syrShortCount c K M = 0 := by
  unfold syrShortCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have hge := syrCValSum_ge_K_19a hc (by omega : (2 * j + 1) % 2 = 1) K
  omega

/-- Periodicity of `syrCValSum c n K ≤ M` modulo `2 ^ (M + 1)` using `syracuse_prefix_residue_count`. -/
private theorem syrCValSum_le_mod_invariance_19a {c K M n₁ n₂ : ℕ} (hc : c % 2 = 1)
    (h1 : n₁ % 2 = 1) (h2 : n₂ % 2 = 1) (hmod : n₁ % 2 ^ (M + 1) = n₂ % 2 ^ (M + 1))
    (hle : syrCValSum c n₁ K ≤ M) :
    syrCValSum c n₂ K ≤ M := by
  set pat := syrCValVec c n₁ K
  have hlen : pat.length = K := syrCValVec_length_19a c n₁ K
  have hpos : ∀ a ∈ pat, 1 ≤ a := syrCValVec_pos_19a hc h1 K
  have hsum : pat.sum ≤ M := by rwa [← syrCValSum_eq_vec_sum_19a]
  obtain ⟨r, ⟨_, _, hr_iff⟩, _⟩ := (syracuse_prefix_residue_count hc pat hpos).1
  have hdiv : 2 ^ (pat.sum + 1) ∣ 2 ^ (M + 1) := Nat.pow_dvd_pow 2 (by omega)
  have hmod_small : n₁ % 2 ^ (pat.sum + 1) = n₂ % 2 ^ (pat.sum + 1) := by
    have := congrArg (· % 2 ^ (pat.sum + 1)) hmod
    rwa [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv] at this
  have hnr : n₁ % 2 ^ (pat.sum + 1) = r := (hr_iff n₁ h1).mp (by rw [hlen])
  have hvec2 : syrCValVec c n₂ K = pat := by
    rw [← hlen]; exact (hr_iff n₂ h2).mpr (hmod_small.symm.trans hnr)
  rw [syrCValSum_eq_vec_sum_19a, hvec2]
  exact hsum

/-- Upper bound on odd integers `n ∈ Icc 1 N` satisfying `syrCValSum c n K ≤ M`. -/
private theorem card_odd_short_sum_le_19a {c K M N : ℕ} (hc : c % 2 = 1) :
    ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M)).card ≤
      syrShortCount c K M * (N / 2 ^ (M + 1) + 1) := by
  let S := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M)
  let T := ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M)) ×ˢ
    Finset.range (N / 2 ^ (M + 1) + 1)
  have hcardT : T.card = syrShortCount c K M * (N / 2 ^ (M + 1) + 1) := by
    simp [T, syrShortCount, Finset.card_product, Finset.card_range]
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn (fun n => ((n % 2 ^ (M + 1)) / 2, n / 2 ^ (M + 1))) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    have hlt : n % 2 ^ (M + 1) < 2 ^ (M + 1) := Nat.mod_lt n (by positivity)
    have hodd_mod : (n % 2 ^ (M + 1)) % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (M + 1) := ⟨2 ^ M, by rw [pow_succ']⟩
      rw [Nat.mod_mod_of_dvd _ h2]; exact hn.2.1
    have hrep : 2 * ((n % 2 ^ (M + 1)) / 2) + 1 = n % 2 ^ (M + 1) := by omega
    refine ⟨⟨by rw [pow_succ'] at hlt; omega, ?_⟩, ?_⟩
    · rw [hrep]
      exact syrCValSum_le_mod_invariance_19a hc hn.2.1 hodd_mod (Nat.mod_mod n _).symm hn.2.2
    · have hdiv_le : n / 2 ^ (M + 1) ≤ N / 2 ^ (M + 1) := Nat.div_le_div_right hn.1.2
      omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    simp only [Prod.mk.injEq] at heq
    have h2 : 2 ∣ 2 ^ (M + 1) := ⟨2 ^ M, by rw [pow_succ']⟩
    have ho1 : (n₁ % 2 ^ (M + 1)) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2]; exact hn₁.2.1
    have ho2 : (n₂ % 2 ^ (M + 1)) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2]; exact hn₂.2.1
    have hmod_eq : n₁ % 2 ^ (M + 1) = n₂ % 2 ^ (M + 1) := by omega
    have hd1 := Nat.div_add_mod n₁ (2 ^ (M + 1))
    have hd2 := Nat.div_add_mod n₂ (2 ^ (M + 1))
    rw [heq.2, hmod_eq] at hd1
    omega

/-- Real-valued version when `2 ^ (M + 1) ≤ N`: absorbs the `+ 1` boundary term into the exact factor `2`. -/
private theorem card_odd_short_sum_le_real_19a {c K M N : ℕ} (hc : c % 2 = 1)
    (hMN : 2 ^ (M + 1) ≤ N) :
    (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M)).card : ℝ) ≤
      ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) * (N : ℝ) := by
  have hnat := card_odd_short_sum_le_19a (c := c) (K := K) (M := M) (N := N) hc
  have hcast : (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M)).card : ℝ) ≤
      (syrShortCount c K M : ℝ) * ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hq : 2 ^ (M + 1) * (N / 2 ^ (M + 1) + 1) ≤ 2 * N := by
    have h1 : 2 ^ (M + 1) * (N / 2 ^ (M + 1)) ≤ N := Nat.mul_div_le N (2 ^ (M + 1))
    rw [Nat.mul_add, mul_one]; omega
  have hqR : (2 : ℝ) ^ (M + 1) * ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast hq
  have hdiv : ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ M := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
    rw [pow_succ'] at hqR
    linarith
  calc (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M)).card : ℝ)
      ≤ (syrShortCount c K M : ℝ) * ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) := hcast
    _ ≤ (syrShortCount c K M : ℝ) * ((N : ℝ) / (2 : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) * (N : ℝ) := by ring

/-- Lower bound on odd integers `n ∈ Icc 1 N` satisfying `syrCValSum c n K ≤ M` across `q` full periods. -/
private theorem card_odd_short_sum_ge_19a {c K M N q : ℕ} (hc : c % 2 = 1)
    (hq : q * 2 ^ (M + 1) ≤ N) :
    syrShortCount c K M * q ≤
      ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M)).card := by
  let S := ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M)) ×ˢ
    Finset.range q
  let T := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M)
  have hcardS : S.card = syrShortCount c K M * q := by
    simp [S, syrShortCount, Finset.card_product, Finset.card_range]
  rw [← hcardS]
  refine Finset.card_le_card_of_injOn (fun p => p.2 * 2 ^ (M + 1) + (2 * p.1 + 1)) ?_ ?_
  · intro ⟨j, b⟩ hp
    simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have hj_lt : 2 * j + 1 < 2 ^ (M + 1) := by rw [pow_succ']; omega
    have hleN : b * 2 ^ (M + 1) + (2 * j + 1) ≤ N := by
      have h1 : (b + 1) * 2 ^ (M + 1) ≤ q * 2 ^ (M + 1) := Nat.mul_le_mul_right _ hp.2
      rw [Nat.add_mul, one_mul] at h1
      omega
    have hodd_n : (b * 2 ^ (M + 1) + (2 * j + 1)) % 2 = 1 := by
      have h2 : (b * 2 ^ (M + 1)) % 2 = 0 := by
        rw [pow_succ']; have : b * (2 * 2 ^ M) = 2 * (b * 2 ^ M) := by ring
        rw [this]; exact Nat.mul_mod_right 2 _
      omega
    have hmod : (2 * j + 1) % 2 ^ (M + 1) = (b * 2 ^ (M + 1) + (2 * j + 1)) % 2 ^ (M + 1) := by
      rw [Nat.add_comm (b * 2 ^ (M + 1)) (2 * j + 1), Nat.add_mul_mod_self_right]
    refine ⟨⟨by omega, hleN⟩, hodd_n, ?_⟩
    exact syrCValSum_le_mod_invariance_19a hc (by omega) hodd_n hmod hp.1.2
  · intro ⟨j₁, b₁⟩ hp₁ ⟨j₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    dsimp only at heq
    have hlt1 : 2 * j₁ + 1 < 2 ^ (M + 1) := by rw [pow_succ']; omega
    have hlt2 : 2 * j₂ + 1 < 2 ^ (M + 1) := by rw [pow_succ']; omega
    have hmod := congrArg (· % 2 ^ (M + 1)) heq
    rw [Nat.add_comm (b₁ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1,
        Nat.add_comm (b₂ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2] at hmod
    have hj : j₁ = j₂ := by omega
    subst hj
    have hb_mul : b₁ * 2 ^ (M + 1) = b₂ * 2 ^ (M + 1) := by omega
    have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right (by positivity) hb_mul
    subst hb
    rfl

private theorem sum_three_quarters_pow_le_four (J : ℕ) :
    ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j ≤ 4 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ (j + 1) =
        (3 / 4 : ℝ) * ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    rw [hmul, pow_zero]
    linarith

private theorem two_rpow_neg_le_three_quarters {α : ℝ} (hα : (1 / 2 : ℝ) ≤ α) :
    (2 : ℝ) ^ (-α) ≤ 3 / 4 := by
  have h1 : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hnn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  exact h1.trans h2

private theorem log_two_bounds_19a :
    (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < (70 / 100 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

end SharedHelpers

/-! ## Section 1: Pillar 1 — Full Terras (1976) & Korec (1994) Power-Saving Almost-All Theorems -/

section Pillar1TerrasKorec

/-- Exact Syracuse affine carry sequence:
`syrCarry n 0 = 0`, `syrCarry n (K + 1) = 3 * syrCarry n K + 2 ^ (syrValSum n K)`. -/
def syrCarry (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => 3 * syrCarry n K + 2 ^ syrValSum n K

/-- Finite stopping time predicate directly on frozen `Collatz.iter`. -/
def HasFiniteStoppingTime (n : ℕ) : Prop :=
  ∃ k : ℕ, Collatz.iter k n < n

/-- Korec power-drop predicate `(Collatz.iter k n) ^ q < n ^ p` directly on frozen `Collatz.iter`. -/
def DropsBelowPower (p q n : ℕ) : Prop :=
  ∃ k : ℕ, (Collatz.iter k n) ^ q < n ^ p

/-- Count of positive integers `n ∈ Icc 1 N` (BOTH even and odd) failing `HasFiniteStoppingTime`. -/
noncomputable def terrasBadCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card

/-- Count of positive integers `n ∈ Icc 1 N` (BOTH even and odd) failing `DropsBelowPower p q`. -/
noncomputable def korecBadCount (p q N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ¬ DropsBelowPower p q n)).card

/-- **Pillar 1.1a — Exact Syracuse Affine Identity & Frozen `Collatz.iter` Bridge:**
For EVERY odd `n` (`n % 2 = 1`) and EVERY `K : ℕ`:
1. `2 ^ syrValSum n K * syrIter K n = 3 ^ K * n + syrCarry n K`,
2. `K ≤ syrValSum n K`, AND
3. `syrIter K n = Collatz.iter (syrValSum n K + K) n`. -/
theorem syracuse_affine_identity {n : ℕ} (hn : n % 2 = 1) (K : ℕ) :
    2 ^ syrValSum n K * syrIter K n = 3 ^ K * n + syrCarry n K ∧
    K ≤ syrValSum n K ∧
    syrIter K n = Collatz.iter (syrValSum n K + K) n := by
  have hge : K ≤ syrValSum n K := syrCValSum_ge_K_19a (by decide) hn K
  have haff : ∀ k : ℕ, 2 ^ syrValSum n k * syrIter k n = 3 ^ k * n + syrCarry n k := by
    intro k
    induction k with
    | zero => simp [syrValSum, syrCValSum, syrIter, syrCIter, syrCarry]
    | succ k ih =>
      have hadd_sum : syrValSum n (k + 1) = syrValSum n k + syrVal (syrIter k n) := by
        simpa [syrValSum, syrCValSum, syrVal] using syrCValSum_add_19a 3 k 1 n
      have hadd_iter : syrIter (k + 1) n = syr (syrIter k n) := by
        simpa [syrIter, syrCIter, syr] using syrCIter_add_19a 3 k 1 n
      have hstep : 2 ^ syrVal (syrIter k n) * syr (syrIter k n) = 3 * syrIter k n + 1 :=
        (syrC_spec_19a (c := 3) (x := syrIter k n)).1
      rw [hadd_sum, hadd_iter, pow_add, mul_assoc, hstep, syrCarry, pow_succ']
      linear_combination 3 * ih
  have hiter : ∀ k m : ℕ, m % 2 = 1 → syrIter k m = Collatz.iter (syrValSum m k + k) m := by
    intro k
    induction k with
    | zero => intro m _; simp [syrIter, syrCIter, syrValSum, syrCValSum, Collatz.iter]
    | succ k ih =>
      intro m hm
      have h1 := (syracuse_val_mod_four_iff hm).2.2.2.2.2
      have hm' : syr m % 2 = 1 := (syracuse_val_mod_four_iff hm).2.2.1
      have htail := ih (syr m) hm'
      change syrIter k (syr m) = Collatz.iter (syrVal m + syrValSum (syr m) k + (k + 1)) m
      rw [show syrVal m + syrValSum (syr m) k + (k + 1) =
        (syrVal m + 1) + (syrValSum (syr m) k + k) by omega, iter_add_19a, ← h1]
      exact htail
  exact ⟨haff K, hge, hiter K n hn⟩

/-- **Pillar 1.1b — Exact Uniform Syracuse Carry Upper Bound:**
For EVERY odd `n` (`n % 2 = 1`) and EVERY `K : ℕ`:
1. `syrCarry n K ≤ 2 ^ (syrValSum n K - K) * (3 ^ K - 2 ^ K)`,
2. `2 ^ K * syrCarry n K ≤ 2 ^ syrValSum n K * (3 ^ K - 2 ^ K)`, AND
3. `2 ^ K * (2 ^ syrValSum n K * syrIter K n) ≤ 2 ^ K * (3 ^ K * n) + 2 ^ syrValSum n K * (3 ^ K - 2 ^ K)`. -/
theorem syracuse_carry_upper_bound {n : ℕ} (hn : n % 2 = 1) (K : ℕ) :
    syrCarry n K ≤ 2 ^ (syrValSum n K - K) * (3 ^ K - 2 ^ K) ∧
    2 ^ K * syrCarry n K ≤ 2 ^ syrValSum n K * (3 ^ K - 2 ^ K) ∧
    2 ^ K * (2 ^ syrValSum n K * syrIter K n) ≤
      2 ^ K * (3 ^ K * n) + 2 ^ syrValSum n K * (3 ^ K - 2 ^ K) := by
  have hcarry : ∀ k : ℕ, syrCarry n k ≤ 2 ^ (syrValSum n k - k) * (3 ^ k - 2 ^ k) := by
    intro k
    induction k with
    | zero => simp [syrCarry]
    | succ k ih =>
      have hk_le : k ≤ syrValSum n k := syrCValSum_ge_K_19a (by decide) hn k
      have hadd_sum : syrValSum n (k + 1) = syrValSum n k + syrVal (syrIter k n) := by
        simpa [syrValSum, syrCValSum, syrVal] using syrCValSum_add_19a 3 k 1 n
      have hv_pos : 1 ≤ syrVal (syrIter k n) :=
        syrCVal_pos_19a (by decide) (syrCIter_odd_19a hn k)
      have hsub_le : syrValSum n k - k ≤ syrValSum n (k + 1) - (k + 1) := by omega
      have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
      have h2split : 2 ^ syrValSum n k = 2 ^ (syrValSum n k - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      have h32_id : 3 * (3 ^ k - 2 ^ k) + 2 ^ k = 3 ^ (k + 1) - 2 ^ (k + 1) := by
        have h23' : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) (k + 1)
        zify [h23, h23']
        rw [pow_succ', pow_succ']
        ring
      calc syrCarry n (k + 1)
          = 3 * syrCarry n k + 2 ^ syrValSum n k := rfl
        _ ≤ 3 * (2 ^ (syrValSum n k - k) * (3 ^ k - 2 ^ k)) + 2 ^ (syrValSum n k - k) * 2 ^ k := by
            rw [← h2split]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) _
        _ = 2 ^ (syrValSum n k - k) * (3 * (3 ^ k - 2 ^ k) + 2 ^ k) := by ring
        _ = 2 ^ (syrValSum n k - k) * (3 ^ (k + 1) - 2 ^ (k + 1)) := by rw [h32_id]
        _ ≤ 2 ^ (syrValSum n (k + 1) - (k + 1)) * (3 ^ (k + 1) - 2 ^ (k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsub_le)
  have h1 := hcarry K
  have hge := (syracuse_affine_identity hn K).2.1
  have h2 : 2 ^ K * syrCarry n K ≤ 2 ^ syrValSum n K * (3 ^ K - 2 ^ K) := by
    calc 2 ^ K * syrCarry n K
        ≤ 2 ^ K * (2 ^ (syrValSum n K - K) * (3 ^ K - 2 ^ K)) := Nat.mul_le_mul_left _ h1
      _ = (2 ^ K * 2 ^ (syrValSum n K - K)) * (3 ^ K - 2 ^ K) := by ring
      _ = 2 ^ syrValSum n K * (3 ^ K - 2 ^ K) := by rw [← pow_add, Nat.add_sub_of_le hge]
  have h3 : 2 ^ K * (2 ^ syrValSum n K * syrIter K n) ≤
      2 ^ K * (3 ^ K * n) + 2 ^ syrValSum n K * (3 ^ K - 2 ^ K) := by
    rw [(syracuse_affine_identity hn K).1, Nat.mul_add]
    exact Nat.add_le_add_left h2 _
  exact ⟨h1, h2, h3⟩

/-- Helper lifting `syracuse_short_sum_chernoff_bound` directly to `syrShortCount c K M / 2^M`
for ALL `M : ℕ` (including `M < K`). -/
private theorem syrShortCount_chernoff_param_19a {c K M : ℕ} (hc : c % 2 = 1) (hK : 1 ≤ K)
    {t : ℝ} (ht : 1 ≤ t) :
    (syrShortCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ((1 + t) / 2) ^ M / t ^ K := by
  by_cases hKM : K ≤ M
  · rw [(syracuse_short_sum_exact_binomial hc hK hKM).2.2]
    exact (syracuse_short_sum_chernoff_bound hK).1 t ht
  · have hz := syrShortCount_eq_zero_of_lt_19a hc (by omega : M < K)
    rw [hz, Nat.cast_zero, zero_div]
    positivity

/-- **Pillar 1.2 Flagship — General Rational-Slope & Concrete Binomial Chernoff Bounds:**
1. **General rational slope `a / b < 2` (`0 < b`, `a < 2 * b`):** there exists `ρ ∈ (0, 1)` such
   that `(syrShortCount c K M : ℝ) / 2^M ≤ ρ^K` for ALL odd `c`, `K ≥ 1`, and `b * M ≤ a * K`.
2. **Sharp analytical `a = 2 * b - 1` family (`b ≥ 2`):**
   `((syrShortCount c K M : ℝ) / 2^M)^b ≤ exp(-((2b - 3) / (4(b - 1)(2b - 1))) * K)`.
3. **Concrete Terras certificate (`θ = 8 / 5`):**
   `((syrShortCount c K M : ℝ) / 2^M)^5 ≤ (65536 / 84375)^K` for all `5 * M ≤ 8 * K`, and
   `((syrShortCount c (5 * r) (8 * r) : ℝ) / 2^(8 * r))^3 ≤ (1 / 2)^r` for all `r ≥ 1`.
4. **Concrete Korec `4/5` certificate (`θ = 127 / 64`):**
   `(syrShortCount c (64 * r) (127 * r) : ℝ) / 2^(127 * r) ≤ exp(-(125 / 32004) * r)` for all `r ≥ 1`. -/
theorem syracuse_short_sum_general_chernoff :
    (∀ a b : ℕ, 0 < b → a < 2 * b →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → b * M ≤ a * K →
          (syrShortCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ρ ^ K) ∧
    (∀ b c K M : ℕ, 2 ≤ b → c % 2 = 1 → 1 ≤ K → b * M ≤ (2 * b - 1) * K →
      ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤
        Real.exp (-(((2 * b - 3 : ℕ) : ℝ) /
          (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ))) * (K : ℝ))) ∧
    (∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → 5 * M ≤ 8 * K →
      ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 5 ≤ (65536 / 84375 : ℝ) ^ K) ∧
    (∀ c r : ℕ, c % 2 = 1 → 1 ≤ r →
      ((syrShortCount c (5 * r) (8 * r) : ℝ) / (2 : ℝ) ^ (8 * r)) ^ 3 ≤ (1 / 2 : ℝ) ^ r) ∧
    (∀ c r : ℕ, c % 2 = 1 → 1 ≤ r →
      (syrShortCount c (64 * r) (127 * r) : ℝ) / (2 : ℝ) ^ (127 * r) ≤
        Real.exp (-(125 / 32004 : ℝ) * (r : ℝ))) := by
  -- Part 1: General rational slope `a / b < 2`
  have hgen : ∀ a b : ℕ, 0 < b → a < 2 * b →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → b * M ≤ a * K →
          (syrShortCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ρ ^ K := by
    intro a b hb hab
    by_cases hle : a ≤ b
    · refine ⟨2 / 3, by norm_num, by norm_num, ?_⟩
      intro c K M hc hK hM
      have hMK : M ≤ K := by nlinarith
      have h3 := syrShortCount_chernoff_param_19a (M := M) hc hK (t := (3 : ℝ)) (by norm_num)
      have hsimp : ((1 + (3 : ℝ)) / 2) ^ M / (3 : ℝ) ^ K = (2 : ℝ) ^ M / (3 : ℝ) ^ K := by norm_num
      rw [hsimp] at h3
      have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hMK
      have hdiv : (2 : ℝ) ^ M / (3 : ℝ) ^ K ≤ (2 : ℝ) ^ K / (3 : ℝ) ^ K :=
        div_le_div_of_nonneg_right hpow (by positivity)
      rw [← div_pow] at hdiv
      exact h3.trans hdiv
    · have hba : b < a := by omega
      set d := a - b
      have hd_pos : 0 < d := by omega
      have hd_lt_b : d < b := by omega
      have ha_eq : a = b + d := by omega
      set t : ℝ := (b : ℝ) / (d : ℝ)
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ht_gt1 : 1 < t := (one_lt_div hdR).mpr (by exact_mod_cast hd_lt_b)
      have h1t : (1 + t) / 2 = (a : ℝ) / (2 * (d : ℝ)) := by
        dsimp only [t]
        have haR_eq : (a : ℝ) = (b : ℝ) + (d : ℝ) := by exact_mod_cast ha_eq
        rw [haR_eq]
        field_simp [hdR.ne']
        ring
      have h1t_ge1 : (1 : ℝ) ≤ (1 + t) / 2 := by linarith
      set R : ℝ := ((1 + t) / 2) ^ a / t ^ b
      have hR_pos : 0 < R := by dsimp only [R]; positivity
      have hR_lt1 : R < 1 := by
        have hlog_neg : Real.log R < 0 := by
          dsimp only [R]
          rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, h1t]
          have hx1_pos : (0 : ℝ) < (a : ℝ) / (2 * (d : ℝ)) := by positivity
          have hx1_ne1 : (a : ℝ) / (2 * (d : ℝ)) ≠ 1 := by
            intro h
            have : (a : ℝ) = 2 * (d : ℝ) := (div_eq_one_iff_eq (by positivity)).mp h
            have ha2d : a = 2 * d := by exact_mod_cast this
            omega
          have hx2_pos : (0 : ℝ) < (a : ℝ) / (2 * (b : ℝ)) := by positivity
          have hx2_ne1 : (a : ℝ) / (2 * (b : ℝ)) ≠ 1 := by
            intro h
            have : (a : ℝ) = 2 * (b : ℝ) := (div_eq_one_iff_eq (by positivity)).mp h
            have ha2b : a = 2 * b := by exact_mod_cast this
            omega
          have hlt1 := Real.log_lt_sub_one_of_pos hx1_pos hx1_ne1
          have hlt2 := Real.log_lt_sub_one_of_pos hx2_pos hx2_ne1
          have hlog_split : (a : ℝ) * Real.log ((a : ℝ) / (2 * (d : ℝ))) - (b : ℝ) * Real.log t =
              (d : ℝ) * Real.log ((a : ℝ) / (2 * (d : ℝ))) +
              (b : ℝ) * Real.log ((a : ℝ) / (2 * (b : ℝ))) := by
            have haR_eq : (a : ℝ) = (b : ℝ) + (d : ℝ) := by exact_mod_cast ha_eq
            dsimp only [t]
            rw [Real.log_div haR.ne' (by positivity), Real.log_div hbR.ne' hdR.ne',
                Real.log_div haR.ne' (by positivity),
                Real.log_mul (by norm_num) hdR.ne', Real.log_mul (by norm_num) hbR.ne', haR_eq]
            ring
          rw [hlog_split]
          have hsum_zero : (d : ℝ) * ((a : ℝ) / (2 * (d : ℝ)) - 1) +
              (b : ℝ) * ((a : ℝ) / (2 * (b : ℝ)) - 1) = 0 := by
            have haR_eq : (a : ℝ) = (b : ℝ) + (d : ℝ) := by exact_mod_cast ha_eq
            field_simp [hdR.ne', hbR.ne']
            linarith
          have h1 := mul_lt_mul_of_pos_left hlt1 hdR
          have h2 := mul_lt_mul_of_pos_left hlt2 hbR
          linarith
        have hlt_exp : Real.exp (Real.log R) < Real.exp 0 := Real.exp_lt_exp.mpr hlog_neg
        rwa [Real.exp_log hR_pos, Real.exp_zero] at hlt_exp
      set ρ : ℝ := R ^ ((1 : ℝ) / (b : ℝ))
      have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hR_pos _
      have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hR_pos.le hR_lt1 (by positivity)
      have hρ_pow_b : ρ ^ b = R := by
        dsimp only [ρ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le, one_div_mul_cancel hbR.ne',
            Real.rpow_one]
      refine ⟨ρ, hρ_pos, hρ_lt1, ?_⟩
      intro c K M hc hK hM
      have hch := syrShortCount_chernoff_param_19a (M := M) hc hK ht_gt1.le
      have hpow_b : ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤ (ρ ^ K) ^ b := by
        calc ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b
            ≤ (((1 + t) / 2) ^ M / t ^ K) ^ b := pow_le_pow_left₀ (by positivity) hch b
          _ = ((1 + t) / 2) ^ (b * M) / t ^ (b * K) := by
              rw [div_pow, ← pow_mul, ← pow_mul, mul_comm M b, mul_comm K b]
          _ ≤ ((1 + t) / 2) ^ (a * K) / t ^ (b * K) :=
              div_le_div_of_nonneg_right (pow_le_pow_right₀ h1t_ge1 hM) (by positivity)
          _ = R ^ K := by
              symm; dsimp only [R]; rw [div_pow, ← pow_mul, ← pow_mul]
          _ = (ρ ^ b) ^ K := by rw [hρ_pow_b]
          _ = (ρ ^ K) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
      exact le_of_pow_le_pow_left₀ (by omega : b ≠ 0) (by positivity) hpow_b
  -- Part 2: Sharp analytical `a = 2b - 1` family via `Real.add_one_le_exp`
  have h2b1 : ∀ b c K M : ℕ, 2 ≤ b → c % 2 = 1 → 1 ≤ K → b * M ≤ (2 * b - 1) * K →
      ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤
        Real.exp (-(((2 * b - 3 : ℕ) : ℝ) /
          (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ))) * (K : ℝ)) := by
    intro b c K M hb hc hK hM
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hb1R : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
    have h2b1R : (0 : ℝ) < ((2 * b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * b - 1)
    have hb1_eq : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
    have h2b1_eq : ((2 * b - 1 : ℕ) : ℝ) = 2 * (b : ℝ) - 1 := by
      have : 1 ≤ 2 * b := by omega
      push_cast [Nat.cast_sub this]; ring
    have h2b3_eq : ((2 * b - 3 : ℕ) : ℝ) = 2 * (b : ℝ) - 3 := by
      have : 3 ≤ 2 * b := by omega
      push_cast [Nat.cast_sub this]; ring
    set t : ℝ := (b : ℝ) / ((b - 1 : ℕ) : ℝ)
    have ht_ge1 : (1 : ℝ) ≤ t := (one_le_div hb1R).mpr (by linarith)
    have h1t : (1 + t) / 2 = ((2 * b - 1 : ℕ) : ℝ) / (2 * ((b - 1 : ℕ) : ℝ)) := by
      dsimp only [t]; rw [h2b1_eq, hb1_eq]; field_simp [show (b : ℝ) - 1 ≠ 0 by linarith]; ring
    have h1t_ge1 : (1 : ℝ) ≤ (1 + t) / 2 := by linarith
    have hch := syrShortCount_chernoff_param_19a (M := M) hc hK ht_ge1
    set R : ℝ := ((1 + t) / 2) ^ (2 * b - 1) / t ^ b
    have hR_eq : R = (1 - 1 / ((2 * b - 1 : ℕ) : ℝ)) *
        (1 + 1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ))) ^ b := by
      dsimp only [R]
      have hsq : ((1 + t) / 2) ^ 2 / t = 1 + 1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ)) := by
        rw [h1t]; dsimp only [t]; rw [h2b1_eq, hb1_eq]
        field_simp [hbR.ne', show (b : ℝ) - 1 ≠ 0 by linarith]; ring
      have hinv : ((1 + t) / 2)⁻¹ = 1 - 1 / ((2 * b - 1 : ℕ) : ℝ) := by
        rw [h1t, h2b1_eq, hb1_eq]
        field_simp [show 2 * (b : ℝ) - 1 ≠ 0 by linarith]; ring
      have hpow_split : ((1 + t) / 2) ^ (2 * b - 1) * ((1 + t) / 2) = (((1 + t) / 2) ^ 2) ^ b := by
        rw [← pow_succ, show 2 * b - 1 + 1 = 2 * b by omega, pow_mul]
      have h1t_pos : (0 : ℝ) < (1 + t) / 2 := by linarith
      rw [← hinv, ← hsq]
      conv_rhs => rw [div_pow, ← hpow_split]
      field_simp [h1t_pos.ne', (by positivity : t ^ b ≠ 0)]
    have hR_le_exp : R ≤ Real.exp (-(((2 * b - 3 : ℕ) : ℝ) /
        (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ)))) := by
      rw [hR_eq]
      have he1 : 1 - 1 / ((2 * b - 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((2 * b - 1 : ℕ) : ℝ))) := by
        have := Real.add_one_le_exp (-(1 / ((2 * b - 1 : ℕ) : ℝ)))
        linarith
      have he2 : 1 + 1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ)) ≤
          Real.exp (1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ))) := by
        have := Real.add_one_le_exp (1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ)))
        linarith
      have he2p : (1 + 1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ))) ^ b ≤
          Real.exp ((b : ℝ) * (1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ)))) := by
        calc (1 + 1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ))) ^ b
            ≤ (Real.exp (1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ)))) ^ b :=
              pow_le_pow_left₀ (by positivity) he2 b
          _ = Real.exp ((b : ℝ) * (1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ)))) :=
              (Real.exp_nat_mul _ b).symm
      have h1_nn : 0 ≤ 1 - 1 / ((2 * b - 1 : ℕ) : ℝ) := by
        have : 1 / ((2 * b - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one h2b1R).mpr (by linarith)
        linarith
      have hmul : (1 - 1 / ((2 * b - 1 : ℕ) : ℝ)) *
          (1 + 1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ))) ^ b ≤
          Real.exp (-(1 / ((2 * b - 1 : ℕ) : ℝ)) +
            (b : ℝ) * (1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ)))) := by
        rw [Real.exp_add]
        exact mul_le_mul he1 he2p (by positivity) (by positivity)
      have hexp_eq : -(1 / ((2 * b - 1 : ℕ) : ℝ)) +
          (b : ℝ) * (1 / (4 * (b : ℝ) * ((b - 1 : ℕ) : ℝ))) =
          -(((2 * b - 3 : ℕ) : ℝ) / (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ))) := by
        rw [h2b3_eq, h2b1_eq, hb1_eq]
        field_simp [hbR.ne', show (b : ℝ) - 1 ≠ 0 by linarith, show 2 * (b : ℝ) - 1 ≠ 0 by linarith]
        ring
      rwa [hexp_eq] at hmul
    calc ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b
        ≤ (((1 + t) / 2) ^ M / t ^ K) ^ b := pow_le_pow_left₀ (by positivity) hch b
      _ = ((1 + t) / 2) ^ (b * M) / t ^ (b * K) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm M b, mul_comm K b]
      _ ≤ ((1 + t) / 2) ^ ((2 * b - 1) * K) / t ^ (b * K) :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ h1t_ge1 hM) (by positivity)
      _ = R ^ K := by symm; dsimp only [R]; rw [div_pow, ← pow_mul, ← pow_mul]
      _ ≤ (Real.exp (-(((2 * b - 3 : ℕ) : ℝ) /
            (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ))))) ^ K :=
          pow_le_pow_left₀ (by dsimp only [R]; positivity) hR_le_exp K
      _ = Real.exp (-(((2 * b - 3 : ℕ) : ℝ) /
            (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ))) * (K : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm]
  -- Part 3: Concrete Terras certificate at `θ = 8 / 5`
  have hterras5 : ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → 5 * M ≤ 8 * K →
      ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 5 ≤ (65536 / 84375 : ℝ) ^ K := by
    intro c K M hc hK hM
    have hch := syrShortCount_chernoff_param_19a (M := M) hc hK (t := (5 / 3 : ℝ)) (by norm_num)
    have hsimp : ((1 + (5 / 3 : ℝ)) / 2) ^ M / (5 / 3 : ℝ) ^ K =
        (4 / 3 : ℝ) ^ M / (5 / 3 : ℝ) ^ K := by norm_num
    rw [hsimp] at hch
    calc ((syrShortCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 5
        ≤ ((4 / 3 : ℝ) ^ M / (5 / 3 : ℝ) ^ K) ^ 5 := pow_le_pow_left₀ (by positivity) hch 5
      _ = (4 / 3 : ℝ) ^ (5 * M) / (5 / 3 : ℝ) ^ (5 * K) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm M 5, mul_comm K 5]
      _ ≤ (4 / 3 : ℝ) ^ (8 * K) / (5 / 3 : ℝ) ^ (5 * K) :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hM) (by positivity)
      _ = ((4 / 3 : ℝ) ^ 8 / (5 / 3 : ℝ) ^ 5) ^ K := by symm; rw [div_pow, ← pow_mul, ← pow_mul]
      _ = (65536 / 84375 : ℝ) ^ K := by norm_num
  have hterras3 : ∀ c r : ℕ, c % 2 = 1 → 1 ≤ r →
      ((syrShortCount c (5 * r) (8 * r) : ℝ) / (2 : ℝ) ^ (8 * r)) ^ 3 ≤ (1 / 2 : ℝ) ^ r := by
    intro c r hc hr
    have h5 := hterras5 c (5 * r) (8 * r) hc (by omega) (by omega)
    have h1 : (syrShortCount c (5 * r) (8 * r) : ℝ) / (2 : ℝ) ^ (8 * r) ≤
        (65536 / 84375 : ℝ) ^ r := by
      have hpow : ((syrShortCount c (5 * r) (8 * r) : ℝ) / (2 : ℝ) ^ (8 * r)) ^ 5 ≤
          ((65536 / 84375 : ℝ) ^ r) ^ 5 := by
        rwa [← pow_mul, mul_comm r 5]
      exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hpow
    calc ((syrShortCount c (5 * r) (8 * r) : ℝ) / (2 : ℝ) ^ (8 * r)) ^ 3
        ≤ ((65536 / 84375 : ℝ) ^ r) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = ((65536 / 84375 : ℝ) ^ 3) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) (by norm_num) r
  -- Part 4: Concrete Korec `4/5` certificate at `θ = 127 / 64`
  have hkorec64 : ∀ c r : ℕ, c % 2 = 1 → 1 ≤ r →
      (syrShortCount c (64 * r) (127 * r) : ℝ) / (2 : ℝ) ^ (127 * r) ≤
        Real.exp (-(125 / 32004 : ℝ) * (r : ℝ)) := by
    intro c r hc hr
    have h64 := h2b1 64 c (64 * r) (127 * r) (by decide) hc (by omega) (by omega)
    have hrhs : Real.exp (-(((2 * 64 - 3 : ℕ) : ℝ) /
        (4 * ((64 - 1 : ℕ) : ℝ) * ((2 * 64 - 1 : ℕ) : ℝ))) * ((64 * r : ℕ) : ℝ)) =
        (Real.exp (-(125 / 32004 : ℝ) * (r : ℝ))) ^ 64 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hrhs] at h64
    exact le_of_pow_le_pow_left₀ (by decide : 64 ≠ 0) (by positivity) h64
  exact ⟨hgen, h2b1, hterras5, hterras3, hkorec64⟩

/-- **Pillar 1.3a Flagship — Full Terras (1976) / Everett (1977) Stopping-Time Theorem with Explicit Power-Saving `O(N^{23/24})`:**
For EVERY positive integer `N ≥ 1` (covering BOTH even and odd integers `n ∈ Icc 1 N`):
1. `(terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24)`, AND
2. Pure integer-power form: `(terrasBadCount N) ^ 24 ≤ 3 ^ 24 * N ^ 23`! -/
theorem terras_explicit_power_saving {N : ℕ} (hN : 1 ≤ N) :
    (terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24) ∧
    (terrasBadCount N) ^ 24 ≤ 3 ^ 24 * N ^ 23 := by
  classical
  have hreal_to_nat : (terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24) →
      (terrasBadCount N) ^ 24 ≤ 3 ^ 24 * N ^ 23 := by
    intro hle
    have hpow : (terrasBadCount N : ℝ) ^ 24 ≤ (3 * (N : ℝ) ^ ((23 : ℝ) / 24)) ^ 24 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 24
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((23 : ℝ) / 24)) 24,
        ← Real.rpow_mul (Nat.cast_nonneg N)] at hpow
    have hexp : ((23 : ℝ) / 24) * (24 : ℕ) = (23 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  suffices hmain : (terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24) from
    ⟨hmain, hreal_to_nat hmain⟩
  -- Every even `n ≥ 2` has `Collatz.iter 1 n = n / 2 < n`, so `HasFiniteStoppingTime n`!
  have heven_ok : ∀ n : ℕ, 1 ≤ n → n % 2 = 0 → HasFiniteStoppingTime n := by
    intro n hn hev
    refine ⟨1, ?_⟩
    simp only [Collatz.iter, Collatz.step, hev, ↓reduceIte]
    omega
  by_cases hsmall : N < 512
  · have hcard_le : terrasBadCount N ≤ N := by
      unfold terrasBadCount
      calc ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card
          ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by simp
    have hN_pow : (N : ℝ) ^ ((1 : ℝ) / 24) ≤ 2 := by
      have hle512 : (N : ℝ) ≤ 512 := by exact_mod_cast hsmall.le
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 24) ≤ (512 : ℝ) ^ ((1 : ℝ) / 24) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hle512 (by norm_num)
      have h2 : (512 : ℝ) ^ ((1 : ℝ) / 24) ≤ 2 := by
        have hpow : ((512 : ℝ) ^ ((1 : ℝ) / 24)) ^ 24 ≤ (2 : ℝ) ^ 24 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 512)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) (by norm_num) hpow
      exact h1.trans h2
    have hsplit : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ ((23 : ℝ) / 24) := by
      rw [← Real.rpow_add (by exact_mod_cast hN : (0 : ℝ) < N)]
      norm_num
    calc (terrasBadCount N : ℝ)
        ≤ (N : ℝ) := by exact_mod_cast hcard_le
      _ = (N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ ((23 : ℝ) / 24) := hsplit
      _ ≤ 2 * (N : ℝ) ^ ((23 : ℝ) / 24) :=
          mul_le_mul_of_nonneg_right hN_pow (by positivity)
      _ ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24) := by
          have : (0 : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 24) := by positivity
          linarith
  · push Not at hsmall
    set L := Nat.log 2 N
    have hL_ge : 9 ≤ L := by
      have h29 : 2 ^ 9 ≤ N := by omega
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h29
    have h2L_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) N
    set r := (L - 1) / 8
    have hr_pos : 1 ≤ r := by omega
    set K := 5 * r
    set M := 8 * r
    have hM1_le_L : M + 1 ≤ L := by omega
    have hL_le : L + 1 ≤ 8 * r + 9 := by omega
    have h2M1_le : 2 ^ (M + 1) ≤ N := (Nat.pow_le_pow_right (by decide) hM1_le_L).trans h2L_le
    have hN_lt_M : N < 512 * 2 ^ M := by
      calc N < 2 ^ (L + 1) := hN_lt
        _ ≤ 2 ^ (8 * r + 9) := Nat.pow_le_pow_right (by decide) hL_le
        _ = 512 * 2 ^ M := by rw [pow_add]; ring
    -- Key implication: any odd `n ≥ 2 * 2^(3*r)` with `syrValSum n K > M` has `HasFiniteStoppingTime n`!
    have hgood : ∀ n : ℕ, n % 2 = 1 → 2 * 2 ^ (3 * r) ≤ n → M < syrValSum n K →
        HasFiniteStoppingTime n := by
      intro n hodd hn_big hS_gt
      have haff := syracuse_affine_identity hodd K
      have hcar := (syracuse_carry_upper_bound hodd K).2.2
      have h3K_lt_2M : 3 ^ K < 2 ^ M := by
        have h35 : 3 ^ 5 < 2 ^ 8 := by decide
        have : (3 ^ 5) ^ r < (2 ^ 8) ^ r := Nat.pow_lt_pow_left h35 (by omega)
        simpa [K, M, pow_mul] using this
      have h2M1_le_2S : 2 ^ (M + 1) ≤ 2 ^ syrValSum n K :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hterm1 : 2 * (2 ^ K * (3 ^ K * n)) ≤ 2 ^ K * (2 ^ syrValSum n K * n) := by
        calc 2 * (2 ^ K * (3 ^ K * n))
            = 2 ^ K * ((2 * 3 ^ K) * n) := by ring
          _ ≤ 2 ^ K * (2 ^ (M + 1) * n) := by
              refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
              rw [pow_succ']; omega
          _ ≤ 2 ^ K * (2 ^ syrValSum n K * n) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2M1_le_2S)
      have hterm2 : 2 * (2 ^ syrValSum n K * (3 ^ K - 2 ^ K)) < 2 ^ K * (2 ^ syrValSum n K * n) := by
        have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
        have hsub_lt : 3 ^ K - 2 ^ K < 3 ^ K := by
          have : 0 < 2 ^ K := by positivity
          omega
        have h2_3K_lt : 2 * (3 ^ K - 2 ^ K) < 2 ^ K * n := by
          have h1 : 2 * 3 ^ K < 2 * 2 ^ M := by omega
          have h2 : 2 * 2 ^ M = 2 ^ K * (2 * 2 ^ (3 * r)) := by
            dsimp only [K, M]; rw [show 8 * r = 5 * r + 3 * r by omega, pow_add]; ring
          have h3 : 2 ^ K * (2 * 2 ^ (3 * r)) ≤ 2 ^ K * n := Nat.mul_le_mul_left _ hn_big
          omega
        calc 2 * (2 ^ syrValSum n K * (3 ^ K - 2 ^ K))
            = 2 ^ syrValSum n K * (2 * (3 ^ K - 2 ^ K)) := by ring
          _ < 2 ^ syrValSum n K * (2 ^ K * n) := Nat.mul_lt_mul_of_pos_left h2_3K_lt (by positivity)
          _ = 2 ^ K * (2 ^ syrValSum n K * n) := by ring
      have hlt_mul : 2 ^ K * (2 ^ syrValSum n K * syrIter K n) < 2 ^ K * (2 ^ syrValSum n K * n) := by
        omega
      have hlt_syr : syrIter K n < n :=
        Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hlt_mul)
      exact ⟨syrValSum n K + K, by rw [← haff.2.2]; exact hlt_syr⟩
    -- Split bad integers into `n < 2 * 2^(3*r)` (odd) and `n ∈ Icc 1 N` (odd with `syrValSum n K ≤ M`)
    have hsub : (Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n) ⊆
        ((Finset.range (2 ^ (3 * r))).image (fun j => 2 * j + 1)) ∪
        ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hodd : n % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with hev | ho
        · exact absurd (heven_ok n hn.1.1 hev) hn.2
        · exact ho
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc]
      by_cases hlt : n < 2 * 2 ^ (3 * r)
      · exact Or.inl ⟨n / 2, by omega, by omega⟩
      · right
        refine ⟨hn.1, hodd, ?_⟩
        by_contra hgt
        exact hn.2 (hgood n hodd (by omega) (by omega))
    have hcard_le : terrasBadCount N ≤ 2 ^ (3 * r) +
        ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card := by
      unfold terrasBadCount
      calc ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card
          ≤ (((Finset.range (2 ^ (3 * r))).image (fun j => 2 * j + 1)) ∪
              ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M))).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.range (2 ^ (3 * r))).image (fun j => 2 * j + 1)).card +
              ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.range (2 ^ (3 * r))).card + _ :=
            Nat.add_le_add_right Finset.card_image_le _
        _ = 2 ^ (3 * r) + _ := by rw [Finset.card_range]
    -- Bound part 1: `2^(3*r) ≤ N^(23/24)`
    have hpart1 : ((2 ^ (3 * r) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 24) := by
      have h2M_le_N : 2 ^ M ≤ N := (Nat.pow_le_pow_right (by decide) (by omega : M ≤ M + 1)).trans h2M1_le
      have hpow24 : ((2 ^ (3 * r) : ℕ) : ℝ) ^ 24 ≤ ((N : ℝ) ^ ((23 : ℝ) / 24)) ^ 24 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((23 : ℝ) / 24)) 24,
            ← Real.rpow_mul (Nat.cast_nonneg N), show ((23 : ℝ) / 24) * (24 : ℕ) = (23 : ℕ) by norm_num,
            Real.rpow_natCast]
        have hnat : (2 ^ (3 * r)) ^ 24 ≤ N ^ 23 := by
          calc (2 ^ (3 * r)) ^ 24 = 2 ^ (72 * r) := by rw [← pow_mul]; ring_nf
            _ ≤ 2 ^ (184 * r) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = (2 ^ M) ^ 23 := by dsimp only [M]; rw [← pow_mul]; ring_nf
            _ ≤ N ^ 23 := Nat.pow_le_pow_left h2M_le_N 23
        exact_mod_cast hnat
      exact le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) (by positivity) hpow24
    -- Bound part 2: `(shortCount / 2^M) * N ≤ 2 * N^(23/24)`
    have hpart2 : (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) ≤
        2 * (N : ℝ) ^ ((23 : ℝ) / 24) := by
      have h1 := card_odd_short_sum_le_real_19a (c := 3) (K := K) (M := M) (N := N) (by decide) h2M1_le
      have hch := syracuse_short_sum_general_chernoff.2.2.2.1 3 r (by decide) hr_pos
      have hpow24 : (((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) * (N : ℝ)) ^ 24 ≤
          (2 * (N : ℝ) ^ ((23 : ℝ) / 24)) ^ 24 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((23 : ℝ) / 24)) 24,
            ← Real.rpow_mul (Nat.cast_nonneg N), show ((23 : ℝ) / 24) * (24 : ℕ) = (23 : ℕ) by norm_num,
            Real.rpow_natCast]
        have hch24 : ((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) ^ 24 ≤ (1 / 2 : ℝ) ^ M := by
          calc ((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) ^ 24
              = (((syrShortCount 3 (5 * r) (8 * r) : ℝ) / (2 : ℝ) ^ (8 * r)) ^ 3) ^ 8 := by
                  rw [← pow_mul]
            _ ≤ ((1 / 2 : ℝ) ^ r) ^ 8 := pow_le_pow_left₀ (by positivity) hch 8
            _ = (1 / 2 : ℝ) ^ M := by dsimp only [M]; rw [← pow_mul, mul_comm]
        have hN_le : (N : ℝ) ≤ 512 * (2 : ℝ) ^ M := by exact_mod_cast hN_lt_M.le
        have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        have hinv : (1 / 2 : ℝ) ^ M * (N : ℝ) ≤ 512 := by
          rw [one_div, inv_pow]
          calc ((2 : ℝ) ^ M)⁻¹ * (N : ℝ)
              ≤ ((2 : ℝ) ^ M)⁻¹ * (512 * (2 : ℝ) ^ M) :=
                mul_le_mul_of_nonneg_left hN_le (by positivity)
            _ = 512 := by field_simp [h2M_pos.ne']
        have hN24 : (N : ℝ) ^ 24 = (N : ℝ) * (N : ℝ) ^ 23 := by ring
        calc ((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) ^ 24 * (N : ℝ) ^ 24
            ≤ (1 / 2 : ℝ) ^ M * ((N : ℝ) * (N : ℝ) ^ 23) := by
              rw [← hN24]; exact mul_le_mul_of_nonneg_right hch24 (by positivity)
          _ = ((1 / 2 : ℝ) ^ M * (N : ℝ)) * (N : ℝ) ^ 23 := by ring
          _ ≤ 512 * (N : ℝ) ^ 23 := mul_le_mul_of_nonneg_right hinv (by positivity)
          _ ≤ (2 : ℝ) ^ 24 * (N : ℝ) ^ 23 := by
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact h1.trans (le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) (by positivity) hpow24)
    have hcast : (terrasBadCount N : ℝ) ≤ ((2 ^ (3 * r) : ℕ) : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith

/-- Helper: any `O(N^{1 - η})` bound (`0 < η`) implies natural density `0`. -/
private theorem density_zero_of_power_saving_19a {f : ℕ → ℕ} {C η : ℝ}
    (hC : 0 < C) (hη : 0 < η) (hbound : ∀ N : ℕ, 1 ≤ N → (f N : ℝ) ≤ C * (N : ℝ) ^ (1 - η))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (f N : ℝ) < ε * (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp ((Real.log (C / ε) + 1) / η))
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_gt : Real.exp ((Real.log (C / ε) + 1) / η) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast (le_trans (le_max_left _ _) hN))
  have hlogN : (Real.log (C / ε) + 1) / η < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_gt
    rwa [Real.log_exp] at this
  have hmul : Real.log (C / ε) + 1 < η * Real.log (N : ℝ) := by
    have := (div_lt_iff₀ hη).mp hlogN
    linarith
  have hlt_log : Real.log (C / ε) < η * Real.log (N : ℝ) := by linarith
  have hexp : C / ε < (N : ℝ) ^ η := by
    have := Real.exp_lt_exp.mpr hlt_log
    rw [Real.exp_log (div_pos hC hε)] at this
    rwa [Real.rpow_def_of_pos hNpos, mul_comm]
  have hC_lt : C < ε * (N : ℝ) ^ η := by
    have := (div_lt_iff₀ hε).mp hexp
    linarith only [this]
  have hsplit : (N : ℝ) = (N : ℝ) ^ η * (N : ℝ) ^ (1 - η) := by
    rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
  calc (f N : ℝ)
      ≤ C * (N : ℝ) ^ (1 - η) := hbound N hN1
    _ < (ε * (N : ℝ) ^ η) * (N : ℝ) ^ (1 - η) :=
        mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hNpos _)
    _ = ε * ((N : ℝ) ^ η * (N : ℝ) ^ (1 - η)) := by ring
    _ = ε * (N : ℝ) := by rw [← hsplit]

/-- **Pillar 1.3b — Full Terras (1976) Almost-All Stopping-Time Theorem (Natural Density `0`):**
For EVERY `ε > 0`, there exists `N₀` such that for ALL `N ≥ N₀`,
`(terrasBadCount N : ℝ) < ε * (N : ℝ)`. -/
theorem terras_almost_all_finite_stopping_time {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (terrasBadCount N : ℝ) < ε * (N : ℝ) :=
  density_zero_of_power_saving_19a (C := 3) (η := 1 / 24) (by norm_num) (by norm_num)
    (fun N hN => by
      have h := (terras_explicit_power_saving hN).1
      rwa [show (1 : ℝ) - 1 / 24 = 23 / 24 by norm_num]) hε

/-- Odd-only Korec bad count in `Icc 1 N`. -/
private noncomputable def korecBadOddCount (p q N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ ¬ DropsBelowPower p q n)).card

/-- Reduction of ALL integers `n ∈ Icc 1 N` (even and odd) to odd integers via `n = 2^j * m`:
if `m` drops below `m^{p/q}`, then `n = 2^j * m` ALSO drops below `n^{p/q}`! -/
private theorem korecBadCount_le_sum_odd_19a (p q N : ℕ) (hN : 1 ≤ N) :
    korecBadCount p q N ≤
      ∑ j ∈ Finset.range (Nat.log 2 N + 1), korecBadOddCount p q (N / 2 ^ j) := by
  classical
  have hodd_of_bad : ∀ n : ℕ, 1 ≤ n → ¬ DropsBelowPower p q n →
      ¬ DropsBelowPower p q (n / 2 ^ twoVal n) := by
    intro n hn hnot ⟨k, hk⟩
    have hspec := twoVal_spec_19a hn
    have hm_le : n / 2 ^ twoVal n ≤ n := Nat.div_le_self n _
    refine hnot ⟨twoVal n + k, ?_⟩
    rw [iter_add_19a]
    have hhalve : Collatz.iter (twoVal n) n = n / 2 ^ twoVal n := by
      have h := iter_halve_19a (twoVal n) (n / 2 ^ twoVal n)
      rwa [hspec.1] at h
    rw [hhalve]
    exact lt_of_lt_of_le hk (Nat.pow_le_pow_left hm_le p)
  let S := (Finset.Icc 1 N).filter (fun n => ¬ DropsBelowPower p q n)
  let T := (Finset.range (Nat.log 2 N + 1)).sigma fun j =>
    (Finset.Icc 1 (N / 2 ^ j)).filter (fun m => m % 2 = 1 ∧ ¬ DropsBelowPower p q m)
  have hcardT : T.card = ∑ j ∈ Finset.range (Nat.log 2 N + 1), korecBadOddCount p q (N / 2 ^ j) := by
    simp [T, korecBadOddCount, Finset.card_sigma]
  rw [← hcardT]
  unfold korecBadCount
  refine Finset.card_le_card_of_injOn (fun n => ⟨twoVal n, n / 2 ^ twoVal n⟩) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    have hspec := twoVal_spec_19a hn.1.1
    have hm_pos : 1 ≤ n / 2 ^ twoVal n := by
      have hne : n / 2 ^ twoVal n ≠ 0 := fun h => by
        have h2 := hspec.2; rw [h] at h2; exact absurd h2 (by decide)
      exact Nat.pos_of_ne_zero hne
    have h2v_le : 2 ^ twoVal n ≤ N := by
      calc 2 ^ twoVal n = 2 ^ twoVal n * 1 := (mul_one _).symm
        _ ≤ 2 ^ twoVal n * (n / 2 ^ twoVal n) := Nat.mul_le_mul_left _ hm_pos
        _ = n := hspec.1
        _ ≤ N := hn.1.2
    have hv_le_log : twoVal n ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2v_le
    refine ⟨by omega, ⟨hm_pos, Nat.div_le_div_right hn.1.2⟩, hspec.2, hodd_of_bad n hn.1.1 hn.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have h1 := (twoVal_spec_19a hn₁.1.1).1
    have h2 := (twoVal_spec_19a hn₂.1.1).1
    have hfst : twoVal n₁ = twoVal n₂ := congrArg Sigma.fst heq
    have hsnd : n₁ / 2 ^ twoVal n₁ = n₂ / 2 ^ twoVal n₂ := congrArg Sigma.snd heq
    calc n₁ = 2 ^ twoVal n₁ * (n₁ / 2 ^ twoVal n₁) := h1.symm
      _ = 2 ^ twoVal n₂ * (n₂ / 2 ^ twoVal n₂) := by rw [hsnd, hfst]
      _ = n₂ := h2

/-- Lifts any odd-only power-saving bound `≤ C * X^(1 - η)` (`η ≤ 1/2`) to ALL integers `n ∈ Icc 1 N`
with factor `4` (`≤ 4 * C * N^(1 - η)`). -/
private theorem korecBadCount_of_odd_bound_19a {p q : ℕ} {C η : ℝ} (hC : 0 ≤ C)
    (hη : η ≤ 1 / 2)
    (hodd : ∀ X : ℕ, 1 ≤ X → (korecBadOddCount p q X : ℝ) ≤ C * (X : ℝ) ^ (1 - η))
    {N : ℕ} (hN : 1 ≤ N) :
    (korecBadCount p q N : ℝ) ≤ 4 * C * (N : ℝ) ^ (1 - η) := by
  have hsum_nat := korecBadCount_le_sum_odd_19a p q N hN
  have hsum_R : (korecBadCount p q N : ℝ) ≤
      ∑ j ∈ Finset.range (Nat.log 2 N + 1), (korecBadOddCount p q (N / 2 ^ j) : ℝ) := by
    exact_mod_cast hsum_nat
  have h1mη : (1 / 2 : ℝ) ≤ 1 - η := by linarith
  have hterm : ∀ j ∈ Finset.range (Nat.log 2 N + 1),
      (korecBadOddCount p q (N / 2 ^ j) : ℝ) ≤ C * (N : ℝ) ^ (1 - η) * (3 / 4 : ℝ) ^ j := by
    intro j hj
    have hj_le : j ≤ Nat.log 2 N := by have := Finset.mem_range.mp hj; omega
    have h2j_le : 2 ^ j ≤ N :=
      (Nat.pow_le_pow_right (by decide) hj_le).trans (Nat.pow_log_le_self 2 (by omega))
    have hdiv_pos : 1 ≤ N / 2 ^ j := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h2j_le)
    have hdiv_le : ((N / 2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (2 ^ j)
    have hpow_le : ((N / 2 ^ j : ℕ) : ℝ) ^ (1 - η) ≤ ((N : ℝ) / (2 : ℝ) ^ j) ^ (1 - η) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by linarith)
    have hsplit : ((N : ℝ) / (2 : ℝ) ^ j) ^ (1 - η) =
        (N : ℝ) ^ (1 - η) * ((2 : ℝ) ^ (-(1 - η))) ^ j := by
      rw [Real.div_rpow (Nat.cast_nonneg N) (by positivity), div_eq_mul_inv,
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - η))) j,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have h34 : ((2 : ℝ) ^ (-(1 - η))) ^ j ≤ (3 / 4 : ℝ) ^ j :=
      pow_le_pow_left₀ (by positivity) (two_rpow_neg_le_three_quarters h1mη) j
    calc (korecBadOddCount p q (N / 2 ^ j) : ℝ)
        ≤ C * ((N / 2 ^ j : ℕ) : ℝ) ^ (1 - η) := hodd _ hdiv_pos
      _ ≤ C * ((N : ℝ) / (2 : ℝ) ^ j) ^ (1 - η) := mul_le_mul_of_nonneg_left hpow_le hC
      _ = C * (N : ℝ) ^ (1 - η) * ((2 : ℝ) ^ (-(1 - η))) ^ j := by rw [hsplit]; ring
      _ ≤ C * (N : ℝ) ^ (1 - η) * (3 / 4 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left h34 (by positivity)
  calc (korecBadCount p q N : ℝ)
      ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1), (korecBadOddCount p q (N / 2 ^ j) : ℝ) := hsum_R
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1), C * (N : ℝ) ^ (1 - η) * (3 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum hterm
    _ = C * (N : ℝ) ^ (1 - η) * ∑ j ∈ Finset.range (Nat.log 2 N + 1), (3 / 4 : ℝ) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ C * (N : ℝ) ^ (1 - η) * 4 :=
        mul_le_mul_of_nonneg_left (sum_three_quarters_pow_le_four _) (by positivity)
    _ = 4 * C * (N : ℝ) ^ (1 - η) := by ring

/-- Core algebraic criterion for `DropsBelowPower p q n` from a long valuation sum `M < syrValSum n K`:
if `n^{q - p} * 3^{q * K} ≤ 2^{q * M}` and `2^q * 3^{q * K} ≤ 2^{q * K} * n^p`, then
`(syrIter K n)^q < n^p` and hence `DropsBelowPower p q n`! -/
private theorem dropsBelowPower_of_syrValSum_gt_19a {p q K M n : ℕ} (hq : 0 < q) (hpq : p ≤ q)
    (hodd : n % 2 = 1) (hS : M < syrValSum n K)
    (hcondA : n ^ (q - p) * 3 ^ (q * K) ≤ 2 ^ (q * M))
    (hcondB : 2 ^ q * 3 ^ (q * K) ≤ 2 ^ (q * K) * n ^ p) :
    DropsBelowPower p q n := by
  have haff := syracuse_affine_identity hodd K
  have hcar := (syracuse_carry_upper_bound hodd K).2.2
  have hS_ge : M + 1 ≤ syrValSum n K := by omega
  have h2M1_le_2S : 2 ^ (M + 1) ≤ 2 ^ syrValSum n K := Nat.pow_le_pow_right (by decide) hS_ge
  have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
  have h3sub_lt : 3 ^ K - 2 ^ K < 3 ^ K := by
    have : 0 < 2 ^ K := by positivity
    omega
  -- Prove `(2 * (2^K * (3^K * n)))^q ≤ (2^K * 2^S)^q * n^p` and `(2 * (2^S * (3^K - 2^K)))^q < (2^K * 2^S)^q * n^p`!
  -- Actually even simpler: work in `ℝ` to take `q`-th roots cleanly!
  have hR_step : (2 : ℝ) ^ K * (2 : ℝ) ^ syrValSum n K * (syrIter K n : ℝ) <
      (2 : ℝ) ^ K * (3 : ℝ) ^ K * (n : ℝ) + (2 : ℝ) ^ syrValSum n K * (3 : ℝ) ^ K := by
    have hcarR : (2 : ℝ) ^ K * ((2 : ℝ) ^ syrValSum n K * (syrIter K n : ℝ)) ≤
        (2 : ℝ) ^ K * ((3 : ℝ) ^ K * (n : ℝ)) +
        (2 : ℝ) ^ syrValSum n K * ((3 ^ K - 2 ^ K : ℕ) : ℝ) := by exact_mod_cast hcar
    have hsubR : ((3 ^ K - 2 ^ K : ℕ) : ℝ) < (3 : ℝ) ^ K := by exact_mod_cast h3sub_lt
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ syrValSum n K := by positivity
    nlinarith
  have hterm1 : (2 : ℝ) ^ K * (3 : ℝ) ^ K * (n : ℝ) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ syrValSum n K * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ)))) := by
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcondAR : (n : ℝ) ^ (q - p) * (3 : ℝ) ^ (q * K) ≤ (2 : ℝ) ^ (q * M) := by
      exact_mod_cast hcondA
    have hpowq : ((2 : ℝ) ^ K * (3 : ℝ) ^ K * (n : ℝ)) ^ q ≤
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ syrValSum n K * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ))))) ^ q := by
      have hrp : ((n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (n : ℝ) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hqR.ne',
            Real.rpow_natCast]
      have hnp : (n : ℝ) ^ q = (n : ℝ) ^ (q - p) * (n : ℝ) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel hpq]
      have h2S_q : (2 : ℝ) ^ (q * (M + 1)) ≤ ((2 : ℝ) ^ syrValSum n K) ^ q := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2M1_le_2S) q
      have hhalf : ((1 / 2 : ℝ) ^ q) * (2 : ℝ) ^ (q * (M + 1)) = (2 : ℝ) ^ (q * M) := by
        rw [show q * (M + 1) = q + q * M by ring, pow_add, one_div, inv_pow]
        field_simp [(by positivity : (2 : ℝ) ^ q ≠ 0)]
      calc ((2 : ℝ) ^ K * (3 : ℝ) ^ K * (n : ℝ)) ^ q
          = ((2 : ℝ) ^ K) ^ q * ((n : ℝ) ^ (q - p) * (3 : ℝ) ^ (q * K)) * (n : ℝ) ^ p := by
              rw [mul_pow, mul_pow, hnp, ← pow_mul, mul_comm K q]; ring
        _ ≤ ((2 : ℝ) ^ K) ^ q * (2 : ℝ) ^ (q * M) * (n : ℝ) ^ p := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcondAR (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ K) ^ q * ((1 / 2 : ℝ) ^ q * (2 : ℝ) ^ (q * (M + 1))) * (n : ℝ) ^ p := by
              rw [hhalf]
        _ ≤ ((2 : ℝ) ^ K) ^ q * ((1 / 2 : ℝ) ^ q * ((2 : ℝ) ^ syrValSum n K) ^ q) * (n : ℝ) ^ p := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2S_q (by positivity))
                  (by positivity)) (by positivity)
        _ = ((1 / 2 : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ syrValSum n K * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ))))) ^ q := by
              rw [mul_pow, mul_pow, mul_pow, hrp]; ring
    exact le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (by positivity) hpowq
  have hterm2 : (2 : ℝ) ^ syrValSum n K * (3 : ℝ) ^ K ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ syrValSum n K * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ)))) := by
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcondBR : (2 : ℝ) ^ q * (3 : ℝ) ^ (q * K) ≤ (2 : ℝ) ^ (q * K) * (n : ℝ) ^ p := by
      exact_mod_cast hcondB
    have hpowq : ((2 : ℝ) ^ syrValSum n K * (3 : ℝ) ^ K) ^ q ≤
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ syrValSum n K * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ))))) ^ q := by
      have hrp : ((n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (n : ℝ) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hqR.ne',
            Real.rpow_natCast]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hrp, one_div, inv_pow]
      have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have h2Sq_pos : (0 : ℝ) < ((2 : ℝ) ^ syrValSum n K) ^ q := by positivity
      have h3qK : ((3 : ℝ) ^ K) ^ q = (3 : ℝ) ^ (q * K) := by rw [← pow_mul, mul_comm]
      have h2qK : ((2 : ℝ) ^ K) ^ q = (2 : ℝ) ^ (q * K) := by rw [← pow_mul, mul_comm]
      rw [h3qK, h2qK]
      have h1 : (2 : ℝ) ^ q * (((2 : ℝ) ^ syrValSum n K) ^ q * (3 : ℝ) ^ (q * K)) ≤
          ((2 : ℝ) ^ syrValSum n K) ^ q * ((2 : ℝ) ^ (q * K) * (n : ℝ) ^ p) := by
        calc (2 : ℝ) ^ q * (((2 : ℝ) ^ syrValSum n K) ^ q * (3 : ℝ) ^ (q * K))
            = ((2 : ℝ) ^ syrValSum n K) ^ q * ((2 : ℝ) ^ q * (3 : ℝ) ^ (q * K)) := by ring
          _ ≤ ((2 : ℝ) ^ syrValSum n K) ^ q * ((2 : ℝ) ^ (q * K) * (n : ℝ) ^ p) :=
              mul_le_mul_of_nonneg_left hcondBR h2Sq_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2q_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ h2q_pos.ne', one_mul] at h2
      linarith only [h2]
    exact le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (by positivity) hpowq
  have hlt_xK : (syrIter K n : ℝ) < (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ K * (2 : ℝ) ^ syrValSum n K := by positivity
    nlinarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt_pow : (syrIter K n : ℝ) ^ q < (n : ℝ) ^ p := by
    have h1 := pow_lt_pow_left₀ hlt_xK (Nat.cast_nonneg _) (by omega : q ≠ 0)
    have hrhs : ((n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (n : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hqR.ne',
          Real.rpow_natCast]
    rwa [hrhs] at h1
  have hlt_nat : (syrIter K n) ^ q < n ^ p := by exact_mod_cast hlt_pow
  exact ⟨syrValSum n K + K, by rw [← haff.2.2]; exact hlt_nat⟩

/-- **Pillar 1.4a Flagship — Concrete Korec (1994) `c = 4 / 5` Power-Saving Theorem:**
For EVERY positive integer `N ≥ 1` (covering BOTH even and odd integers `n ∈ Icc 1 N`),
`(korecBadCount 4 5 N : ℝ) ≤ 8 * (N : ℝ) ^ ((24999 : ℝ) / 25000)`! -/
theorem korec_four_fifths_power_saving {N : ℕ} (hN : 1 ≤ N) :
    (korecBadCount 4 5 N : ℝ) ≤ 8 * (N : ℝ) ^ ((24999 : ℝ) / 25000) := by
  classical
  have hodd_bound : ∀ X : ℕ, 1 ≤ X →
      (korecBadOddCount 4 5 X : ℝ) ≤ 2 * (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
    intro X hX
    by_cases hsmall : Nat.log 2 X < 20321
    · have hcard_le : korecBadOddCount 4 5 X ≤ X := by
        unfold korecBadOddCount
        calc ((Finset.Icc 1 X).filter _).card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
          _ = X := by simp
      set E : ℕ := 20321
      have hX_lt : X < 2 ^ E := by
        calc X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
          _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
      have hX_pow : (X : ℝ) ^ ((1 : ℝ) / 25000) ≤ 2 := by
        have h1 : (X : ℝ) ^ ((1 : ℝ) / 25000) ≤ ((2 : ℝ) ^ E) ^ ((1 : ℝ) / 25000) :=
          Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast hX_lt.le) (by norm_num)
        have h2 : ((2 : ℝ) ^ E) ^ ((1 : ℝ) / 25000) ≤ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          calc (2 : ℝ) ^ ((E : ℕ) * ((1 : ℝ) / 25000))
              ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [E]; norm_num)
            _ = 2 := Real.rpow_one 2
        exact h1.trans h2
      have hsplit : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 25000) * (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
        rw [← Real.rpow_add (by exact_mod_cast hX : (0 : ℝ) < X)]; norm_num
      calc (korecBadOddCount 4 5 X : ℝ)
          ≤ (X : ℝ) := by exact_mod_cast hcard_le
        _ = (X : ℝ) ^ ((1 : ℝ) / 25000) * (X : ℝ) ^ ((24999 : ℝ) / 25000) := hsplit
        _ ≤ 2 * (X : ℝ) ^ ((24999 : ℝ) / 25000) :=
            mul_le_mul_of_nonneg_right hX_pow (by positivity)
    · push Not at hsmall
      set L := Nat.log 2 X
      have h2L_le : 2 ^ L ≤ X := Nat.pow_log_le_self 2 (by omega)
      have hX_lt : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
      set r := (L - 1) / 127
      have hr_ge : 160 ≤ r := by omega
      set K := 64 * r
      set M := 127 * r
      have hM1_le_L : M + 1 ≤ L := by omega
      have hL1_le : L + 1 ≤ M + 128 := by omega
      have h2M1_le : 2 ^ (M + 1) ≤ X :=
        (Nat.pow_le_pow_right (by decide) hM1_le_L).trans h2L_le
      have hX_lt_M : X < 2 ^ (M + 128) :=
        lt_of_lt_of_le hX_lt (Nat.pow_le_pow_right (by decide) hL1_le)
      -- Verify Condition A: `X * 3^(5*K) ≤ 2^(5*M)` via certified log bounds
      have hcondA_X : X * 3 ^ (5 * K) ≤ 2 ^ (5 * M) := by
        have hlog_ineq : (128 : ℝ) * Real.log 2 + (320 * r : ℕ) * Real.log 3 ≤
            (508 * r : ℕ) * Real.log 2 := by
          have hl2 := Real.log_two_gt_d9
          have hu2 := Real.log_two_lt_d9
          have hu3 := Real.log_three_lt_d9
          have hrR : (160 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
          have hcoeff : (508 : ℝ) * Real.log 2 - 320 * Real.log 3 ≥ 56 / 100 := by
            linarith only [hl2, hu3]
          have h128 : (128 : ℝ) * Real.log 2 ≤ 160 * (56 / 100 : ℝ) := by
            linarith only [hu2]
          push_cast
          nlinarith only [hcoeff, h128, hrR]
        have hpowR : (2 : ℝ) ^ (M + 128) * (3 : ℝ) ^ (5 * K) ≤ (2 : ℝ) ^ (5 * M) := by
          apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
          have h5K : 5 * K = 320 * r := by dsimp only [K]; omega
          have h5M : 5 * M = M + 508 * r := by dsimp only [M]; omega
          rw [h5K, h5M]
          push_cast at hlog_ineq ⊢
          linarith
        have hpow_nat : 2 ^ (M + 128) * 3 ^ (5 * K) ≤ 2 ^ (5 * M) := by exact_mod_cast hpowR
        exact (Nat.mul_le_mul_right _ hX_lt_M.le).trans hpow_nat
      -- Verify Condition B for `n ≥ 2 * 2^(48*r)`: `2^5 * 3^(5*K) ≤ 2^(5*K) * n^4`
      have h320_lt : 3 ^ 320 < 2 ^ 508 := by
        have hR : (3 : ℝ) ^ 320 < (2 : ℝ) ^ 508 := by
          apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
          rw [Real.log_pow, Real.log_pow]
          have hl2 := Real.log_two_gt_d9
          have hu3 := Real.log_three_lt_d9
          norm_num; linarith
        exact_mod_cast hR
      have hgood : ∀ n : ℕ, n ≤ X → n % 2 = 1 → 2 * 2 ^ (48 * r) ≤ n → M < syrValSum n K →
          DropsBelowPower 4 5 n := by
        intro n hnX hodd hn_big hS_gt
        have hA : n ^ (5 - 4) * 3 ^ (5 * K) ≤ 2 ^ (5 * M) := by
          simpa using (Nat.mul_le_mul_right (3 ^ (5 * K)) hnX).trans hcondA_X
        have hB : 2 ^ 5 * 3 ^ (5 * K) ≤ 2 ^ (5 * K) * n ^ 4 := by
          have h3K_le : 3 ^ (5 * K) ≤ 2 ^ (508 * r) := by
            rw [show 5 * K = 320 * r by dsimp only [K]; omega, pow_mul, pow_mul]
            exact Nat.pow_le_pow_left h320_lt.le r
          have hn4 : (2 * 2 ^ (48 * r)) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn_big 4
          have h5K : 5 * K = 320 * r := by dsimp only [K]; omega
          calc 2 ^ 5 * 3 ^ (5 * K)
              ≤ 2 ^ 5 * 2 ^ (508 * r) := Nat.mul_le_mul_left _ h3K_le
            _ = 2 ^ (5 + 508 * r) := (pow_add 2 5 (508 * r)).symm
            _ ≤ 2 ^ (4 + 512 * r) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 2 ^ (320 * r) * (2 * 2 ^ (48 * r)) ^ 4 := by
                rw [mul_pow, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (5 * K) * n ^ 4 := by rw [h5K]; exact Nat.mul_le_mul_left _ hn4
        exact dropsBelowPower_of_syrValSum_gt_19a (by decide) (by decide) hodd hS_gt hA hB
      -- Split odd bad integers into `n < 2 * 2^(48*r)` and `syrValSum n K ≤ M`
      have hsub : (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ ¬ DropsBelowPower 4 5 n) ⊆
          ((Finset.range (2 ^ (48 * r))).image (fun j => 2 * j + 1)) ∪
          ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
          Finset.mem_Icc]
        by_cases hlt : n < 2 * 2 ^ (48 * r)
        · exact Or.inl ⟨n / 2, by omega, by omega⟩
        · right
          refine ⟨hn.1, hn.2.1, ?_⟩
          by_contra hgt
          exact hn.2.2 (hgood n hn.1.2 hn.2.1 (by omega) (by omega))
      have hcard_le : korecBadOddCount 4 5 X ≤ 2 ^ (48 * r) +
          ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card := by
        unfold korecBadOddCount
        calc ((Finset.Icc 1 X).filter _).card
            ≤ (((Finset.range (2 ^ (48 * r))).image (fun j => 2 * j + 1)) ∪
                ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.range (2 ^ (48 * r))).image (fun j => 2 * j + 1)).card + _ :=
              Finset.card_union_le _ _
          _ ≤ (Finset.range (2 ^ (48 * r))).card + _ :=
              Nat.add_le_add_right Finset.card_image_le _
          _ = 2 ^ (48 * r) + _ := by rw [Finset.card_range]
      -- Part 1: `2^(48*r) ≤ X^(24999/25000)` (since `2^(127*r) ≤ X` and `48/127 < 24999/25000`)
      have hpart1 : ((2 ^ (48 * r) : ℕ) : ℝ) ≤ (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
        have h2M_le_X : (2 : ℝ) ^ M ≤ (X : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega : M ≤ M + 1)).trans h2M1_le
        have h1 : ((2 ^ (48 * r) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ M) ^ ((24999 : ℝ) / 25000) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (48 * r),
              ← Real.rpow_natCast 2 M, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          dsimp only [M]; push_cast; linarith
        exact h1.trans (Real.rpow_le_rpow (by positivity) h2M_le_X (by norm_num))
      -- Part 2: `exp(-(125 / 32004) * r) * X ≤ X^(24999/25000)`
      have hpart2 : (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) ≤
          (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
        have h1 := card_odd_short_sum_le_real_19a (c := 3) (K := K) (M := M) (N := X) (by decide) h2M1_le
        have hch := syracuse_short_sum_general_chernoff.2.2.2.2 3 r (by decide) (by omega)
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
        have hexp_le : Real.exp (-(125 / 32004 : ℝ) * (r : ℝ)) ≤ (X : ℝ) ^ (-(1 / 25000 : ℝ)) := by
          rw [Real.rpow_def_of_pos hXpos]
          refine Real.exp_le_exp.mpr ?_
          have hlogX_lt : Real.log (X : ℝ) ≤ ((M + 128 : ℕ) : ℝ) * Real.log 2 := by
            have := Real.log_le_log hXpos (by exact_mod_cast hX_lt_M.le : (X : ℝ) ≤ (2 : ℝ) ^ (M + 128))
            rwa [Real.log_pow] at this
          have hu2 := Real.log_two_lt_d9
          have hrR : (160 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
          dsimp only [M] at hlogX_lt
          push_cast at hlogX_lt
          have hlin : (127 * (r : ℝ) + 128) * Real.log 2 ≤ (127 * (r : ℝ) + 128) * (70 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hu2]) (by linarith only [hrR])
          linarith only [hlogX_lt, hlin, hrR]
        have hsplit : (X : ℝ) ^ (-(1 / 25000 : ℝ)) * (X : ℝ) = (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_add hXpos]
          norm_num
        calc (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ)
            ≤ ((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) * (X : ℝ) := h1
          _ ≤ Real.exp (-(125 / 32004 : ℝ) * (r : ℝ)) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right hch hXpos.le
          _ ≤ (X : ℝ) ^ (-(1 / 25000 : ℝ)) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_le hXpos.le
          _ = (X : ℝ) ^ ((24999 : ℝ) / 25000) := hsplit
      have hcast : (korecBadOddCount 4 5 X : ℝ) ≤ ((2 ^ (48 * r) : ℕ) : ℝ) +
          (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) := by
        exact_mod_cast hcard_le
      linarith
  have hfin := korecBadCount_of_odd_bound_19a (p := 4) (q := 5) (C := 2) (η := 1 / 25000)
    (by norm_num) (by norm_num)
    (fun X hX => by
      have h := hodd_bound X hX
      rwa [show (1 : ℝ) - 1 / 25000 = 24999 / 25000 by norm_num]) hN
  rw [show (4 : ℝ) * 2 = 8 by norm_num, show (1 : ℝ) - 1 / 25000 = 24999 / 25000 by norm_num] at hfin
  exact hfin

/-- **Pillar 1.4b Flagship — Full General Korec (1994) Power-Saving Theorem:**
For EVERY `p q : ℕ` with `0 < q` and `3 ^ q < 2 ^ (2 * p)` (i.e., `p / q > log₂(3) / 2`),
there exist `η ∈ (0, 1/2]` and `C > 0` such that for ALL `N ≥ 1` (even and odd):
`(korecBadCount p q N : ℝ) ≤ C * (N : ℝ) ^ (1 - η)`! -/
theorem korec_general_power_saving {p q : ℕ} (hq : 0 < q) (hpq : 3 ^ q < 2 ^ (2 * p)) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → (korecBadCount p q N : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
  classical
  -- Case 1: `q ≤ p` follows directly from Terras (`η = 1 / 24`, `C = 3`)!
  by_cases hqp : q ≤ p
  · refine ⟨1 / 24, 3, by norm_num, by norm_num, by norm_num, ?_⟩
    intro N hN
    have hle : korecBadCount p q N ≤ terrasBadCount N := by
      unfold korecBadCount terrasBadCount
      refine Finset.card_le_card fun n hn => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1, fun ⟨k, hk⟩ => hn.2 ⟨k, ?_⟩⟩
      calc (Collatz.iter k n) ^ q < n ^ q := Nat.pow_lt_pow_left hk (by omega)
        _ ≤ n ^ p := Nat.pow_le_pow_right hn.1.1 hqp
    have hT := (terras_explicit_power_saving hN).1
    rw [show (1 : ℝ) - 1 / 24 = 23 / 24 by norm_num]
    exact (by exact_mod_cast hle : (korecBadCount p q N : ℝ) ≤ terrasBadCount N).trans hT
  -- Case 2: `p < q` and `3 ^ q < 2 ^ (2 * p)`
  have hlt_pq : p < q := by omega
  have hp_pos : 0 < p := by
    by_contra hp0
    have hz : p = 0 := by omega
    subst hz
    have h3 : 3 ≤ 3 ^ q := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq
    simp at hpq
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_pos : 0 < 2 * (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
    have hR : (3 : ℝ) ^ q < (2 : ℝ) ^ (2 * p) := by exact_mod_cast hpq
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  -- Choose `b ≥ 2` so that `p * (2 * b - 1) * log 2 > q * b * log 3`!
  obtain ⟨b0, hb0⟩ := exists_nat_gt ((p : ℝ) * Real.log 2 / (2 * (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3))
  set b := max b0 2
  have hb2 : 2 ≤ b := le_max_right _ _
  have hb_gt : (p : ℝ) * Real.log 2 / (2 * (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) < (b : ℝ) :=
    lt_of_lt_of_le hb0 (by exact_mod_cast le_max_left b0 2)
  set a := 2 * b - 1
  have ha_pos : 0 < a := by omega
  have ha_eq : (a : ℝ) = 2 * (b : ℝ) - 1 := by
    have : 1 ≤ 2 * b := by omega
    push_cast [a, Nat.cast_sub this]; ring
  set δ : ℝ := (p : ℝ) * (a : ℝ) * Real.log 2 - (q : ℝ) * (b : ℝ) * Real.log 3
  have hδ_pos : 0 < δ := by
    have h1 := (div_lt_iff₀ hgap_pos).mp hb_gt
    dsimp only [δ]; rw [ha_eq]; nlinarith
  -- Decay rate `c_b` from Part 2 of `syracuse_short_sum_general_chernoff`
  set cb : ℝ := ((2 * b - 3 : ℕ) : ℝ) / (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ))
  have hcb_pos : 0 < cb := by
    dsimp only [cb]
    have h1 : (0 : ℝ) < ((2 * b - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * b - 3)
    have h2 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
    have h3 : (0 : ℝ) < ((2 * b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * b - 1)
    positivity
  set η : ℝ := min (1 / 2) (cb / ((a : ℝ) * Real.log 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_cb : η * ((a : ℝ) * Real.log 2) ≤ cb := by
    have h1 : η ≤ cb / ((a : ℝ) * Real.log 2) := min_le_right _ _
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * Real.log 2)).mp h1
  -- Threshold `r₀` for Condition A
  obtain ⟨rA, hrA⟩ := exists_nat_gt (((q - p : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) * Real.log 2 / δ)
  set r₀ := max rA 1
  have hr₀_pos : 1 ≤ r₀ := le_max_right _ _
  set L₀ := a * r₀ + 1
  -- Constant `C_odd` covering both `L < L₀` and `L ≥ L₀`
  set C_odd : ℝ := max ((2 : ℝ) ^ L₀) ((2 : ℝ) ^ q + Real.exp (2 * cb))
  have hC_odd_pos : 0 < C_odd := lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ L₀) (le_max_left _ _)
  have hodd_bound : ∀ X : ℕ, 1 ≤ X → (korecBadOddCount p q X : ℝ) ≤ C_odd * (X : ℝ) ^ (1 - η) := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    by_cases hsmall : Nat.log 2 X < L₀
    · have hcard_le : korecBadOddCount p q X ≤ X := by
        unfold korecBadOddCount
        calc ((Finset.Icc 1 X).filter _).card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
          _ = X := by simp
      have hX_lt : X < 2 ^ L₀ :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) X) (Nat.pow_le_pow_right (by decide) (by omega))
      have hX_η : (X : ℝ) ^ η ≤ (2 : ℝ) ^ L₀ := by
        calc (X : ℝ) ^ η ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by linarith)
          _ = (X : ℝ) := Real.rpow_one _
          _ ≤ (2 : ℝ) ^ L₀ := by exact_mod_cast hX_lt.le
      have hsplit : (X : ℝ) = (X : ℝ) ^ η * (X : ℝ) ^ (1 - η) := by
        rw [← Real.rpow_add hXpos, add_sub_cancel, Real.rpow_one]
      calc (korecBadOddCount p q X : ℝ)
          ≤ (X : ℝ) := by exact_mod_cast hcard_le
        _ = (X : ℝ) ^ η * (X : ℝ) ^ (1 - η) := hsplit
        _ ≤ (2 : ℝ) ^ L₀ * (X : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_right hX_η (by positivity)
        _ ≤ C_odd * (X : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hsmall
      set L := Nat.log 2 X
      have h2L_le : 2 ^ L ≤ X := Nat.pow_log_le_self 2 (by omega)
      have hX_lt : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
      set r := (L - 1) / a
      have hr_ge : r₀ ≤ r := by
        have : a * r₀ ≤ L - 1 := by omega
        exact (Nat.le_div_iff_mul_le ha_pos).mpr (by simpa [mul_comm] using this)
      have hr_pos : 1 ≤ r := le_trans hr₀_pos hr_ge
      set K := b * r
      set M := a * r
      have hM1_le_L : M + 1 ≤ L := by
        have : a * ((L - 1) / a) ≤ L - 1 := Nat.mul_div_le (L - 1) a
        dsimp only [M, r]; omega
      have hL1_le : L + 1 ≤ M + (a + 1) := by
        have hrem : (L - 1) % a < a := Nat.mod_lt _ ha_pos
        have hdiv := Nat.div_add_mod (L - 1) a
        dsimp only [M, r]; omega
      have h2M1_le : 2 ^ (M + 1) ≤ X :=
        (Nat.pow_le_pow_right (by decide) hM1_le_L).trans h2L_le
      have hX_lt_M : X < 2 ^ (M + (a + 1)) :=
        lt_of_lt_of_le hX_lt (Nat.pow_le_pow_right (by decide) hL1_le)
      -- Condition A: `X^(q - p) * 3^(q * K) ≤ 2^(q * M)`
      have hcondA_X : X ^ (q - p) * 3 ^ (q * K) ≤ 2 ^ (q * M) := by
        have hr_gt : ((q - p : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) * Real.log 2 / δ < (r : ℝ) :=
          lt_of_lt_of_le hrA (by exact_mod_cast le_trans (le_max_left rA 1) hr_ge)
        have hmul_δ : ((q - p : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) * Real.log 2 < (r : ℝ) * δ :=
          (div_lt_iff₀ hδ_pos).mp hr_gt
        have hpowR : ((2 : ℝ) ^ (M + (a + 1))) ^ (q - p) * (3 : ℝ) ^ (q * K) ≤ (2 : ℝ) ^ (q * M) := by
          apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
              Real.log_pow, Real.log_pow]
          have hqp_eq : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := by exact_mod_cast Nat.cast_sub hlt_pq.le
          dsimp only [M, K, δ] at hmul_δ ⊢
          push_cast at hmul_δ ⊢
          rw [hqp_eq] at hmul_δ ⊢
          linarith only [hmul_δ]
        have hpow_nat : (2 ^ (M + (a + 1))) ^ (q - p) * 3 ^ (q * K) ≤ 2 ^ (q * M) := by
          exact_mod_cast hpowR
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX_lt_M.le _)).trans hpow_nat
      -- Condition B for `n ≥ 2 ^ q * 2 ^ ((a - b) * r)`: `2^q * 3^(q*K) ≤ 2^(q*K) * n^p`
      have hcondB_base : 2 ^ q * 3 ^ (q * K) ≤ 2 ^ (q * K) * (2 ^ q * 2 ^ ((a - b) * r)) ^ p := by
        have hR : (2 : ℝ) ^ q * (3 : ℝ) ^ (q * K) ≤
            (2 : ℝ) ^ (q * K) * ((2 : ℝ) ^ q * (2 : ℝ) ^ ((a - b) * r)) ^ p := by
          apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
              Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          have hab_eq : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
            exact_mod_cast Nat.cast_sub (by omega : b ≤ a)
          have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
          have hpqR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlt_pq.le
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          dsimp only [K, δ] at hδ_pos ⊢
          push_cast
          rw [hab_eq]
          have h1 : (q : ℝ) * Real.log 2 ≤ (p : ℝ) * (q : ℝ) * Real.log 2 := by
            have : 0 ≤ (q : ℝ) * Real.log 2 := by positivity
            nlinarith only [h1p, this]
          have h2 : (p : ℝ) * (b : ℝ) * Real.log 2 ≤ (q : ℝ) * (b : ℝ) * Real.log 2 := by
            have : 0 ≤ (b : ℝ) * Real.log 2 := by positivity
            nlinarith only [hpqR, this]
          have h3 : (q : ℝ) * (b : ℝ) * Real.log 3 ≤ (p : ℝ) * (a : ℝ) * Real.log 2 := by
            linarith only [hδ_pos]
          have h4 : (q : ℝ) * (b : ℝ) * (Real.log 3 - Real.log 2) ≤
              (p : ℝ) * ((a : ℝ) - (b : ℝ)) * Real.log 2 := by
            linarith only [h2, h3]
          have h5 := mul_le_mul_of_nonneg_right h4 hr_nn
          linarith only [h1, h5]
        exact_mod_cast hR
      have hgood : ∀ n : ℕ, n ≤ X → n % 2 = 1 → 2 ^ q * 2 ^ ((a - b) * r) ≤ n →
          M < syrValSum n K → DropsBelowPower p q n := by
        intro n hnX hodd hn_big hS_gt
        exact dropsBelowPower_of_syrValSum_gt_19a hq hlt_pq.le hodd hS_gt
          ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnX _)).trans hcondA_X)
          (hcondB_base.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_big p)))
      -- Split odd bad integers into `< 2^q * 2^((a-b)*r)` and `syrValSum n K ≤ M`
      have hsub : (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ ¬ DropsBelowPower p q n) ⊆
          Finset.range (2 ^ q * 2 ^ ((a - b) * r)) ∪
          ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        by_cases hlt : n < 2 ^ q * 2 ^ ((a - b) * r)
        · exact Or.inl hlt
        · right
          refine ⟨hn.1, hn.2.1, ?_⟩
          by_contra hgt
          exact hn.2.2 (hgood n hn.1.2 hn.2.1 (by omega) (by omega))
      have hcard_le : korecBadOddCount p q X ≤ 2 ^ q * 2 ^ ((a - b) * r) +
          ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card := by
        unfold korecBadOddCount
        calc ((Finset.Icc 1 X).filter _).card
            ≤ (Finset.range (2 ^ q * 2 ^ ((a - b) * r)) ∪
                ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range (2 ^ q * 2 ^ ((a - b) * r))).card + _ := Finset.card_union_le _ _
          _ = 2 ^ q * 2 ^ ((a - b) * r) + _ := by rw [Finset.card_range]
      -- Part 1: `2^q * 2^((a-b)*r) ≤ 2^q * X^(1 - η)` (since `2*(a-b) = 2b - 2 < a` and `1 - η ≥ 1/2`)
      have hpart1 : ((2 ^ q * 2 ^ ((a - b) * r) : ℕ) : ℝ) ≤ (2 : ℝ) ^ q * (X : ℝ) ^ (1 - η) := by
        have h2M_le_X : (2 : ℝ) ^ M ≤ (X : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega : M ≤ M + 1)).trans h2M1_le
        have hpow_le : (2 : ℝ) ^ ((a - b) * r) ≤ (X : ℝ) ^ (1 - η) := by
          have h1 : (2 : ℝ) ^ ((a - b) * r) ≤ ((2 : ℝ) ^ M) ^ (1 - η) := by
            rw [← Real.rpow_natCast 2 ((a - b) * r), ← Real.rpow_natCast 2 M,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h2ab : 2 * (a - b) ≤ a := by dsimp only [a]; omega
            have h2abR : 2 * ((a - b : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2ab
            have h1m : (1 / 2 : ℝ) ≤ 1 - η := by linarith only [hη_le]
            have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            dsimp only [M]
            push_cast
            have hstep : ((a - b : ℕ) : ℝ) ≤ (a : ℝ) * (1 - η) := by nlinarith only [h2abR, h1m, ha_nn]
            have hmul := mul_le_mul_of_nonneg_right hstep hr_nn
            linarith only [hmul]
          exact h1.trans (Real.rpow_le_rpow (by positivity) h2M_le_X (by linarith))
        push_cast
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      -- Part 2: Chernoff decay `≤ exp(2 * cb) * X^(1 - η)`
      have hpart2 : (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) ≤
          Real.exp (2 * cb) * (X : ℝ) ^ (1 - η) := by
        have h1 := card_odd_short_sum_le_real_19a (c := 3) (K := K) (M := M) (N := X) (by decide) h2M1_le
        have hch_b := syracuse_short_sum_general_chernoff.2.1 b 3 K M hb2 (by decide)
          (by dsimp only [K]; nlinarith) (by dsimp only [K, M, a]; nlinarith)
        have hch : (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ Real.exp (-cb * (r : ℝ)) := by
          have hrhs : Real.exp (-cb * (K : ℝ)) = (Real.exp (-cb * (r : ℝ))) ^ b := by
            rw [← Real.exp_nat_mul]
            congr 1; dsimp only [K]; push_cast; ring
          rw [hrhs] at hch_b
          exact le_of_pow_le_pow_left₀ (by omega : b ≠ 0) (by positivity) hch_b
        have hlogX_le : Real.log (X : ℝ) ≤ ((M + (a + 1) : ℕ) : ℝ) * Real.log 2 := by
          have := Real.log_le_log hXpos (by exact_mod_cast hX_lt_M.le : (X : ℝ) ≤ (2 : ℝ) ^ (M + (a + 1)))
          rwa [Real.log_pow] at this
        have hma2 : ((M + (a + 1) : ℕ) : ℝ) ≤ ((r : ℝ) + 2) * (a : ℝ) := by
          have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
          dsimp only [M]; push_cast; linarith only [ha1]
        have hexp_le : Real.exp (-cb * (r : ℝ)) ≤ Real.exp (2 * cb) * (X : ℝ) ^ (-η) := by
          rw [Real.rpow_def_of_pos hXpos, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmul1 : η * Real.log (X : ℝ) ≤ η * (((r : ℝ) + 2) * (a : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (hlogX_le.trans (mul_le_mul_of_nonneg_right hma2 hln2.le)) hη_pos.le
          have hmul2 : η * (((r : ℝ) + 2) * (a : ℝ) * Real.log 2) ≤ cb * ((r : ℝ) + 2) := by
            have : η * (((r : ℝ) + 2) * (a : ℝ) * Real.log 2) =
                (η * ((a : ℝ) * Real.log 2)) * ((r : ℝ) + 2) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hη_le_cb (by positivity)
          linarith
        have hsplit : (X : ℝ) ^ (-η) * (X : ℝ) = (X : ℝ) ^ (1 - η) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_add hXpos]; ring_nf
        calc (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ)
            ≤ ((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) * (X : ℝ) := h1
          _ ≤ Real.exp (-cb * (r : ℝ)) * (X : ℝ) := mul_le_mul_of_nonneg_right hch hXpos.le
          _ ≤ (Real.exp (2 * cb) * (X : ℝ) ^ (-η)) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_le hXpos.le
          _ = Real.exp (2 * cb) * ((X : ℝ) ^ (-η) * (X : ℝ)) := by ring
          _ = Real.exp (2 * cb) * (X : ℝ) ^ (1 - η) := by rw [hsplit]
      have hcast : (korecBadOddCount p q X : ℝ) ≤ ((2 ^ q * 2 ^ ((a - b) * r) : ℕ) : ℝ) +
          (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hsum_le : (korecBadOddCount p q X : ℝ) ≤
          ((2 : ℝ) ^ q + Real.exp (2 * cb)) * (X : ℝ) ^ (1 - η) := by linarith
      exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨η, 4 * C_odd, hη_pos, hη_le, by positivity, ?_⟩
  intro N hN
  exact korecBadCount_of_odd_bound_19a hC_odd_pos.le hη_le hodd_bound hN

/-- **Pillar 1.4c Flagship — Full Korec (1994) Natural-Density-Zero Theorem:**
For EVERY `p q : ℕ` with `0 < q` and `3 ^ q < 2 ^ (2 * p)` (i.e. `p / q > log₂(3) / 2 ≈ 0.79248125`)
and EVERY `ε > 0`, there exists `N₀` such that for ALL `N ≥ N₀`:
`(korecBadCount p q N : ℝ) < ε * (N : ℝ)`! -/
theorem korec_almost_all_drop_below_power {p q : ℕ} (hq : 0 < q) (hpq : 3 ^ q < 2 ^ (2 * p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (korecBadCount p q N : ℝ) < ε * (N : ℝ) := by
  obtain ⟨η, C, hη, _, hC, hbound⟩ := korec_general_power_saving hq hpq
  exact density_zero_of_power_saving_19a hC hη hbound hε

/-- Every `Collatz.iter t x` along a single circuit `c.Fits x y` is `≥ min x y`! -/
private theorem circuit_fits_iter_ge_min_19a {c : Circuit} {x y : ℕ} (hf : c.Fits x y) :
    ∀ t : ℕ, t ≤ 2 * c.rise + c.fall → min x y ≤ Collatz.iter t x := by
  obtain ⟨a, hk, hl, hxeq, hyeq, _⟩ := hf
  have ha_pos : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, mul_zero] at hxeq; omega
  -- Explicit formula for odd iterates `Collatz.iter (2*i) x = 2^(c.rise - i) * 3^i * a - 1` (`i ≤ c.rise`)
  have hodd_trace : ∀ i : ℕ, i ≤ c.rise →
      Collatz.iter (2 * i) x = 2 ^ (c.rise - i) * 3 ^ i * a - 1 ∧
      x ≤ Collatz.iter (2 * i) x := by
    intro i
    induction i with
    | zero => intro _; simp [Collatz.iter]; omega
    | succ i ih =>
      intro hi
      obtain ⟨hprev, hprev_ge⟩ := ih (by omega)
      have hge1 : 1 ≤ 2 ^ (c.rise - i) * 3 ^ i * a := by
        have : 0 < 2 ^ (c.rise - i) * 3 ^ i * a := by positivity
        omega
      have hsub : c.rise - i = (c.rise - (i + 1)) + 1 := by omega
      have hprev_odd : Collatz.iter (2 * i) x % 2 = 1 := by
        rw [hprev]
        have hev : (2 ^ (c.rise - i) * 3 ^ i * a) % 2 = 0 := by
          rw [hsub, pow_succ', mul_assoc, mul_assoc]; exact Nat.mul_mod_right 2 _
        omega
      have h31 : 3 * Collatz.iter (2 * i) x + 1 = 2 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1) := by
        rw [hprev]
        have hge2 : 1 ≤ 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a := by
          have : 0 < 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a := by positivity
          omega
        have halg : 2 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a) =
            3 * (2 ^ (c.rise - i) * 3 ^ i * a) := by
          rw [hsub, pow_succ', pow_succ']; ring
        omega
      have hstep2 : Collatz.iter (2 * (i + 1)) x = 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1 := by
        rw [show 2 * (i + 1) = 2 * i + 2 by ring, iter_add_19a]
        change Collatz.step (Collatz.step (Collatz.iter (2 * i) x)) = _
        have hs1 : Collatz.step (Collatz.iter (2 * i) x) = 3 * Collatz.iter (2 * i) x + 1 := by
          unfold Collatz.step; have hne : Collatz.iter (2 * i) x % 2 ≠ 0 := by omega
          simp [hne]
        rw [hs1, h31]
        unfold Collatz.step
        have hev : (2 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1)) % 2 = 0 :=
          Nat.mul_mod_right 2 _
        simp only [hev, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      refine ⟨hstep2, ?_⟩
      omega
  -- End of rise: `Collatz.iter (2 * c.rise) x = 2 ^ c.fall * y`
  have hend_rise : Collatz.iter (2 * c.rise) x = 2 ^ c.fall * y := by
    have h1 := (hodd_trace c.rise le_rfl).1
    rw [Nat.sub_self, pow_zero, one_mul] at h1
    omega
  intro t ht
  by_cases htr : t ≤ 2 * c.rise
  · rcases Nat.mod_two_eq_zero_or_one t with hev | hodd
    · have ht_eq : t = 2 * (t / 2) := by omega
      rw [ht_eq]
      exact (min_le_left x y).trans (hodd_trace (t / 2) (by omega)).2
    · have ht_eq : t = 2 * (t / 2) + 1 := by omega
      have hi_lt : t / 2 < c.rise := by omega
      rw [ht_eq, iter_add_19a]
      have ⟨hprev, hprev_ge⟩ := hodd_trace (t / 2) hi_lt.le
      have hge1 : 1 ≤ 2 ^ (c.rise - t / 2) * 3 ^ (t / 2) * a := by
        have : 0 < 2 ^ (c.rise - t / 2) * 3 ^ (t / 2) * a := by positivity
        omega
      have hprev_odd : Collatz.iter (2 * (t / 2)) x % 2 = 1 := by
        rw [hprev]
        obtain ⟨d, hd⟩ : ∃ d, c.rise - t / 2 = d + 1 := ⟨c.rise - t / 2 - 1, by omega⟩
        have hev : (2 ^ (c.rise - t / 2) * 3 ^ (t / 2) * a) % 2 = 0 := by
          rw [hd, pow_succ', mul_assoc, mul_assoc]; exact Nat.mul_mod_right 2 _
        omega
      have hs1 : Collatz.iter 1 (Collatz.iter (2 * (t / 2)) x) = 3 * Collatz.iter (2 * (t / 2)) x + 1 := by
        simp only [Collatz.iter, Collatz.step]
        have hne : Collatz.iter (2 * (t / 2)) x % 2 ≠ 0 := by omega
        simp [hne]
      rw [hs1]
      exact (min_le_left x y).trans (by omega)
  · set j := t - 2 * c.rise
    have hj_le : j ≤ c.fall := by omega
    rw [show t = 2 * c.rise + j by omega, iter_add_19a, hend_rise]
    have hpow_split : 2 ^ c.fall * y = 2 ^ j * (2 ^ (c.fall - j) * y) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj_le]
    rw [hpow_split, iter_halve_19a]
    have hge_y : y ≤ 2 ^ (c.fall - j) * y := by
      have : 1 ≤ 2 ^ (c.fall - j) := Nat.one_le_two_pow
      calc y = 1 * y := (one_mul y).symm
        _ ≤ 2 ^ (c.fall - j) * y := Nat.mul_le_mul_right y this
    exact (min_le_right x y).trans hge_y

/-- Total Collatz ticks of a single circuit `c.Fits x y`: `Collatz.iter (2 * c.rise + c.fall) x = y`. -/
private theorem circuit_fits_ticks_eq_19a {c : Circuit} {x y : ℕ} (hf : c.Fits x y) :
    Collatz.iter (2 * c.rise + c.fall) x = y := by
  obtain ⟨a, hk, hl, hxeq, hyeq, _⟩ := hf
  have ha_pos : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, mul_zero] at hxeq; omega
  have hodd_trace : ∀ i : ℕ, i ≤ c.rise →
      Collatz.iter (2 * i) x = 2 ^ (c.rise - i) * 3 ^ i * a - 1 := by
    intro i
    induction i with
    | zero => intro _; simp [Collatz.iter]; omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hsub : c.rise - i = (c.rise - (i + 1)) + 1 := by omega
      have hge1 : 1 ≤ 2 ^ (c.rise - i) * 3 ^ i * a := by
        have : 0 < 2 ^ (c.rise - i) * 3 ^ i * a := by positivity
        omega
      have hge2 : 1 ≤ 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a := by
        have : 0 < 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a := by positivity
        omega
      have hprev_odd : Collatz.iter (2 * i) x % 2 = 1 := by
        rw [hprev]
        have hev : (2 ^ (c.rise - i) * 3 ^ i * a) % 2 = 0 := by
          rw [hsub, pow_succ', mul_assoc, mul_assoc]; exact Nat.mul_mod_right 2 _
        omega
      have h31 : 3 * Collatz.iter (2 * i) x + 1 = 2 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1) := by
        rw [hprev]
        have halg : 2 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a) =
            3 * (2 ^ (c.rise - i) * 3 ^ i * a) := by
          rw [hsub, pow_succ', pow_succ']; ring
        omega
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, iter_add_19a]
      change Collatz.step (Collatz.step (Collatz.iter (2 * i) x)) = _
      have hs1 : Collatz.step (Collatz.iter (2 * i) x) = 3 * Collatz.iter (2 * i) x + 1 := by
        unfold Collatz.step
        have hne : Collatz.iter (2 * i) x % 2 ≠ 0 := by omega
        simp [hne]
      rw [hs1, h31]
      unfold Collatz.step
      have hev : (2 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1)) % 2 = 0 :=
        Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [iter_add_19a, hodd_trace c.rise le_rfl, Nat.sub_self, pow_zero, one_mul,
      show 3 ^ c.rise * a - 1 = 2 ^ c.fall * y by omega, iter_halve_19a]

private theorem circuitPath_ticks_and_floor_19a {x y m : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs y) (hmin : ∀ v ∈ circuitValleys x cs, m ≤ v) (hmy : m ≤ y) :
    Collatz.iter (circuitOdds cs + circuitSteps cs) x = y ∧
    ∀ t : ℕ, t ≤ circuitOdds cs + circuitSteps cs → m ≤ Collatz.iter t x := by
  induction p with
  | nil _ =>
    refine ⟨rfl, fun t ht => ?_⟩
    have ht0 : t = 0 := by simp [circuitOdds, circuitSteps] at ht; omega
    subst ht0; exact hmy
  | @cons a b z c rest hf q ih =>
    have hma : m ≤ a := hmin a (by simp [circuitValleys])
    have hmb : m ≤ b := by
      cases q with
      | nil _ => exact hmy
      | cons _ _ => exact hmin b (by simp [circuitValleys, hf.next_eq])
    have hrest_min : ∀ v ∈ circuitValleys b rest, m ≤ v := by
      intro v hv
      exact hmin v (by simp [circuitValleys, hf.next_eq, hv])
    obtain ⟨hend_rest, hfloor_rest⟩ := ih hrest_min hmy
    have hticks_split : circuitOdds (c :: rest) + circuitSteps (c :: rest) =
        (2 * c.rise + c.fall) + (circuitOdds rest + circuitSteps rest) := by
      simp [circuitOdds, circuitSteps]; omega
    refine ⟨?_, ?_⟩
    · rw [hticks_split, iter_add_19a, circuit_fits_ticks_eq_19a hf, hend_rest]
    · intro t ht
      rw [hticks_split] at ht
      by_cases hlt : t ≤ 2 * c.rise + c.fall
      · exact (le_min hma hmb).trans (circuit_fits_iter_ge_min_19a hf t hlt)
      · rw [show t = (2 * c.rise + c.fall) + (t - (2 * c.rise + c.fall)) by omega,
            iter_add_19a, circuit_fits_ticks_eq_19a hf]
        exact hfloor_rest (t - (2 * c.rise + c.fall)) (by omega)

/-- **Pillar 1.5 Flagship — Minimal Cycle Elements & Escaping Orbit Tail Minima Live Inside the `O(N^{1 - η})` Exceptional Set:**
1. Every minimal valley `x` of ANY nontrivial Collatz cycle `CircuitPath x cs x` (`cs ≠ []`, `x ≠ 1`,
   `∀ v ∈ circuitValleys x cs, x ≤ v`) satisfies `∀ k, x ≤ Collatz.iter k x`, hence
   `¬ HasFiniteStoppingTime x` AND `∀ p q, 0 < q → p ≤ q → ¬ DropsBelowPower p q x`.
2. On EVERY escaping orbit `Escapes n` (`1 ≤ n`), for EVERY threshold `B : ℕ`, there exists an
   actual orbit iterate `x = Collatz.iter k n` with `B < x` such that `∀ j, x ≤ Collatz.iter j x`,
   hence `¬ HasFiniteStoppingTime x` AND `∀ p q, 0 < q → p ≤ q → ¬ DropsBelowPower p q x`!
3. Every such `x ≤ N` belongs to both exceptional sets counted by `terrasBadCount N ≤ 3 * N^(23/24)`
   and `korecBadCount 4 5 N ≤ 8 * N^(24999/25000)`. -/
theorem cycle_min_and_escaping_tail_in_korec_exceptional :
    (∀ {x : ℕ} {cs : List Circuit}, CircuitPath x cs x → cs ≠ [] → x ≠ 1 →
      (∀ v ∈ circuitValleys x cs, x ≤ v) →
      (∀ k : ℕ, x ≤ Collatz.iter k x) ∧
      ¬ HasFiniteStoppingTime x ∧
      (∀ p q : ℕ, 0 < q → p ≤ q → ¬ DropsBelowPower p q x)) ∧
    (∀ {n : ℕ}, 1 ≤ n → Escapes n → ∀ B : ℕ,
      ∃ k : ℕ, let x := Collatz.iter k n
        B < x ∧ (∀ j : ℕ, x ≤ Collatz.iter j x) ∧
        ¬ HasFiniteStoppingTime x ∧
        (∀ p q : ℕ, 0 < q → p ≤ q → ¬ DropsBelowPower p q x)) ∧
    (∀ {x N : ℕ}, 1 ≤ x → x ≤ N → (∀ j : ℕ, x ≤ Collatz.iter j x) →
      1 ≤ terrasBadCount N ∧ (terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24) ∧
      1 ≤ korecBadCount 4 5 N ∧ (korecBadCount 4 5 N : ℝ) ≤ 8 * (N : ℝ) ^ ((24999 : ℝ) / 25000)) := by
  classical
  have hnot_of_min : ∀ {x : ℕ}, 1 ≤ x → (∀ k : ℕ, x ≤ Collatz.iter k x) →
      ¬ HasFiniteStoppingTime x ∧ (∀ p q : ℕ, 0 < q → p ≤ q → ¬ DropsBelowPower p q x) := by
    intro x hx hmin
    refine ⟨fun ⟨k, hk⟩ => by have := hmin k; omega, ?_⟩
    intro p q hq hpq ⟨k, hk⟩
    have h1 : x ^ q ≤ (Collatz.iter k x) ^ q := Nat.pow_le_pow_left (hmin k) q
    have h2 : x ^ p ≤ x ^ q := Nat.pow_le_pow_right hx hpq
    omega
  -- Part 1: Minimal valley of any nontrivial cycle
  have hcyc : ∀ {x : ℕ} {cs : List Circuit}, CircuitPath x cs x → cs ≠ [] → x ≠ 1 →
      (∀ v ∈ circuitValleys x cs, x ≤ v) →
      (∀ k : ℕ, x ≤ Collatz.iter k x) ∧
      ¬ HasFiniteStoppingTime x ∧
      (∀ p q : ℕ, 0 < q → p ≤ q → ¬ DropsBelowPower p q x) := by
    intro x cs p ne nx hmin
    have hx_pos : 1 ≤ x := by
      have hfloor := universal_min_valley_ge_6174023680 p ne nx x (by cases cs with | nil => exact absurd rfl ne | cons _ _ => simp [circuitValleys])
      omega
    obtain ⟨hper, hwin⟩ := circuitPath_ticks_and_floor_19a p hmin le_rfl
    set T := circuitOdds cs + circuitSteps cs
    have hT_pos : 0 < T := by
      have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
      dsimp only [T]; omega
    have hmod_iter : ∀ k : ℕ, Collatz.iter k x = Collatz.iter (k % T) x := by
      intro k
      have hq : ∀ q : ℕ, Collatz.iter (q * T + k % T) x = Collatz.iter (k % T) x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * T + k % T = T + (q * T + k % T) by ring, iter_add_19a, hper, ih]
      have hd := Nat.div_add_mod k T
      conv_lhs => rw [← hd, mul_comm T]
      exact hq (k / T)
    have hall : ∀ k : ℕ, x ≤ Collatz.iter k x := by
      intro k
      rw [hmod_iter k]
      exact hwin (k % T) (Nat.mod_lt k hT_pos).le
    exact ⟨hall, (hnot_of_min hx_pos hall).1, (hnot_of_min hx_pos hall).2⟩
  -- Part 2: Escaping orbits have arbitrarily large tail minima
  have hesc : ∀ {n : ℕ}, 1 ≤ n → Escapes n → ∀ B : ℕ,
      ∃ k : ℕ, let x := Collatz.iter k n
        B < x ∧ (∀ j : ℕ, x ≤ Collatz.iter j x) ∧
        ¬ HasFiniteStoppingTime x ∧
        (∀ p q : ℕ, 0 < q → p ≤ q → ¬ DropsBelowPower p q x) := by
    intro n hn hesc B
    -- First show `Collatz.iter` is injective on an escaping orbit (else periodic -> bounded!)
    have hinj : ∀ a b : ℕ, Collatz.iter a n = Collatz.iter b n → a = b := by
      have haux : ∀ a d : ℕ, 0 < d → Collatz.iter a n ≠ Collatz.iter (a + d) n := by
        intro a d hd heq
        have hper : ∀ q r : ℕ, Collatz.iter (a + q * d + r) n = Collatz.iter (a + r) n := by
          intro q
          induction q with
          | zero => intro r; simp
          | succ q ih =>
            intro r
            rw [show a + (q + 1) * d + r = (a + d) + (q * d + r) by ring, iter_add_19a, ← heq,
                ← iter_add_19a, show a + (q * d + r) = a + q * d + r by ring]
            exact ih r
        have hmax : ∀ M : ℕ, ∃ C : ℕ, ∀ j ≤ M, Collatz.iter j n ≤ C := by
          intro M
          induction M with
          | zero => exact ⟨Collatz.iter 0 n, fun j hj => by
              have hj0 : j = 0 := by omega
              subst hj0; exact le_rfl⟩
          | succ M ih =>
            obtain ⟨C, hC⟩ := ih
            exact ⟨max C (Collatz.iter (M + 1) n), fun j hj => by
              rcases Nat.eq_or_lt_of_le hj with rfl | hlt
              · exact le_max_right _ _
              · exact (hC j (by omega)).trans (le_max_left _ _)⟩
        obtain ⟨C, hC⟩ := hmax (a + d)
        obtain ⟨k, hk⟩ := hesc C
        have hle : Collatz.iter k n ≤ C := by
          by_cases hka : k ≤ a
          · exact hC k (by omega)
          · set m := k - a
            have hk_eq : k = a + (m / d) * d + m % d := by
              have := Nat.div_add_mod m d
              rw [mul_comm] at this; omega
            rw [hk_eq, hper (m / d) (m % d)]
            exact hC (a + m % d) (by have := Nat.mod_lt m hd; omega)
        omega
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd (by simpa [Nat.add_sub_of_le hlt.le] using hab) (haux a (b - a) (by omega))
      · rfl
      · exact absurd (by simpa [Nat.add_sub_of_le hgt.le] using hab.symm) (haux b (a - b) (by omega))
    -- Find `t₀` after which every `Collatz.iter t n > B` (by induction on `B`!)
    have htail_gt : ∀ M : ℕ, ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → M < Collatz.iter t n := by
      intro M
      induction M with
      | zero =>
        refine ⟨0, fun t _ => ?_⟩
        have hpos_all : ∀ k m : ℕ, 1 ≤ m → 0 < Collatz.iter k m := by
          intro k
          induction k with
          | zero => intro m hm; simpa [Collatz.iter] using (by omega : 0 < m)
          | succ k ih =>
            intro m hm
            apply ih
            unfold Collatz.step
            split <;> omega
        exact hpos_all t n hn
      | succ M ih =>
        obtain ⟨t₁, ht₁⟩ := ih
        by_cases hex : ∃ t, Collatz.iter t n = M + 1
        · obtain ⟨tM, htM⟩ := hex
          refine ⟨max t₁ (tM + 1), fun t ht => ?_⟩
          have hgtM := ht₁ t (le_trans (le_max_left _ _) ht)
          have hne : Collatz.iter t n ≠ M + 1 := fun h => by
            have := hinj t tM (h.trans htM.symm)
            have : tM + 1 ≤ t := le_trans (le_max_right _ _) ht
            omega
          omega
        · refine ⟨t₁, fun t ht => ?_⟩
          have hgtM := ht₁ t ht
          have hne : Collatz.iter t n ≠ M + 1 := fun h => hex ⟨t, h⟩
          omega
    obtain ⟨t₀, ht₀⟩ := htail_gt B
    have hex_m : ∃ m : ℕ, ∃ k : ℕ, t₀ ≤ k ∧ Collatz.iter k n = m := ⟨Collatz.iter t₀ n, t₀, le_rfl, rfl⟩
    set m := Nat.find hex_m
    obtain ⟨k, hk_ge, hk_eq⟩ := Nat.find_spec hex_m
    change Collatz.iter k n = m at hk_eq
    have hm_gt : B < m := by rw [← hk_eq]; exact ht₀ k hk_ge
    have hall : ∀ j : ℕ, m ≤ Collatz.iter j m := by
      intro j
      conv_rhs => rw [← hk_eq]
      rw [← iter_add_19a]
      exact Nat.find_min' hex_m ⟨k + j, by omega, rfl⟩
    have hm_pos : 1 ≤ m := by omega
    exact ⟨k, by rw [hk_eq]; exact hm_gt, by rw [hk_eq]; exact hall,
      by rw [hk_eq]; exact (hnot_of_min hm_pos hall).1,
      by rw [hk_eq]; exact (hnot_of_min hm_pos hall).2⟩
  -- Part 3: Membership in both `O(N^{1 - η})` exceptional counts
  have hmem : ∀ {x N : ℕ}, 1 ≤ x → x ≤ N → (∀ j : ℕ, x ≤ Collatz.iter j x) →
      1 ≤ terrasBadCount N ∧ (terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24) ∧
      1 ≤ korecBadCount 4 5 N ∧ (korecBadCount 4 5 N : ℝ) ≤ 8 * (N : ℝ) ^ ((24999 : ℝ) / 25000) := by
    intro x N hx hxN hmin
    have hN : 1 ≤ N := le_trans hx hxN
    obtain ⟨hnt, hnk⟩ := hnot_of_min hx hmin
    have h1 : 1 ≤ terrasBadCount N := by
      unfold terrasBadCount
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx, hxN⟩, hnt⟩⟩
    have h2 : 1 ≤ korecBadCount 4 5 N := by
      unfold korecBadCount
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx, hxN⟩,
        hnk 4 5 (by decide) (by decide)⟩⟩
    exact ⟨h1, (terras_explicit_power_saving hN).1, h2, korec_four_fifths_power_saving hN⟩
  exact ⟨hcyc, hesc, hmem⟩

end Pillar1TerrasKorec

/-! ## Section 2: Pillar 2 — Universal All-Words Two-Circuit Rearrangement Envelopes & Exact Algebraic Reduction -/

section Pillar2TwoCircuitEnvelopes

/-- Cycle numerator `cycleNum w := circuitOffset w`, satisfying `(2^S - 3^K) * x = cycleNum w`
on every closed Collatz cycle `CircuitPath x w x`. -/
abbrev cycleNum (w : List Circuit) : ℕ := circuitOffset w

/-- Weighted non-`A` indicator cocycle on any word `w`:
`wordOtherWeight A w = ∑_{i : w_i ≠ A} 2^{S(w_{< i})} * 3^{K(w_{> i})}`. -/
def wordOtherWeight (A : Circuit) : List Circuit → ℤ
  | [] => 0
  | c :: rest =>
      (if c = A then 0 else (3 : ℤ) ^ circuitOdds rest) +
        (2 : ℤ) ^ (c.rise + c.fall) * wordOtherWeight A rest

private theorem cycleNum_eq_defectZ_add_cutDenZ (w : List Circuit) :
    (cycleNum w : ℤ) = defectZ w + cutDenZ w := by
  have h1 := circuitOffset_add_denom_eq_fallSum w
  unfold cycleNum defectZ cutDenZ
  linarith

private theorem cycleNum_append (u v : List Circuit) :
    cycleNum (u ++ v) = 3 ^ circuitOdds v * cycleNum u + 2 ^ circuitSteps u * cycleNum v := by
  have hZ : (cycleNum (u ++ v) : ℤ) =
      (3 : ℤ) ^ circuitOdds v * (cycleNum u : ℤ) +
      (2 : ℤ) ^ circuitSteps u * (cycleNum v : ℤ) := by
    rw [cycleNum_eq_defectZ_add_cutDenZ, cycleNum_eq_defectZ_add_cutDenZ,
        cycleNum_eq_defectZ_add_cutDenZ, defectZ_append, cutDenZ_append]
    ring
  exact_mod_cast hZ

private theorem odds_replicate_19a (C : Circuit) (n : ℕ) :
    circuitOdds (List.replicate n C) = n * C.rise := by
  induction n with
  | zero => simp [circuitOdds]
  | succ n ih =>
    simp only [List.replicate_succ, circuitOdds, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

private theorem steps_replicate_19a (C : Circuit) (n : ℕ) :
    circuitSteps (List.replicate n C) = n * (C.rise + C.fall) := by
  induction n with
  | zero => simp [circuitSteps]
  | succ n ih =>
    simp only [List.replicate_succ, circuitSteps, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

private theorem perm_odds_steps_19a {w₁ w₂ : List Circuit} (h : w₁.Perm w₂) :
    circuitOdds w₁ = circuitOdds w₂ ∧ circuitSteps w₁ = circuitSteps w₂ ∧
    cutDenZ w₁ = cutDenZ w₂ ∧ cutDen w₁ = cutDen w₂ := by
  have hK : circuitOdds w₁ = circuitOdds w₂ := by
    unfold circuitOdds; exact (h.map Circuit.rise).sum_eq
  have hS : circuitSteps w₁ = circuitSteps w₂ := by
    unfold circuitSteps; exact (h.map (fun c => c.rise + c.fall)).sum_eq
  exact ⟨hK, hS, by unfold cutDenZ; rw [hK, hS], by unfold cutDen; rw [hK, hS]⟩

/-- Geometric weight `∑_{i=0}^{n-1} 2^{i s_C} * 3^{(n-1-i) k_C} ≥ 0` for `n` copies of circuit `C`. -/
private def circuitGeomSum (C : Circuit) : ℕ → ℤ
  | 0 => 0
  | n + 1 => (3 : ℤ) ^ (n * C.rise) + (2 : ℤ) ^ (C.rise + C.fall) * circuitGeomSum C n

private theorem circuitGeomSum_nonneg (C : Circuit) (n : ℕ) : 0 ≤ circuitGeomSum C n := by
  induction n with
  | zero => simp [circuitGeomSum]
  | succ n ih => unfold circuitGeomSum; positivity

private theorem replicate_geom_identities (C : Circuit) (n : ℕ) :
    defectZ (List.replicate n C) = circuitGeomSum C n * defectZ [C] ∧
    cutDenZ (List.replicate n C) = circuitGeomSum C n * cutDenZ [C] ∧
    (cycleNum (List.replicate n C) : ℤ) = circuitGeomSum C n * (cycleNum [C] : ℤ) := by
  induction n with
  | zero =>
    simp [circuitGeomSum, defectZ_nil, cutDenZ, circuitSteps, circuitOdds, cycleNum, circuitOffset]
  | succ n ih =>
    have hrep : List.replicate (n + 1) C = [C] ++ List.replicate n C := rfl
    have hgs : circuitGeomSum C (n + 1) =
        (3 : ℤ) ^ (n * C.rise) + (2 : ℤ) ^ (C.rise + C.fall) * circuitGeomSum C n := rfl
    have hdef : defectZ (List.replicate (n + 1) C) = circuitGeomSum C (n + 1) * defectZ [C] := by
      rw [hrep, defectZ_append, ih.1, odds_replicate_19a, steps_singleton, hgs]
      ring
    have hden : cutDenZ (List.replicate (n + 1) C) = circuitGeomSum C (n + 1) * cutDenZ [C] := by
      rw [hrep, cutDenZ_append, ih.2.1, odds_replicate_19a, steps_singleton, hgs]
      ring
    have hnum : (cycleNum (List.replicate (n + 1) C) : ℤ) =
        circuitGeomSum C (n + 1) * (cycleNum [C] : ℤ) := by
      rw [cycleNum_eq_defectZ_add_cutDenZ, cycleNum_eq_defectZ_add_cutDenZ, hdef, hden]; ring
    exact ⟨hdef, hden, hnum⟩

private theorem cocycleDet_replicate_right (A B : Circuit) (b : ℕ) :
    cocycleDet [A] (List.replicate b B) = circuitGeomSum B b * cocycleDet [A] [B] := by
  unfold cocycleDet
  rw [(replicate_geom_identities B b).1, (replicate_geom_identities B b).2.1]
  ring

private theorem cocycleDet_replicate_left (A B : Circuit) (a : ℕ) :
    cocycleDet (List.replicate a A) [B] = circuitGeomSum A a * cocycleDet [A] [B] := by
  unfold cocycleDet
  rw [(replicate_geom_identities A a).1, (replicate_geom_identities A a).2.1]
  ring

/-- **Pillar 2.1 Flagship — Universal All-Words Two-Circuit Rearrangement Envelope:**
For ANY two circuits `A, B` with `0 ≤ cocycleDet [A] [B]`:
1. Exact adjacent-swap identity:
   `(cycleNum (pref ++ [B, A] ++ suf) : ℤ) - (cycleNum (pref ++ [A, B] ++ suf) : ℤ) = 2^{S(pref)} * 3^{K(suf)} * cocycleDet [A] [B]`.
2. Global all-words envelope: for EVERY `a, b : ℕ` and EVERY word `w` with `a` copies of `A` and
   `b` copies of `B` (`w.Perm (List.replicate a A ++ List.replicate b B)` — ALL `binom(a + b, a)`
   permutations simultaneously!):
   `cycleNum (List.replicate a A ++ List.replicate b B) ≤ cycleNum w` AND
   `cycleNum w ≤ cycleNum (List.replicate b B ++ List.replicate a A)`, with
   `cutDen w = cutDen (List.replicate b B ++ List.replicate a A)`. -/
theorem two_circuit_all_words_num_envelope {A B : Circuit} (hdet : 0 ≤ cocycleDet [A] [B]) :
    (∀ pref suf : List Circuit,
      (cycleNum (pref ++ [B, A] ++ suf) : ℤ) - (cycleNum (pref ++ [A, B] ++ suf) : ℤ) =
        (2 : ℤ) ^ circuitSteps pref * (3 : ℤ) ^ circuitOdds suf * cocycleDet [A] [B]) ∧
    (∀ (a b : ℕ) (w : List Circuit),
      w.Perm (List.replicate a A ++ List.replicate b B) →
      cycleNum (List.replicate a A ++ List.replicate b B) ≤ cycleNum w ∧
      cycleNum w ≤ cycleNum (List.replicate b B ++ List.replicate a A) ∧
      cutDen w = cutDen (List.replicate b B ++ List.replicate a A)) := by
  have hswap : ∀ pref suf : List Circuit,
      (cycleNum (pref ++ [B, A] ++ suf) : ℤ) - (cycleNum (pref ++ [A, B] ++ suf) : ℤ) =
        (2 : ℤ) ^ circuitSteps pref * (3 : ℤ) ^ circuitOdds suf * cocycleDet [A] [B] := by
    intro pref suf
    have hden_eq : cutDenZ (pref ++ [B, A] ++ suf) = cutDenZ (pref ++ [A, B] ++ suf) := by
      unfold cutDenZ
      rw [odds_append, odds_append, odds_append, odds_append,
          steps_append, steps_append, steps_append, steps_append]
      have h1 : circuitOdds [B, A] = circuitOdds [A, B] := by simp [circuitOdds]; omega
      have h2 : circuitSteps [B, A] = circuitSteps [A, B] := by simp [circuitSteps]; omega
      rw [h1, h2]
    rw [cycleNum_eq_defectZ_add_cutDenZ, cycleNum_eq_defectZ_add_cutDenZ, hden_eq]
    have hd := defectZ_adjacent_swap pref suf A B
    linarith
  have henv : ∀ (w : List Circuit) (a b : ℕ),
      w.Perm (List.replicate a A ++ List.replicate b B) →
      cycleNum (List.replicate a A ++ List.replicate b B) ≤ cycleNum w ∧
      cycleNum w ≤ cycleNum (List.replicate b B ++ List.replicate a A) := by
    intro w
    induction w with
    | nil =>
      intro a b hp
      have hlen := hp.length_eq
      simp only [List.length_nil, List.length_append, List.length_replicate] at hlen
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; simp
    | cons c rest ih =>
      intro a b hp
      have hc_mem : c ∈ List.replicate a A ++ List.replicate b B := hp.subset (by simp)
      simp only [List.mem_append, List.mem_replicate] at hc_mem
      rcases hc_mem with ⟨ha_ne, hcA⟩ | ⟨hb_ne, hcB⟩
      · -- Head is `A`, so `a ≥ 1`
        rw [hcA] at hp ⊢
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have hp_rest : rest.Perm (List.replicate a' A ++ List.replicate b B) := by
          have : (A :: rest).Perm (A :: (List.replicate a' A ++ List.replicate b B)) := by
            simpa [List.replicate_succ] using hp
          exact (List.perm_cons A).mp this
        obtain ⟨hlo, hhi⟩ := ih a' b hp_rest
        have hK_eq : circuitOdds rest = circuitOdds (List.replicate a' A ++ List.replicate b B) :=
          (perm_odds_steps_19a hp_rest).1
        have hK_eq2 : circuitOdds rest = circuitOdds (List.replicate b B ++ List.replicate a' A) := by
          rw [hK_eq, odds_append, odds_append, add_comm]
        -- Lower bound: `A :: rest` vs `A :: (A^a' ++ B^b)`
        have hlo' : cycleNum (List.replicate (a' + 1) A ++ List.replicate b B) ≤ cycleNum (A :: rest) := by
          have h1 : List.replicate (a' + 1) A ++ List.replicate b B =
              [A] ++ (List.replicate a' A ++ List.replicate b B) := by simp [List.replicate_succ]
          have h2 : A :: rest = [A] ++ rest := rfl
          rw [h1, h2, cycleNum_append [A], cycleNum_append [A], hK_eq]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlo) _
        -- Upper bound: `A :: rest ≤ A :: (B^b ++ A^a') ≤ B^b ++ A^(a'+1)` via one block swap!
        have hhi1 : cycleNum (A :: rest) ≤
            cycleNum ([A] ++ List.replicate b B ++ List.replicate a' A) := by
          have h1 : A :: rest = [A] ++ rest := rfl
          have h2 : [A] ++ List.replicate b B ++ List.replicate a' A =
              [A] ++ (List.replicate b B ++ List.replicate a' A) := by simp
          rw [h1, h2, cycleNum_append [A], cycleNum_append [A], hK_eq2]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _
        have hhi2 : cycleNum ([A] ++ List.replicate b B ++ List.replicate a' A) ≤
            cycleNum (List.replicate b B ++ List.replicate (a' + 1) A) := by
          have hswap_b := defectZ_block_swap [] [A] (List.replicate b B) (List.replicate a' A)
          simp only [List.nil_append] at hswap_b
          have hgoal_eq : List.replicate b B ++ [A] ++ List.replicate a' A =
              List.replicate b B ++ List.replicate (a' + 1) A := by
            simp [List.replicate_succ]
          rw [hgoal_eq, cocycleDet_replicate_right] at hswap_b
          have hden_eq : cutDenZ (List.replicate b B ++ List.replicate (a' + 1) A) =
              cutDenZ ([A] ++ List.replicate b B ++ List.replicate a' A) := by
            have hperm : (List.replicate b B ++ List.replicate (a' + 1) A).Perm
                ([A] ++ List.replicate b B ++ List.replicate a' A) := by
              rw [← hgoal_eq]
              exact (List.perm_append_comm.append_right _)
            exact (perm_odds_steps_19a hperm).2.2.1
          have hZ : (cycleNum ([A] ++ List.replicate b B ++ List.replicate a' A) : ℤ) ≤
              (cycleNum (List.replicate b B ++ List.replicate (a' + 1) A) : ℤ) := by
            rw [cycleNum_eq_defectZ_add_cutDenZ, cycleNum_eq_defectZ_add_cutDenZ, hden_eq]
            have hnn : 0 ≤ (2 : ℤ) ^ circuitSteps [] * (3 : ℤ) ^ circuitOdds (List.replicate a' A) *
                (circuitGeomSum B b * cocycleDet [A] [B]) :=
              mul_nonneg (by positivity) (mul_nonneg (circuitGeomSum_nonneg B b) hdet)
            linarith
          exact_mod_cast hZ
        exact ⟨hlo', hhi1.trans hhi2⟩
      · -- Head is `B`, so `b ≥ 1`
        rw [hcB] at hp ⊢
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have hp_rest : rest.Perm (List.replicate a A ++ List.replicate b' B) := by
          have h1 : (List.replicate a A ++ List.replicate (b' + 1) B).Perm
              (B :: (List.replicate a A ++ List.replicate b' B)) := by
            have h2 : List.replicate a A ++ List.replicate (b' + 1) B =
                List.replicate a A ++ (B :: List.replicate b' B) := by simp [List.replicate_succ]
            rw [h2]
            exact List.perm_middle
          exact (List.perm_cons B).mp (hp.trans h1)
        obtain ⟨hlo, hhi⟩ := ih a b' hp_rest
        have hK_eq : circuitOdds rest = circuitOdds (List.replicate a A ++ List.replicate b' B) :=
          (perm_odds_steps_19a hp_rest).1
        have hK_eq2 : circuitOdds rest = circuitOdds (List.replicate b' B ++ List.replicate a A) := by
          rw [hK_eq, odds_append, odds_append, add_comm]
        -- Upper bound: `B :: rest` vs `B :: (B^b' ++ A^a)`
        have hhi' : cycleNum (B :: rest) ≤ cycleNum (List.replicate (b' + 1) B ++ List.replicate a A) := by
          have h1 : List.replicate (b' + 1) B ++ List.replicate a A =
              [B] ++ (List.replicate b' B ++ List.replicate a A) := by simp [List.replicate_succ]
          have h2 : B :: rest = [B] ++ rest := rfl
          rw [h1, h2, cycleNum_append [B], cycleNum_append [B], hK_eq2]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _
        -- Lower bound: `A^a ++ B^(b'+1) ≤ B :: (A^a ++ B^b') ≤ B :: rest` via one block swap!
        have hlo1 : cycleNum (List.replicate a A ++ List.replicate (b' + 1) B) ≤
            cycleNum ([B] ++ List.replicate a A ++ List.replicate b' B) := by
          have hswap_a := defectZ_block_swap [] (List.replicate a A) [B] (List.replicate b' B)
          simp only [List.nil_append] at hswap_a
          have hgoal_eq : List.replicate a A ++ [B] ++ List.replicate b' B =
              List.replicate a A ++ List.replicate (b' + 1) B := by
            simp [List.replicate_succ]
          rw [hgoal_eq, cocycleDet_replicate_left] at hswap_a
          have hden_eq : cutDenZ ([B] ++ List.replicate a A ++ List.replicate b' B) =
              cutDenZ (List.replicate a A ++ List.replicate (b' + 1) B) := by
            have hperm : ([B] ++ List.replicate a A ++ List.replicate b' B).Perm
                (List.replicate a A ++ List.replicate (b' + 1) B) := by
              rw [← hgoal_eq]
              exact (List.perm_append_comm.append_right _)
            exact (perm_odds_steps_19a hperm).2.2.1
          have hZ : (cycleNum (List.replicate a A ++ List.replicate (b' + 1) B) : ℤ) ≤
              (cycleNum ([B] ++ List.replicate a A ++ List.replicate b' B) : ℤ) := by
            rw [cycleNum_eq_defectZ_add_cutDenZ, cycleNum_eq_defectZ_add_cutDenZ, hden_eq]
            have hnn : 0 ≤ (2 : ℤ) ^ circuitSteps [] * (3 : ℤ) ^ circuitOdds (List.replicate b' B) *
                (circuitGeomSum A a * cocycleDet [A] [B]) :=
              mul_nonneg (by positivity) (mul_nonneg (circuitGeomSum_nonneg A a) hdet)
            linarith
          exact_mod_cast hZ
        have hlo2 : cycleNum ([B] ++ List.replicate a A ++ List.replicate b' B) ≤
            cycleNum (B :: rest) := by
          have h1 : B :: rest = [B] ++ rest := rfl
          have h2 : [B] ++ List.replicate a A ++ List.replicate b' B =
              [B] ++ (List.replicate a A ++ List.replicate b' B) := by simp
          rw [h1, h2, cycleNum_append [B], cycleNum_append [B], hK_eq]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlo) _
        exact ⟨hlo1.trans hlo2, hhi'⟩
  refine ⟨hswap, ?_⟩
  intro a b w hp
  obtain ⟨hlo, hhi⟩ := henv w a b hp
  have hden : cutDen w = cutDen (List.replicate b B ++ List.replicate a A) :=
    (perm_odds_steps_19a (hp.trans List.perm_append_comm)).2.2.2
  exact ⟨hlo, hhi, hden⟩

/-- **Pillar 2.2a Flagship — Universal All-Words Two-Circuit Bilinear-Cocycle Identity:**
For ANY two circuits `A, B` and EVERY word `w ∈ {A, B}^m` (`TwoCircuitWord A B w` — ALL `2^m`
words, not restricted to Christoffel or `t`-swaps!):
1. `cutDenZ [A] * cycleNum w = cycleNum [A] * cutDenZ w - cocycleDet [A] [B] * wordOtherWeight A w`,
2. `cutDenZ [A] * cutDenZ [B] * cycleNum w = cycleNum [A] * cutDenZ [B] * cutDenZ w - cocycleDet [A] [B] * (cutDenZ [B] * wordOtherWeight A w)`,
3. `cutDenZ [B] * cycleNum w = cycleNum [B] * cutDenZ w + cocycleDet [A] [B] * wordOtherWeight B w`. -/
theorem two_circuit_all_words_cocycle_identity (A B : Circuit) {w : List Circuit}
    (hw : TwoCircuitWord A B w) :
    cutDenZ [A] * (cycleNum w : ℤ) =
      (cycleNum [A] : ℤ) * cutDenZ w - cocycleDet [A] [B] * wordOtherWeight A w ∧
    cutDenZ [A] * cutDenZ [B] * (cycleNum w : ℤ) =
      (cycleNum [A] : ℤ) * cutDenZ [B] * cutDenZ w -
        cocycleDet [A] [B] * (cutDenZ [B] * wordOtherWeight A w) ∧
    cutDenZ [B] * (cycleNum w : ℤ) =
      (cycleNum [B] : ℤ) * cutDenZ w + cocycleDet [A] [B] * wordOtherWeight B w := by
  have hcore : ∀ (X Y : Circuit) (u : List Circuit), TwoCircuitWord X Y u →
      cutDenZ [X] * (cycleNum u : ℤ) =
        (cycleNum [X] : ℤ) * cutDenZ u - cocycleDet [X] [Y] * wordOtherWeight X u := by
    intro X Y u hu
    induction u with
    | nil =>
      simp [cycleNum, circuitOffset, cutDenZ, circuitSteps, circuitOdds, wordOtherWeight]
    | cons c rest ih =>
      have hc : c = X ∨ c = Y := hu c (by simp)
      have hrest := ih (fun d hd => hu d (by simp [hd]))
      have hsplit_num : (cycleNum (c :: rest) : ℤ) =
          (3 : ℤ) ^ circuitOdds rest * (cycleNum [c] : ℤ) +
          (2 : ℤ) ^ (c.rise + c.fall) * (cycleNum rest : ℤ) := by
        have : c :: rest = [c] ++ rest := rfl
        rw [this, cycleNum_append, steps_singleton]
        push_cast; ring
      have hsplit_den : cutDenZ (c :: rest) =
          (3 : ℤ) ^ circuitOdds rest * cutDenZ [c] +
          (2 : ℤ) ^ (c.rise + c.fall) * cutDenZ rest := by
        have : c :: rest = [c] ++ rest := rfl
        rw [this, cutDenZ_append, steps_singleton]
      have hdet_eq : cocycleDet [X] [Y] =
          (cycleNum [X] : ℤ) * cutDenZ [Y] - (cycleNum [Y] : ℤ) * cutDenZ [X] := by
        unfold cocycleDet
        rw [cycleNum_eq_defectZ_add_cutDenZ [X], cycleNum_eq_defectZ_add_cutDenZ [Y]]
        ring
      rw [hsplit_num, hsplit_den]
      unfold wordOtherWeight
      rcases hc with hcX | hcY
      · rw [hcX]
        simp only [↓reduceIte, zero_add]
        linear_combination (2 : ℤ) ^ (X.rise + X.fall) * hrest
      · rw [hcY]
        by_cases hYX : Y = X
        · rw [hYX] at hrest ⊢
          simp only [↓reduceIte, zero_add]
          linear_combination (2 : ℤ) ^ (X.rise + X.fall) * hrest
        · simp only [hYX, ↓reduceIte]
          linear_combination (2 : ℤ) ^ (Y.rise + Y.fall) * hrest +
            (3 : ℤ) ^ circuitOdds rest * hdet_eq
  have h1 := hcore A B w hw
  have hw_sym : TwoCircuitWord B A w := fun c hc => (hw c hc).symm
  have h3 := hcore B A w hw_sym
  rw [cocycleDet_skew] at h3
  refine ⟨h1, ?_, ?_⟩
  · linear_combination cutDenZ [B] * h1
  · linear_combination h3

/-- **Pillar 2.2b Flagship — All-Words Smooth-Determinant Divisibility Obstruction:**
Whenever `w ∈ {A, B}^m` forms a closed Collatz cycle `CircuitPath x w x` (`w ≠ []`) and
`|cocycleDet [A] [B]|` is `{2, 3}`-smooth (`oddCoprime3 (cocycleDet [A] [B]).natAbs = 1`),
`cutDen w` MUST divide BOTH `wordOtherWeight A w` AND `wordOtherWeight B w` for ALL
`binom(a + b, a)` words!
Verified concretely on both flat `{⟨2, 1⟩, ⟨1, 1⟩}` (`Δ = +6`) and non-flat `{⟨4, 2⟩, ⟨3, 2⟩}`
(`Δ = +648`). -/
theorem two_circuit_smooth_det_all_words_divisibility :
    (∀ {A B : Circuit} {x : ℕ} {w : List Circuit},
      TwoCircuitWord A B w → w ≠ [] → CircuitPath x w x →
      oddCoprime3 (cocycleDet [A] [B]).natAbs = 1 →
      ((cutDen w : ℤ) ∣ wordOtherWeight A w) ∧ ((cutDen w : ℤ) ∣ wordOtherWeight B w)) ∧
    oddCoprime3 (cocycleDet [⟨2, 1⟩] [⟨1, 1⟩]).natAbs = 1 ∧
    oddCoprime3 (cocycleDet [⟨4, 2⟩] [⟨3, 2⟩]).natAbs = 1 := by
  have hmain : ∀ {A B : Circuit} {x : ℕ} {w : List Circuit},
      TwoCircuitWord A B w → w ≠ [] → CircuitPath x w x →
      oddCoprime3 (cocycleDet [A] [B]).natAbs = 1 →
      ((cutDen w : ℤ) ∣ wordOtherWeight A w) ∧ ((cutDen w : ℤ) ∣ wordOtherWeight B w) := by
    intro A B x w hw hne hp hsmooth
    have hlt := closed_path_sign hp hne
    have hK_pos : 0 < circuitOdds w := (List.length_pos_iff.mpr hne).trans_le hp.count_bounds.1
    have hS_pos : 0 < circuitSteps w := by
      have : 1 ≤ 3 ^ circuitOdds w := Nat.one_le_pow _ _ (by decide)
      by_contra h0; have : circuitSteps w = 0 := by omega
      rw [this, pow_zero] at hlt; omega
    have hcut_eq : (cutDen w : ℤ) = cutDenZ w := by
      unfold cutDen cutDenZ
      exact_mod_cast Nat.cast_sub hlt.le
    have hfund : (cutDen w : ℤ) * (x : ℤ) = (cycleNum w : ℤ) := by
      have hf := hp.fundamental
      unfold cutDen cycleNum; exact_mod_cast hf
    have hdvd_num : (cutDen w : ℤ) ∣ (cycleNum w : ℤ) := ⟨(x : ℤ), hfund.symm⟩
    have hc2 : Nat.Coprime (cutDen w) 2 := by
      have hodd : cutDen w % 2 = 1 := by
        unfold cutDen
        have h2 : (2 ^ circuitSteps w) % 2 = 0 := by
          obtain ⟨s', hs'⟩ : ∃ s', circuitSteps w = s' + 1 := ⟨circuitSteps w - 1, by omega⟩
          rw [hs', pow_succ']; exact Nat.mul_mod_right 2 _
        have h3 : (3 ^ circuitOdds w) % 2 = 1 := by
          clear hlt hS_pos hcut_eq hfund hdvd_num h2 hK_pos
          induction circuitOdds w with
          | zero => rfl
          | succ k ih => rw [pow_succ', Nat.mul_mod, ih]
        omega
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm
    have hc3 : Nat.Coprime (cutDen w) 3 := by
      have hnd3 : ¬ 3 ∣ cutDen w := by
        intro h3
        have h3K : 3 ∣ 3 ^ circuitOdds w := dvd_pow_self 3 (by omega)
        have h2S : 3 ∣ 2 ^ circuitSteps w := by
          have : 2 ^ circuitSteps w = cutDen w + 3 ^ circuitOdds w := by
            unfold cutDen; exact (Nat.sub_add_cancel hlt.le).symm
          rw [this]; exact dvd_add h3 h3K
        have hcop : Nat.Coprime 3 (2 ^ circuitSteps w) :=
          (by decide : Nat.Coprime 3 2).pow_right _
        exact (Nat.Prime.not_dvd_one Nat.prime_three) (hcop.dvd_of_dvd_mul_left (by simpa using h2S))
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3 |>.symm
    obtain ⟨a, b, hab⟩ := oddCoprime3_decomp (cocycleDet [A] [B]).natAbs
    rw [hsmooth, mul_one] at hab
    have hcop_det : Nat.Coprime (cutDen w) (cocycleDet [A] [B]).natAbs := by
      rw [hab]
      exact (hc2.pow_right a).mul_right (hc3.pow_right b)
    have hcancel : ∀ W : ℤ, (cutDen w : ℤ) ∣ cocycleDet [A] [B] * W → (cutDen w : ℤ) ∣ W := by
      intro W hdvd
      have hdvd_nat : cutDen w ∣ (cocycleDet [A] [B]).natAbs * W.natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natCast_dvd.mp hdvd
      exact Int.natCast_dvd.mpr (hcop_det.dvd_of_dvd_mul_left hdvd_nat)
    obtain ⟨hidA, _, hidB⟩ := two_circuit_all_words_cocycle_identity A B hw
    have hdvd_A : (cutDen w : ℤ) ∣ cocycleDet [A] [B] * wordOtherWeight A w := by
      have heq : cocycleDet [A] [B] * wordOtherWeight A w =
          (cycleNum [A] : ℤ) * (cutDen w : ℤ) - cutDenZ [A] * (cycleNum w : ℤ) := by
        rw [hcut_eq]; linarith
      rw [heq]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd_num _)
    have hdvd_B : (cutDen w : ℤ) ∣ cocycleDet [A] [B] * wordOtherWeight B w := by
      have heq : cocycleDet [A] [B] * wordOtherWeight B w =
          cutDenZ [B] * (cycleNum w : ℤ) - (cycleNum [B] : ℤ) * (cutDen w : ℤ) := by
        rw [hcut_eq]; linarith
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd_num _) (dvd_mul_left _ _)
    exact ⟨hcancel _ hdvd_A, hcancel _ hdvd_B⟩
  refine ⟨hmain, ?_, ?_⟩
  · have h6 : (cocycleDet [⟨2, 1⟩] [⟨1, 1⟩]).natAbs = 2 ^ 1 * 3 ^ 1 * 1 := by
      unfold cocycleDet defectZ cutDenZ circuitFallSum circuitSteps circuitOdds; decide
    rw [h6, oddCoprime3_mul_two_three_pow, oddCoprime3_one]
  · have h648 : (cocycleDet [⟨4, 2⟩] [⟨3, 2⟩]).natAbs = 2 ^ 3 * 3 ^ 4 * 1 := by
      unfold cocycleDet defectZ cutDenZ circuitFallSum circuitSteps circuitOdds; decide
    rw [h648, oddCoprime3_mul_two_three_pow, oddCoprime3_one]

/-- **Pillar 2.3a Flagship — Unconditional All-Words Exclusion from Rearrangement Envelope:**
For ANY two circuits `A, B` with `0 ≤ cocycleDet [A] [B]` and ANY counts `a, b : ℕ`:
if `cycleNum (B^b ++ A^a) < 6,174,023,680 * cutDen (B^b ++ A^a)`, then NO word `w` with `a`
copies of `A` and `b` copies of `B` (out of ALL `binom(a + b, a)` permutations simultaneously!)
can form a nontrivial Collatz cycle! -/
theorem two_circuit_all_words_excluded_of_envelope {A B : Circuit}
    (hdet : 0 ≤ cocycleDet [A] [B]) {a b : ℕ}
    (henv : cycleNum (List.replicate b B ++ List.replicate a A) <
      6174023680 * cutDen (List.replicate b B ++ List.replicate a A))
    {w : List Circuit} (hp : w.Perm (List.replicate a A ++ List.replicate b B))
    {x : ℕ} (p : CircuitPath x w x) (hne : w ≠ []) :
    x = 1 := by
  by_contra nx
  have hx_mem : x ∈ circuitValleys x w := by
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [circuitValleys]
  have hx_ge : 6174023680 ≤ x := universal_min_valley_ge_6174023680 p hne nx x hx_mem
  obtain ⟨_, hle, hden⟩ := (two_circuit_all_words_num_envelope hdet).2 a b w hp
  have hfund : cutDen w * x = cycleNum w := p.fundamental
  have hmul : 6174023680 * cutDen w ≤ cycleNum w := by
    rw [← hfund, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hx_ge
  rw [hden] at hmul
  omega

private theorem cutDen_cast_eq_cutDenZ_19a {w : List Circuit} (hpos : 0 < cutDenZ w) :
    (cutDen w : ℤ) = cutDenZ w := by
  unfold cutDenZ at hpos ⊢
  have hleZ : (3 : ℤ) ^ circuitOdds w ≤ (2 : ℤ) ^ circuitSteps w := by linarith only [hpos]
  have hle : 3 ^ circuitOdds w ≤ 2 ^ circuitSteps w := by exact_mod_cast hleZ
  unfold cutDen
  rw [Nat.cast_sub hle]
  push_cast
  rfl

/-- **Pillar 2.3b Flagship — Unconditional All-Words Exclusions on Concrete Infinite Families:**
Instantiates `two_circuit_all_words_excluded_of_envelope` on BOTH flat and non-flat mixed-sign
smooth pairs across ALL `binom(a + b, a)` permutations simultaneously:
1. Flat `{⟨2, 1⟩, ⟨1, 1⟩}` (`Δ = +6`):
   - `a = 1` and ALL `b ≥ 1`;
   - ALL `1 ≤ a ≤ 170` and ALL `b` with `2 * 9 ^ a * 3 ^ b ≤ 8 ^ a * 4 ^ b`.
2. Non-flat smooth `{⟨4, 2⟩, ⟨3, 2⟩}` (`Δ = +648`):
   - `a = 1` and ALL `b ≥ 1`;
   - ALL `1 ≤ a ≤ 84` and ALL `b` with `2 * 81 ^ a * 27 ^ b ≤ 64 ^ a * 32 ^ b`. -/
theorem two_circuit_all_words_concrete_infinite_families :
    (∀ b : ℕ, 1 ≤ b → ∀ w : List Circuit,
      w.Perm (List.replicate 1 ⟨2, 1⟩ ++ List.replicate b ⟨1, 1⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1) ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ 170 → 2 * 9 ^ a * 3 ^ b ≤ 8 ^ a * 4 ^ b →
      ∀ w : List Circuit, w.Perm (List.replicate a ⟨2, 1⟩ ++ List.replicate b ⟨1, 1⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1) ∧
    (∀ b : ℕ, 1 ≤ b → ∀ w : List Circuit,
      w.Perm (List.replicate 1 ⟨4, 2⟩ ++ List.replicate b ⟨3, 2⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1) ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ 84 → 2 * 81 ^ a * 27 ^ b ≤ 64 ^ a * 32 ^ b →
      ∀ w : List Circuit, w.Perm (List.replicate a ⟨4, 2⟩ ++ List.replicate b ⟨3, 2⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1) := by
  -- Flat `{⟨2, 1⟩, ⟨1, 1⟩}` formulas
  have hdet_flat : 0 ≤ cocycleDet [⟨2, 1⟩] [⟨1, 1⟩] := by
    unfold cocycleDet defectZ cutDenZ circuitFallSum circuitSteps circuitOdds; decide
  have hflat_max : ∀ a b : ℕ,
      (cycleNum (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) : ℤ) =
        (4 : ℤ) ^ b * (6 * (9 : ℤ) ^ a - 5 * (8 : ℤ) ^ a) - (3 : ℤ) ^ b * (9 : ℤ) ^ a ∧
      cutDenZ (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) =
        (4 : ℤ) ^ b * (8 : ℤ) ^ a - (3 : ℤ) ^ b * (9 : ℤ) ^ a := by
    intro a b
    have hK : circuitOdds (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) = b + 2 * a := by
      rw [odds_append, odds_replicate_19a, odds_replicate_19a]; ring
    have hS : circuitSteps (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) = 2 * b + 3 * a := by
      rw [steps_append, steps_replicate_19a, steps_replicate_19a]; ring
    have hden : cutDenZ (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) =
        (4 : ℤ) ^ b * (8 : ℤ) ^ a - (3 : ℤ) ^ b * (9 : ℤ) ^ a := by
      unfold cutDenZ; rw [hK, hS, pow_add, pow_add, pow_mul, pow_mul, pow_mul]; norm_num
    have hrepA : (cycleNum (List.replicate a ⟨2, 1⟩) : ℤ) = 5 * ((9 : ℤ) ^ a - (8 : ℤ) ^ a) := by
      have h1 := (replicate_geom_identities ⟨2, 1⟩ a).2.1
      have h2 := (replicate_geom_identities ⟨2, 1⟩ a).2.2
      have hdA : cutDenZ [⟨2, 1⟩] = -1 := by unfold cutDenZ circuitSteps circuitOdds; decide
      have hrA : (cycleNum [⟨2, 1⟩] : ℤ) = 5 := by unfold cycleNum circuitOffset; decide
      have hdenA : cutDenZ (List.replicate a ⟨2, 1⟩) = (8 : ℤ) ^ a - (9 : ℤ) ^ a := by
        unfold cutDenZ; rw [odds_replicate_19a, steps_replicate_19a]; dsimp only
        rw [mul_comm a 3, mul_comm a 2, pow_mul, pow_mul]; norm_num
      rw [hdA] at h1; rw [hrA] at h2; linarith
    have hrepB : (cycleNum (List.replicate b ⟨1, 1⟩) : ℤ) = (4 : ℤ) ^ b - (3 : ℤ) ^ b := by
      have h1 := (replicate_geom_identities ⟨1, 1⟩ b).2.1
      have h2 := (replicate_geom_identities ⟨1, 1⟩ b).2.2
      have hdB : cutDenZ [⟨1, 1⟩] = 1 := by unfold cutDenZ circuitSteps circuitOdds; decide
      have hrB : (cycleNum [⟨1, 1⟩] : ℤ) = 1 := by unfold cycleNum circuitOffset; decide
      have hdenB : cutDenZ (List.replicate b ⟨1, 1⟩) = (4 : ℤ) ^ b - (3 : ℤ) ^ b := by
        unfold cutDenZ; rw [odds_replicate_19a, steps_replicate_19a]; dsimp only
        rw [mul_comm b 2, pow_mul]; norm_num
      rw [hdB] at h1; rw [hrB] at h2; linarith
    have hnum : (cycleNum (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) : ℤ) =
        (4 : ℤ) ^ b * (6 * (9 : ℤ) ^ a - 5 * (8 : ℤ) ^ a) - (3 : ℤ) ^ b * (9 : ℤ) ^ a := by
      have hcast : (cycleNum (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) : ℤ) =
          (3 : ℤ) ^ circuitOdds (List.replicate a ⟨2, 1⟩) * (cycleNum (List.replicate b ⟨1, 1⟩) : ℤ) +
          (2 : ℤ) ^ circuitSteps (List.replicate b ⟨1, 1⟩) * (cycleNum (List.replicate a ⟨2, 1⟩) : ℤ) := by
        exact_mod_cast cycleNum_append (List.replicate b ⟨1, 1⟩) (List.replicate a ⟨2, 1⟩)
      rw [hcast, odds_replicate_19a, steps_replicate_19a, hrepA, hrepB]; dsimp only
      rw [mul_comm a 2, mul_comm b 2, pow_mul, pow_mul]
      norm_num; ring
    exact ⟨hnum, hden⟩
  -- Flat Part 1: `a = 1`, ALL `b ≥ 1`
  have hflat1 : ∀ b : ℕ, 1 ≤ b → ∀ w : List Circuit,
      w.Perm (List.replicate 1 ⟨2, 1⟩ ++ List.replicate b ⟨1, 1⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1 := by
    intro b hb w hp x p hne
    apply two_circuit_all_words_excluded_of_envelope hdet_flat ?_ hp p hne
    obtain ⟨hnum, hden⟩ := hflat_max 1 b
    have h34 : 36 * (3 : ℤ) ^ b ≤ 27 * (4 : ℤ) ^ b := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hle : (3 : ℤ) ^ b' ≤ (4 : ℤ) ^ b' := pow_le_pow_left₀ (by norm_num) (by norm_num) b'
      rw [pow_succ', pow_succ']; linarith
    have hD_pos : (0 : ℤ) < cutDenZ (List.replicate b ⟨1, 1⟩ ++ List.replicate 1 ⟨2, 1⟩) := by
      rw [hden]; have : (0 : ℤ) < (4 : ℤ) ^ b := by positivity
      norm_num at h34 ⊢; linarith
    have hcut_eq : (cutDen (List.replicate b ⟨1, 1⟩ ++ List.replicate 1 ⟨2, 1⟩) : ℤ) =
        cutDenZ (List.replicate b ⟨1, 1⟩ ++ List.replicate 1 ⟨2, 1⟩) :=
      cutDen_cast_eq_cutDenZ_19a hD_pos
    have hZ : (cycleNum (List.replicate b ⟨1, 1⟩ ++ List.replicate 1 ⟨2, 1⟩) : ℤ) <
        6174023680 * (cutDen (List.replicate b ⟨1, 1⟩ ++ List.replicate 1 ⟨2, 1⟩) : ℤ) := by
      rw [hcut_eq, hnum, hden]
      have h4pos : (0 : ℤ) < (4 : ℤ) ^ b := by positivity
      have h3pos : (0 : ℤ) < (3 : ℤ) ^ b := by positivity
      norm_num at h34 ⊢; linarith
    exact_mod_cast hZ
  -- Flat Part 2: `1 ≤ a ≤ 170`, `2 * 9^a * 3^b ≤ 8^a * 4^b`
  have hflat170 : ∀ a b : ℕ, 1 ≤ a → a ≤ 170 → 2 * 9 ^ a * 3 ^ b ≤ 8 ^ a * 4 ^ b →
      ∀ w : List Circuit, w.Perm (List.replicate a ⟨2, 1⟩ ++ List.replicate b ⟨1, 1⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1 := by
    intro a b ha ha170 hsep w hp x p hne
    apply two_circuit_all_words_excluded_of_envelope hdet_flat ?_ hp p hne
    obtain ⟨hnum, hden⟩ := hflat_max a b
    have hcert : 12 * 9 ^ 170 < 6174023679 * 8 ^ 170 := by decide +kernel
    have ha_ratio : 12 * 9 ^ a < 6174023679 * 8 ^ a := by
      have h1 : 9 ^ a * 8 ^ (170 - a) ≤ 9 ^ 170 := by
        calc 9 ^ a * 8 ^ (170 - a) ≤ 9 ^ a * 9 ^ (170 - a) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
          _ = 9 ^ 170 := by rw [← pow_add, Nat.add_sub_of_le ha170]
      have h2 : (12 * 9 ^ a) * 8 ^ (170 - a) < (6174023679 * 8 ^ a) * 8 ^ (170 - a) := by
        calc (12 * 9 ^ a) * 8 ^ (170 - a) = 12 * (9 ^ a * 8 ^ (170 - a)) := by ring
          _ ≤ 12 * 9 ^ 170 := Nat.mul_le_mul_left 12 h1
          _ < 6174023679 * 8 ^ 170 := hcert
          _ = 6174023679 * (8 ^ a * 8 ^ (170 - a)) := by rw [← pow_add, Nat.add_sub_of_le ha170]
          _ = (6174023679 * 8 ^ a) * 8 ^ (170 - a) := by ring
      exact Nat.lt_of_mul_lt_mul_right h2
    have hsepZ : 2 * ((3 : ℤ) ^ b * (9 : ℤ) ^ a) ≤ (4 : ℤ) ^ b * (8 : ℤ) ^ a := by
      have : 2 * (9 ^ a * 3 ^ b) ≤ 8 ^ a * 4 ^ b := by linarith
      exact_mod_cast (by linarith : 2 * (3 ^ b * 9 ^ a) ≤ 4 ^ b * 8 ^ a)
    have hD_pos : (0 : ℤ) < cutDenZ (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) := by
      rw [hden]; have : (0 : ℤ) < (3 : ℤ) ^ b * (9 : ℤ) ^ a := by positivity
      linarith
    have hcut_eq : (cutDen (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) : ℤ) =
        cutDenZ (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) :=
      cutDen_cast_eq_cutDenZ_19a hD_pos
    have ha_ratioZ : 12 * (9 : ℤ) ^ a < 6174023679 * (8 : ℤ) ^ a := by exact_mod_cast ha_ratio
    have hZ : (cycleNum (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) : ℤ) <
        6174023680 * (cutDen (List.replicate b ⟨1, 1⟩ ++ List.replicate a ⟨2, 1⟩) : ℤ) := by
      rw [hcut_eq, hnum, hden]
      have h4pos : (0 : ℤ) < (4 : ℤ) ^ b := by positivity
      have h8pos : (0 : ℤ) < (8 : ℤ) ^ a := by positivity
      have h3pos : (0 : ℤ) < (3 : ℤ) ^ b * (9 : ℤ) ^ a := by positivity
      have hmul : (4 : ℤ) ^ b * (12 * (9 : ℤ) ^ a) < (4 : ℤ) ^ b * (6174023679 * (8 : ℤ) ^ a) :=
        mul_lt_mul_of_pos_left ha_ratioZ h4pos
      linarith
    exact_mod_cast hZ
  -- Non-flat `{⟨4, 2⟩, ⟨3, 2⟩}` formulas
  have hdet_nf : 0 ≤ cocycleDet [⟨4, 2⟩] [⟨3, 2⟩] := by
    unfold cocycleDet defectZ cutDenZ circuitFallSum circuitSteps circuitOdds; decide
  have hnf_max : ∀ a b : ℕ,
      85 * (cycleNum (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ) =
        323 * (81 : ℤ) ^ a * ((32 : ℤ) ^ b - (27 : ℤ) ^ b) +
        325 * (32 : ℤ) ^ b * ((81 : ℤ) ^ a - (64 : ℤ) ^ a) ∧
      cutDenZ (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) =
        (32 : ℤ) ^ b * (64 : ℤ) ^ a - (27 : ℤ) ^ b * (81 : ℤ) ^ a := by
    intro a b
    have hK : circuitOdds (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) = 3 * b + 4 * a := by
      rw [odds_append, odds_replicate_19a, odds_replicate_19a]; ring
    have hS : circuitSteps (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) = 5 * b + 6 * a := by
      rw [steps_append, steps_replicate_19a, steps_replicate_19a]; ring
    have hden : cutDenZ (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) =
        (32 : ℤ) ^ b * (64 : ℤ) ^ a - (27 : ℤ) ^ b * (81 : ℤ) ^ a := by
      unfold cutDenZ; rw [hK, hS, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]; norm_num
    have hrepA : 17 * (cycleNum (List.replicate a ⟨4, 2⟩) : ℤ) = 65 * ((81 : ℤ) ^ a - (64 : ℤ) ^ a) := by
      have h1 := (replicate_geom_identities ⟨4, 2⟩ a).2.1
      have h2 := (replicate_geom_identities ⟨4, 2⟩ a).2.2
      have hdA : cutDenZ [⟨4, 2⟩] = -17 := by unfold cutDenZ circuitSteps circuitOdds; decide
      have hrA : (cycleNum [⟨4, 2⟩] : ℤ) = 65 := by unfold cycleNum circuitOffset; decide
      have hdenA : cutDenZ (List.replicate a ⟨4, 2⟩) = (64 : ℤ) ^ a - (81 : ℤ) ^ a := by
        unfold cutDenZ; rw [odds_replicate_19a, steps_replicate_19a]; dsimp only
        rw [mul_comm a 6, mul_comm a 4, pow_mul, pow_mul]; norm_num
      rw [hdA] at h1; rw [hrA] at h2; linarith
    have hrepB : 5 * (cycleNum (List.replicate b ⟨3, 2⟩) : ℤ) = 19 * ((32 : ℤ) ^ b - (27 : ℤ) ^ b) := by
      have h1 := (replicate_geom_identities ⟨3, 2⟩ b).2.1
      have h2 := (replicate_geom_identities ⟨3, 2⟩ b).2.2
      have hdB : cutDenZ [⟨3, 2⟩] = 5 := by unfold cutDenZ circuitSteps circuitOdds; decide
      have hrB : (cycleNum [⟨3, 2⟩] : ℤ) = 19 := by unfold cycleNum circuitOffset; decide
      have hdenB : cutDenZ (List.replicate b ⟨3, 2⟩) = (32 : ℤ) ^ b - (27 : ℤ) ^ b := by
        unfold cutDenZ; rw [odds_replicate_19a, steps_replicate_19a]; dsimp only
        rw [mul_comm b 5, mul_comm b 3, pow_mul, pow_mul]; norm_num
      rw [hdB] at h1; rw [hrB] at h2; linarith
    have hnum : 85 * (cycleNum (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ) =
        323 * (81 : ℤ) ^ a * ((32 : ℤ) ^ b - (27 : ℤ) ^ b) +
        325 * (32 : ℤ) ^ b * ((81 : ℤ) ^ a - (64 : ℤ) ^ a) := by
      have hcast : (cycleNum (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ) =
          (3 : ℤ) ^ circuitOdds (List.replicate a ⟨4, 2⟩) * (cycleNum (List.replicate b ⟨3, 2⟩) : ℤ) +
          (2 : ℤ) ^ circuitSteps (List.replicate b ⟨3, 2⟩) * (cycleNum (List.replicate a ⟨4, 2⟩) : ℤ) := by
        exact_mod_cast cycleNum_append (List.replicate b ⟨3, 2⟩) (List.replicate a ⟨4, 2⟩)
      rw [hcast, odds_replicate_19a, steps_replicate_19a]; dsimp only
      rw [mul_comm a 4, mul_comm b 5, pow_mul, pow_mul]
      norm_num
      linear_combination 17 * (81 : ℤ) ^ a * hrepB + 5 * (32 : ℤ) ^ b * hrepA
    exact ⟨hnum, hden⟩
  -- Non-flat Part 1: `a = 1`, ALL `b ≥ 1`
  have hnf1 : ∀ b : ℕ, 1 ≤ b → ∀ w : List Circuit,
      w.Perm (List.replicate 1 ⟨4, 2⟩ ++ List.replicate b ⟨3, 2⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1 := by
    intro b hb w hp x p hne
    by_cases hb1 : b = 1
    · -- At `a = 1, b = 1`: `S = 11`, `K = 7`, `2^11 = 2048 < 2187 = 3^7`, violating `closed_path_sign`!
      subst hb1
      have hlt := closed_path_sign p hne
      have ⟨hK, hS, _, _⟩ := perm_odds_steps_19a hp
      rw [hK, hS] at hlt
      simp [circuitOdds, circuitSteps] at hlt
    · have hb2 : 2 ≤ b := by omega
      apply two_circuit_all_words_excluded_of_envelope hdet_nf ?_ hp p hne
      obtain ⟨hnum, hden⟩ := hnf_max 1 b
      have h2732 : 1024 * (27 : ℤ) ^ b ≤ 729 * (32 : ℤ) ^ b := by
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        have hle : (27 : ℤ) ^ b' ≤ (32 : ℤ) ^ b' := pow_le_pow_left₀ (by norm_num) (by norm_num) b'
        rw [pow_add, pow_add]; norm_num; linarith
      have hD_pos : (0 : ℤ) < cutDenZ (List.replicate b ⟨3, 2⟩ ++ List.replicate 1 ⟨4, 2⟩) := by
        rw [hden]; have : (0 : ℤ) < (32 : ℤ) ^ b := by positivity
        norm_num at h2732 ⊢; linarith
      have hcut_eq : (cutDen (List.replicate b ⟨3, 2⟩ ++ List.replicate 1 ⟨4, 2⟩) : ℤ) =
          cutDenZ (List.replicate b ⟨3, 2⟩ ++ List.replicate 1 ⟨4, 2⟩) :=
        cutDen_cast_eq_cutDenZ_19a hD_pos
      have hZ85 : 85 * (cycleNum (List.replicate b ⟨3, 2⟩ ++ List.replicate 1 ⟨4, 2⟩) : ℤ) <
          85 * (6174023680 * (cutDen (List.replicate b ⟨3, 2⟩ ++ List.replicate 1 ⟨4, 2⟩) : ℤ)) := by
        rw [hcut_eq, hnum, hden]
        have h32pos : (0 : ℤ) < (32 : ℤ) ^ b := by positivity
        have h27pos : (0 : ℤ) < (27 : ℤ) ^ b := by positivity
        norm_num at h2732 ⊢; linarith
      have hZ : (cycleNum (List.replicate b ⟨3, 2⟩ ++ List.replicate 1 ⟨4, 2⟩) : ℤ) <
          6174023680 * (cutDen (List.replicate b ⟨3, 2⟩ ++ List.replicate 1 ⟨4, 2⟩) : ℤ) := by
        linarith
      exact_mod_cast hZ
  -- Non-flat Part 2: `1 ≤ a ≤ 84`, `2 * 81^a * 27^b ≤ 64^a * 32^b`
  have hnf84 : ∀ a b : ℕ, 1 ≤ a → a ≤ 84 → 2 * 81 ^ a * 27 ^ b ≤ 64 ^ a * 32 ^ b →
      ∀ w : List Circuit, w.Perm (List.replicate a ⟨4, 2⟩ ++ List.replicate b ⟨3, 2⟩) →
      ∀ x : ℕ, CircuitPath x w x → w ≠ [] → x = 1 := by
    intro a b ha ha84 hsep w hp x p hne
    apply two_circuit_all_words_excluded_of_envelope hdet_nf ?_ hp p hne
    obtain ⟨hnum, hden⟩ := hnf_max a b
    have hcert : 1296 * 81 ^ 84 < 85 * 6174023680 * 64 ^ 84 := by decide +kernel
    have ha_ratio : 1296 * 81 ^ a < 85 * 6174023680 * 64 ^ a := by
      have h1 : 81 ^ a * 64 ^ (84 - a) ≤ 81 ^ 84 := by
        calc 81 ^ a * 64 ^ (84 - a) ≤ 81 ^ a * 81 ^ (84 - a) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
          _ = 81 ^ 84 := by rw [← pow_add, Nat.add_sub_of_le ha84]
      have h2 : (1296 * 81 ^ a) * 64 ^ (84 - a) < (85 * 6174023680 * 64 ^ a) * 64 ^ (84 - a) := by
        calc (1296 * 81 ^ a) * 64 ^ (84 - a) = 1296 * (81 ^ a * 64 ^ (84 - a)) := by ring
          _ ≤ 1296 * 81 ^ 84 := Nat.mul_le_mul_left 1296 h1
          _ < 85 * 6174023680 * 64 ^ 84 := hcert
          _ = 85 * 6174023680 * (64 ^ a * 64 ^ (84 - a)) := by rw [← pow_add, Nat.add_sub_of_le ha84]
          _ = (85 * 6174023680 * 64 ^ a) * 64 ^ (84 - a) := by ring
      exact Nat.lt_of_mul_lt_mul_right h2
    have hsepZ : 2 * ((27 : ℤ) ^ b * (81 : ℤ) ^ a) ≤ (32 : ℤ) ^ b * (64 : ℤ) ^ a := by
      have : 2 * (81 ^ a * 27 ^ b) ≤ 64 ^ a * 32 ^ b := by linarith
      exact_mod_cast (by linarith : 2 * (27 ^ b * 81 ^ a) ≤ 32 ^ b * 64 ^ a)
    have hD_pos : (0 : ℤ) < cutDenZ (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) := by
      rw [hden]; have : (0 : ℤ) < (27 : ℤ) ^ b * (81 : ℤ) ^ a := by positivity
      linarith
    have hcut_eq : (cutDen (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ) =
        cutDenZ (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) :=
      cutDen_cast_eq_cutDenZ_19a hD_pos
    have ha_ratioZ : 1296 * (81 : ℤ) ^ a < 85 * 6174023680 * (64 : ℤ) ^ a := by exact_mod_cast ha_ratio
    have hZ85 : 85 * (cycleNum (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ) <
        85 * (6174023680 * (cutDen (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ)) := by
      rw [hcut_eq, hnum, hden]
      have h32pos : (0 : ℤ) < (32 : ℤ) ^ b := by positivity
      have h64pos : (0 : ℤ) < (64 : ℤ) ^ a := by positivity
      have h27pos : (0 : ℤ) < (27 : ℤ) ^ b * (81 : ℤ) ^ a := by positivity
      have hmul : (32 : ℤ) ^ b * (1296 * (81 : ℤ) ^ a) <
          (32 : ℤ) ^ b * (85 * 6174023680 * (64 : ℤ) ^ a) :=
        mul_lt_mul_of_pos_left ha_ratioZ h32pos
      linarith
    have hZ : (cycleNum (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ) <
        6174023680 * (cutDen (List.replicate b ⟨3, 2⟩ ++ List.replicate a ⟨4, 2⟩) : ℤ) := by
      linarith
    exact_mod_cast hZ
  exact ⟨hflat1, hflat170, hnf1, hnf84⟩

end Pillar2TwoCircuitEnvelopes

/-! ## Section 3: Pillar 3 — Sharp Finite-`N` `3n + 1` vs. `5n + 1` Natural-Density Separation (`0` vs. `> 1/2`) -/

section Pillar3FiniteNSeparation

/-- Number of odd integers in `Finset.Icc 1 N` (`= (N + 1) / 2`). -/
def oddCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => n % 2 = 1)).card

/-- Number of odd integers `n ∈ Finset.Icc 1 N` exhibiting exponential growth
`5 ^ K * n < 4 ^ K * syr5Iter K n` on the `5n + 1` control map. -/
def fiveGrowCount (K N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ 5 ^ K * n < 4 ^ K * syr5Iter K n)).card

private theorem oddCount_eq_19a (N : ℕ) : oddCount N = (N + 1) / 2 := by
  unfold oddCount
  have hfilt : (Finset.Icc 1 N).filter (fun n => n % 2 = 1) =
      (Finset.range ((N + 1) / 2)).image (fun j => 2 * j + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hodd⟩; exact ⟨n / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

/-- Strict central binomial lower bound for `K ≥ 1`:
`2 ^ (2 * K) < (2 * K + 1) * Nat.choose (2 * K) K`. -/
private theorem central_choose_lower_19a {K : ℕ} (hK : 1 ≤ K) :
    2 ^ (2 * K) < (2 * K + 1) * Nat.choose (2 * K) K := by
  have htot := Nat.sum_range_choose (2 * K)
  have hsplit : Finset.range (2 * K + 1) = insert 0 (Finset.Icc 1 (2 * K)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : Nat.choose (2 * K) 0 < Nat.choose (2 * K) K := by
    rw [Nat.choose_zero_right]
    have hmid := Nat.choose_le_middle 1 (2 * K)
    rw [show 2 * K / 2 = K by omega, Nat.choose_one_right] at hmid
    omega
  have htail : ∑ j ∈ Finset.Icc 1 (2 * K), Nat.choose (2 * K) j ≤
      (2 * K) * Nat.choose (2 * K) K := by
    calc ∑ j ∈ Finset.Icc 1 (2 * K), Nat.choose (2 * K) j
        ≤ ∑ _j ∈ Finset.Icc 1 (2 * K), Nat.choose (2 * K) K := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hmid := Nat.choose_le_middle j (2 * K)
          simpa [show 2 * K / 2 = K by omega] using hmid
      _ = (2 * K) * Nat.choose (2 * K) K := by simp
  rw [← htot, hsplit, Finset.sum_insert (by simp)]
  have hmul : (2 * K + 1) * Nat.choose (2 * K) K =
      Nat.choose (2 * K) K + (2 * K) * Nat.choose (2 * K) K := by ring
  omega

/-- **Pillar 3.1 Flagship — Sharp Finite-`N` `5n + 1` Exponential-Growth Density (`> 1 / 2` on `{1, ..., N}`):**
Upgrades Wave 18D's residue-class separation to actual finite-`N` integer counts on `Finset.Icc 1 N`:
1. For EVERY `K ≥ 1` and EVERY `N ≥ (2 * K + 1) * 2 ^ (2 * K + 1)`:
   `oddCount N < 2 * fiveGrowCount K N` AND `(1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ)`.
2. For EVERY `K ≥ 1` and EVERY exact block multiple `N = m * 2 ^ (2 * K + 1)` (`m ≥ 1`, including
   `N = 2 ^ (2 * K + 1)` and `N = 2 ^ (2 * K + 2)`):
   `(1 / 2 : ℝ) + (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) ≤ (fiveGrowCount K N : ℝ) / (oddCount N : ℝ)`
   AND strictly `(1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ)`! -/
theorem five_n_plus_one_finite_N_growth_density :
    (∀ K N : ℕ, 1 ≤ K → (2 * K + 1) * 2 ^ (2 * K + 1) ≤ N →
      oddCount N < 2 * fiveGrowCount K N ∧
      (1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ)) ∧
    (∀ K m : ℕ, 1 ≤ K → 1 ≤ m →
      let N := m * 2 ^ (2 * K + 1)
      (1 / 2 : ℝ) + (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) ≤
        (fiveGrowCount K N : ℝ) / (oddCount N : ℝ) ∧
      (1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ)) := by
  have hsub_grow : ∀ K N : ℕ, 1 ≤ K →
      ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syr5ValSum n K ≤ 2 * K)).card ≤
        fiveGrowCount K N := by
    intro K N hK
    unfold fiveGrowCount
    refine Finset.card_le_card fun n hn => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.1, (five_n_plus_one_no_chernoff_decay.2.1 K n hK hn.1.1 hn.2.2).1⟩
  have h2S_eq : ∀ K : ℕ, 1 ≤ K →
      2 * syrShortCount 5 K (2 * K) = 2 ^ (2 * K) + Nat.choose (2 * K) K := by
    intro K hK
    have hR := (five_n_plus_one_no_chernoff_decay.1 K hK).1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * K) := by positivity
    have hmul : 2 * (syrShortCount 5 K (2 * K) : ℝ) =
        (2 : ℝ) ^ (2 * K) + (Nat.choose (2 * K) K : ℝ) := by
      have h1 := congrArg (fun z => z * (2 : ℝ) ^ (2 * K + 1)) hR
      rw [pow_succ'] at h1
      field_simp [h2pos.ne'] at h1
      linarith
    exact_mod_cast hmul
  have hpart1 : ∀ K N : ℕ, 1 ≤ K → (2 * K + 1) * 2 ^ (2 * K + 1) ≤ N →
      oddCount N < 2 * fiveGrowCount K N ∧
      (1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ) := by
    intro K N hK hN
    set q := N / 2 ^ (2 * K + 1)
    have hq_ge : 2 * K + 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr hN
    have hq_mul : q * 2 ^ (2 * K + 1) ≤ N := Nat.div_mul_le_self N (2 ^ (2 * K + 1))
    have hge_cnt : syrShortCount 5 K (2 * K) * q ≤ fiveGrowCount K N :=
      (card_odd_short_sum_ge_19a (c := 5) (K := K) (M := 2 * K) (N := N) (q := q) (by decide) hq_mul).trans
        (hsub_grow K N hK)
    have hN_lt : N < (q + 1) * 2 ^ (2 * K + 1) := by
      have := Nat.lt_div_mul_add (a := N) (b := 2 ^ (2 * K + 1)) (by positivity)
      rw [Nat.add_mul, one_mul]; omega
    have hodd_le : oddCount N ≤ (q + 1) * 2 ^ (2 * K) := by
      rw [oddCount_eq_19a]
      rw [pow_succ'] at hN_lt
      have : (q + 1) * (2 * 2 ^ (2 * K)) = 2 * ((q + 1) * 2 ^ (2 * K)) := by ring
      omega
    have hcentral : 2 ^ (2 * K) < q * Nat.choose (2 * K) K :=
      lt_of_lt_of_le (central_choose_lower_19a hK) (Nat.mul_le_mul_right _ hq_ge)
    have hstrict_nat : oddCount N < 2 * fiveGrowCount K N := by
      have h1 : 2 * (syrShortCount 5 K (2 * K) * q) = q * 2 ^ (2 * K) + q * Nat.choose (2 * K) K := by
        have h2s := h2S_eq K hK
        calc 2 * (syrShortCount 5 K (2 * K) * q) = q * (2 * syrShortCount 5 K (2 * K)) := by ring
          _ = q * (2 ^ (2 * K) + Nat.choose (2 * K) K) := by rw [h2s]
          _ = q * 2 ^ (2 * K) + q * Nat.choose (2 * K) K := by ring
      have h2 : (q + 1) * 2 ^ (2 * K) = q * 2 ^ (2 * K) + 2 ^ (2 * K) := by ring
      omega
    have hodd_pos : 0 < oddCount N := by
      rw [oddCount_eq_19a]
      have hpow : 1 ≤ 2 ^ (2 * K + 1) := Nat.one_le_two_pow
      have : 1 ≤ N := by nlinarith
      omega
    have hstrict_R : (1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ) := by
      have hposR : (0 : ℝ) < (oddCount N : ℝ) := by exact_mod_cast hodd_pos
      rw [div_lt_div_iff₀ (by norm_num) hposR]
      have : (oddCount N : ℝ) < 2 * (fiveGrowCount K N : ℝ) := by exact_mod_cast hstrict_nat
      linarith
    exact ⟨hstrict_nat, hstrict_R⟩
  have hpart2 : ∀ K m : ℕ, 1 ≤ K → 1 ≤ m →
      let N := m * 2 ^ (2 * K + 1)
      (1 / 2 : ℝ) + (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) ≤
        (fiveGrowCount K N : ℝ) / (oddCount N : ℝ) ∧
      (1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ) := by
    intro K m hK hm N
    have hge_cnt : syrShortCount 5 K (2 * K) * m ≤ fiveGrowCount K N :=
      (card_odd_short_sum_ge_19a (c := 5) (K := K) (M := 2 * K) (N := N) (q := m) (by decide) le_rfl).trans
        (hsub_grow K N hK)
    have hodd_eq : oddCount N = m * 2 ^ (2 * K) := by
      rw [oddCount_eq_19a]
      dsimp only [N]
      rw [pow_succ', show m * (2 * 2 ^ (2 * K)) + 1 = 2 * (m * 2 ^ (2 * K)) + 1 by ring]
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * K) := by positivity
    have hodd_pos : (0 : ℝ) < (oddCount N : ℝ) := by rw [hodd_eq]; push_cast; positivity
    have hle : (1 / 2 : ℝ) + (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) ≤
        (fiveGrowCount K N : ℝ) / (oddCount N : ℝ) := by
      rw [← (five_n_plus_one_no_chernoff_decay.1 K hK).1]
      have hgeR : (syrShortCount 5 K (2 * K) : ℝ) * (m : ℝ) ≤ (fiveGrowCount K N : ℝ) := by
        exact_mod_cast hge_cnt
      have hoddR : (oddCount N : ℝ) = (m : ℝ) * (2 : ℝ) ^ (2 * K) := by
        rw [hodd_eq]; push_cast; rfl
      rw [hoddR, div_le_div_iff₀ h2pos (by positivity)]
      nlinarith
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) := by
      have : (0 : ℝ) < (Nat.choose (2 * K) K : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : K ≤ 2 * K)
      positivity
    exact ⟨hle, lt_of_lt_of_le (by linarith) hle⟩
  exact ⟨hpart1, hpart2⟩

/-- **Pillar 3.2 Flagship — Unified Finite-`N` `3n + 1` vs. `5n + 1` Natural-Density Separation:**
Combines Pillar 1 and Pillar 3 into a single sharp separation directly on `{1, ..., N}`:
1. On `3n + 1`, for EVERY `N ≥ 1`, the exceptional set failing `HasFiniteStoppingTime` has size
   `≤ 3 * N^(23/24)` and the exceptional set failing `DropsBelowPower 4 5` (`n^(4/5)`) has size
   `≤ 8 * N^(24999/25000)`.
2. On `5n + 1`, at EVERY scale `K ≥ 1` and EVERY `N ≥ (2 * K + 1) * 2 ^ (2 * K + 1)`, strictly
   `> 1 / 2` of all odd integers in `{1, ..., N}` grow exponentially by `5^K * n < 4^K * syr5Iter K n`.
3. For EVERY `ε > 0` and EVERY `K ≥ 1`, there exists `N₀` such that for ALL `N ≥ N₀`, BOTH `3n + 1`
   exceptional fractions are `< ε` WHILE `5n + 1`'s exponential-growth odd fraction is strictly `> 1 / 2`! -/
theorem terras_korec_vs_five_n_plus_one_finite_N :
    (∀ N : ℕ, 1 ≤ N →
      (terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24) ∧
      (korecBadCount 4 5 N : ℝ) ≤ 8 * (N : ℝ) ^ ((24999 : ℝ) / 25000)) ∧
    (∀ K N : ℕ, 1 ≤ K → (2 * K + 1) * 2 ^ (2 * K + 1) ≤ N →
      (1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (terrasBadCount N : ℝ) / (N : ℝ) < ε ∧
      (korecBadCount 4 5 N : ℝ) / (N : ℝ) < ε ∧
      (1 / 2 : ℝ) < (fiveGrowCount K N : ℝ) / (oddCount N : ℝ)) := by
  refine ⟨fun N hN => ⟨(terras_explicit_power_saving hN).1, korec_four_fifths_power_saving hN⟩,
    fun K N hK hN => (five_n_plus_one_finite_N_growth_density.1 K N hK hN).2, ?_⟩
  intro ε hε K hK
  obtain ⟨N₁, hN₁⟩ := terras_almost_all_finite_stopping_time hε
  obtain ⟨N₂, hN₂⟩ := korec_almost_all_drop_below_power (p := 4) (q := 5) (by decide) (by decide) hε
  set N₃ := (2 * K + 1) * 2 ^ (2 * K + 1)
  refine ⟨max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro N hN
  have h1 : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hN
  have h2 : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN
  have h3 : N₃ ≤ N := le_trans (le_trans (le_max_left N₃ 1) (le_max_right _ _)) hN
  have hpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_right N₃ 1) (le_max_right _ _)) hN
  exact ⟨(div_lt_iff₀ hpos).mpr (hN₁ N h1), (div_lt_iff₀ hpos).mpr (hN₂ N h2),
    (five_n_plus_one_finite_N_growth_density.1 K N hK h3).2⟩

end Pillar3FiniteNSeparation

end Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes

/-! ## Public Theorem Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.syracuse_affine_identity
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.syracuse_carry_upper_bound
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.syracuse_short_sum_general_chernoff
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.terras_explicit_power_saving
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.terras_almost_all_finite_stopping_time
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.korec_four_fifths_power_saving
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.korec_general_power_saving
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.korec_almost_all_drop_below_power
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.cycle_min_and_escaping_tail_in_korec_exceptional
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.two_circuit_all_words_num_envelope
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.two_circuit_all_words_cocycle_identity
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.two_circuit_smooth_det_all_words_divisibility
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.two_circuit_all_words_excluded_of_envelope
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.two_circuit_all_words_concrete_infinite_families
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.five_n_plus_one_finite_N_growth_density
#print axioms Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes.terras_korec_vs_five_n_plus_one_finite_N
