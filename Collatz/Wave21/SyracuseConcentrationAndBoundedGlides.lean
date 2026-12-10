import Collatz.Wave19.TaoSyracuseMarkovAndLogDensity

/-!
# Wave 21E — Exact Independence & Moments (`E = 2K`, `Var = 2K`) of Syracuse Valuations, Two-Sided Exponential Drift Concentration (`(3/4)^K` vs. `(5/4)^K`), and Almost-All Bounded Peak Glides (`≤ n^{1+ε}`) Before Dropping Below `n^{4/5}` on Frozen `Collatz.iter`

This module delivers three orthogonal, 100% kernel-verified pillars on top of Wave 18D
(`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`), Wave 19A
(`Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes`), and Wave 19E
(`Collatz.Wave19.TaoSyracuseMarkovAndLogDensity`), using zero measure theory, pure finite sums
and exact arithmetic, strictly targeted already-built imports (zero monolithic `import Mathlib`),
zero `sorry` / `admit` / `native_decide` / custom `axiom`, and zero warnings:

## Pillar 1 — Exact Independence, Mean `2K`, Variance `2K` & Two-Sided Exponential Concentration
- **`syracuse_valuations_exact_joint_and_pairwise_indep`:** Exact Lagarias–Weiss (1992) cylinder
  probability `geomProb pat = 2^{-pat.sum}` matching exact odd-residue density on `Finset.range (2^M)`
  for EVERY odd multiplier `c` (`3n + 1`, `5n + 1`), exact product factorization
  `geomProb (pat₁ ++ pat₂) = geomProb pat₁ * geomProb pat₂`, finite-modulus prefix/suffix
  independence, exact conditional single-step marginal `2^{-a}`, exact pairwise independence for
  any `i < k`, and exact truncated single-step marginal count `syrShortCount c i (M - a)`.
- **`syracuse_valuation_sum_exact_pmf`:** Exact negative-binomial PMF directly on odd classes mod
  `2^{M + 1}`: `#{j < 2^M : syrCValSum c (2j + 1) K = S} = C(S - 1, K - 1) * 2^{M - S}` for all
  `1 ≤ K ≤ S ≤ M`.
- **`syracuse_exact_moments_mean_and_variance`:** Exact finite-modulus mean and variance identities
  on `Finset.range (2^M)`:
  - `syrTruncMean c K M = 2 * K * (1 - binomLowerTail (K + 1) (M + 1))`,
  - `syrTruncVar c K M = 2 * K - 2 * K * binomLowerTail (K + 1) (M + 1) - K * (M + 1 - 2*K) * C(M, K) / 2^M`,
  - Explicit closed-form exponential tails `≤ 2 * K * (3/4)^M` and `≤ M^2 * (3/4)^M` for all
    `M ≥ 8 * (K + 1)`, proving `E[S_K] → 2 * K` and `Var(S_K) → 2 * K`.
- **`syracuse_upper_tail_chernoff_bound`:** Missing upper-tail companion to Wave 18D/19A:
  exact duality `syrLongCount c K M = 2^M - syrShortCount c K M = ∑_{j < K} C(M, j)`,
  general rational-slope exponential decay `≤ ρ^K` (`a / b > 2`), sharp analytical `a = 2*b + 1`
  family (`exp(-K / (4*(b + 1)))`), and concrete `5/2` certificate (`≤ (24/25)^K`).
- **`syracuse_two_sided_concentration`:** Combines Wave 19A's lower tail and Pillar 1's upper tail
  to prove two-sided exponential concentration of `syrCValSum c (2j + 1) K` in `((2 - δ)K, (2 + δ)K)`
  for EVERY rational `δ = p / q ∈ (0, 1)` on both `3n + 1` and `5n + 1` (and concrete `2 * (24/25)^K`
  certificate at `δ = 1/2`).

## Pillar 2 — Exact Two-Sided Trajectory Drift Law of Large Numbers (`(3/4)^K` vs. `(5/4)^K`) on `{1, ..., N}`
- **`syracuse_general_affine_and_carry`:** Exact affine carry decomposition and uniform carry upper
  bound for every odd `c ≥ 3` (`3n + 1` and `5n + 1`).
- **`syracuse_two_sided_drift_lln_3n1`:** For every `b ≥ 2` (`δ = 1/b`), at scale
  `r = (Nat.log 2 N - 1) / (2*b + 1)`, `K = b * r`, `1 - O(N^{-η})` of all odd `n ∈ Icc 1 N` satisfy
  both the affine two-sided drift law and the pure-power two-sided drift law
  `(3^K / 2^((2b + 1) r)) * n ≤ syrIter K n ≤ (3^K / 2^((2b - 1) r)) * n`.
- **`syracuse_two_sided_drift_separation_3n1_vs_5n1`:** At scale `r = (Nat.log 2 N - 1) / 35`,
  `K = 17 * r`, `1 - O(N^{-η})` of all odd `n ∈ Icc 1 N` simultaneously obey exponential DECAY
  `(3/5)^K * n < syrIter K n < (4/5)^K * n` on `3n + 1` AND exponential GROWTH
  `(6/5)^K * n < syr5Iter K n < (3/2)^K * n` on `5n + 1`.

## Pillar 3 — Almost-All Bounded Peak Glides Before Dropping Below `n^{4/5}` (Converse to Wave 19D)
- **`syrIter_intermediate_iter_bound`:** Every intermediate frozen `Collatz.iter t n` between odd
  Syracuse iterates `x_j = syrIter j n` satisfies `Collatz.iter t n ≤ 3 * x_j + 1`, plus exact
  deterministic growth bound `2^j * (syrIter j n + 1) ≤ 3^j * (n + 1)`.
- **`almost_all_korec_4_5_with_peak_6_5`:** Explicit power-saving bound for ALL `N ≥ 1` (covering
  BOTH even and odd `n ∈ Icc 1 N`):
  `(boundedPeakBadCount 4 5 6 5 N : ℝ) ≤ 12 * (N : ℝ) ^ ((24999 : ℝ) / 25000)`.
- **`almost_all_bounded_glide_arbitrary_eps` & `almost_all_bounded_glide_before_korec_drop`:**
  For EVERY peak exponent `a / b > 1` (`0 < b < a`) and EVERY Korec drop exponent `p / q > log₂(3)/2`
  (`0 < q`, `3^q < 2^(2*p)`), the count of `n ∈ Icc 1 N` failing `DropsWithBoundedPeak p q a b n`
  satisfies an explicit power-saving bound `≤ C * N^(1 - η)`, and has BOTH natural density `0`
  (`HasNatDensityZero`) AND logarithmic density `0` (`HasLogDensityZero`) directly on frozen
  `Collatz.iter`!
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave21.SyracuseConcentrationAndBoundedGlides

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes
open Collatz.Wave19.TaoSyracuseMarkovAndLogDensity

/-! ## Section 0: Shared Self-Contained Elementary Helpers -/

section SharedHelpers

private theorem iter_add_21e (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private theorem iter_halve_21e (a y : ℕ) :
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

private theorem twoVal_of_odd_21e {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_21e {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_21e {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · set m := n / 2
      have hm_pos : 0 < m := by omega
      have hn_eq : n = 2 * m := by omega
      have htv : twoVal n = twoVal m + 1 := by rw [hn_eq]; exact twoVal_two_mul_21e hm_pos
      have ⟨h1, h2⟩ := ih m (by omega) hm_pos
      have hdiv : n / 2 ^ twoVal n = m / 2 ^ twoVal m := by
        rw [htv, pow_succ', hn_eq, Nat.mul_div_mul_left _ _ (by decide)]
      refine ⟨?_, ?_⟩
      · rw [hdiv, htv, pow_succ', mul_assoc, h1, hn_eq]
      · rwa [hdiv]
    · rw [twoVal_of_odd_21e hodd, pow_zero, one_mul, Nat.div_one]
      exact ⟨rfl, hodd⟩

private theorem syrC_spec_21e {c x : ℕ} :
    2 ^ syrCVal c x * syrC c x = c * x + 1 ∧ (syrC c x) % 2 = 1 :=
  twoVal_spec_21e (Nat.succ_pos (c * x))

private theorem syrCVal_pos_21e {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    1 ≤ syrCVal c x := by
  have hev : (c * x + 1) % 2 = 0 := by
    have : (c * x) % 2 = 1 := by rw [Nat.mul_mod, hc, hx]
    omega
  obtain ⟨m, hm⟩ : ∃ m, c * x + 1 = 2 * m := ⟨(c * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  unfold syrCVal
  rw [hm, twoVal_two_mul_21e hm_pos]
  omega

private theorem syrCIter_odd_21e {c x : ℕ} (hx : x % 2 = 1) : ∀ k, syrCIter c k x % 2 = 1
  | 0 => hx
  | k + 1 => syrCIter_odd_21e syrC_spec_21e.2 k

private theorem syrCIter_add_21e (c a b x : ℕ) :
    syrCIter c (a + b) x = syrCIter c b (syrCIter c a x) := by
  induction a generalizing x with
  | zero => simp [syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syrC c x)

private theorem syrCValSum_add_21e (c a b x : ℕ) :
    syrCValSum c x (a + b) = syrCValSum c x a + syrCValSum c (syrCIter c a x) b := by
  induction a generalizing x with
  | zero => simp [syrCValSum, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrCValSum, syrCIter, ih (syrC c x), Nat.add_assoc]

private theorem syrCValVec_add_21e (c a b x : ℕ) :
    syrCValVec c x (a + b) = syrCValVec c x a ++ syrCValVec c (syrCIter c a x) b := by
  induction a generalizing x with
  | zero => simp [syrCValVec, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrCValVec, syrCIter, ih (syrC c x), List.cons_append]

private theorem syrCValVec_length_21e (c x K : ℕ) : (syrCValVec c x K).length = K := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValVec, ih]

private theorem syrCValSum_eq_vec_sum_21e (c x K : ℕ) :
    syrCValSum c x K = (syrCValVec c x K).sum := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValSum, syrCValVec, ih]

private theorem syrCValVec_pos_21e {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (K : ℕ) :
    ∀ b ∈ syrCValVec c x K, 1 ≤ b := by
  induction K generalizing x with
  | zero => intro b hb; cases hb
  | succ k ih =>
    intro b hb
    simp only [syrCValVec, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · exact syrCVal_pos_21e hc hx
    · exact ih syrC_spec_21e.2 b hb'

private theorem syrCValSum_ge_K_21e {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (K : ℕ) :
    K ≤ syrCValSum c x K := by
  induction K generalizing x with
  | zero => simp [syrCValSum]
  | succ k ih =>
    simp only [syrCValSum]
    have h1 := syrCVal_pos_21e hc hx
    have h2 := ih (x := syrC c x) syrC_spec_21e.2
    omega

private theorem syrShortCount_eq_zero_of_lt_21e {c K M : ℕ} (hc : c % 2 = 1) (hMK : M < K) :
    syrShortCount c K M = 0 := by
  unfold syrShortCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have hge := syrCValSum_ge_K_21e hc (by omega : (2 * j + 1) % 2 = 1) K
  omega

/-- Periodicity of `syrCValSum c n K ≤ M` modulo `2 ^ (M + 1)`. -/
private theorem syrCValSum_le_mod_invariance_21e {c K M n₁ n₂ : ℕ} (hc : c % 2 = 1)
    (h1 : n₁ % 2 = 1) (h2 : n₂ % 2 = 1) (hmod : n₁ % 2 ^ (M + 1) = n₂ % 2 ^ (M + 1))
    (hle : syrCValSum c n₁ K ≤ M) :
    syrCValSum c n₂ K ≤ M := by
  set pat := syrCValVec c n₁ K
  have hlen : pat.length = K := syrCValVec_length_21e c n₁ K
  have hpos : ∀ a ∈ pat, 1 ≤ a := syrCValVec_pos_21e hc h1 K
  have hsum : pat.sum ≤ M := by rwa [← syrCValSum_eq_vec_sum_21e]
  obtain ⟨r, ⟨_, _, hr_iff⟩, _⟩ := (syracuse_prefix_residue_count hc pat hpos).1
  have hdiv : 2 ^ (pat.sum + 1) ∣ 2 ^ (M + 1) := Nat.pow_dvd_pow 2 (by omega)
  have hmod_small : n₁ % 2 ^ (pat.sum + 1) = n₂ % 2 ^ (pat.sum + 1) := by
    have := congrArg (· % 2 ^ (pat.sum + 1)) hmod
    rwa [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv] at this
  have hnr : n₁ % 2 ^ (pat.sum + 1) = r := (hr_iff n₁ h1).mp (by rw [hlen])
  have hvec2 : syrCValVec c n₂ K = pat := by
    rw [← hlen]; exact (hr_iff n₂ h2).mpr (hmod_small.symm.trans hnr)
  rw [syrCValSum_eq_vec_sum_21e, hvec2]
  exact hsum

/-- Bidirectional periodicity of `syrCValSum c n K ≤ M` modulo `2 ^ (M + 1)`. -/
private theorem syrCValSum_le_mod_iff_21e {c K M n₁ n₂ : ℕ} (hc : c % 2 = 1)
    (h1 : n₁ % 2 = 1) (h2 : n₂ % 2 = 1) (hmod : n₁ % 2 ^ (M + 1) = n₂ % 2 ^ (M + 1)) :
    syrCValSum c n₁ K ≤ M ↔ syrCValSum c n₂ K ≤ M :=
  ⟨syrCValSum_le_mod_invariance_21e hc h1 h2 hmod,
   syrCValSum_le_mod_invariance_21e hc h2 h1 hmod.symm⟩

/-- Exact scaling of `syrCValSum c (2j + 1) K ≤ S` from `range (2^S)` to `range (2^M)` (`S ≤ M`). -/
private theorem card_short_sum_lift_21e {c K S M : ℕ} (hc : c % 2 = 1) (hSM : S ≤ M) :
    ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ S)).card =
      syrShortCount c K S * 2 ^ (M - S) := by
  let A := (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ S)
  let B := ((Finset.range (2 ^ S)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ S)) ×ˢ
    Finset.range (2 ^ (M - S))
  have hcardB : B.card = syrShortCount c K S * 2 ^ (M - S) := by
    simp [B, syrShortCount, Finset.card_product, Finset.card_range]
  rw [← hcardB]
  have hpowM : 2 ^ M = 2 ^ S * 2 ^ (M - S) := by rw [← pow_add, Nat.add_sub_of_le hSM]
  refine Finset.card_bij (fun j _ => (j % 2 ^ S, j / 2 ^ S)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [B, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    have hmod_lt : j % 2 ^ S < 2 ^ S := Nat.mod_lt j (by positivity)
    have hdiv_lt : j / 2 ^ S < 2 ^ (M - S) := by
      have : j < 2 ^ S * 2 ^ (M - S) := by rw [← hpowM]; exact hj.1
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact this)
    have hmod_n : (2 * j + 1) % 2 ^ (S + 1) = (2 * (j % 2 ^ S) + 1) % 2 ^ (S + 1) := by
      have hd := Nat.div_add_mod j (2 ^ S)
      have h1 : 2 * j + 1 = (2 * (j % 2 ^ S) + 1) + 2 ^ (S + 1) * (j / 2 ^ S) := by
        rw [pow_succ']; linarith
      rw [h1, Nat.add_mul_mod_self_left]
    refine ⟨⟨hmod_lt, ?_⟩, hdiv_lt⟩
    exact (syrCValSum_le_mod_iff_21e hc (by omega) (by omega) hmod_n).mp hj.2
  · intro j₁ _ j₂ _ heq
    simp only [Prod.mk.injEq] at heq
    have hd1 := Nat.div_add_mod j₁ (2 ^ S)
    have hd2 := Nat.div_add_mod j₂ (2 ^ S)
    rw [heq.1, heq.2] at hd1
    omega
  · intro ⟨j0, q⟩ hp
    simp only [B, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨j0 + 2 ^ S * q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hltM : j0 + 2 ^ S * q < 2 ^ M := by
        rw [hpowM]
        have h1 : 2 ^ S * q + j0 < 2 ^ S * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
        have h2 : 2 ^ S * (q + 1) ≤ 2 ^ S * 2 ^ (M - S) := Nat.mul_le_mul_left _ hp.2
        omega
      have hmod_n : (2 * j0 + 1) % 2 ^ (S + 1) = (2 * (j0 + 2 ^ S * q) + 1) % 2 ^ (S + 1) := by
        have h1 : 2 * (j0 + 2 ^ S * q) + 1 = (2 * j0 + 1) + 2 ^ (S + 1) * q := by
          rw [pow_succ']; ring
        rw [h1, Nat.add_mul_mod_self_left]
      exact ⟨hltM, (syrCValSum_le_mod_iff_21e hc (by omega) (by omega) hmod_n).mp hp.1.2⟩
    · simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]
      · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp.1.1, zero_add]

/-- Finite-`N` upper bound for ANY `2^(M+1)`-periodic odd predicate `P` (covering both lower and upper tails). -/
private theorem card_odd_periodic_le_real_21e {M N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hper : ∀ n₁ n₂ : ℕ, n₁ % 2 = 1 → n₂ % 2 = 1 →
      n₁ % 2 ^ (M + 1) = n₂ % 2 ^ (M + 1) → (P n₁ ↔ P n₂))
    (hMN : 2 ^ (M + 1) ≤ N) :
    (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P n)).card : ℝ) ≤
      ((((Finset.range (2 ^ M)).filter (fun j => P (2 * j + 1))).card : ℝ) / (2 : ℝ) ^ M) * (N : ℝ) := by
  set C := ((Finset.range (2 ^ M)).filter (fun j => P (2 * j + 1))).card
  have hnat : ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P n)).card ≤
      C * (N / 2 ^ (M + 1) + 1) := by
    let T := ((Finset.range (2 ^ M)).filter (fun j => P (2 * j + 1))) ×ˢ
      Finset.range (N / 2 ^ (M + 1) + 1)
    have hcardT : T.card = C * (N / 2 ^ (M + 1) + 1) := by
      simp [T, C, Finset.card_product, Finset.card_range]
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
        exact (hper n (n % 2 ^ (M + 1)) hn.2.1 hodd_mod (Nat.mod_mod n _).symm).mp hn.2.2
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
  have hcast : (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P n)).card : ℝ) ≤
      (C : ℝ) * ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hq : 2 ^ (M + 1) * (N / 2 ^ (M + 1) + 1) ≤ 2 * N := by
    have h1 : 2 ^ (M + 1) * (N / 2 ^ (M + 1)) ≤ N := Nat.mul_div_le N (2 ^ (M + 1))
    rw [Nat.mul_add, mul_one]; omega
  have hqR : (2 : ℝ) ^ (M + 1) * ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast hq
  have hdiv : ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ M := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
    rw [pow_succ'] at hqR
    linarith
  calc (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ P n)).card : ℝ)
      ≤ (C : ℝ) * ((N / 2 ^ (M + 1) + 1 : ℕ) : ℝ) := hcast
    _ ≤ (C : ℝ) * ((N : ℝ) / (2 : ℝ) ^ M) := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = ((C : ℝ) / (2 : ℝ) ^ M) * (N : ℝ) := by ring

private theorem sum_three_quarters_pow_le_four_21e (J : ℕ) :
    ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j ≤ 4 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ (j + 1) =
        (3 / 4 : ℝ) * ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hmul, pow_zero]
    linarith

private theorem sum_24_25_pow_le_25_21e (J : ℕ) :
    ∑ j ∈ Finset.range J, (24 / 25 : ℝ) ^ j ≤ 25 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ j ∈ Finset.range J, (24 / 25 : ℝ) ^ (j + 1) =
        (24 / 25 : ℝ) * ∑ j ∈ Finset.range J, (24 / 25 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hmul, pow_zero]
    linarith

private theorem two_rpow_neg_le_three_quarters_21e {α : ℝ} (hα : (1 / 2 : ℝ) ≤ α) :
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

private theorem density_zero_of_power_saving_21e {f : ℕ → ℕ} {C η : ℝ}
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

private theorem oddCount_eq_21e (N : ℕ) : oddCount N = (N + 1) / 2 := by
  unfold oddCount
  have hfilt : (Finset.Icc 1 N).filter (fun n => n % 2 = 1) =
      (Finset.range ((N + 1) / 2)).image (fun j => 2 * j + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hodd⟩; exact ⟨n / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

end SharedHelpers

/-!
===============================================================================
PILLAR 1: EXACT INDEPENDENCE, MEAN `2K`, VARIANCE `2K` & TWO-SIDED CONCENTRATION
===============================================================================
-/

section Pillar1IndependenceMomentsAndConcentration

/-- Exact positive-integer geometric cylinder probability `2^{-pat.sum}` (Lagarias–Weiss 1992). -/
def geomProb (pat : List ℕ) : ℚ :=
  (2 : ℚ) ^ (-(pat.sum : ℤ))

/-- Strict upper-tail count on `Finset.range (2^M)`: odd residues mod `2^{M+1}` with
`M < syrCValSum c (2j + 1) K`. -/
def syrLongCount (c K M : ℕ) : ℕ :=
  ((Finset.range (2 ^ M)).filter (fun j => M < syrCValSum c (2 * j + 1) K)).card

/-- Non-strict upper-tail count on `Finset.range (2^M)`: odd residues mod `2^{M+1}` with
`M ≤ syrCValSum c (2j + 1) K`. -/
def syrUpperCount (c K M : ℕ) : ℕ :=
  ((Finset.range (2 ^ M)).filter (fun j => M ≤ syrCValSum c (2 * j + 1) K)).card

/-- Lower binomial tail `Q(K, M) = (∑_{j=0}^{K-1} C(M, j)) / 2^M`. -/
noncomputable def binomLowerTail (K M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range K, (Nat.choose M j : ℝ)) / (2 : ℝ) ^ M

/-- Finite-modulus `M`-bit truncated first moment of `syrCValSum c (2j + 1) K` on `Fin (2^M)`. -/
noncomputable def syrTruncMean (c K M : ℕ) : ℝ :=
  (∑ j ∈ (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M),
    (syrCValSum c (2 * j + 1) K : ℝ)) / (2 : ℝ) ^ M

/-- Finite-modulus `M`-bit truncated centered second moment of `syrCValSum c (2j + 1) K` on `Fin (2^M)`. -/
noncomputable def syrTruncVar (c K M : ℕ) : ℝ :=
  (∑ j ∈ (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M),
    ((syrCValSum c (2 * j + 1) K : ℝ) - 2 * (K : ℝ)) ^ 2) / (2 : ℝ) ^ M

private theorem geomProb_eq_inv_pow (pat : List ℕ) :
    geomProb pat = ((2 : ℚ) ^ pat.sum)⁻¹ := by
  unfold geomProb
  rw [zpow_neg, zpow_natCast]

private theorem card_vec_density_eq_geomProb {c : ℕ} (hc : c % 2 = 1) (pat : List ℕ)
    (hpos : ∀ a ∈ pat, 1 ≤ a) {M : ℕ} (hM : pat.sum ≤ M) :
    (((Finset.range (2 ^ M)).filter
      (fun j => syrCValVec c (2 * j + 1) pat.length = pat)).card : ℚ) / (2 : ℚ) ^ M =
      geomProb pat := by
  rw [(syracuse_prefix_residue_count hc pat hpos).2.2 M hM, geomProb_eq_inv_pow]
  have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ pat.sum * (2 : ℚ) ^ (M - pat.sum) := by
    rw [← pow_add, Nat.add_sub_of_le hM]
  push_cast
  rw [hpow]
  have h1 : (2 : ℚ) ^ pat.sum ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ (M - pat.sum) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- **Pillar 1.1 Flagship — Exact Joint, Prefix/Suffix, Conditional Marginal & Pairwise Independence of Syracuse Valuations:**
For ANY odd multiplier `c` (`c % 2 = 1`, covering both `3n + 1` and `5n + 1`):
1. **Exact cylinder density:** for every positive valuation pattern `pat` and every `M ≥ pat.sum`,
   the odd-residue density of `syrCValVec c (2j+1) pat.length = pat` on `Finset.range (2^M)` equals
   `geomProb pat = 2^{-pat.sum}`.
2. **Exact product factorization:** `geomProb (pat₁ ++ pat₂) = geomProb pat₁ * geomProb pat₂` and
   `geomProb pat = (pat.map (fun a => (2 : ℚ) ^ (-(a : ℤ)))).prod`.
3. **Exact finite-modulus prefix/suffix independence:** for positive `pat₁, pat₂` and `M ≥ pat₁.sum + pat₂.sum`,
   the joint odd-residue density of `(syrCValVec c (2j+1) pat₁.length = pat₁ ∧ syrCValVec c (syrCIter c pat₁.length (2j+1)) pat₂.length = pat₂)`
   equals `geomProb pat₁ * geomProb pat₂` (the exact product of their individual densities!).
4. **Exact conditional single-step marginal `Geom(1/2)`:** for any step `i`, positive prefix `pat` of
   length `i`, `a ≥ 1`, and `M ≥ pat.sum + a`, the joint density of `(vec_i = pat ∧ val_i = a)` on
   `Finset.range (2^M)` is `geomProb pat * 2^{-a}` (exact conditional fraction `2^{-a}` given `pat`!).
5. **Exact pairwise independence at arbitrary steps `i < k`:** for any positive prefix `pat₀` (`len = i`),
   `a ≥ 1`, middle `pat₁` (`len = k - i - 1`), `b ≥ 1`, and `M ≥ pat₀.sum + a + pat₁.sum + b`, the
   joint density of `(vec_i = pat₀ ∧ val_i = a ∧ middle = pat₁ ∧ val_k = b)` factorizes exactly as
   `geomProb pat₀ * 2^{-a} * geomProb pat₁ * 2^{-b}`.
6. **Exact truncated single-step marginal count on `Finset.range (2^M)`:** for `i ≥ 1, a ≥ 1, i + a ≤ M`,
   `#{j < 2^M : syrCValSum c (2j+1) i ≤ M - a ∧ syrCVal c (syrCIter c i (2j+1)) = a} = syrShortCount c i (M - a)`
   (density `2^{-a} * (syrShortCount c i (M - a) / 2^{M - a})`)! -/
theorem syracuse_valuations_exact_joint_and_pairwise_indep {c : ℕ} (hc : c % 2 = 1) :
    (∀ pat : List ℕ, (∀ a ∈ pat, 1 ≤ a) → ∀ M : ℕ, pat.sum ≤ M →
      (((Finset.range (2 ^ M)).filter
        (fun j => syrCValVec c (2 * j + 1) pat.length = pat)).card : ℚ) / (2 : ℚ) ^ M =
        geomProb pat) ∧
    (∀ pat₁ pat₂ : List ℕ, geomProb (pat₁ ++ pat₂) = geomProb pat₁ * geomProb pat₂) ∧
    (∀ pat : List ℕ, geomProb pat = (pat.map (fun a : ℕ => (2 : ℚ) ^ (-(a : ℤ)))).prod) ∧
    (∀ pat₁ pat₂ : List ℕ, (∀ a ∈ pat₁, 1 ≤ a) → (∀ a ∈ pat₂, 1 ≤ a) →
      ∀ M : ℕ, pat₁.sum + pat₂.sum ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) pat₁.length = pat₁ ∧
          syrCValVec c (syrCIter c pat₁.length (2 * j + 1)) pat₂.length = pat₂)).card : ℚ) / (2 : ℚ) ^ M =
        geomProb pat₁ * geomProb pat₂) ∧
    (∀ (i a M : ℕ) (pat : List ℕ), pat.length = i → (∀ b ∈ pat, 1 ≤ b) → 1 ≤ a → pat.sum + a ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) i = pat ∧
          syrCVal c (syrCIter c i (2 * j + 1)) = a)).card : ℚ) / (2 : ℚ) ^ M =
        geomProb pat * (2 : ℚ) ^ (-(a : ℤ))) ∧
    (∀ (i k a b M : ℕ) (pat₀ pat₁ : List ℕ), i < k → pat₀.length = i → pat₁.length = k - i - 1 →
      (∀ x ∈ pat₀, 1 ≤ x) → (∀ x ∈ pat₁, 1 ≤ x) → 1 ≤ a → 1 ≤ b →
      pat₀.sum + a + pat₁.sum + b ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) i = pat₀ ∧
          syrCVal c (syrCIter c i (2 * j + 1)) = a ∧
          syrCValVec c (syrCIter c (i + 1) (2 * j + 1)) (k - i - 1) = pat₁ ∧
          syrCVal c (syrCIter c k (2 * j + 1)) = b)).card : ℚ) / (2 : ℚ) ^ M =
        geomProb pat₀ * (2 : ℚ) ^ (-(a : ℤ)) * geomProb pat₁ * (2 : ℚ) ^ (-(b : ℤ))) ∧
    (∀ i a M : ℕ, 1 ≤ i → 1 ≤ a → i + a ≤ M →
      ((Finset.range (2 ^ M)).filter (fun j =>
          syrCValSum c (2 * j + 1) i ≤ M - a ∧
          syrCVal c (syrCIter c i (2 * j + 1)) = a)).card =
        syrShortCount c i (M - a)) := by
  have hprod : ∀ pat₁ pat₂ : List ℕ, geomProb (pat₁ ++ pat₂) = geomProb pat₁ * geomProb pat₂ := by
    intro pat₁ pat₂
    simp only [geomProb_eq_inv_pow, List.sum_append, pow_add, mul_inv]
  have hmap : ∀ pat : List ℕ, geomProb pat = (pat.map (fun a : ℕ => (2 : ℚ) ^ (-(a : ℤ)))).prod := by
    intro pat
    induction pat with
    | nil => simp [geomProb]
    | cons a rest ih =>
      rw [List.map_cons, List.prod_cons, ← ih]
      simp [geomProb_eq_inv_pow, pow_add]
      ring
  have hprefix_suffix : ∀ pat₁ pat₂ : List ℕ, (∀ a ∈ pat₁, 1 ≤ a) → (∀ a ∈ pat₂, 1 ≤ a) →
      ∀ M : ℕ, pat₁.sum + pat₂.sum ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) pat₁.length = pat₁ ∧
          syrCValVec c (syrCIter c pat₁.length (2 * j + 1)) pat₂.length = pat₂)).card : ℚ) / (2 : ℚ) ^ M =
        geomProb pat₁ * geomProb pat₂ := by
    intro pat₁ pat₂ h1 h2 M hM
    have hfilt :
        (Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) pat₁.length = pat₁ ∧
          syrCValVec c (syrCIter c pat₁.length (2 * j + 1)) pat₂.length = pat₂) =
        (Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) (pat₁ ++ pat₂).length = pat₁ ++ pat₂) := by
      ext j
      simp only [Finset.mem_filter, List.length_append, syrCValVec_add_21e]
      constructor
      · rintro ⟨hj, hA, hB⟩; exact ⟨hj, by rw [hA, hB]⟩
      · rintro ⟨hj, hAB⟩
        have hlen1 : (syrCValVec c (2 * j + 1) pat₁.length).length = pat₁.length :=
          syrCValVec_length_21e c (2 * j + 1) pat₁.length
        have ⟨hA, hB⟩ := (List.append_inj hAB hlen1)
        exact ⟨hj, hA, hB⟩
    rw [hfilt, card_vec_density_eq_geomProb hc (pat₁ ++ pat₂) (fun x hx => by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact h1 x hx1
      · exact h2 x hx2) (by simpa [List.sum_append] using hM), hprod]
  have hcond : ∀ (i a M : ℕ) (pat : List ℕ), pat.length = i → (∀ b ∈ pat, 1 ≤ b) → 1 ≤ a →
      pat.sum + a ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) i = pat ∧
          syrCVal c (syrCIter c i (2 * j + 1)) = a)).card : ℚ) / (2 : ℚ) ^ M =
        geomProb pat * (2 : ℚ) ^ (-(a : ℤ)) := by
    intro i a M pat hlen hpos ha hM
    subst hlen
    have h1 := hprefix_suffix pat [a] hpos (by simp [ha]) M (by simpa using hM)
    have hfilt :
        (Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) pat.length = pat ∧
          syrCVal c (syrCIter c pat.length (2 * j + 1)) = a) =
        (Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) pat.length = pat ∧
          syrCValVec c (syrCIter c pat.length (2 * j + 1)) ([a] : List ℕ).length = [a]) := by
      ext j
      simp [syrCValVec]
    rw [hfilt, h1]
    simp [geomProb]
  have hpair : ∀ (i k a b M : ℕ) (pat₀ pat₁ : List ℕ), i < k → pat₀.length = i →
      pat₁.length = k - i - 1 → (∀ x ∈ pat₀, 1 ≤ x) → (∀ x ∈ pat₁, 1 ≤ x) → 1 ≤ a → 1 ≤ b →
      pat₀.sum + a + pat₁.sum + b ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) i = pat₀ ∧
          syrCVal c (syrCIter c i (2 * j + 1)) = a ∧
          syrCValVec c (syrCIter c (i + 1) (2 * j + 1)) (k - i - 1) = pat₁ ∧
          syrCVal c (syrCIter c k (2 * j + 1)) = b)).card : ℚ) / (2 : ℚ) ^ M =
        geomProb pat₀ * (2 : ℚ) ^ (-(a : ℤ)) * geomProb pat₁ * (2 : ℚ) ^ (-(b : ℤ)) := by
    intro i k a b M pat₀ pat₁ hik hlen0 hlen1 hpos0 hpos1 ha hb hM
    set full := pat₀ ++ [a] ++ pat₁ ++ [b]
    have hfull_len : full.length = k + 1 := by
      simp [full, hlen0, hlen1]; omega
    have hfull_pos : ∀ x ∈ full, 1 ≤ x := by
      intro x hx
      simp only [full, List.mem_append, List.mem_singleton] at hx
      rcases hx with ((h0 | rfl) | h1) | rfl
      · exact hpos0 x h0
      · exact ha
      · exact hpos1 x h1
      · exact hb
    have hfull_sum : full.sum ≤ M := by
      simp only [full, List.sum_append, List.sum_singleton]; omega
    have hfilt :
        (Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) i = pat₀ ∧
          syrCVal c (syrCIter c i (2 * j + 1)) = a ∧
          syrCValVec c (syrCIter c (i + 1) (2 * j + 1)) (k - i - 1) = pat₁ ∧
          syrCVal c (syrCIter c k (2 * j + 1)) = b) =
        (Finset.range (2 ^ M)).filter (fun j =>
          syrCValVec c (2 * j + 1) full.length = full) := by
      ext j
      simp only [Finset.mem_filter]
      have hdecomp : syrCValVec c (2 * j + 1) full.length =
          syrCValVec c (2 * j + 1) i ++
          [syrCVal c (syrCIter c i (2 * j + 1))] ++
          syrCValVec c (syrCIter c (i + 1) (2 * j + 1)) (k - i - 1) ++
          [syrCVal c (syrCIter c k (2 * j + 1))] := by
        rw [hfull_len, show k + 1 = k + 1 from rfl, syrCValVec_add_21e]
        have hstep_b : syrCValVec c (syrCIter c k (2 * j + 1)) 1 =
            [syrCVal c (syrCIter c k (2 * j + 1))] := by simp [syrCValVec]
        rw [hstep_b]
        congr 1
        conv_lhs => rw [show k = (i + 1) + (k - i - 1) by omega]
        rw [syrCValVec_add_21e, syrCValVec_add_21e]
        have hstep_a : syrCValVec c (syrCIter c i (2 * j + 1)) 1 =
            [syrCVal c (syrCIter c i (2 * j + 1))] := by simp [syrCValVec]
        rw [hstep_a]
      rw [hdecomp]
      constructor
      · rintro ⟨hj, h0, ha', h1, hb'⟩
        exact ⟨hj, by simp [full, h0, ha', h1, hb']⟩
      · rintro ⟨hj, heq⟩
        have hl1 : (syrCValVec c (2 * j + 1) i ++ [syrCVal c (syrCIter c i (2 * j + 1))] ++
            syrCValVec c (syrCIter c (i + 1) (2 * j + 1)) (k - i - 1)).length =
            (pat₀ ++ [a] ++ pat₁).length := by
          simp [syrCValVec_length_21e, hlen0, hlen1]
        obtain ⟨heq1, hlast⟩ := List.append_inj heq hl1
        have hl2 : (syrCValVec c (2 * j + 1) i ++ [syrCVal c (syrCIter c i (2 * j + 1))]).length =
            (pat₀ ++ [a]).length := by
          simp [syrCValVec_length_21e, hlen0]
        obtain ⟨heq2, hmid⟩ := List.append_inj heq1 hl2
        have hl3 : (syrCValVec c (2 * j + 1) i).length = pat₀.length := by
          rw [syrCValVec_length_21e, hlen0]
        obtain ⟨h0, ha_list⟩ := List.append_inj heq2 hl3
        exact ⟨hj, h0, List.singleton_injective ha_list, hmid, List.singleton_injective hlast⟩
    rw [hfilt, card_vec_density_eq_geomProb hc full hfull_pos hfull_sum]
    dsimp only [full]
    rw [hprod, hprod, hprod]
    simp [geomProb]
  have htrunc : ∀ i a M : ℕ, 1 ≤ i → 1 ≤ a → i + a ≤ M →
      ((Finset.range (2 ^ M)).filter (fun j =>
          syrCValSum c (2 * j + 1) i ≤ M - a ∧
          syrCVal c (syrCIter c i (2 * j + 1)) = a)).card =
        syrShortCount c i (M - a) := by
    intro i a M hi ha hia
    set M' := M - a
    set A := (Finset.range (2 ^ M)).filter (fun j =>
      syrCValSum c (2 * j + 1) i ≤ M' ∧ syrCVal c (syrCIter c i (2 * j + 1)) = a)
    set B := (Finset.range (2 ^ M')).filter (fun j => syrCValSum c (2 * j + 1) i ≤ M')
    change A.card = B.card
    -- Partition both sides fiberwise by `pat = syrCValVec c (2 * j + 1) i`!
    set P := B.image (fun j => syrCValVec c (2 * j + 1) i)
    have hmapsA : ∀ j ∈ A, syrCValVec c (2 * j + 1) i ∈ P := by
      intro j hj
      simp only [A, Finset.mem_filter, Finset.mem_range] at hj
      set pat := syrCValVec c (2 * j + 1) i
      have hpos : ∀ x ∈ pat, 1 ≤ x := syrCValVec_pos_21e hc (by omega) i
      have hlen : pat.length = i := syrCValVec_length_21e c (2 * j + 1) i
      have hsum : pat.sum ≤ M' := by rw [← syrCValSum_eq_vec_sum_21e]; exact hj.2.1
      obtain ⟨r, ⟨hr_lt, hr_odd, hr_iff⟩, _⟩ := (syracuse_prefix_residue_count hc pat hpos).1
      set j0 := r / 2
      have hr_eq : 2 * j0 + 1 = r := by omega
      have hj0_lt : j0 < 2 ^ M' := by
        have h1 : r < 2 ^ (M' + 1) := lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [pow_succ'] at h1; omega
      have hj0_vec : syrCValVec c (2 * j0 + 1) i = pat := by
        rw [← hlen]; exact (hr_iff (2 * j0 + 1) (by omega)).mpr (by rw [hr_eq, Nat.mod_eq_of_lt hr_lt])
      have hj0_B : j0 ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj0_lt, by rw [syrCValSum_eq_vec_sum_21e, hj0_vec]; exact hsum⟩
      exact Finset.mem_image.mpr ⟨j0, hj0_B, hj0_vec⟩
    have hmapsB : ∀ j ∈ B, syrCValVec c (2 * j + 1) i ∈ P :=
      fun j hj => Finset.mem_image_of_mem _ hj
    rw [Finset.card_eq_sum_card_fiberwise hmapsA, Finset.card_eq_sum_card_fiberwise hmapsB]
    refine Finset.sum_congr rfl fun pat hpat => ?_
    obtain ⟨j0, hj0B, rfl⟩ := Finset.mem_image.mp hpat
    simp only [B, Finset.mem_filter, Finset.mem_range] at hj0B
    set pat := syrCValVec c (2 * j0 + 1) i
    have hlen : pat.length = i := syrCValVec_length_21e c (2 * j0 + 1) i
    have hpos : ∀ x ∈ pat, 1 ≤ x := syrCValVec_pos_21e hc (by omega) i
    have hsum : pat.sum ≤ M' := by rw [← syrCValSum_eq_vec_sum_21e]; exact hj0B.2
    have hcardB :
        (B.filter (fun j => syrCValVec c (2 * j + 1) i = pat)).card = 2 ^ (M' - pat.sum) := by
      have hEq : B.filter (fun j => syrCValVec c (2 * j + 1) i = pat) =
          (Finset.range (2 ^ M')).filter (fun j => syrCValVec c (2 * j + 1) pat.length = pat) := by
        ext j
        simp only [B, Finset.mem_filter, Finset.mem_range, hlen]
        constructor
        · rintro ⟨⟨hj, _⟩, hv⟩; exact ⟨hj, hv⟩
        · rintro ⟨hj, hv⟩; exact ⟨⟨hj, by rw [syrCValSum_eq_vec_sum_21e, hv]; exact hsum⟩, hv⟩
      rw [hEq]
      exact (syracuse_prefix_residue_count hc pat hpos).2.2 M' hsum
    have hcardA :
        (A.filter (fun j => syrCValVec c (2 * j + 1) i = pat)).card = 2 ^ (M - (pat.sum + a)) := by
      have hEq : A.filter (fun j => syrCValVec c (2 * j + 1) i = pat) =
          (Finset.range (2 ^ M)).filter
            (fun j => syrCValVec c (2 * j + 1) (pat ++ [a]).length = pat ++ [a]) := by
        ext j
        simp only [A, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton,
          hlen, syrCValVec_add_21e]
        have hstep1 : syrCValVec c (syrCIter c i (2 * j + 1)) 1 =
            [syrCVal c (syrCIter c i (2 * j + 1))] := by simp [syrCValVec]
        rw [hstep1]
        constructor
        · rintro ⟨⟨hj, _, hva⟩, hv⟩; exact ⟨hj, by rw [hv, hva]⟩
        · rintro ⟨hj, hcat⟩
          have hl : (syrCValVec c (2 * j + 1) i).length = pat.length := by
            rw [syrCValVec_length_21e, hlen]
          obtain ⟨hv, hva_list⟩ := List.append_inj hcat hl
          have hva := List.singleton_injective hva_list
          exact ⟨⟨hj, by rw [syrCValSum_eq_vec_sum_21e, hv]; exact hsum, hva⟩, hv⟩
      rw [hEq]
      have hpos' : ∀ x ∈ pat ++ [a], 1 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hpos x hx1
        · simp only [List.mem_singleton] at hx2; omega
      have hsum' : (pat ++ [a]).sum ≤ M := by simp [List.sum_append]; omega
      simpa [List.sum_append] using (syracuse_prefix_residue_count hc (pat ++ [a]) hpos').2.2 M hsum'
    rw [hcardA, hcardB, show M - (pat.sum + a) = M' - pat.sum by dsimp only [M']; omega]
  exact ⟨fun pat hpos M hM => card_vec_density_eq_geomProb hc pat hpos hM,
    hprod, hmap, hprefix_suffix, hcond, hpair, htrunc⟩

/-- **Pillar 1.2a — Exact Negative-Binomial PMF of `syrCValSum c (2j + 1) K` Mod `2^{M + 1}`:**
For EVERY odd multiplier `c` (`c % 2 = 1`) and EVERY `1 ≤ K ≤ S ≤ M`:
1. `#{j < 2^M : syrCValSum c (2j + 1) K = S} = C(S - 1, K - 1) * 2^{M - S}`, AND
2. Exact density: `#{j < 2^M : syrCValSum c (2j + 1) K = S} / 2^M = C(S - 1, K - 1) / 2^S`. -/
theorem syracuse_valuation_sum_exact_pmf {c K S M : ℕ} (hc : c % 2 = 1) (hK : 1 ≤ K)
    (hKS : K ≤ S) (hSM : S ≤ M) :
    ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K = S)).card =
      Nat.choose (S - 1) (K - 1) * 2 ^ (M - S) ∧
    (((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K = S)).card : ℝ) / (2 : ℝ) ^ M =
      (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S := by
  have hcard : ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K = S)).card =
      Nat.choose (S - 1) (K - 1) * 2 ^ (M - S) := by
    by_cases hEq : S = K
    · subst hEq
      have hfilt : (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) S = S) =
          (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) S ≤ S) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, heq⟩; exact ⟨hj, by omega⟩
        · rintro ⟨hj, hle⟩
          have hge := syrCValSum_ge_K_21e hc (by omega : (2 * j + 1) % 2 = 1) S
          exact ⟨hj, by omega⟩
      rw [hfilt, card_short_sum_lift_21e hc hSM,
        (syracuse_short_sum_exact_binomial hc hK le_rfl).2.1]
      simp
    · have hS_gt : K < S := by omega
      have hS1_ge : K ≤ S - 1 := by omega
      have hS1_le : S - 1 ≤ M := by omega
      have hdisj : Disjoint
          ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ S - 1))
          ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K = S)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      have hunion :
          (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ S) =
          (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ S - 1) ∪
          (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K = S) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hj, hle⟩
          by_cases hEq' : syrCValSum c (2 * j + 1) K = S
          · exact Or.inr ⟨hj, hEq'⟩
          · exact Or.inl ⟨hj, by omega⟩
        · rintro (⟨hj, hle⟩ | ⟨hj, hEq'⟩) <;> exact ⟨hj, by omega⟩
      have hadd := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj,
        card_short_sum_lift_21e hc hSM, card_short_sum_lift_21e hc hS1_le] at hadd
      have hbinS := (syracuse_short_sum_exact_binomial hc hK hKS).2.1
      have hbinS1 := (syracuse_short_sum_exact_binomial hc hK hS1_ge).2.1
      have hstep : syrShortCount c K S =
          Nat.choose (S - 1) (K - 1) + 2 * syrShortCount c K (S - 1) := by
        rw [hbinS, hbinS1]
        have hI : Finset.Icc K S = insert S (Finset.Icc K (S - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_le : t ≤ S - 1 := (Finset.mem_Icc.mp ht).2
        rw [show S - t = (S - 1 - t) + 1 by omega, pow_succ']
        ring
      have hpow_shift : 2 ^ (M - (S - 1)) = 2 * 2 ^ (M - S) := by
        rw [show M - (S - 1) = (M - S) + 1 by omega, pow_succ']
      rw [hstep, hpow_shift] at hadd
      have hmul_eq : (Nat.choose (S - 1) (K - 1) + 2 * syrShortCount c K (S - 1)) * 2 ^ (M - S) =
          syrShortCount c K (S - 1) * (2 * 2 ^ (M - S)) +
          Nat.choose (S - 1) (K - 1) * 2 ^ (M - S) := by ring
      omega
  refine ⟨hcard, ?_⟩
  rw [hcard]
  push_cast
  have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ S * (2 : ℝ) ^ (M - S) := by
    rw [← pow_add, Nat.add_sub_of_le hSM]
  rw [hpow]
  have h1 : (2 : ℝ) ^ (M - S) ≠ 0 := by positivity
  field_simp [h1]

/-- Exact Pascal recurrence for `binomLowerTail`:
`binomLowerTail (K + 1) (M + 1) = binomLowerTail K M + C(M, K) / 2^{M + 1}`. -/
private theorem binomLowerTail_succ_succ (K M : ℕ) :
    binomLowerTail (K + 1) (M + 1) =
      binomLowerTail K M + (Nat.choose M K : ℝ) / (2 : ℝ) ^ (M + 1) := by
  unfold binomLowerTail
  have hsum : ∑ j ∈ Finset.range (K + 1), Nat.choose (M + 1) j =
      2 * (∑ j ∈ Finset.range K, Nat.choose M j) + Nat.choose M K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.choose_succ_succ]
      ring
  have hsumR : ∑ j ∈ Finset.range (K + 1), (Nat.choose (M + 1) j : ℝ) =
      2 * (∑ j ∈ Finset.range K, (Nat.choose M j : ℝ)) + (Nat.choose M K : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR, pow_succ']
  have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
  field_simp [h2M]

/-- Exact complement identity: `∑_{S=K}^M C(S - 1, K - 1) / 2^S = 1 - binomLowerTail K M`. -/
private theorem negBinom_sum_eq_one_sub_binomLowerTail {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S =
      1 - binomLowerTail K M := by
  have h1 := syracuse_short_sum_exact_binomial (c := 3) (by decide) hK hKM
  rw [← h1.2.2, h1.1]
  unfold binomLowerTail
  have htot := Nat.sum_range_choose M
  have hsplit : ∑ j ∈ Finset.range (M + 1), Nat.choose M j =
      (∑ j ∈ Finset.range K, Nat.choose M j) + ∑ j ∈ Finset.Icc K M, Nat.choose M j := by
    have hdisj : Disjoint (Finset.range K) (Finset.Icc K M) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.range (M + 1) = Finset.range K ∪ Finset.Icc K M := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union hdisj]
  have htotR : (∑ j ∈ Finset.range K, (Nat.choose M j : ℝ)) +
      ((∑ j ∈ Finset.Icc K M, Nat.choose M j : ℕ) : ℝ) = (2 : ℝ) ^ M := by
    have hnat : (∑ j ∈ Finset.range K, Nat.choose M j) + ∑ j ∈ Finset.Icc K M, Nat.choose M j =
        2 ^ M := by linarith
    exact_mod_cast hnat
  have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
  field_simp [h2M]
  linarith

/-- Elementary parameter upper-tail Chernoff bound on `binomLowerTail K M`:
for ALL `K, M : ℕ` and ALL `0 < s ≤ 1`,
`binomLowerTail K M ≤ ((1 + s) / 2)^M / s^K` AND (when `1 ≤ K, 1 ≤ M`)
`binomLowerTail K (M - 1) ≤ ((1 + s) / 2)^M / s^K`. -/
private theorem binomLowerTail_chernoff_param {K M : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    binomLowerTail K M ≤ ((1 + s) / 2) ^ M / s ^ K ∧
    (1 ≤ K → 1 ≤ M → binomLowerTail K (M - 1) ≤ ((1 + s) / 2) ^ M / s ^ K) := by
  have hmain : ∀ k m : ℕ, 1 ≤ k →
      s ^ (k - 1) * (∑ j ∈ Finset.range k, (Nat.choose m j : ℝ)) ≤ (1 + s) ^ m := by
    intro k m hk
    rw [Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range k, s ^ (k - 1) * (Nat.choose m j : ℝ) ≤
        ∑ j ∈ Finset.range k, s ^ j * (Nat.choose m j : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0.le hs1 hj_le) (Nat.cast_nonneg _)
    have hsub : (Finset.range k).filter (fun j => j ≤ m) ⊆ Finset.range (m + 1) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    have h2 : ∑ j ∈ Finset.range k, s ^ j * (Nat.choose m j : ℝ) =
        ∑ j ∈ (Finset.range k).filter (fun j => j ≤ m), s ^ j * (Nat.choose m j : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
      have hgt : m < j := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    have h3 : ∑ j ∈ (Finset.range k).filter (fun j => j ≤ m), s ^ j * (Nat.choose m j : ℝ) ≤
        ∑ j ∈ Finset.range (m + 1), s ^ j * (Nat.choose m j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hbin : (1 + s) ^ m = ∑ j ∈ Finset.range (m + 1), s ^ j * (Nat.choose m j : ℝ) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp
    linarith
  constructor
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [binomLowerTail]; positivity
    · have h0 := hmain K M hK
      have hpow : s ^ K ≤ s ^ (K - 1) := pow_le_pow_of_le_one hs0.le hs1 (Nat.sub_le K 1)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, (Nat.choose M j : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h1 : s ^ K * (∑ j ∈ Finset.range K, (Nat.choose M j : ℝ)) ≤ (1 + s) ^ M :=
        (mul_le_mul_of_nonneg_right hpow hsum_nn).trans h0
      unfold binomLowerTail
      rw [div_pow, div_div, mul_comm ((2 : ℝ) ^ M) (s ^ K), ← div_div,
        div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ M),
        le_div_iff₀ (by positivity : (0 : ℝ) < s ^ K)]
      linarith
  · intro hK hM
    have h0 := hmain K (M - 1) hK
    have h2s : 2 * s ≤ 1 + s := by linarith
    have hmul : s ^ K * (2 * ∑ j ∈ Finset.range K, (Nat.choose (M - 1) j : ℝ)) ≤ (1 + s) ^ M := by
      have hpowK : s ^ K = s * s ^ (K - 1) := by
        rw [← pow_succ', show K - 1 + 1 = K by omega]
      have hpowM : (1 + s) ^ M = (1 + s) * (1 + s) ^ (M - 1) := by
        rw [← pow_succ', show M - 1 + 1 = M by omega]
      rw [hpowK, hpowM]
      calc s * s ^ (K - 1) * (2 * ∑ j ∈ Finset.range K, (Nat.choose (M - 1) j : ℝ))
          = (2 * s) * (s ^ (K - 1) * ∑ j ∈ Finset.range K, (Nat.choose (M - 1) j : ℝ)) := by ring
        _ ≤ (1 + s) * (1 + s) ^ (M - 1) :=
            mul_le_mul h2s h0 (by positivity) (by positivity)
    unfold binomLowerTail
    have h2M : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_succ', show M - 1 + 1 = M by omega]
    rw [div_pow, div_div, mul_comm ((2 : ℝ) ^ M) (s ^ K), ← div_div, h2M]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := by positivity
    have hpos2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (M - 1) := by positivity
    have hpos3 : (0 : ℝ) < s ^ K := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2, div_mul_eq_mul_div, le_div_iff₀ hpos3]
    have : (∑ j ∈ Finset.range K, (Nat.choose (M - 1) j : ℝ)) * (2 * (2 : ℝ) ^ (M - 1)) * s ^ K =
        (s ^ K * (2 * ∑ j ∈ Finset.range K, (Nat.choose (M - 1) j : ℝ))) * (2 : ℝ) ^ (M - 1) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hmul hpos1.le

/-- Exponential `(3/4)^M` tail bound on `binomLowerTail K M` for `M ≥ 8 * K` (`1 ≤ K`). -/
private theorem binomLowerTail_le_three_quarters_pow {K M : ℕ} (_hK : 1 ≤ K) (hM : 8 * K ≤ M) :
    binomLowerTail K M ≤ (3 / 4 : ℝ) ^ M := by
  have h1 := (binomLowerTail_chernoff_param (K := K) (M := M) (s := 1 / 4) (by norm_num) (by norm_num)).1
  have hsimp : ((1 + (1 / 4 : ℝ)) / 2) ^ M / (1 / 4 : ℝ) ^ K = (5 / 8 : ℝ) ^ M * (4 : ℝ) ^ K := by
    rw [show (1 + (1 / 4 : ℝ)) / 2 = (5 / 8 : ℝ) by norm_num, div_eq_mul_inv, ← inv_pow]
    norm_num
  rw [hsimp] at h1
  have hsplit : (5 / 8 : ℝ) ^ M * (4 : ℝ) ^ K =
      ((5 / 8 : ℝ) ^ 8 * 4) ^ K * (5 / 8 : ℝ) ^ (M - 8 * K) := by
    rw [mul_pow, ← pow_mul]
    calc (5 / 8 : ℝ) ^ M * (4 : ℝ) ^ K
        = (5 / 8 : ℝ) ^ (8 * K + (M - 8 * K)) * (4 : ℝ) ^ K := by rw [Nat.add_sub_of_le hM]
      _ = (5 / 8 : ℝ) ^ (8 * K) * (4 : ℝ) ^ K * (5 / 8 : ℝ) ^ (M - 8 * K) := by rw [pow_add]; ring
  have hbase : (5 / 8 : ℝ) ^ 8 * 4 ≤ (3 / 4 : ℝ) ^ 8 := by norm_num
  have hbound : ((5 / 8 : ℝ) ^ 8 * 4) ^ K * (5 / 8 : ℝ) ^ (M - 8 * K) ≤ (3 / 4 : ℝ) ^ M := by
    calc ((5 / 8 : ℝ) ^ 8 * 4) ^ K * (5 / 8 : ℝ) ^ (M - 8 * K)
        ≤ ((3 / 4 : ℝ) ^ 8) ^ K * (3 / 4 : ℝ) ^ (M - 8 * K) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hbase K)
            (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity) (by positivity)
      _ = (3 / 4 : ℝ) ^ (8 * K + (M - 8 * K)) := by rw [← pow_mul, ← pow_add]
      _ = (3 / 4 : ℝ) ^ M := by rw [Nat.add_sub_of_le hM]
  exact h1.trans (hsplit.le.trans hbound)

/-- Standard binomial absorption identity: `(n + 1) * C(n, k) = (k + 1) * C(n + 1, k + 1)`. -/
private theorem succ_mul_choose_21e (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      have hc2 : Nat.choose (n + 2) (k + 2) = Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) + Nat.choose (n + 1) (k + 1) := by rw [hc1]
        _ = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
        _ = (k + 1) * Nat.choose (n + 1) (k + 1) + (k + 2) * Nat.choose (n + 1) (k + 2) +
            Nat.choose (n + 1) (k + 1) := by rw [h1, h2]
        _ = (k + 1 + 1) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) := by ring
        _ = (k + 1 + 1) * Nat.choose (n + 1 + 1) (k + 1 + 1) := by rw [← hc2]

/-- **Pillar 1.2b Flagship — Exact Finite-Modulus Moments (`E[S_K] = 2K`, `Var(S_K) = 2K`) & Exponential Tail Convergence:**
For EVERY odd multiplier `c` (`c % 2 = 1`, covering both `3n + 1` and `5n + 1`) and EVERY `1 ≤ K`:
1. **Exact finite-modulus mean (`∀ M ≥ K`):**
   `syrTruncMean c K M = ∑ S ∈ Icc K M, S * C(S - 1, K - 1) / 2^S = 2 * K * (1 - binomLowerTail (K + 1) (M + 1))`.
2. **Exact finite-modulus variance (`∀ M ≥ K`):**
   `syrTruncVar c K M = ∑ S ∈ Icc K M, (S - 2*K)^2 * C(S - 1, K - 1) / 2^S`
   `= 2 * K - 2 * K * binomLowerTail (K + 1) (M + 1) - K * (M + 1 - 2*K) * C(M, K) / 2^M`.
3. **Explicit closed-form exponential tails (`∀ M ≥ 8 * (K + 1)`):**
   `0 ≤ 2*K - syrTruncMean c K M ≤ 2*K * (3/4)^M` AND
   `0 ≤ 2*K - syrTruncVar c K M ≤ M^2 * (3/4)^M`.
4. **Exact convergence `E[S_K] → 2K` and `Var(S_K) → 2K`:** for every `ε > 0`, there exists `M₀`
   such that for all `M ≥ M₀`, `|syrTruncMean c K M - 2 * K| < ε` and `|syrTruncVar c K M - 2 * K| < ε`! -/
theorem syracuse_exact_moments_mean_and_variance {c K : ℕ} (hc : c % 2 = 1) (hK : 1 ≤ K) :
    (∀ M : ℕ, K ≤ M →
      syrTruncMean c K M =
        ∑ S ∈ Finset.Icc K M, (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ∧
      syrTruncMean c K M = 2 * (K : ℝ) * (1 - binomLowerTail (K + 1) (M + 1))) ∧
    (∀ M : ℕ, K ≤ M →
      syrTruncVar c K M =
        ∑ S ∈ Finset.Icc K M, ((S : ℝ) - 2 * (K : ℝ)) ^ 2 * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ∧
      syrTruncVar c K M =
        2 * (K : ℝ) - 2 * (K : ℝ) * binomLowerTail (K + 1) (M + 1) -
        (K : ℝ) * (((M + 1 : ℕ) : ℝ) - 2 * (K : ℝ)) * (Nat.choose M K : ℝ) / (2 : ℝ) ^ M) ∧
    (∀ M : ℕ, 8 * (K + 1) ≤ M →
      0 ≤ 2 * (K : ℝ) - syrTruncMean c K M ∧
      2 * (K : ℝ) - syrTruncMean c K M ≤ 2 * (K : ℝ) * (3 / 4 : ℝ) ^ M ∧
      0 ≤ 2 * (K : ℝ) - syrTruncVar c K M ∧
      2 * (K : ℝ) - syrTruncVar c K M ≤ (M : ℝ) ^ 2 * (3 / 4 : ℝ) ^ M) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      |syrTruncMean c K M - 2 * (K : ℝ)| < ε ∧ |syrTruncVar c K M - 2 * (K : ℝ)| < ε) := by
  -- Helper: fiberwise rewrite of any function of `syrCValSum c (2j + 1) K` on `{j < 2^M : S_K ≤ M}`
  have hfiber : ∀ (M : ℕ) (f : ℕ → ℝ), K ≤ M →
      (∑ j ∈ (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M),
        f (syrCValSum c (2 * j + 1) K)) / (2 : ℝ) ^ M =
      ∑ S ∈ Finset.Icc K M, f S * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S := by
    intro M f hKM
    set F := (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M)
    have hmaps : ∀ j ∈ F, syrCValSum c (2 * j + 1) K ∈ Finset.Icc K M := by
      intro j hj
      simp only [F, Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨syrCValSum_ge_K_21e hc (by omega) K, hj.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS => ?_
    have ⟨hKS, hSM⟩ := Finset.mem_Icc.mp hS
    have hcongr : ∑ j ∈ F.filter (fun j => syrCValSum c (2 * j + 1) K = S),
        f (syrCValSum c (2 * j + 1) K) =
        ((F.filter (fun j => syrCValSum c (2 * j + 1) K = S)).card : ℝ) * f S := by
      have h1 : ∑ j ∈ F.filter (fun j => syrCValSum c (2 * j + 1) K = S),
          f (syrCValSum c (2 * j + 1) K) =
          ∑ _j ∈ F.filter (fun j => syrCValSum c (2 * j + 1) K = S), f S :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hfeq : F.filter (fun j => syrCValSum c (2 * j + 1) K = S) =
        (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K = S) := by
      ext j; simp only [F, Finset.mem_filter]; constructor
      · rintro ⟨⟨hj, _⟩, heq⟩; exact ⟨hj, heq⟩
      · rintro ⟨hj, heq⟩; exact ⟨⟨hj, by omega⟩, heq⟩
    rw [hcongr, hfeq, mul_comm _ (f S), mul_div_assoc,
      (syracuse_valuation_sum_exact_pmf hc hK hKS hSM).2, mul_div_assoc]
  -- Exact closed-form for `E1(K, M)` via `S * C(S - 1, K - 1) = K * C(S, K)`
  have hE1_closed : ∀ M : ℕ, K ≤ M →
      ∑ S ∈ Finset.Icc K M, (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S =
        2 * (K : ℝ) * (1 - binomLowerTail (K + 1) (M + 1)) := by
    intro M hKM
    have hshift :
        ∑ S ∈ Finset.Icc K M, (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S =
        2 * (K : ℝ) * ∑ T ∈ Finset.Icc (K + 1) (M + 1),
          (Nat.choose (T - 1) ((K + 1) - 1) : ℝ) / (2 : ℝ) ^ T := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S + 1) ?_ ?_ ?_ ?_
      · intro S hS; simp only [Finset.mem_Icc] at hS ⊢; omega
      · intro S₁ _ S₂ _ heq; omega
      · intro T hT; refine ⟨T - 1, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hT ⊢; omega)
      · intro S hS
        have hKS : K ≤ S := (Finset.mem_Icc.mp hS).1
        have habs : S * Nat.choose (S - 1) (K - 1) = K * Nat.choose S K := by
          obtain ⟨s', hs'⟩ : ∃ s', S = s' + 1 := ⟨S - 1, by omega⟩
          obtain ⟨k', hk'⟩ : ∃ k', K = k' + 1 := ⟨K - 1, by omega⟩
          rw [hs', hk']
          simp only [Nat.add_sub_cancel]
          have h := succ_mul_choose_21e s' k'
          linarith
        have habsR : (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) = (K : ℝ) * (Nat.choose S K : ℝ) := by
          exact_mod_cast habs
        simp only [Nat.add_sub_cancel]
        rw [habsR, pow_succ']
        have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
        field_simp [h2S]
    rw [hshift, negBinom_sum_eq_one_sub_binomLowerTail (by omega) (by omega)]
  -- Exact closed-form for `∑ S * (S + 1) * C(S - 1, K - 1) / 2^S`
  have hE12_closed : ∀ M : ℕ, K ≤ M →
      ∑ S ∈ Finset.Icc K M, (S : ℝ) * ((S : ℝ) + 1) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S =
        4 * (K : ℝ) * ((K : ℝ) + 1) * (1 - binomLowerTail (K + 2) (M + 2)) := by
    intro M hKM
    have hshift :
        ∑ S ∈ Finset.Icc K M, (S : ℝ) * ((S : ℝ) + 1) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S =
        4 * (K : ℝ) * ((K : ℝ) + 1) * ∑ T ∈ Finset.Icc (K + 2) (M + 2),
          (Nat.choose (T - 1) ((K + 2) - 1) : ℝ) / (2 : ℝ) ^ T := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S + 2) ?_ ?_ ?_ ?_
      · intro S hS; simp only [Finset.mem_Icc] at hS ⊢; omega
      · intro S₁ _ S₂ _ heq; omega
      · intro T hT; refine ⟨T - 2, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hT ⊢; omega)
      · intro S hS
        have hKS : K ≤ S := (Finset.mem_Icc.mp hS).1
        have habs1 : S * Nat.choose (S - 1) (K - 1) = K * Nat.choose S K := by
          obtain ⟨s', hs'⟩ : ∃ s', S = s' + 1 := ⟨S - 1, by omega⟩
          obtain ⟨k', hk'⟩ : ∃ k', K = k' + 1 := ⟨K - 1, by omega⟩
          rw [hs', hk']; simp only [Nat.add_sub_cancel]
          have h := succ_mul_choose_21e s' k'; linarith
        have habs2 : (S + 1) * Nat.choose S K = (K + 1) * Nat.choose (S + 1) (K + 1) := by
          have h := succ_mul_choose_21e S K; linarith
        have habs : S * (S + 1) * Nat.choose (S - 1) (K - 1) =
            K * (K + 1) * Nat.choose (S + 1) (K + 1) := by
          calc S * (S + 1) * Nat.choose (S - 1) (K - 1)
              = (S + 1) * (S * Nat.choose (S - 1) (K - 1)) := by ring
            _ = (S + 1) * (K * Nat.choose S K) := by rw [habs1]
            _ = K * ((S + 1) * Nat.choose S K) := by ring
            _ = K * ((K + 1) * Nat.choose (S + 1) (K + 1)) := by rw [habs2]
            _ = K * (K + 1) * Nat.choose (S + 1) (K + 1) := by ring
        have habsR : (S : ℝ) * ((S : ℝ) + 1) * (Nat.choose (S - 1) (K - 1) : ℝ) =
            (K : ℝ) * ((K : ℝ) + 1) * (Nat.choose (S + 1) (K + 1) : ℝ) := by
          exact_mod_cast habs
        rw [show S + 2 - 1 = S + 1 by omega, show K + 2 - 1 = K + 1 by omega, habsR,
          show (2 : ℝ) ^ (S + 2) = 4 * (2 : ℝ) ^ S by rw [pow_add]; ring]
        have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
        field_simp [h2S]
    rw [hshift, negBinom_sum_eq_one_sub_binomLowerTail (by omega) (by omega)]
  -- Part 1: Exact finite-modulus mean
  have hmean : ∀ M : ℕ, K ≤ M →
      syrTruncMean c K M =
        ∑ S ∈ Finset.Icc K M, (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ∧
      syrTruncMean c K M = 2 * (K : ℝ) * (1 - binomLowerTail (K + 1) (M + 1)) := by
    intro M hKM
    have h1 : syrTruncMean c K M =
        ∑ S ∈ Finset.Icc K M, (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S :=
      hfiber M (fun S => (S : ℝ)) hKM
    exact ⟨h1, h1.trans (hE1_closed M hKM)⟩
  -- Part 2: Exact finite-modulus variance
  have hvar : ∀ M : ℕ, K ≤ M →
      syrTruncVar c K M =
        ∑ S ∈ Finset.Icc K M, ((S : ℝ) - 2 * (K : ℝ)) ^ 2 * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ∧
      syrTruncVar c K M =
        2 * (K : ℝ) - 2 * (K : ℝ) * binomLowerTail (K + 1) (M + 1) -
        (K : ℝ) * (((M + 1 : ℕ) : ℝ) - 2 * (K : ℝ)) * (Nat.choose M K : ℝ) / (2 : ℝ) ^ M := by
    intro M hKM
    have h1 : syrTruncVar c K M =
        ∑ S ∈ Finset.Icc K M, ((S : ℝ) - 2 * (K : ℝ)) ^ 2 * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S :=
      hfiber M (fun S => ((S : ℝ) - 2 * (K : ℝ)) ^ 2) hKM
    refine ⟨h1, ?_⟩
    rw [h1]
    have hdecomp :
        ∑ S ∈ Finset.Icc K M, ((S : ℝ) - 2 * (K : ℝ)) ^ 2 * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S =
        (∑ S ∈ Finset.Icc K M, (S : ℝ) * ((S : ℝ) + 1) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S) -
        (4 * (K : ℝ) + 1) * (∑ S ∈ Finset.Icc K M, (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S) +
        4 * (K : ℝ) ^ 2 * (∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hdecomp, hE12_closed M hKM, hE1_closed M hKM, negBinom_sum_eq_one_sub_binomLowerTail hK hKM]
    have hq1 := binomLowerTail_succ_succ K M
    have hq2 := binomLowerTail_succ_succ (K + 1) (M + 1)
    have habs : (K + 1) * Nat.choose (M + 1) (K + 1) = (M + 1) * Nat.choose M K := by
      have := succ_mul_choose_21e M K; linarith
    have habsR : ((K : ℝ) + 1) * (Nat.choose (M + 1) (K + 1) : ℝ) =
        ((M + 1 : ℕ) : ℝ) * (Nat.choose M K : ℝ) := by exact_mod_cast habs
    have hq2_term : 4 * (K : ℝ) * ((K : ℝ) + 1) * ((Nat.choose (M + 1) (K + 1) : ℝ) / (2 : ℝ) ^ (M + 2)) =
        (K : ℝ) * ((M + 1 : ℕ) : ℝ) * (Nat.choose M K : ℝ) / (2 : ℝ) ^ M := by
      rw [show (2 : ℝ) ^ (M + 2) = 4 * (2 : ℝ) ^ M by rw [pow_add]; ring]
      have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
      calc 4 * (K : ℝ) * ((K : ℝ) + 1) * ((Nat.choose (M + 1) (K + 1) : ℝ) / (4 * (2 : ℝ) ^ M))
          = (K : ℝ) * (((K : ℝ) + 1) * (Nat.choose (M + 1) (K + 1) : ℝ)) / (2 : ℝ) ^ M := by
            field_simp [h2M]
        _ = (K : ℝ) * ((M + 1 : ℕ) : ℝ) * (Nat.choose M K : ℝ) / (2 : ℝ) ^ M := by
            rw [habsR]; ring
    have hq1_term : 4 * (K : ℝ) ^ 2 * ((Nat.choose M K : ℝ) / (2 : ℝ) ^ (M + 1)) =
        2 * (K : ℝ) ^ 2 * (Nat.choose M K : ℝ) / (2 : ℝ) ^ M := by
      rw [pow_succ']
      have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [h2M]; ring
    -- Express `Q(K, M)` and `Q(K+2, M+2)` in terms of `Q(K+1, M+1)`
    have hq0 : binomLowerTail K M = binomLowerTail (K + 1) (M + 1) - (Nat.choose M K : ℝ) / (2 : ℝ) ^ (M + 1) := by
      linarith
    rw [hq2, hq0]
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    linear_combination -hq2_term + hq1_term
  -- Part 3: Explicit closed-form exponential tails for `M ≥ 8 * (K + 1)`
  have htails : ∀ M : ℕ, 8 * (K + 1) ≤ M →
      0 ≤ 2 * (K : ℝ) - syrTruncMean c K M ∧
      2 * (K : ℝ) - syrTruncMean c K M ≤ 2 * (K : ℝ) * (3 / 4 : ℝ) ^ M ∧
      0 ≤ 2 * (K : ℝ) - syrTruncVar c K M ∧
      2 * (K : ℝ) - syrTruncVar c K M ≤ (M : ℝ) ^ 2 * (3 / 4 : ℝ) ^ M := by
    intro M hM
    have hKM : K ≤ M := by omega
    have hQ_nn : 0 ≤ binomLowerTail (K + 1) (M + 1) := by
      unfold binomLowerTail; positivity
    have hQ_le : binomLowerTail (K + 1) (M + 1) ≤ (3 / 4 : ℝ) ^ (M + 1) :=
      binomLowerTail_le_three_quarters_pow (by omega) (by omega)
    have hQ_leM : binomLowerTail (K + 1) (M + 1) ≤ (3 / 4 : ℝ) ^ M :=
      hQ_le.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ M))
    have hC_le : (Nat.choose M K : ℝ) / (2 : ℝ) ^ M ≤ 2 * (3 / 4 : ℝ) ^ (M + 1) := by
      have hq := binomLowerTail_succ_succ K M
      have hQ0_nn : 0 ≤ binomLowerTail K M := by unfold binomLowerTail; positivity
      have h1 : (Nat.choose M K : ℝ) / (2 : ℝ) ^ (M + 1) ≤ binomLowerTail (K + 1) (M + 1) := by linarith
      have h2 : (Nat.choose M K : ℝ) / (2 : ℝ) ^ M = 2 * ((Nat.choose M K : ℝ) / (2 : ℝ) ^ (M + 1)) := by
        rw [pow_succ']; ring
      linarith
    have hmean_err : 2 * (K : ℝ) - syrTruncMean c K M = 2 * (K : ℝ) * binomLowerTail (K + 1) (M + 1) := by
      rw [(hmean M hKM).2]; ring
    have hvar_err : 2 * (K : ℝ) - syrTruncVar c K M =
        2 * (K : ℝ) * binomLowerTail (K + 1) (M + 1) +
        (K : ℝ) * (((M + 1 : ℕ) : ℝ) - 2 * (K : ℝ)) * ((Nat.choose M K : ℝ) / (2 : ℝ) ^ M) := by
      rw [(hvar M hKM).2]; ring
    have hM2K : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) - 2 * (K : ℝ) := by
      have : 2 * K ≤ M + 1 := by omega
      have : (2 * K : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmean_err]; positivity
    · rw [hmean_err]; exact mul_le_mul_of_nonneg_left hQ_leM (by positivity)
    · rw [hvar_err]; positivity
    · rw [hvar_err]
      have hterm1 : 2 * (K : ℝ) * binomLowerTail (K + 1) (M + 1) ≤ 2 * (K : ℝ) * (3 / 4 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_left hQ_leM (by positivity)
      have hterm2 : (K : ℝ) * (((M + 1 : ℕ) : ℝ) - 2 * (K : ℝ)) * ((Nat.choose M K : ℝ) / (2 : ℝ) ^ M) ≤
          (K : ℝ) * ((M + 1 : ℕ) : ℝ) * (2 * (3 / 4 : ℝ) ^ M) := by
        have h1 : (K : ℝ) * (((M + 1 : ℕ) : ℝ) - 2 * (K : ℝ)) ≤ (K : ℝ) * ((M + 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          nlinarith
        have h2 : (Nat.choose M K : ℝ) / (2 : ℝ) ^ M ≤ 2 * (3 / 4 : ℝ) ^ M :=
          hC_le.trans (by
            have hpow : (3 / 4 : ℝ) ^ (M + 1) ≤ (3 / 4 : ℝ) ^ M :=
              pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) (show M ≤ M + 1 by omega)
            linarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hcoeff : 2 * (K : ℝ) + 2 * (K : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        have hnat : 2 * K + 2 * K * (M + 1) ≤ M ^ 2 := by nlinarith
        exact_mod_cast hnat
      have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ M := by positivity
      calc 2 * (K : ℝ) * binomLowerTail (K + 1) (M + 1) +
            (K : ℝ) * (((M + 1 : ℕ) : ℝ) - 2 * (K : ℝ)) * ((Nat.choose M K : ℝ) / (2 : ℝ) ^ M)
          ≤ 2 * (K : ℝ) * (3 / 4 : ℝ) ^ M + (K : ℝ) * ((M + 1 : ℕ) : ℝ) * (2 * (3 / 4 : ℝ) ^ M) := by
            linarith
        _ = (2 * (K : ℝ) + 2 * (K : ℝ) * ((M + 1 : ℕ) : ℝ)) * (3 / 4 : ℝ) ^ M := by ring
        _ ≤ (M : ℝ) ^ 2 * (3 / 4 : ℝ) ^ M := mul_le_mul_of_nonneg_right hcoeff hpow_nn
  -- Part 4: Exact limit `E → 2K`, `Var → 2K` using `(4/3)^M ≥ C(M, 3) * (1/3)^3` (elementary binomial bound)
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      |syrTruncMean c K M - 2 * (K : ℝ)| < ε ∧ |syrTruncVar c K M - 2 * (K : ℝ)| < ε := by
    intro ε hε
    -- For `M ≥ 3`: `(4/3)^M = (1 + 1/3)^M ≥ (1/27) * C(M, 3) ≥ M^3 / 162` (for `M ≥ 6`: `M*(M-1)*(M-2) ≥ M^3/3`, so `(4/3)^M ≥ M^3 / 486`!)
    have hpow_cubic : ∀ M : ℕ, 6 ≤ M → (M : ℝ) ^ 3 ≤ 972 * (4 / 3 : ℝ) ^ M := by
      intro M hM
      have hbin : (1 + (1 / 3 : ℝ)) ^ M =
          ∑ j ∈ Finset.range (M + 1), (1 / 3 : ℝ) ^ j * (Nat.choose M j : ℝ) := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => by simp
      have h3mem : 3 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hterm : (1 / 3 : ℝ) ^ 3 * (Nat.choose M 3 : ℝ) ≤ (4 / 3 : ℝ) ^ M := by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, hbin]
        exact Finset.single_le_sum (f := fun j => (1 / 3 : ℝ) ^ j * (Nat.choose M j : ℝ))
          (fun _ _ => by positivity) h3mem
      have hc3 : 6 * Nat.choose M 3 = M * (M - 1) * (M - 2) := by
        have h1 := succ_mul_choose_21e (M - 1) 2
        have h2 := succ_mul_choose_21e (M - 2) 1
        have h3 := succ_mul_choose_21e (M - 3) 0
        rw [show M - 1 + 1 = M by omega] at h1
        rw [show M - 2 + 1 = M - 1 by omega] at h2
        rw [show M - 3 + 1 = M - 2 by omega, Nat.choose_zero_right, mul_one] at h3
        calc 6 * Nat.choose M 3 = 2 * (3 * Nat.choose M 3) := by ring
          _ = 2 * (M * Nat.choose (M - 1) 2) := by rw [← h1]
          _ = M * (2 * Nat.choose (M - 1) 2) := by ring
          _ = M * ((M - 1) * Nat.choose (M - 2) 1) := by rw [← h2]
          _ = M * ((M - 1) * (M - 2)) := by rw [show Nat.choose (M - 2) 1 = M - 2 by linarith]
          _ = M * (M - 1) * (M - 2) := by ring
      have hcube : M ^ 3 ≤ 6 * (M * (M - 1) * (M - 2)) := by
        have h1 : M ≤ 3 * (M - 2) := by omega
        have h2 : M ≤ 2 * (M - 1) := by omega
        calc M ^ 3 = M * M * M := by ring
          _ ≤ M * (2 * (M - 1)) * (3 * (M - 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left M h2) h1
          _ = 6 * (M * (M - 1) * (M - 2)) := by ring
      have hc3R : (M : ℝ) ^ 3 ≤ 36 * (Nat.choose M 3 : ℝ) := by
        have hnat : M ^ 3 ≤ 36 * Nat.choose M 3 := by omega
        exact_mod_cast hnat
      linarith
    obtain ⟨M1, hM1⟩ := exists_nat_gt (972 / ε)
    refine ⟨max (max M1 6) (8 * (K + 1)), fun M hM => ?_⟩
    have hM_ge1 : M1 ≤ M := le_trans (le_trans (le_max_left M1 6) (le_max_left _ _)) hM
    have hM_ge6 : 6 ≤ M := le_trans (le_trans (le_max_right M1 6) (le_max_left _ _)) hM
    have hM_ge8 : 8 * (K + 1) ≤ M := le_trans (le_max_right _ _) hM
    obtain ⟨h1, h2, h3, h4⟩ := htails M hM_ge8
    have hM_gt : 972 / ε < (M : ℝ) := lt_of_lt_of_le hM1 (by exact_mod_cast hM_ge1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM2_lt : (M : ℝ) ^ 2 * (3 / 4 : ℝ) ^ M < ε := by
      have hc := hpow_cubic M hM_ge6
      have hinv : (3 / 4 : ℝ) ^ M = ((4 / 3 : ℝ) ^ M)⁻¹ := by rw [← inv_pow]; norm_num
      have h43_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ M := by positivity
      have hlt_eps : 972 < ε * (M : ℝ) := by
        have := (div_lt_iff₀ hε).mp hM_gt
        linarith
      have hmul : (M : ℝ) ^ 2 < ε * (4 / 3 : ℝ) ^ M := by
        have hstep : (M : ℝ) ^ 3 < ε * (M : ℝ) * (4 / 3 : ℝ) ^ M := by nlinarith
        have : (M : ℝ) * (M : ℝ) ^ 2 < (M : ℝ) * (ε * (4 / 3 : ℝ) ^ M) := by linarith
        exact lt_of_mul_lt_mul_left this hM_pos.le
      rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ h43_pos]
      exact hmul
    have h2K_le : 2 * (K : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hnat : 2 * K ≤ M ^ 2 := by nlinarith
      exact_mod_cast hnat
    have hmean_lt : 2 * (K : ℝ) - syrTruncMean c K M < ε :=
      lt_of_le_of_lt (h2.trans (mul_le_mul_of_nonneg_right h2K_le (by positivity))) hM2_lt
    have hvar_lt : 2 * (K : ℝ) - syrTruncVar c K M < ε := lt_of_le_of_lt h4 hM2_lt
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg h3]
    exact ⟨hmean_lt, hvar_lt⟩
  exact ⟨hmean, hvar, htails, hlim⟩

/-- Exact relation between `syrLongCount`, `syrUpperCount`, `syrShortCount`, and `binomLowerTail`. -/
private theorem syrUpperCount_eq_21e {c K M : ℕ} (hc : c % 2 = 1) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    syrLongCount c K M = 2 ^ M - syrShortCount c K M ∧
    (K ≤ M → syrLongCount c K M = ∑ j ∈ Finset.range K, Nat.choose M j) ∧
    (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M = binomLowerTail K M ∧
    (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M = binomLowerTail K (M - 1) ∧
    (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M := by
  have hcomp : syrLongCount c K M = 2 ^ M - syrShortCount c K M := by
    unfold syrLongCount syrShortCount
    have hdisj : Disjoint
        ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M))
        ((Finset.range (2 ^ M)).filter (fun j => M < syrCValSum c (2 * j + 1) K)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    have hunion :
        (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M) ∪
        (Finset.range (2 ^ M)).filter (fun j => M < syrCValSum c (2 * j + 1) K) =
        Finset.range (2 ^ M) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    have hadd := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hadd
    omega
  have hbin : K ≤ M → syrLongCount c K M = ∑ j ∈ Finset.range K, Nat.choose M j := by
    intro hKM
    rw [hcomp, (syracuse_short_sum_exact_binomial hc hK hKM).1]
    have htot := Nat.sum_range_choose M
    have hdisj : Disjoint (Finset.range K) (Finset.Icc K M) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.range (M + 1) = Finset.range K ∪ Finset.Icc K M := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union hdisj] at htot
    omega
  have hlong_eq_Q : (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M = binomLowerTail K M := by
    unfold binomLowerTail
    by_cases hKM : K ≤ M
    · rw [hbin hKM, Nat.cast_sum]
    · have hz := syrShortCount_eq_zero_of_lt_21e hc (by omega : M < K)
      rw [hcomp, hz, Nat.sub_zero]
      have hsum_all : ∑ j ∈ Finset.range K, Nat.choose M j = 2 ^ M := by
        have hsub : Finset.range (M + 1) ⊆ Finset.range K := by
          intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        rw [← Nat.sum_range_choose M]
        symm
        refine Finset.sum_subset hsub fun j _ hnot => ?_
        simp only [Finset.mem_range] at hnot
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hsumR : ∑ j ∈ Finset.range K, (Nat.choose M j : ℝ) = (2 : ℝ) ^ M := by
        exact_mod_cast hsum_all
      rw [hsumR, Nat.cast_pow, Nat.cast_ofNat]
  have hupper_eq : syrUpperCount c K M = 2 * syrLongCount c K (M - 1) := by
    unfold syrUpperCount
    have hdisj : Disjoint
        ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M - 1))
        ((Finset.range (2 ^ M)).filter (fun j => M ≤ syrCValSum c (2 * j + 1) K)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    have hunion :
        (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M - 1) ∪
        (Finset.range (2 ^ M)).filter (fun j => M ≤ syrCValSum c (2 * j + 1) K) =
        Finset.range (2 ^ M) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    have hadd := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range,
      card_short_sum_lift_21e hc (Nat.sub_le M 1)] at hadd
    have hsub1 : M - (M - 1) = 1 := by omega
    rw [hsub1, pow_one] at hadd
    have hpowM : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', show M - 1 + 1 = M by omega]
    have hcomp1 : syrLongCount c K (M - 1) = 2 ^ (M - 1) - syrShortCount c K (M - 1) := by
      unfold syrLongCount syrShortCount
      have hd : Disjoint
          ((Finset.range (2 ^ (M - 1))).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M - 1))
          ((Finset.range (2 ^ (M - 1))).filter (fun j => M - 1 < syrCValSum c (2 * j + 1) K)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hu :
          (Finset.range (2 ^ (M - 1))).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M - 1) ∪
          (Finset.range (2 ^ (M - 1))).filter (fun j => M - 1 < syrCValSum c (2 * j + 1) K) =
          Finset.range (2 ^ (M - 1)) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
      have ha := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, Finset.card_range] at ha
      omega
    have hle1 : syrShortCount c K (M - 1) ≤ 2 ^ (M - 1) := by
      unfold syrShortCount
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    omega
  have hupper_eq_Q : (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M = binomLowerTail K (M - 1) := by
    rw [hupper_eq]
    have hpowM : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_succ', show M - 1 + 1 = M by omega]
    rw [hpowM, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num)]
    by_cases hM1 : 1 ≤ M - 1
    · -- Reuse the same proof for `M - 1`
      unfold binomLowerTail
      by_cases hKM1 : K ≤ M - 1
      · have hbin1 : syrLongCount c K (M - 1) = ∑ j ∈ Finset.range K, Nat.choose (M - 1) j := by
          have hc1 : syrLongCount c K (M - 1) = 2 ^ (M - 1) - syrShortCount c K (M - 1) := by
            unfold syrLongCount syrShortCount
            have hd : Disjoint
                ((Finset.range (2 ^ (M - 1))).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M - 1))
                ((Finset.range (2 ^ (M - 1))).filter (fun j => M - 1 < syrCValSum c (2 * j + 1) K)) := by
              rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
            have hu :
                (Finset.range (2 ^ (M - 1))).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M - 1) ∪
                (Finset.range (2 ^ (M - 1))).filter (fun j => M - 1 < syrCValSum c (2 * j + 1) K) =
                Finset.range (2 ^ (M - 1)) := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
            have ha := congrArg Finset.card hu
            rw [Finset.card_union_of_disjoint hd, Finset.card_range] at ha; omega
          rw [hc1, (syracuse_short_sum_exact_binomial hc hK hKM1).1]
          have htot := Nat.sum_range_choose (M - 1)
          have hdisj : Disjoint (Finset.range K) (Finset.Icc K (M - 1)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
          have hunion : Finset.range (M - 1 + 1) = Finset.range K ∪ Finset.Icc K (M - 1) := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          rw [hunion, Finset.sum_union hdisj] at htot; omega
        rw [hbin1, Nat.cast_sum]
      · have hz := syrShortCount_eq_zero_of_lt_21e hc (by omega : M - 1 < K)
        have hc1 : syrLongCount c K (M - 1) = 2 ^ (M - 1) := by
          unfold syrLongCount
          have heq : (Finset.range (2 ^ (M - 1))).filter (fun j => M - 1 < syrCValSum c (2 * j + 1) K) =
              Finset.range (2 ^ (M - 1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
            intro _; have := syrCValSum_ge_K_21e hc (by omega : (2 * j + 1) % 2 = 1) K; omega
          rw [heq, Finset.card_range]
        rw [hc1]
        have hsum_all : ∑ j ∈ Finset.range K, Nat.choose (M - 1) j = 2 ^ (M - 1) := by
          have hsub : Finset.range (M - 1 + 1) ⊆ Finset.range K := by
            intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          rw [← Nat.sum_range_choose (M - 1)]
          symm
          refine Finset.sum_subset hsub fun j _ hnot => ?_
          simp only [Finset.mem_range] at hnot
          exact Nat.choose_eq_zero_of_lt (by omega)
        have hsumR : ∑ j ∈ Finset.range K, (Nat.choose (M - 1) j : ℝ) = (2 : ℝ) ^ (M - 1) := by
          exact_mod_cast hsum_all
        rw [hsumR, Nat.cast_pow, Nat.cast_ofNat]
    · have hM_eq1 : M - 1 = 0 := by omega
      rw [hM_eq1]
      unfold syrLongCount binomLowerTail
      have hge := syrCValSum_ge_K_21e hc (by decide : (2 * 0 + 1) % 2 = 1) K
      have hfilt : (Finset.range (2 ^ 0)).filter (fun j => 0 < syrCValSum c (2 * j + 1) K) = {0} := by
        ext j; simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, _⟩; omega
        · rintro rfl; exact ⟨by decide, by omega⟩
      rw [hfilt, Finset.card_singleton]
      have hsum0 : ∑ j ∈ Finset.range K, (Nat.choose 0 j : ℝ) = 1 := by
        have hsub : ({0} : Finset ℕ) ⊆ Finset.range K := by
          intro j hj; simp only [Finset.mem_singleton] at hj; subst hj; exact Finset.mem_range.mpr hK
        have h1 : ∑ j ∈ ({0} : Finset ℕ), (Nat.choose 0 j : ℝ) =
            ∑ j ∈ Finset.range K, (Nat.choose 0 j : ℝ) := by
          refine Finset.sum_subset hsub fun j _ hnot => ?_
          simp only [Finset.mem_singleton] at hnot
          simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hnot)]
        rw [← h1, Finset.sum_singleton]
        simp
      rw [hsum0]
      simp
  have hle_lu : (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold syrLongCount syrUpperCount
    exact_mod_cast Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, Nat.le_of_lt hj.2⟩
  exact ⟨hcomp, hbin, hlong_eq_Q, hupper_eq_Q, hle_lu⟩

/-- **Pillar 1.3 Flagship — Upper-Tail Binomial Chernoff Bound (Missing Companion to Wave 18D/19A):**
For EVERY odd multiplier `c` (`c % 2 = 1`, covering BOTH `3n + 1` and `5n + 1`):
1. **Exact duality:** `syrLongCount c K M = 2^M - syrShortCount c K M = ∑_{j < K} C(M, j)` (`1 ≤ K ≤ M`),
   and `(syrUpperCount c K M : ℝ) / 2^M = binomLowerTail K (M - 1)` (`1 ≤ K, 1 ≤ M`).
2. **General parameter form (`0 < s ≤ 1`):**
   `(syrLongCount c K M : ℝ) / 2^M ≤ (syrUpperCount c K M : ℝ) / 2^M ≤ ((1 + s) / 2)^M / s^K`.
3. **General rational upper slope `a / b > 2` (`0 < b`, `2 * b < a`):**
   there exists `ρ ∈ (0, 1)` such that for ALL odd `c`, `K ≥ 1`, and `M` with `a * K ≤ b * M`,
   BOTH `(syrUpperCount c K M : ℝ) / 2^M ≤ ρ^K` AND `(syrLongCount c K M : ℝ) / 2^M ≤ ρ^K`.
4. **Sharp analytical `a = 2 * b + 1` family (`1 ≤ b`):**
   `((syrUpperCount c K M : ℝ) / 2^M)^b ≤ exp(-K / (4 * (b + 1)))` (and same for `syrLongCount`).
5. **Concrete `5 / 2` certificate (`5 * K ≤ 2 * M`):**
   `((syrUpperCount c K M : ℝ) / 2^M)^2 ≤ (3125 / 3456)^K` AND
   `(syrUpperCount c K M : ℝ) / 2^M ≤ (24 / 25)^K`! -/
theorem syracuse_upper_tail_chernoff_bound :
    (∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → K ≤ M →
      syrLongCount c K M = 2 ^ M - syrShortCount c K M ∧
      syrLongCount c K M = ∑ j ∈ Finset.range K, Nat.choose M j ∧
      (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M = binomLowerTail K (M - 1)) ∧
    (∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → 1 ≤ M → ∀ s : ℝ, 0 < s → s ≤ 1 →
      (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ∧
      (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ((1 + s) / 2) ^ M / s ^ K) ∧
    (∀ a b : ℕ, 0 < b → 2 * b < a →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → a * K ≤ b * M →
          (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ρ ^ K ∧
          (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ρ ^ K) ∧
    (∀ b c K M : ℕ, 1 ≤ b → c % 2 = 1 → 1 ≤ K → (2 * b + 1) * K ≤ b * M →
      ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤
        Real.exp (-(K : ℝ) / (4 * ((b + 1 : ℕ) : ℝ))) ∧
      ((syrLongCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤
        Real.exp (-(K : ℝ) / (4 * ((b + 1 : ℕ) : ℝ)))) ∧
    (∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → 5 * K ≤ 2 * M →
      ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 2 ≤ (3125 / 3456 : ℝ) ^ K ∧
      (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (24 / 25 : ℝ) ^ K ∧
      (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (24 / 25 : ℝ) ^ K) := by
  have hdual : ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → K ≤ M →
      syrLongCount c K M = 2 ^ M - syrShortCount c K M ∧
      syrLongCount c K M = ∑ j ∈ Finset.range K, Nat.choose M j ∧
      (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M = binomLowerTail K (M - 1) := by
    intro c K M hc hK hKM
    have h := syrUpperCount_eq_21e hc hK (by omega : 1 ≤ M)
    exact ⟨h.1, h.2.1 hKM, h.2.2.2.1⟩
  have hparam : ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → 1 ≤ M → ∀ s : ℝ, 0 < s → s ≤ 1 →
      (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ∧
      (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ((1 + s) / 2) ^ M / s ^ K := by
    intro c K M hc hK hM s hs0 hs1
    have h := syrUpperCount_eq_21e hc hK hM
    refine ⟨h.2.2.2.2, ?_⟩
    rw [h.2.2.2.1]
    exact (binomLowerTail_chernoff_param hs0 hs1).2 hK hM
  -- General rational upper slope `a / b > 2`
  have hgen : ∀ a b : ℕ, 0 < b → 2 * b < a →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → a * K ≤ b * M →
          (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ρ ^ K ∧
          (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ ρ ^ K := by
    intro a b hb hab
    set d := a - b
    have hd_gt_b : b < d := by omega
    have ha_eq : a = b + d := by omega
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    set s : ℝ := (b : ℝ) / (d : ℝ)
    have hs_pos : 0 < s := by positivity
    have hs_lt1 : s < 1 := (div_lt_one hdR).mpr (by exact_mod_cast hd_gt_b)
    have h1s : (1 + s) / 2 = (a : ℝ) / (2 * (d : ℝ)) := by
      dsimp only [s]
      have haR_eq : (a : ℝ) = (b : ℝ) + (d : ℝ) := by exact_mod_cast ha_eq
      rw [haR_eq]; field_simp [hdR.ne']; ring
    have h1s_le1 : (1 + s) / 2 ≤ 1 := by linarith
    have h1s_nn : 0 ≤ (1 + s) / 2 := by linarith
    set R : ℝ := ((1 + s) / 2) ^ a / s ^ b
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hR_lt1 : R < 1 := by
      have hlog_neg : Real.log R < 0 := by
        dsimp only [R]
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, h1s]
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
        have hlog_split : (a : ℝ) * Real.log ((a : ℝ) / (2 * (d : ℝ))) - (b : ℝ) * Real.log s =
            (d : ℝ) * Real.log ((a : ℝ) / (2 * (d : ℝ))) +
            (b : ℝ) * Real.log ((a : ℝ) / (2 * (b : ℝ))) := by
          have haR_eq : (a : ℝ) = (b : ℝ) + (d : ℝ) := by exact_mod_cast ha_eq
          dsimp only [s]
          rw [Real.log_div haR.ne' (by positivity), Real.log_div hbR.ne' hdR.ne',
              Real.log_div haR.ne' (by positivity),
              Real.log_mul (by norm_num) hdR.ne', Real.log_mul (by norm_num) hbR.ne', haR_eq]
          ring
        rw [hlog_split]
        have hsum_zero : (d : ℝ) * ((a : ℝ) / (2 * (d : ℝ)) - 1) +
            (b : ℝ) * ((a : ℝ) / (2 * (b : ℝ)) - 1) = 0 := by
          have haR_eq : (a : ℝ) = (b : ℝ) + (d : ℝ) := by exact_mod_cast ha_eq
          field_simp [hdR.ne', hbR.ne']; linarith
        have h1 := mul_lt_mul_of_pos_left hlt1 hdR
        have h2 := mul_lt_mul_of_pos_left hlt2 hbR
        linarith
      have hlt_exp := Real.exp_lt_exp.mpr hlog_neg
      rwa [Real.exp_log hR_pos, Real.exp_zero] at hlt_exp
    set ρ : ℝ := R ^ ((1 : ℝ) / (b : ℝ))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hR_pos _
    have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hR_pos.le hR_lt1 (by positivity)
    have hρ_pow_b : ρ ^ b = R := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le, one_div_mul_cancel hbR.ne', Real.rpow_one]
    refine ⟨ρ, hρ_pos, hρ_lt1, ?_⟩
    intro c K M hc hK hM
    have hM1 : 1 ≤ M := by nlinarith
    have ⟨hle_lu, hch⟩ := hparam c K M hc hK hM1 s hs_pos hs_lt1.le
    have hpow_b : ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤ (ρ ^ K) ^ b := by
      calc ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b
          ≤ (((1 + s) / 2) ^ M / s ^ K) ^ b := pow_le_pow_left₀ (by positivity) hch b
        _ = ((1 + s) / 2) ^ (b * M) / s ^ (b * K) := by
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm M b, mul_comm K b]
        _ ≤ ((1 + s) / 2) ^ (a * K) / s ^ (b * K) :=
            div_le_div_of_nonneg_right (pow_le_pow_of_le_one h1s_nn h1s_le1 hM) (by positivity)
        _ = R ^ K := by symm; dsimp only [R]; rw [div_pow, ← pow_mul, ← pow_mul]
        _ = (ρ ^ b) ^ K := by rw [hρ_pow_b]
        _ = (ρ ^ K) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hup := le_of_pow_le_pow_left₀ (by omega : b ≠ 0) (by positivity) hpow_b
    exact ⟨hup, hle_lu.trans hup⟩
  -- Sharp analytical `a = 2b + 1` family (`b ≥ 1`)
  have h2b1 : ∀ b c K M : ℕ, 1 ≤ b → c % 2 = 1 → 1 ≤ K → (2 * b + 1) * K ≤ b * M →
      ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤
        Real.exp (-(K : ℝ) / (4 * ((b + 1 : ℕ) : ℝ))) ∧
      ((syrLongCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤
        Real.exp (-(K : ℝ) / (4 * ((b + 1 : ℕ) : ℝ))) := by
    intro b c K M hb hc hK hM
    have hM1 : 1 ≤ M := by nlinarith
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hb1R : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    set s : ℝ := (b : ℝ) / ((b + 1 : ℕ) : ℝ)
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ 1 := (div_le_one hb1R).mpr (by push_cast; linarith)
    have h1s : (1 + s) / 2 = (2 * (b : ℝ) + 1) / (2 * ((b + 1 : ℕ) : ℝ)) := by
      dsimp only [s]; push_cast; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring
    have h1s_le1 : (1 + s) / 2 ≤ 1 := by linarith
    have h1s_nn : 0 ≤ (1 + s) / 2 := by linarith
    have ⟨hle_lu, hch⟩ := hparam c K M hc hK hM1 s hs_pos hs_le1
    set R : ℝ := ((1 + s) / 2) ^ (2 * b + 1) / s ^ b
    have hR_eq : R = (1 - 1 / (2 * ((b + 1 : ℕ) : ℝ))) *
        (1 + 1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ))) ^ b := by
      dsimp only [R]
      have hsq : ((1 + s) / 2) ^ 2 / s = 1 + 1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ)) := by
        rw [h1s]; dsimp only [s]; push_cast
        field_simp [hbR.ne', show (b : ℝ) + 1 ≠ 0 by linarith]; ring
      have h1_sub : (1 + s) / 2 = 1 - 1 / (2 * ((b + 1 : ℕ) : ℝ)) := by
        rw [h1s]; push_cast; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring
      rw [← h1_sub, ← hsq]
      conv_rhs => rw [div_pow, ← pow_mul]
      rw [show (1 + s) / 2 * (((1 + s) / 2) ^ (2 * b) / s ^ b) =
          ((1 + s) / 2 * ((1 + s) / 2) ^ (2 * b)) / s ^ b by ring, ← pow_succ']
    have hR_le_exp : R ≤ Real.exp (-(1 : ℝ) / (4 * ((b + 1 : ℕ) : ℝ))) := by
      rw [hR_eq]
      have he1 : 1 - 1 / (2 * ((b + 1 : ℕ) : ℝ)) ≤ Real.exp (-(1 / (2 * ((b + 1 : ℕ) : ℝ)))) := by
        have := Real.add_one_le_exp (-(1 / (2 * ((b + 1 : ℕ) : ℝ)))); linarith
      have he2 : 1 + 1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ)) ≤
          Real.exp (1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ))) := by
        have := Real.add_one_le_exp (1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ))); linarith
      have he2p : (1 + 1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ))) ^ b ≤
          Real.exp ((b : ℝ) * (1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ)))) := by
        calc (1 + 1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ))) ^ b
            ≤ (Real.exp (1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ)))) ^ b :=
              pow_le_pow_left₀ (by positivity) he2 b
          _ = Real.exp ((b : ℝ) * (1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ)))) :=
              (Real.exp_nat_mul _ b).symm
      have h1_nn : 0 ≤ 1 - 1 / (2 * ((b + 1 : ℕ) : ℝ)) := by
        have : 1 / (2 * ((b + 1 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by push_cast; linarith)
        linarith
      have hmul : (1 - 1 / (2 * ((b + 1 : ℕ) : ℝ))) *
          (1 + 1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ))) ^ b ≤
          Real.exp (-(1 / (2 * ((b + 1 : ℕ) : ℝ))) +
            (b : ℝ) * (1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ)))) := by
        rw [Real.exp_add]
        exact mul_le_mul he1 he2p (by positivity) (by positivity)
      have hexp_eq : -(1 / (2 * ((b + 1 : ℕ) : ℝ))) +
          (b : ℝ) * (1 / (4 * (b : ℝ) * ((b + 1 : ℕ) : ℝ))) =
          -(1 : ℝ) / (4 * ((b + 1 : ℕ) : ℝ)) := by
        field_simp [hbR.ne', hb1R.ne']; ring
      rwa [hexp_eq] at hmul
    have hup : ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b ≤
        Real.exp (-(K : ℝ) / (4 * ((b + 1 : ℕ) : ℝ))) := by
      calc ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ b
          ≤ (((1 + s) / 2) ^ M / s ^ K) ^ b := pow_le_pow_left₀ (by positivity) hch b
        _ = ((1 + s) / 2) ^ (b * M) / s ^ (b * K) := by
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm M b, mul_comm K b]
        _ ≤ ((1 + s) / 2) ^ ((2 * b + 1) * K) / s ^ (b * K) :=
            div_le_div_of_nonneg_right (pow_le_pow_of_le_one h1s_nn h1s_le1 hM) (by positivity)
        _ = R ^ K := by symm; dsimp only [R]; rw [div_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Real.exp (-(1 : ℝ) / (4 * ((b + 1 : ℕ) : ℝ)))) ^ K :=
            pow_le_pow_left₀ (by dsimp only [R]; positivity) hR_le_exp K
        _ = Real.exp (-(K : ℝ) / (4 * ((b + 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    exact ⟨hup, (pow_le_pow_left₀ (by positivity) hle_lu b).trans hup⟩
  -- Concrete 5/2 certificate
  have h52 : ∀ c K M : ℕ, c % 2 = 1 → 1 ≤ K → 5 * K ≤ 2 * M →
      ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 2 ≤ (3125 / 3456 : ℝ) ^ K ∧
      (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (24 / 25 : ℝ) ^ K ∧
      (syrLongCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (24 / 25 : ℝ) ^ K := by
    intro c K M hc hK hM
    have hM1 : 1 ≤ M := by omega
    have ⟨hle_lu, hch⟩ := hparam c K M hc hK hM1 (2 / 3 : ℝ) (by norm_num) (by norm_num)
    have hsimp : ((1 + (2 / 3 : ℝ)) / 2) ^ M / (2 / 3 : ℝ) ^ K =
        (5 / 6 : ℝ) ^ M / (2 / 3 : ℝ) ^ K := by norm_num
    rw [hsimp] at hch
    have hsq : ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 2 ≤ (3125 / 3456 : ℝ) ^ K := by
      calc ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 2
          ≤ ((5 / 6 : ℝ) ^ M / (2 / 3 : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by positivity) hch 2
        _ = (5 / 6 : ℝ) ^ (2 * M) / (2 / 3 : ℝ) ^ (2 * K) := by
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm M 2, mul_comm K 2]
        _ ≤ (5 / 6 : ℝ) ^ (5 * K) / (2 / 3 : ℝ) ^ (2 * K) :=
            div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hM) (by positivity)
        _ = ((5 / 6 : ℝ) ^ 5 / (2 / 3 : ℝ) ^ 2) ^ K := by symm; rw [div_pow, ← pow_mul, ← pow_mul]
        _ = (3125 / 3456 : ℝ) ^ K := by norm_num
    have h2425 : (syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M ≤ (24 / 25 : ℝ) ^ K := by
      have hpow2 : ((syrUpperCount c K M : ℝ) / (2 : ℝ) ^ M) ^ 2 ≤ ((24 / 25 : ℝ) ^ K) ^ 2 :=
        hsq.trans (by
          rw [← pow_mul, mul_comm K 2, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) K)
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow2
    exact ⟨hsq, h2425, hle_lu.trans h2425⟩
  exact ⟨hdual, hparam, hgen, h2b1, h52⟩

/-- **Pillar 1.4 Flagship — Two-Sided Exponential Concentration of Syracuse Valuations (`3n + 1` & `5n + 1`):**
Combines Wave 19A's lower Chernoff tail (`S_K ≤ (2 - δ) K`) with Pillar 1.3's upper Chernoff tail
(`S_K ≥ (2 + δ) K`):
1. **General rational `δ = p / q ∈ (0, 1)` (`0 < p`, `p < q`):** there exists `ρ ∈ (0, 1)` such that
   for EVERY odd multiplier `c` (`3n + 1`, `5n + 1`), EVERY `K ≥ 1`, and EVERY `M_lo, M_hi, M` with
   `q * M_lo ≤ (2 * q - p) * K`, `(2 * q + p) * K ≤ q * M_hi`, `M_hi ≤ M`, the fraction of
   `j ∈ Finset.range (2^M)` failing `M_lo < syrCValSum c (2j + 1) K ∧ syrCValSum c (2j + 1) K < M_hi`
   is **`≤ 2 * ρ ^ K`**!
2. **Concrete `δ = 1 / 2` certificate (`2 * M_lo ≤ 3 * K`, `5 * K ≤ 2 * M_hi`, `M_hi ≤ M`):**
   the two-sided tail failure fraction is **`≤ 2 * (24 / 25) ^ K`**! -/
theorem syracuse_two_sided_concentration :
    (∀ p q : ℕ, 0 < p → p < q →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ c K M_lo M_hi M : ℕ, c % 2 = 1 → 1 ≤ K →
          q * M_lo ≤ (2 * q - p) * K → (2 * q + p) * K ≤ q * M_hi → M_hi ≤ M →
          (((Finset.range (2 ^ M)).filter (fun j =>
              ¬ (M_lo < syrCValSum c (2 * j + 1) K ∧ syrCValSum c (2 * j + 1) K < M_hi))).card : ℝ) /
            (2 : ℝ) ^ M ≤ 2 * ρ ^ K) ∧
    (∀ c K M_lo M_hi M : ℕ, c % 2 = 1 → 1 ≤ K →
      2 * M_lo ≤ 3 * K → 5 * K ≤ 2 * M_hi → M_hi ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          ¬ (M_lo < syrCValSum c (2 * j + 1) K ∧ syrCValSum c (2 * j + 1) K < M_hi))).card : ℝ) /
        (2 : ℝ) ^ M ≤ 2 * (24 / 25 : ℝ) ^ K) := by
  -- Helper splitting the two-sided failure set into lifted lower tail + lifted upper tail
  have hsplit_bound : ∀ c K M_lo M_hi M : ℕ, c % 2 = 1 → 1 ≤ K → M_lo ≤ M_hi → 1 ≤ M_hi → M_hi ≤ M →
      (((Finset.range (2 ^ M)).filter (fun j =>
          ¬ (M_lo < syrCValSum c (2 * j + 1) K ∧ syrCValSum c (2 * j + 1) K < M_hi))).card : ℝ) /
        (2 : ℝ) ^ M ≤
      (syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo + (syrUpperCount c K M_hi : ℝ) / (2 : ℝ) ^ M_hi := by
    intro c K M_lo M_hi M hc hK hlo_hi hhi1 hhi_M
    have hsub : (Finset.range (2 ^ M)).filter (fun j =>
        ¬ (M_lo < syrCValSum c (2 * j + 1) K ∧ syrCValSum c (2 * j + 1) K < M_hi)) ⊆
        (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_lo) ∪
        (Finset.range (2 ^ M)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
      by_cases h1 : syrCValSum c (2 * j + 1) K ≤ M_lo
      · exact Or.inl ⟨hj.1, h1⟩
      · exact Or.inr ⟨hj.1, by omega⟩
    have hcard_le : ((Finset.range (2 ^ M)).filter (fun j =>
        ¬ (M_lo < syrCValSum c (2 * j + 1) K ∧ syrCValSum c (2 * j + 1) K < M_hi))).card ≤
        ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_lo)).card +
        ((Finset.range (2 ^ M)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hlo_card := card_short_sum_lift_21e (c := c) (K := K) (S := M_lo) (M := M) hc (le_trans hlo_hi hhi_M)
    have hhi_card : ((Finset.range (2 ^ M)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K)).card =
        syrUpperCount c K M_hi * 2 ^ (M - M_hi) := by
      have hcompM : ((Finset.range (2 ^ M)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K)).card =
          2 ^ M - ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_hi - 1)).card := by
        have hd : Disjoint
            ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_hi - 1))
            ((Finset.range (2 ^ M)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K)) := by
          rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        have hu :
            (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_hi - 1) ∪
            (Finset.range (2 ^ M)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K) =
            Finset.range (2 ^ M) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
        have ha := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_range] at ha; omega
      have hcompHi : syrUpperCount c K M_hi =
          2 ^ M_hi - ((Finset.range (2 ^ M_hi)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_hi - 1)).card := by
        unfold syrUpperCount
        have hd : Disjoint
            ((Finset.range (2 ^ M_hi)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_hi - 1))
            ((Finset.range (2 ^ M_hi)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K)) := by
          rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        have hu :
            (Finset.range (2 ^ M_hi)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M_hi - 1) ∪
            (Finset.range (2 ^ M_hi)).filter (fun j => M_hi ≤ syrCValSum c (2 * j + 1) K) =
            Finset.range (2 ^ M_hi) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
        have ha := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_range] at ha; omega
      rw [hcompM, hcompHi, card_short_sum_lift_21e hc (by omega : M_hi - 1 ≤ M),
        card_short_sum_lift_21e hc (Nat.sub_le M_hi 1)]
      have hpow1 : 2 ^ M = 2 ^ M_hi * 2 ^ (M - M_hi) := by rw [← pow_add, Nat.add_sub_of_le hhi_M]
      have hpow2 : 2 ^ (M - (M_hi - 1)) = 2 ^ (M_hi - (M_hi - 1)) * 2 ^ (M - M_hi) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow1, hpow2, ← mul_assoc, Nat.mul_sub_right_distrib]
    rw [hlo_card, hhi_card] at hcard_le
    have hcast : (((Finset.range (2 ^ M)).filter (fun j =>
        ¬ (M_lo < syrCValSum c (2 * j + 1) K ∧ syrCValSum c (2 * j + 1) K < M_hi))).card : ℝ) ≤
        (syrShortCount c K M_lo : ℝ) * (2 : ℝ) ^ (M - M_lo) +
        (syrUpperCount c K M_hi : ℝ) * (2 : ℝ) ^ (M - M_hi) := by exact_mod_cast hcard_le
    have hpow_lo : (2 : ℝ) ^ M = (2 : ℝ) ^ M_lo * (2 : ℝ) ^ (M - M_lo) := by
      rw [← pow_add, Nat.add_sub_of_le (le_trans hlo_hi hhi_M)]
    have hpow_hi : (2 : ℝ) ^ M = (2 : ℝ) ^ M_hi * (2 : ℝ) ^ (M - M_hi) := by
      rw [← pow_add, Nat.add_sub_of_le hhi_M]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M), add_mul]
    have hterm1 : (syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo * (2 : ℝ) ^ M =
        (syrShortCount c K M_lo : ℝ) * (2 : ℝ) ^ (M - M_lo) := by
      rw [hpow_lo]; field_simp [show (2 : ℝ) ^ M_lo ≠ 0 by positivity]
    have hterm2 : (syrUpperCount c K M_hi : ℝ) / (2 : ℝ) ^ M_hi * (2 : ℝ) ^ M =
        (syrUpperCount c K M_hi : ℝ) * (2 : ℝ) ^ (M - M_hi) := by
      rw [hpow_hi]; field_simp [show (2 : ℝ) ^ M_hi ≠ 0 by positivity]
    linarith
  constructor
  · intro p q hp hpq
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_lt1, hlo⟩ :=
      syracuse_short_sum_general_chernoff.1 (2 * q - p) q (by omega) (by omega)
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_lt1, hhi⟩ :=
      syracuse_upper_tail_chernoff_bound.2.2.1 (2 * q + p) q (by omega) (by omega)
    set ρ := max ρ₁ ρ₂
    refine ⟨ρ, lt_of_lt_of_le hρ₁_pos (le_max_left _ _), max_lt hρ₁_lt1 hρ₂_lt1, ?_⟩
    intro c K M_lo M_hi M hc hK hMlo hMhi hhiM
    have hlo_hi : M_lo ≤ M_hi := by
      have h1 : (2 * q - p) * K ≤ (2 * q + p) * K := Nat.mul_le_mul_right K (by omega)
      exact Nat.le_of_mul_le_mul_left (le_trans hMlo (le_trans h1 hMhi)) (by omega)
    have hhi1 : 1 ≤ M_hi := by
      have h1 : 0 < (2 * q + p) * K := by nlinarith
      exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le h1 hMhi)
    have h1 := hsplit_bound c K M_lo M_hi M hc hK hlo_hi hhi1 hhiM
    have h2 : (syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo ≤ ρ ^ K :=
      (hlo c K M_lo hc hK hMlo).trans (pow_le_pow_left₀ hρ₁_pos.le (le_max_left _ _) K)
    have h3 : (syrUpperCount c K M_hi : ℝ) / (2 : ℝ) ^ M_hi ≤ ρ ^ K :=
      (hhi c K M_hi hc hK hMhi).1.trans (pow_le_pow_left₀ hρ₂_pos.le (le_max_right _ _) K)
    linarith
  · intro c K M_lo M_hi M hc hK hMlo hMhi hhiM
    have hlo_hi : M_lo ≤ M_hi := by omega
    have hhi1 : 1 ≤ M_hi := by omega
    have h1 := hsplit_bound c K M_lo M_hi M hc hK hlo_hi hhi1 hhiM
    have hhi_bound := (syracuse_upper_tail_chernoff_bound.2.2.2.2 c K M_hi hc hK hMhi).2.1
    have hlo_bound : (syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo ≤ (24 / 25 : ℝ) ^ K := by
      have hch : (syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo ≤ (3 / 2 : ℝ) ^ M_lo / (2 : ℝ) ^ K := by
        by_cases hKM : K ≤ M_lo
        · rw [(syracuse_short_sum_exact_binomial hc hK hKM).2.2]
          simpa [show (1 + (2 : ℝ)) / 2 = 3 / 2 by norm_num] using
            (syracuse_short_sum_chernoff_bound (M := M_lo) hK).1 (2 : ℝ) (by norm_num)
        · rw [syrShortCount_eq_zero_of_lt_21e hc (by omega), Nat.cast_zero, zero_div]; positivity
      have hpow2 : ((syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo) ^ 2 ≤ ((24 / 25 : ℝ) ^ K) ^ 2 := by
        calc ((syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo) ^ 2
            ≤ ((3 / 2 : ℝ) ^ M_lo / (2 : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (by positivity) hch 2
          _ = (3 / 2 : ℝ) ^ (2 * M_lo) / (2 : ℝ) ^ (2 * K) := by
              rw [div_pow, ← pow_mul, ← pow_mul, mul_comm M_lo 2, mul_comm K 2]
          _ ≤ (3 / 2 : ℝ) ^ (3 * K) / (2 : ℝ) ^ (2 * K) :=
              div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hMlo) (by positivity)
          _ = ((3 / 2 : ℝ) ^ 3 / (2 : ℝ) ^ 2) ^ K := by symm; rw [div_pow, ← pow_mul, ← pow_mul]
          _ ≤ ((24 / 25 : ℝ) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by norm_num) K
          _ = ((24 / 25 : ℝ) ^ K) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow2
    linarith

end Pillar1IndependenceMomentsAndConcentration

/-!
===============================================================================
PILLAR 2: EXACT TWO-SIDED TRAJECTORY DRIFT LLN (`(3/4)^K` vs. `(5/4)^K`) ON `{1, ..., N}`
===============================================================================
-/

section Pillar2TwoSidedDriftLLN

open Classical

/-- Exact general Syracuse affine carry sequence for any odd multiplier `c`:
`syrCCarry c n 0 = 0`, `syrCCarry c n (K + 1) = c * syrCCarry c n K + 2 ^ syrCValSum c n K`. -/
def syrCCarry (c n : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => c * syrCCarry c n K + 2 ^ syrCValSum c n K

/-- **Pillar 2.1 — Exact General-`c` Affine Decomposition & Uniform Carry Bound (`3n + 1` & `5n + 1`):**
For EVERY odd multiplier `c ≥ 3`, EVERY odd `n`, and EVERY `K : ℕ`:
1. `2 ^ syrCValSum c n K * syrCIter c K n = c ^ K * n + syrCCarry c n K`,
2. `(c - 2) * syrCCarry c n K ≤ 2 ^ (syrCValSum c n K - K) * (c ^ K - 2 ^ K)`,
3. Lower bound: `((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) ≤ (syrCIter c K n : ℝ)`
   (strictly `<` whenever `1 ≤ K`), AND
4. Upper bound: `(syrCIter c K n : ℝ) ≤ ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) + ((c : ℝ) / 2) ^ K`. -/
theorem syracuse_general_affine_and_carry {c n : ℕ} (hc_odd : c % 2 = 1) (hc3 : 3 ≤ c)
    (hn : n % 2 = 1) (K : ℕ) :
    2 ^ syrCValSum c n K * syrCIter c K n = c ^ K * n + syrCCarry c n K ∧
    (c - 2) * syrCCarry c n K ≤ 2 ^ (syrCValSum c n K - K) * (c ^ K - 2 ^ K) ∧
    ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) ≤ (syrCIter c K n : ℝ) ∧
    (1 ≤ K → ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) < (syrCIter c K n : ℝ)) ∧
    (syrCIter c K n : ℝ) ≤
      ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) + ((c : ℝ) / 2) ^ K := by
  have haff : ∀ k : ℕ, 2 ^ syrCValSum c n k * syrCIter c k n = c ^ k * n + syrCCarry c n k := by
    intro k
    induction k with
    | zero => simp [syrCValSum, syrCIter, syrCCarry]
    | succ k ih =>
      have hadd_sum : syrCValSum c n (k + 1) = syrCValSum c n k + syrCVal c (syrCIter c k n) := by
        simpa [syrCValSum] using syrCValSum_add_21e c k 1 n
      have hadd_iter : syrCIter c (k + 1) n = syrC c (syrCIter c k n) := by
        simpa [syrCIter] using syrCIter_add_21e c k 1 n
      have hstep : 2 ^ syrCVal c (syrCIter c k n) * syrC c (syrCIter c k n) =
          c * syrCIter c k n + 1 := (syrC_spec_21e (c := c) (x := syrCIter c k n)).1
      rw [hadd_sum, hadd_iter, pow_add, mul_assoc, hstep, syrCCarry, pow_succ']
      linear_combination c * ih
  have hcarry : ∀ k : ℕ, (c - 2) * syrCCarry c n k ≤ 2 ^ (syrCValSum c n k - k) * (c ^ k - 2 ^ k) := by
    intro k
    induction k with
    | zero => simp [syrCCarry]
    | succ k ih =>
      have hk_le : k ≤ syrCValSum c n k := syrCValSum_ge_K_21e hc_odd hn k
      have hadd_sum : syrCValSum c n (k + 1) = syrCValSum c n k + syrCVal c (syrCIter c k n) := by
        simpa [syrCValSum] using syrCValSum_add_21e c k 1 n
      have hv_pos : 1 ≤ syrCVal c (syrCIter c k n) :=
        syrCVal_pos_21e hc_odd (syrCIter_odd_21e hn k)
      have hsub_le : syrCValSum c n k - k ≤ syrCValSum c n (k + 1) - (k + 1) := by omega
      have h2c : 2 ^ k ≤ c ^ k := Nat.pow_le_pow_left (by omega) k
      have h2c' : 2 ^ (k + 1) ≤ c ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
      have h2split : 2 ^ syrCValSum c n k = 2 ^ (syrCValSum c n k - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      have hid : c * (c ^ k - 2 ^ k) + (c - 2) * 2 ^ k = c ^ (k + 1) - 2 ^ (k + 1) := by
        zify [h2c, h2c', (by omega : 2 ≤ c)]
        rw [pow_succ', pow_succ']; ring
      calc (c - 2) * syrCCarry c n (k + 1)
          = c * ((c - 2) * syrCCarry c n k) + (c - 2) * 2 ^ syrCValSum c n k := by
            simp only [syrCCarry]; ring
        _ ≤ c * (2 ^ (syrCValSum c n k - k) * (c ^ k - 2 ^ k)) +
            (c - 2) * (2 ^ (syrCValSum c n k - k) * 2 ^ k) := by
            rw [← h2split]; exact Nat.add_le_add_right (Nat.mul_le_mul_left c ih) _
        _ = 2 ^ (syrCValSum c n k - k) * (c * (c ^ k - 2 ^ k) + (c - 2) * 2 ^ k) := by ring
        _ = 2 ^ (syrCValSum c n k - k) * (c ^ (k + 1) - 2 ^ (k + 1)) := by rw [hid]
        _ ≤ 2 ^ (syrCValSum c n (k + 1) - (k + 1)) * (c ^ (k + 1) - 2 ^ (k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsub_le)
  have h1 := haff K
  have h2 := hcarry K
  have h1R : (2 : ℝ) ^ syrCValSum c n K * (syrCIter c K n : ℝ) =
      (c : ℝ) ^ K * (n : ℝ) + (syrCCarry c n K : ℝ) := by exact_mod_cast h1
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ syrCValSum c n K := by positivity
  have hlo : ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) ≤ (syrCIter c K n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2S_pos]
    have hnn : (0 : ℝ) ≤ (syrCCarry c n K : ℝ) := Nat.cast_nonneg _
    linarith
  have hlo_strict : 1 ≤ K →
      ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) < (syrCIter c K n : ℝ) := by
    intro hK1
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have hc_pos : 0 < syrCCarry c n (k + 1) := by
      simp only [syrCCarry]; positivity
    have hc_posR : (0 : ℝ) < (syrCCarry c n (k + 1) : ℝ) := by exact_mod_cast hc_pos
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2S_pos]
    linarith
  have hhi : (syrCIter c K n : ℝ) ≤
      ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) + ((c : ℝ) / 2) ^ K := by
    have hgeK : K ≤ syrCValSum c n K := syrCValSum_ge_K_21e hc_odd hn K
    have hcar_le : syrCCarry c n K ≤ 2 ^ (syrCValSum c n K - K) * c ^ K := by
      have h1le : 1 ≤ c - 2 := by omega
      have hsub : c ^ K - 2 ^ K ≤ c ^ K := Nat.sub_le _ _
      calc syrCCarry c n K ≤ (c - 2) * syrCCarry c n K := Nat.le_mul_of_pos_left _ h1le
        _ ≤ 2 ^ (syrCValSum c n K - K) * (c ^ K - 2 ^ K) := h2
        _ ≤ 2 ^ (syrCValSum c n K - K) * c ^ K := Nat.mul_le_mul_left _ hsub
    have hcar_leR : (syrCCarry c n K : ℝ) ≤ (2 : ℝ) ^ (syrCValSum c n K - K) * (c : ℝ) ^ K := by
      exact_mod_cast hcar_le
    have hpow_split : (2 : ℝ) ^ syrCValSum c n K = (2 : ℝ) ^ K * (2 : ℝ) ^ (syrCValSum c n K - K) := by
      rw [← pow_add, Nat.add_sub_of_le hgeK]
    have hdiv_car : (syrCCarry c n K : ℝ) / (2 : ℝ) ^ syrCValSum c n K ≤ ((c : ℝ) / 2) ^ K := by
      rw [div_pow, div_le_div_iff₀ h2S_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), hpow_split]
      calc (syrCCarry c n K : ℝ) * (2 : ℝ) ^ K
          ≤ ((2 : ℝ) ^ (syrCValSum c n K - K) * (c : ℝ) ^ K) * (2 : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right hcar_leR (by positivity)
        _ = (c : ℝ) ^ K * ((2 : ℝ) ^ K * (2 : ℝ) ^ (syrCValSum c n K - K)) := by ring
    have heq : (syrCIter c K n : ℝ) =
        ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) +
        (syrCCarry c n K : ℝ) / (2 : ℝ) ^ syrCValSum c n K := by
      field_simp [h2S_pos.ne']
      linarith
    linarith
  exact ⟨h1, h2, hlo, hlo_strict, hhi⟩

/-- Core general-`c` finite-`N` two-sided valuation-sum concentration count on `Finset.Icc 1 N`:
for EVERY `b ≥ 2` (`δ = 1 / b`), there exist `η ∈ (0, 1/2]` and `C > 0` (independent of `c`!)
such that for EVERY odd `c` and EVERY `N ≥ 1`, letting `r := (Nat.log 2 N - 1) / (2 * b + 1)`,
`K := b * r`, `M_lo := (2 * b - 1) * r`, `M_hi := (2 * b + 1) * r`, the count of odd `n ∈ Icc 1 N`
failing `(M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi) ∨ r = 0` is `≤ C * N^(1 - η)`. -/
private theorem finite_N_two_sided_valsum_bad_bound {b : ℕ} (hb : 2 ≤ b) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (c N : ℕ), c % 2 = 1 → 1 ≤ N →
        let r := (Nat.log 2 N - 1) / (2 * b + 1)
        let K := b * r
        let M_lo := (2 * b - 1) * r
        let M_hi := (2 * b + 1) * r
        (((Finset.Icc 1 N).filter (fun n =>
            n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi))).card : ℝ) ≤
          C * (N : ℝ) ^ (1 - η) := by
  have hb_pos : 0 < b := by omega
  -- Lower rate `c_lo = (2b - 3) / (4(b - 1)(2b - 1))` and upper rate `c_hi = 1 / (4(b + 1))`
  set c_lo : ℝ := ((2 * b - 3 : ℕ) : ℝ) / (4 * ((b - 1 : ℕ) : ℝ) * ((2 * b - 1 : ℕ) : ℝ))
  set c_hi : ℝ := 1 / (4 * ((b + 1 : ℕ) : ℝ))
  have hclo_pos : 0 < c_lo := by
    dsimp only [c_lo]
    have h1 : (0 : ℝ) < ((2 * b - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * b - 3)
    have h2 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
    have h3 : (0 : ℝ) < ((2 * b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * b - 1)
    positivity
  have hchi_pos : 0 < c_hi := by dsimp only [c_hi]; positivity
  set rate : ℝ := min c_lo c_hi
  have hrate_pos : 0 < rate := lt_min hclo_pos hchi_pos
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set a_hi : ℕ := 2 * b + 1
  have hahi_pos : 0 < a_hi := by omega
  set η : ℝ := min (1 / 2) (rate / ((a_hi : ℝ) * Real.log 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hη_rate : η * ((a_hi : ℝ) * Real.log 2) ≤ rate :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (a_hi : ℝ) * Real.log 2)).mp (min_le_right _ _)
  set C : ℝ := 2 * Real.exp (2 * rate)
  refine ⟨η, C, hη_pos, hη_le, by positivity, ?_⟩
  intro c N hc hN r K M_lo M_hi
  by_cases hr0 : r = 0
  · have hemp : (Finset.Icc 1 N).filter (fun n =>
        n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro n _; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith
    set L := Nat.log 2 N
    have h2L_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hMhi_le : M_hi + 1 ≤ L := by
      have : a_hi * ((L - 1) / a_hi) ≤ L - 1 := Nat.mul_div_le (L - 1) a_hi
      have hL1 : 1 ≤ L := by
        by_contra h0; have : L = 0 := by omega
        have : r = 0 := by dsimp only [r, L] at *; rw [this]; simp
        omega
      dsimp only [M_hi, a_hi, r, L] at *; omega
    have hMlo_le : M_lo + 1 ≤ L := by
      have : M_lo ≤ M_hi := Nat.mul_le_mul_right r (by dsimp only [a_hi]; omega)
      omega
    have hL1_le : L + 1 ≤ M_hi + (a_hi + 1) := by
      have hrem : (L - 1) % a_hi < a_hi := Nat.mod_lt _ hahi_pos
      have hdiv := Nat.div_add_mod (L - 1) a_hi
      dsimp only [M_hi, a_hi, r, L] at *; omega
    have h2Mlo_le : 2 ^ (M_lo + 1) ≤ N := (Nat.pow_le_pow_right (by decide) hMlo_le).trans h2L_le
    have h2Mhi_le : 2 ^ (M_hi + 1) ≤ N := (Nat.pow_le_pow_right (by decide) hMhi_le).trans h2L_le
    have hN_lt_M : N < 2 ^ (M_hi + (a_hi + 1)) :=
      lt_of_lt_of_le hN_lt (Nat.pow_le_pow_right (by decide) hL1_le)
    -- Split into lower tail `syrCValSum c n K ≤ M_lo` and upper tail `M_hi < syrCValSum c n K`
    have hsub : (Finset.Icc 1 N).filter (fun n =>
        n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi)) ⊆
        (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M_lo) ∪
        (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ M_hi < syrCValSum c n K) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      by_cases h1 : syrCValSum c n K ≤ M_lo
      · exact Or.inl ⟨hn.1, hn.2.1, h1⟩
      · exact Or.inr ⟨hn.1, hn.2.1, by omega⟩
    have hcard_le : ((Finset.Icc 1 N).filter (fun n =>
        n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi))).card ≤
        ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M_lo)).card +
        ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ M_hi < syrCValSum c n K)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    -- Bound lower tail on `Icc 1 N`
    have hlo_per := card_odd_periodic_le_real_21e (M := M_lo) (N := N)
      (P := fun n => syrCValSum c n K ≤ M_lo)
      (fun n₁ n₂ h1 h2 hm => syrCValSum_le_mod_iff_21e hc h1 h2 hm) h2Mlo_le
    have hlo_ch_b := syracuse_short_sum_general_chernoff.2.1 b c K M_lo hb hc hK1
      (by dsimp only [K, M_lo]; exact le_of_eq (by ring))
    have hlo_ch : (syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo ≤ Real.exp (-c_lo * (r : ℝ)) := by
      have hrhs : Real.exp (-c_lo * (K : ℝ)) = (Real.exp (-c_lo * (r : ℝ))) ^ b := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [K]; push_cast; ring
      dsimp only [c_lo] at hrhs ⊢
      rw [hrhs] at hlo_ch_b
      exact le_of_pow_le_pow_left₀ (by omega : b ≠ 0) (by positivity) hlo_ch_b
    -- Bound upper tail on `Icc 1 N`
    have hhi_per := card_odd_periodic_le_real_21e (M := M_hi) (N := N)
      (P := fun n => M_hi < syrCValSum c n K)
      (fun n₁ n₂ h1 h2 hm => by
        have h := syrCValSum_le_mod_iff_21e (c := c) (K := K) (M := M_hi) hc h1 h2 hm
        omega) h2Mhi_le
    have hhi_ch_b := (syracuse_upper_tail_chernoff_bound.2.2.2.1 b c K M_hi (by omega) hc hK1
      (by dsimp only [K, M_hi, a_hi]; exact le_of_eq (by ring))).2
    have hhi_ch : (syrLongCount c K M_hi : ℝ) / (2 : ℝ) ^ M_hi ≤ Real.exp (-c_hi * (r : ℝ)) := by
      have hrhs : Real.exp (-(K : ℝ) / (4 * ((b + 1 : ℕ) : ℝ))) =
          (Real.exp (-c_hi * (r : ℝ))) ^ b := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [K, c_hi]; push_cast; ring
      rw [hrhs] at hhi_ch_b
      exact le_of_pow_le_pow_left₀ (by omega : b ≠ 0) (by positivity) hhi_ch_b
    -- Convert `exp(-rate * r)` to `exp(2 * rate) * N^(-η)`
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hlogN_le : Real.log (N : ℝ) ≤ ((M_hi + (a_hi + 1) : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_le_log hNpos (by exact_mod_cast hN_lt_M.le : (N : ℝ) ≤ (2 : ℝ) ^ (M_hi + (a_hi + 1)))
      rwa [Real.log_pow] at this
    have hma2 : ((M_hi + (a_hi + 1) : ℕ) : ℝ) ≤ ((r : ℝ) + 2) * (a_hi : ℝ) := by
      have h1 : (1 : ℝ) ≤ (a_hi : ℝ) := by exact_mod_cast hahi_pos
      dsimp only [M_hi, a_hi]; push_cast; linarith only [h1]
    have hexp_le : Real.exp (-rate * (r : ℝ)) ≤ Real.exp (2 * rate) * (N : ℝ) ^ (-η) := by
      rw [Real.rpow_def_of_pos hNpos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : η * Real.log (N : ℝ) ≤ η * (((r : ℝ) + 2) * (a_hi : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (hlogN_le.trans (mul_le_mul_of_nonneg_right hma2 hln2.le)) hη_pos.le
      have h2 : η * (((r : ℝ) + 2) * (a_hi : ℝ) * Real.log 2) ≤ rate * ((r : ℝ) + 2) := by
        have : η * (((r : ℝ) + 2) * (a_hi : ℝ) * Real.log 2) =
            (η * ((a_hi : ℝ) * Real.log 2)) * ((r : ℝ) + 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hη_rate (by positivity)
      linarith
    have hlo_rate : Real.exp (-c_lo * (r : ℝ)) ≤ Real.exp (-rate * (r : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have : rate ≤ c_lo := min_le_left _ _
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith)
    have hhi_rate : Real.exp (-c_hi * (r : ℝ)) ≤ Real.exp (-rate * (r : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have : rate ≤ c_hi := min_le_right _ _
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith)
    have hsplitN : (N : ℝ) ^ (-η) * (N : ℝ) = (N : ℝ) ^ (1 - η) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; ring_nf
    have hpart1 : (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M_lo)).card : ℝ) ≤
        Real.exp (2 * rate) * (N : ℝ) ^ (1 - η) := by
      calc (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M_lo)).card : ℝ)
          ≤ ((syrShortCount c K M_lo : ℝ) / (2 : ℝ) ^ M_lo) * (N : ℝ) := hlo_per
        _ ≤ Real.exp (-rate * (r : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (hlo_ch.trans hlo_rate) hNpos.le
        _ ≤ (Real.exp (2 * rate) * (N : ℝ) ^ (-η)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le hNpos.le
        _ = Real.exp (2 * rate) * (N : ℝ) ^ (1 - η) := by rw [mul_assoc, hsplitN]
    have hpart2 : (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ M_hi < syrCValSum c n K)).card : ℝ) ≤
        Real.exp (2 * rate) * (N : ℝ) ^ (1 - η) := by
      calc (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ M_hi < syrCValSum c n K)).card : ℝ)
          ≤ ((syrLongCount c K M_hi : ℝ) / (2 : ℝ) ^ M_hi) * (N : ℝ) := hhi_per
        _ ≤ Real.exp (-rate * (r : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (hhi_ch.trans hhi_rate) hNpos.le
        _ ≤ (Real.exp (2 * rate) * (N : ℝ) ^ (-η)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le hNpos.le
        _ = Real.exp (2 * rate) * (N : ℝ) ^ (1 - η) := by rw [mul_assoc, hsplitN]
    have hcast : (((Finset.Icc 1 N).filter (fun n =>
        n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi))).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrCValSum c n K ≤ M_lo)).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ M_hi < syrCValSum c n K)).card : ℝ) := by
      exact_mod_cast hcard_le
    dsimp only [C]
    linarith

/-- **Pillar 2.2 Flagship — Exact Two-Sided Trajectory Drift LLN (`(3/4)^K`) on `{1, ..., N}`:**
For EVERY `b ≥ 2` (`δ = 1 / b ∈ (0, 1/2]`), there exist `η ∈ (0, 1/2]` and `C > 0` such that
for ALL `N ≥ 1`, at scale `r = (Nat.log 2 N - 1) / (2 * b + 1)`, `K = b * r`,
`M_lo = (2 * b - 1) * r`, `M_hi = (2 * b + 1) * r`:
1. **Affine two-sided drift law:** the count of odd `n ∈ Icc 1 N` failing
   `((3 : ℝ)^K / 2^M_hi) * n ≤ syrIter K n ≤ ((3 : ℝ)^K / 2^M_lo) * n + (3/2)^K`
   is **`≤ C * N^(1 - η)`**!
2. **Pure-power two-sided drift law (absorbing carry for `n ≥ 2 * 2^((b - 1) * r)`):** the count of
   odd `n ∈ Icc 1 N` failing
   `((3 : ℝ)^K / 2^M_hi) * n ≤ syrIter K n ≤ ((3 : ℝ)^K / 2^M_lo) * n`
   is **`≤ C * N^(1 - η)`** (and whenever `1 ≤ r`, strict `<` holds on the left)! -/
theorem syracuse_two_sided_drift_lln_3n1 {b : ℕ} (hb : 2 ≤ b) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        let r := (Nat.log 2 N - 1) / (2 * b + 1)
        let K := b * r
        let M_lo := (2 * b - 1) * r
        let M_hi := (2 * b + 1) * r
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ (
              ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
              (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ) + (3 / 2 : ℝ) ^ K))).card : ℝ) ≤
          C * (N : ℝ) ^ (1 - η) ∧
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ (
              ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
              (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)))).card : ℝ) ≤
          C * (N : ℝ) ^ (1 - η) := by
  obtain ⟨η, C₀, hη_pos, hη_le, hC₀_pos, hval⟩ := finite_N_two_sided_valsum_bad_bound hb
  refine ⟨η, C₀ + 1, hη_pos, hη_le, by linarith, ?_⟩
  intro N hN r K M_lo M_hi
  -- Part 1: Affine two-sided law follows whenever `r = 0` OR `M_lo < syrValSum n K ≤ M_hi`
  have hpart1 :
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ) + (3 / 2 : ℝ) ^ K))).card : ℝ) ≤
        C₀ * (N : ℝ) ^ (1 - η) := by
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ =>
        n % 2 = 1 ∧ ¬ (
          ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
          (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ) + (3 / 2 : ℝ) ^ K)) ⊆
        (Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrValSum n K ∧ syrValSum n K ≤ M_hi)) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, hn.2.1, ?_⟩
      by_cases hr0 : r = 0
      · exfalso; apply hn.2.2
        have hK0 : K = 0 := by dsimp only [K]; rw [hr0]; simp
        have hlo0 : M_lo = 0 := by dsimp only [M_lo]; rw [hr0]; simp
        have hhi0 : M_hi = 0 := by dsimp only [M_hi]; rw [hr0]; simp
        rw [hK0, hlo0, hhi0]; simp [syrIter, syrCIter]
      · refine ⟨Nat.pos_of_ne_zero hr0, fun ⟨hgt, hle⟩ => hn.2.2 ?_⟩
        have haff := syracuse_general_affine_and_carry (c := 3) (by decide) (by decide) hn.2.1 K
        constructor
        · calc ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ)
              ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum n K) * (n : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_right₀ (by norm_num) hle)
            _ ≤ (syrIter K n : ℝ) := haff.2.2.1
        · calc (syrIter K n : ℝ)
              ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum n K) * (n : ℝ) + (3 / 2 : ℝ) ^ K := haff.2.2.2.2
            _ ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ) + (3 / 2 : ℝ) ^ K := by
                refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)) le_rfl
                exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_right₀ (by norm_num) (by omega))
    have hle_card : (((Finset.Icc 1 N).filter (fun n : ℕ =>
        n % 2 = 1 ∧ ¬ (
          ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
          (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ) + (3 / 2 : ℝ) ^ K))).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrValSum n K ∧ syrValSum n K ≤ M_hi))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle_card.trans (hval 3 N (by decide) hN)
  -- Part 2: Pure-power two-sided law (drop `n < 2 * 2^((b - 1) * r)` of size `≤ 2^((b - 1) * r) ≤ N^(1/2) ≤ N^(1 - η)`)
  have hpart2 :
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)))).card : ℝ) ≤
        (C₀ + 1) * (N : ℝ) ^ (1 - η) := by
    by_cases hr0 : r = 0
    · have hemp : (Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n _ h
        apply h.2
        have hK0 : K = 0 := by dsimp only [K]; rw [hr0]; simp
        have hlo0 : M_lo = 0 := by dsimp only [M_lo]; rw [hr0]; simp
        have hhi0 : M_hi = 0 := by dsimp only [M_hi]; rw [hr0]; simp
        rw [hK0, hlo0, hhi0]; simp [syrIter, syrCIter]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hsub : (Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ))) ⊆
          ((Finset.range (2 ^ ((b - 1) * r))).image (fun j => 2 * j + 1)) ∪
          (Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrValSum n K ∧ syrValSum n K ≤ M_hi)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hn ⊢
        by_cases hsmall : n < 2 * 2 ^ ((b - 1) * r)
        · exact Or.inl ⟨n / 2, by omega, by omega⟩
        · right
          refine ⟨hn.1, hn.2.1, hr1, fun ⟨hgt, hle⟩ => hn.2.2 ?_⟩
          have haff := syracuse_general_affine_and_carry (c := 3) (by decide) (by decide) hn.2.1 K
          constructor
          · calc ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ)
                ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum n K) * (n : ℝ) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_right₀ (by norm_num) hle)
              _ ≤ (syrIter K n : ℝ) := haff.2.2.1
          · have hS_ge : M_lo + 1 ≤ syrValSum n K := by omega
            have hterm1 : ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum n K) * (n : ℝ) ≤
                (1 / 2 : ℝ) * (((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)) := by
              have h1 : (2 : ℝ) ^ (M_lo + 1) ≤ (2 : ℝ) ^ syrValSum n K :=
                pow_le_pow_right₀ (by norm_num) hS_ge
              have h2 : (3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum n K ≤ (3 : ℝ) ^ K / (2 : ℝ) ^ (M_lo + 1) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h1
              have h3 : (3 : ℝ) ^ K / (2 : ℝ) ^ (M_lo + 1) = (1 / 2 : ℝ) * ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) := by
                rw [pow_succ']; ring
              have h4 := mul_le_mul_of_nonneg_right (h2.trans_eq h3) (Nat.cast_nonneg n)
              linarith
            have hterm2 : (3 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) * (((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)) := by
              have hn_ge : (2 : ℝ) * (2 : ℝ) ^ ((b - 1) * r) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * 2 ^ ((b - 1) * r) ≤ n)
              have hpow_eq : (2 : ℝ) ^ M_lo = (2 : ℝ) ^ K * (2 : ℝ) ^ ((b - 1) * r) := by
                rw [← pow_add]; congr 1; dsimp only [M_lo, K]
                zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]; ring
              rw [div_pow, hpow_eq]
              have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
              have h2b : (0 : ℝ) < (2 : ℝ) ^ ((b - 1) * r) := by positivity
              have h3K : (0 : ℝ) ≤ (3 : ℝ) ^ K := by positivity
              have hmul : (3 : ℝ) ^ K * (2 * (2 : ℝ) ^ ((b - 1) * r)) ≤ (3 : ℝ) ^ K * (n : ℝ) :=
                mul_le_mul_of_nonneg_left hn_ge h3K
              rw [show (1 / 2 : ℝ) * ((3 : ℝ) ^ K / ((2 : ℝ) ^ K * (2 : ℝ) ^ ((b - 1) * r)) * (n : ℝ)) =
                  ((3 : ℝ) ^ K * (n : ℝ)) / (2 * (2 : ℝ) ^ K * (2 : ℝ) ^ ((b - 1) * r)) by ring]
              rw [div_le_div_iff₀ h2K (by positivity)]
              nlinarith
            linarith [haff.2.2.2.2]
      have hcard_le : ((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)))).card ≤
          2 ^ ((b - 1) * r) +
          ((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrValSum n K ∧ syrValSum n K ≤ M_hi))).card := by
        calc _ ≤ (((Finset.range (2 ^ ((b - 1) * r))).image (fun j => 2 * j + 1)) ∪
                (Finset.Icc 1 N).filter (fun n : ℕ =>
                  n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrValSum n K ∧ syrValSum n K ≤ M_hi))).card :=
                Finset.card_le_card hsub
          _ ≤ ((Finset.range (2 ^ ((b - 1) * r))).image (fun j => 2 * j + 1)).card + _ :=
                Finset.card_union_le _ _
          _ ≤ (Finset.range (2 ^ ((b - 1) * r))).card + _ :=
                Nat.add_le_add_right Finset.card_image_le _
          _ = 2 ^ ((b - 1) * r) + _ := by rw [Finset.card_range]
      -- `2^((b - 1) * r) ≤ N^(1/2) ≤ N^(1 - η)` since `2*(b - 1)*r ≤ (2*b + 1)*r ≤ Nat.log 2 N`
      have hsmall_le : ((2 ^ ((b - 1) * r) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
        have h2Mhi : 2 ^ M_hi ≤ N := by
          have h1 : M_hi ≤ Nat.log 2 N := by
            have := Nat.mul_div_le (Nat.log 2 N - 1) (2 * b + 1)
            dsimp only [M_hi, r]; omega
          exact (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 (by omega))
        have hsq : (2 ^ ((b - 1) * r)) ^ 2 ≤ N := by
          have : 2 * ((b - 1) * r) ≤ M_hi := by
            dsimp only [M_hi]
            have : 2 * (b - 1) ≤ 2 * b + 1 := by omega
            simpa [mul_assoc] using Nat.mul_le_mul_right r this
          calc (2 ^ ((b - 1) * r)) ^ 2 = 2 ^ (2 * ((b - 1) * r)) := by rw [← pow_mul, mul_comm]
            _ ≤ 2 ^ M_hi := Nat.pow_le_pow_right (by decide) this
            _ ≤ N := h2Mhi
        have hsqR : ((2 ^ ((b - 1) * r) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have hpow2 : ((2 ^ ((b - 1) * r) : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) 2,
              ← Real.rpow_mul (Nat.cast_nonneg N), show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num,
              Real.rpow_one]
            exact_mod_cast hsq
          exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow2
        exact hsqR.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith))
      have hcast : (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            ((3 : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤ (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)))).card : ℝ) ≤
          ((2 ^ ((b - 1) * r) : ℕ) : ℝ) +
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrValSum n K ∧ syrValSum n K ≤ M_hi))).card : ℝ) := by
        exact_mod_cast hcard_le
      have h2 := hval 3 N (by decide) hN
      linarith
  exact ⟨hpart1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), hpart2⟩

/-- **Pillar 2.3 Flagship — Exact Finite-`N` Two-Sided Drift Separation (`3n + 1` Decay vs. `5n + 1` Growth):**
At scale `r = (Nat.log 2 N - 1) / 35`, `K = 17 * r` (`b = 17`, `δ = 1 / 17`):
1. There exist `η ∈ (0, 1/2]` and `C > 0` such that for ALL `N ≥ 2 ^ 36` (`1 ≤ r`, `17 ≤ K`):
   - The count of odd `n ∈ Icc 1 N` failing exponential DECAY
     `(3 / 5 : ℝ)^K * n < syrIter K n ∧ syrIter K n < (4 / 5 : ℝ)^K * n` on `3n + 1` is `≤ C * N^(1 - η)`, AND
   - The count of odd `n ∈ Icc 1 N` failing exponential GROWTH
     `(6 / 5 : ℝ)^K * n < syr5Iter K n ∧ syr5Iter K n < (3 / 2 : ℝ)^K * n` on `5n + 1` is `≤ C * N^(1 - η)`!
2. **Simultaneous `1 - ε` density separation:** for EVERY `ε > 0`, there exists `N₀` such that for
   ALL `N ≥ N₀`, strictly more than `(1 - ε)` of ALL odd integers `n ∈ Icc 1 N` SIMULTANEOUSLY satisfy:
   - `(3 / 5 : ℝ)^K * n < syrIter K n < (4 / 5 : ℝ)^K * n` on `3n + 1`, AND
   - `(6 / 5 : ℝ)^K * n < syr5Iter K n < (3 / 2 : ℝ)^K * n` on `5n + 1`! -/
theorem syracuse_two_sided_drift_separation_3n1_vs_5n1 :
    (∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
      ∀ N : ℕ, 2 ^ 36 ≤ N →
        let r := (Nat.log 2 N - 1) / 35
        let K := 17 * r
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ ((3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
              (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ)))).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) ∧
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ ((6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
              (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let r := (Nat.log 2 N - 1) / 35
      let K := 17 * r
      (1 - ε) * (oddCount N : ℝ) <
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧
          (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
          (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
          (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
          (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ))).card : ℝ)) := by
  -- Exact certified `b = 17` rational comparisons
  have hcert_3lo : (3 / 5 : ℝ) ^ 17 < (3 : ℝ) ^ 17 / (2 : ℝ) ^ 35 := by norm_num
  have hcert_3hi : (3 : ℝ) ^ 17 / (2 : ℝ) ^ 33 < (4 / 5 : ℝ) ^ 17 := by norm_num
  have hcert_5lo : (6 / 5 : ℝ) ^ 17 < (5 : ℝ) ^ 17 / (2 : ℝ) ^ 35 := by norm_num
  have hcert_5hi : (5 : ℝ) ^ 17 / (2 : ℝ) ^ 33 < (3 / 2 : ℝ) ^ 17 := by norm_num
  obtain ⟨η, C₀, hη_pos, hη_le, hC₀_pos, hval⟩ := finite_N_two_sided_valsum_bad_bound (b := 17) (by decide)
  -- Helper proving the power-saving bound for any odd `c ≥ 3` given ratio certificates
  have hgen_sep : ∀ (c : ℕ) (lo hi : ℝ), c % 2 = 1 → 3 ≤ c → 0 < lo →
      lo ^ 17 < (c : ℝ) ^ 17 / (2 : ℝ) ^ 35 →
      (c : ℝ) ^ 17 / (2 : ℝ) ^ 33 < hi ^ 17 →
      ∀ N : ℕ, 2 ^ 36 ≤ N →
        let r := (Nat.log 2 N - 1) / 35
        let K := 17 * r
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ (lo ^ K * (n : ℝ) < (syrCIter c K n : ℝ) ∧
              (syrCIter c K n : ℝ) < hi ^ K * (n : ℝ)))).card : ℝ) ≤
          (C₀ + 1) * (N : ℝ) ^ (1 - η) := by
    intro c lo hi hc_odd hc3 hlo_pos hlo_cert hhi_cert N hN r K
    have hN1 : 1 ≤ N := by omega
    have hL_ge : 36 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hN
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hK1 : 1 ≤ K := by dsimp only [K]; omega
    set M_lo := 33 * r
    set M_hi := 35 * r
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ =>
        n % 2 = 1 ∧ ¬ (lo ^ K * (n : ℝ) < (syrCIter c K n : ℝ) ∧
          (syrCIter c K n : ℝ) < hi ^ K * (n : ℝ))) ⊆
        ((Finset.range (2 ^ (16 * r))).image (fun j => 2 * j + 1)) ∪
        (Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
        Finset.mem_range] at hn ⊢
      by_cases hsmall : n < 2 * 2 ^ (16 * r)
      · exact Or.inl ⟨n / 2, by omega, by omega⟩
      · right
        refine ⟨hn.1, hn.2.1, hr1, fun ⟨hgt, hle⟩ => hn.2.2 ?_⟩
        have haff := syracuse_general_affine_and_carry hc_odd hc3 hn.2.1 K
        have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
        constructor
        · have hlo_pow : lo ^ K < (c : ℝ) ^ K / (2 : ℝ) ^ M_hi := by
            dsimp only [K, M_hi]
            rw [pow_mul, pow_mul, pow_mul, ← div_pow]
            exact pow_lt_pow_left₀ hlo_cert (by positivity) (by omega)
          have h1 : lo ^ K * (n : ℝ) < ((c : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) :=
            mul_lt_mul_of_pos_right hlo_pow hn_posR
          have h2 : ((c : ℝ) ^ K / (2 : ℝ) ^ M_hi) * (n : ℝ) ≤
              ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hn_posR.le
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ (by norm_num) hle)
          exact lt_of_lt_of_le h1 (h2.trans haff.2.2.1)
        · have hhi_pow : (c : ℝ) ^ K / (2 : ℝ) ^ M_lo < hi ^ K := by
            dsimp only [K, M_lo]
            rw [pow_mul, pow_mul, pow_mul, ← div_pow]
            exact pow_lt_pow_left₀ hhi_cert (by positivity) (by omega)
          have hS_ge : M_lo + 1 ≤ syrCValSum c n K := by omega
          have hterm1 : ((c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K) * (n : ℝ) ≤
              (1 / 2 : ℝ) * (((c : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)) := by
            have h1 : (2 : ℝ) ^ (M_lo + 1) ≤ (2 : ℝ) ^ syrCValSum c n K :=
              pow_le_pow_right₀ (by norm_num) hS_ge
            have h2 : (c : ℝ) ^ K / (2 : ℝ) ^ syrCValSum c n K ≤ (c : ℝ) ^ K / (2 : ℝ) ^ (M_lo + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1
            have h3 : (c : ℝ) ^ K / (2 : ℝ) ^ (M_lo + 1) = (1 / 2 : ℝ) * ((c : ℝ) ^ K / (2 : ℝ) ^ M_lo) := by
              rw [pow_succ']; ring
            have h4 := mul_le_mul_of_nonneg_right (h2.trans_eq h3) hn_posR.le
            linarith
          have hterm2 : ((c : ℝ) / 2) ^ K ≤ (1 / 2 : ℝ) * (((c : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ)) := by
            have hn_ge : (2 : ℝ) * (2 : ℝ) ^ (16 * r) ≤ (n : ℝ) := by
              exact_mod_cast (by omega : 2 * 2 ^ (16 * r) ≤ n)
            have hpow_eq : (2 : ℝ) ^ M_lo = (2 : ℝ) ^ K * (2 : ℝ) ^ (16 * r) := by
              rw [← pow_add]; congr 1; dsimp only [M_lo, K]; omega
            rw [div_pow, hpow_eq]
            have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
            have hcK : (0 : ℝ) ≤ (c : ℝ) ^ K := by positivity
            have hmul : (c : ℝ) ^ K * (2 * (2 : ℝ) ^ (16 * r)) ≤ (c : ℝ) ^ K * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hn_ge hcK
            rw [show (1 / 2 : ℝ) * ((c : ℝ) ^ K / ((2 : ℝ) ^ K * (2 : ℝ) ^ (16 * r)) * (n : ℝ)) =
                ((c : ℝ) ^ K * (n : ℝ)) / (2 * (2 : ℝ) ^ K * (2 : ℝ) ^ (16 * r)) by ring]
            rw [div_le_div_iff₀ h2K (by positivity)]
            nlinarith
          have hle_mid : (syrCIter c K n : ℝ) ≤ ((c : ℝ) ^ K / (2 : ℝ) ^ M_lo) * (n : ℝ) := by
            linarith [haff.2.2.2.2]
          exact lt_of_le_of_lt hle_mid (mul_lt_mul_of_pos_right hhi_pow hn_posR)
    have hcard_le : ((Finset.Icc 1 N).filter (fun n : ℕ =>
        n % 2 = 1 ∧ ¬ (lo ^ K * (n : ℝ) < (syrCIter c K n : ℝ) ∧
          (syrCIter c K n : ℝ) < hi ^ K * (n : ℝ)))).card ≤
        2 ^ (16 * r) +
        ((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi))).card := by
      calc _ ≤ (((Finset.range (2 ^ (16 * r))).image (fun j => 2 * j + 1)) ∪
              (Finset.Icc 1 N).filter (fun n : ℕ =>
                n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi))).card :=
              Finset.card_le_card hsub
        _ ≤ ((Finset.range (2 ^ (16 * r))).image (fun j => 2 * j + 1)).card + _ :=
              Finset.card_union_le _ _
        _ ≤ (Finset.range (2 ^ (16 * r))).card + _ := Nat.add_le_add_right Finset.card_image_le _
        _ = 2 ^ (16 * r) + _ := by rw [Finset.card_range]
    have hsmall_le : ((2 ^ (16 * r) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
      have h2Mhi : 2 ^ M_hi ≤ N := by
        have h1 : M_hi ≤ Nat.log 2 N := by
          have := Nat.mul_div_le (Nat.log 2 N - 1) 35
          dsimp only [M_hi, r]; omega
        exact (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 (by omega))
      have hsq : (2 ^ (16 * r)) ^ 2 ≤ N := by
        calc (2 ^ (16 * r)) ^ 2 = 2 ^ (32 * r) := by rw [← pow_mul]; ring_nf
          _ ≤ 2 ^ M_hi := Nat.pow_le_pow_right (by decide) (by dsimp only [M_hi]; omega)
          _ ≤ N := h2Mhi
      have hsqR : ((2 ^ (16 * r) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have hpow2 : ((2 ^ (16 * r) : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg N), show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num,
            Real.rpow_one]
          exact_mod_cast hsq
        exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow2
      exact hsqR.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith))
    have hcast : (((Finset.Icc 1 N).filter (fun n : ℕ =>
        n % 2 = 1 ∧ ¬ (lo ^ K * (n : ℝ) < (syrCIter c K n : ℝ) ∧
          (syrCIter c K n : ℝ) < hi ^ K * (n : ℝ)))).card : ℝ) ≤
        ((2 ^ (16 * r) : ℕ) : ℝ) +
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ 1 ≤ r ∧ ¬ (M_lo < syrCValSum c n K ∧ syrCValSum c n K ≤ M_hi))).card : ℝ) := by
      exact_mod_cast hcard_le
    have hv := hval c N hc_odd hN1
    linarith
  have hmain : ∀ N : ℕ, 2 ^ 36 ≤ N →
      let r := (Nat.log 2 N - 1) / 35
      let K := 17 * r
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ ((3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ)))).card : ℝ) ≤ (C₀ + 1) * (N : ℝ) ^ (1 - η) ∧
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ ((6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
            (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))).card : ℝ) ≤ (C₀ + 1) * (N : ℝ) ^ (1 - η) :=
    fun N hN =>
      ⟨hgen_sep 3 (3 / 5) (4 / 5) (by decide) (by decide) (by norm_num) hcert_3lo hcert_3hi N hN,
       hgen_sep 5 (6 / 5) (3 / 2) (by decide) (by decide) (by norm_num) hcert_5lo hcert_5hi N hN⟩
  refine ⟨⟨η, C₀ + 1, hη_pos, hη_le, by linarith, hmain⟩, ?_⟩
  intro ε hε
  -- Union of the two bad sets has size `≤ 2*(C₀ + 1) * N^(1 - η) < (ε / 2) * N ≤ ε * oddCount N`!
  set f : ℕ → ℕ := fun N =>
    let r := (Nat.log 2 N - 1) / 35
    let K := 17 * r
    ((Finset.Icc 1 N).filter (fun n : ℕ =>
      n % 2 = 1 ∧ ¬ (
        (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
        (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
        (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
        (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))).card
  set C_all : ℝ := max ((2 : ℝ) ^ 36) (2 * (C₀ + 1))
  have hf_bound : ∀ N : ℕ, 1 ≤ N → (f N : ℝ) ≤ C_all * (N : ℝ) ^ (1 - η) := by
    intro N hN
    by_cases hbig : 2 ^ 36 ≤ N
    · obtain ⟨hb3, hb5⟩ := hmain N hbig
      dsimp only [f]
      set r := (Nat.log 2 N - 1) / 35
      set K := 17 * r
      have hsub : (Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
            (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
            (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ))) ⊆
          (Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ ((3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
              (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ))) ∪
          (Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ ((6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
              (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ))) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
        by_cases h3 : (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ)
        · exact Or.inr ⟨hn.1, hn.2.1, fun h5 => hn.2.2 ⟨h3.1, h3.2, h5.1, h5.2⟩⟩
        · exact Or.inl ⟨hn.1, hn.2.1, h3⟩
      have hle_nat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hle_R : (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
            (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
            (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))).card : ℝ) ≤
          2 * (C₀ + 1) * (N : ℝ) ^ (1 - η) := by
        have hcast : (((Finset.Icc 1 N).filter (fun n : ℕ =>
          n % 2 = 1 ∧ ¬ (
            (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
            (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
            (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
            (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ ((3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
              (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ)))).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            n % 2 = 1 ∧ ¬ ((6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
              (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))).card : ℝ) := by
          exact_mod_cast hle_nat
        linarith
      exact hle_R.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have hcard : f N ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hNη : (N : ℝ) ^ η ≤ (2 : ℝ) ^ 36 := by
        calc (N : ℝ) ^ η ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
          _ ≤ (2 : ℝ) ^ 36 := by exact_mod_cast (by omega : N ≤ 2 ^ 36)
      have hsplit : (N : ℝ) = (N : ℝ) ^ η * (N : ℝ) ^ (1 - η) := by
        rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
      calc (f N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
        _ = (N : ℝ) ^ η * (N : ℝ) ^ (1 - η) := hsplit
        _ ≤ (2 : ℝ) ^ 36 * (N : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right hNη (by positivity)
        _ ≤ C_all * (N : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  obtain ⟨N₀, hN₀⟩ := density_zero_of_power_saving_21e
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ 36) (le_max_left _ _))
    hη_pos hf_bound (ε := ε / 2) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hbad_lt : (f N : ℝ) < (ε / 2) * (N : ℝ) := hN₀ N (le_trans (le_max_left _ _) hN)
  set r := (Nat.log 2 N - 1) / 35
  set K := 17 * r
  have hdisj : Disjoint
      ((Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1 ∧
        (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
        (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
        (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
        (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))
      ((Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1 ∧ ¬ (
        (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
        (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
        (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
        (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)))) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
  have hunion :
      (Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1 ∧
        (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
        (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
        (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
        (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ)) ∪
      (Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1 ∧ ¬ (
        (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
        (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
        (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
        (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ))) =
      (Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1) := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_eq : (((Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1 ∧
        (3 / 5 : ℝ) ^ K * (n : ℝ) < (syrIter K n : ℝ) ∧
        (syrIter K n : ℝ) < (4 / 5 : ℝ) ^ K * (n : ℝ) ∧
        (6 / 5 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) ∧
        (syr5Iter K n : ℝ) < (3 / 2 : ℝ) ^ K * (n : ℝ))).card : ℝ) + (f N : ℝ) = (oddCount N : ℝ) := by
    have hnat := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hnat
    exact_mod_cast hnat
  have hodd_ge : (N : ℝ) / 2 ≤ (oddCount N : ℝ) := by
    rw [oddCount_eq_21e]
    have hnat : N ≤ 2 * ((N + 1) / 2) := by omega
    have hR : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have heps_mul : (ε / 2) * (N : ℝ) ≤ ε * (oddCount N : ℝ) := by nlinarith
  linarith

end Pillar2TwoSidedDriftLLN

/-!
===============================================================================
PILLAR 3: ALMOST-ALL BOUNDED PEAK GLIDES BEFORE KOREC DROP ON FROZEN `Collatz.iter`
===============================================================================
-/

section Pillar3BoundedPeakGlides

/-- Korec drop with bounded peak directly on frozen `Collatz.iter`:
there exists `k : ℕ` where `Collatz.iter k n` drops strictly below `n^{p / q}` WHILE EVERY
intermediate iterate `Collatz.iter t n` (`0 ≤ t ≤ k`) stays `≤ n^{a / b}`! -/
def DropsWithBoundedPeak (p q a b n : ℕ) : Prop :=
  ∃ k : ℕ, (Collatz.iter k n) ^ q < n ^ p ∧ ∀ t ≤ k, (Collatz.iter t n) ^ b ≤ n ^ a

/-- Count of positive integers `n ∈ Finset.Icc 1 N` (covering BOTH even and odd `n`) failing
`DropsWithBoundedPeak p q a b n`. -/
noncomputable def boundedPeakBadCount (p q a b N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ¬ DropsWithBoundedPeak p q a b n)).card

/-- Odd-only count of `n ∈ Finset.Icc 1 N` failing `DropsWithBoundedPeak p q a b n`. -/
private noncomputable def boundedPeakBadOddCount (p q a b N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ ¬ DropsWithBoundedPeak p q a b n)).card

/-- **Pillar 3.1 Flagship — Intermediate Frozen `Collatz.iter` Bound Between Odd Syracuse Iterates & Linear Growth Envelope:**
For EVERY odd `n` (`n % 2 = 1`):
1. **Single Syracuse step (`∀ u ≤ syrVal n + 1`):** `Collatz.iter u n ≤ 3 * n + 1`.
2. **Multi-step (`∀ K, ∀ t ≤ syrValSum n K + K`):**
   - `∃ j ≤ K, Collatz.iter t n ≤ 3 * syrIter j n + 1`,
   - if `∀ j ≤ K, syrIter j n ≤ B`, then `Collatz.iter t n ≤ 3 * B + 1`, AND
   - if `1 ≤ K` and `∀ j < K, syrIter j n ≤ B`, then `Collatz.iter t n ≤ 3 * B + 1`.
3. **Deterministic `(3/2)^j` growth envelope (`∀ j`):**
   `2 ^ j * (syrIter j n + 1) ≤ 3 ^ j * (n + 1)`! -/
theorem syrIter_intermediate_iter_bound :
    (∀ x : ℕ, x % 2 = 1 → ∀ u : ℕ, u ≤ syrVal x + 1 → Collatz.iter u x ≤ 3 * x + 1) ∧
    (∀ n K : ℕ, n % 2 = 1 → ∀ t : ℕ, t ≤ syrValSum n K + K →
      (∃ j ≤ K, Collatz.iter t n ≤ 3 * syrIter j n + 1) ∧
      (∀ B : ℕ, (∀ j ≤ K, syrIter j n ≤ B) → Collatz.iter t n ≤ 3 * B + 1) ∧
      (1 ≤ K → ∀ B : ℕ, (∀ j < K, syrIter j n ≤ B) → Collatz.iter t n ≤ 3 * B + 1)) ∧
    (∀ n j : ℕ, n % 2 = 1 → 2 ^ j * (syrIter j n + 1) ≤ 3 ^ j * (n + 1)) := by
  have hsingle : ∀ x : ℕ, x % 2 = 1 → ∀ u : ℕ, u ≤ syrVal x + 1 → Collatz.iter u x ≤ 3 * x + 1 := by
    intro x hx u hu
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · simp only [Collatz.iter]; omega
    · set r := u - 1
      have hr_le : r ≤ syrVal x := by omega
      have hu_eq : u = 1 + r := by omega
      rw [hu_eq, iter_add_21e]
      have h1 : Collatz.iter 1 x = 3 * x + 1 := by
        simp only [Collatz.iter, Collatz.step]
        have hne : x % 2 ≠ 0 := by omega
        simp [hne]
      rw [h1]
      have hspec : 2 ^ syrVal x * syr x = 3 * x + 1 := (syrC_spec_21e (c := 3) (x := x)).1
      have hsplit : 3 * x + 1 = 2 ^ r * (2 ^ (syrVal x - r) * syr x) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr_le, hspec]
      conv_lhs => rw [hsplit]
      rw [iter_halve_21e]
      have h1le : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      calc 2 ^ (syrVal x - r) * syr x
          = 1 * (2 ^ (syrVal x - r) * syr x) := (one_mul _).symm
        _ ≤ 2 ^ r * (2 ^ (syrVal x - r) * syr x) := Nat.mul_le_mul_right _ h1le
        _ = 3 * x + 1 := hsplit.symm
  have hmulti_lt : ∀ K n : ℕ, n % 2 = 1 → 1 ≤ K → ∀ t : ℕ, t ≤ syrValSum n K + K →
      ∃ j < K, Collatz.iter t n ≤ 3 * syrIter j n + 1 := by
    intro K
    induction K with
    | zero => intro _ _ hK; omega
    | succ k ih =>
      intro n hn _ t ht
      have hsum_step : syrValSum n (k + 1) = syrValSum n k + syrVal (syrIter k n) := by
        simpa [syrValSum, syrVal, syrCValSum] using syrCValSum_add_21e 3 k 1 n
      have haff_k := syracuse_affine_identity hn k
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [syrValSum, syrCValSum, zero_add] at ht
        exact ⟨0, by omega, hsingle n hn t (by simpa [syrVal] using ht)⟩
      · by_cases hle : t ≤ syrValSum n k + k
        · obtain ⟨j, hjk, hbd⟩ := ih n hn hk_pos t hle
          exact ⟨j, by omega, hbd⟩
        · set u := t - (syrValSum n k + k)
          have hu_le : u ≤ syrVal (syrIter k n) + 1 := by rw [hsum_step] at ht; omega
          have ht_eq : t = (syrValSum n k + k) + u := by omega
          rw [ht_eq, iter_add_21e, ← haff_k.2.2]
          exact ⟨k, by omega, hsingle (syrIter k n) (syrCIter_odd_21e hn k) u hu_le⟩
  have hmulti : ∀ n K : ℕ, n % 2 = 1 → ∀ t : ℕ, t ≤ syrValSum n K + K →
      (∃ j ≤ K, Collatz.iter t n ≤ 3 * syrIter j n + 1) ∧
      (∀ B : ℕ, (∀ j ≤ K, syrIter j n ≤ B) → Collatz.iter t n ≤ 3 * B + 1) ∧
      (1 ≤ K → ∀ B : ℕ, (∀ j < K, syrIter j n ≤ B) → Collatz.iter t n ≤ 3 * B + 1) := by
    intro n K hn t ht
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have ht0 : t = 0 := by simp [syrValSum, syrCValSum] at ht; omega
      subst ht0
      refine ⟨⟨0, le_rfl, by simp [Collatz.iter, syrIter, syrCIter]; omega⟩, ?_, fun h => by omega⟩
      intro B hB
      have := hB 0 le_rfl
      simp only [Collatz.iter, syrIter, syrCIter] at this ⊢; omega
    · obtain ⟨j, hjK, hbd⟩ := hmulti_lt K n hn hK_pos t ht
      refine ⟨⟨j, hjK.le, hbd⟩, ?_, ?_⟩
      · intro B hB; have := hB j hjK.le; omega
      · intro _ B hB; have := hB j hjK; omega
  have hlin : ∀ n j : ℕ, n % 2 = 1 → 2 ^ j * (syrIter j n + 1) ≤ 3 ^ j * (n + 1) := by
    intro n j hn
    induction j with
    | zero => simp [syrIter, syrCIter]
    | succ j ih =>
      have hodd_j : syrIter j n % 2 = 1 := syrCIter_odd_21e hn j
      have hstep_eq : syrIter (j + 1) n = syr (syrIter j n) := by
        simpa [syrIter, syr, syrCIter] using syrCIter_add_21e 3 j 1 n
      have hval_ge : 1 ≤ syrVal (syrIter j n) := syrCVal_pos_21e (by decide) hodd_j
      have h2_le : 2 ≤ 2 ^ syrVal (syrIter j n) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ syrVal (syrIter j n) := Nat.pow_le_pow_right (by decide) hval_ge
      have h1step : 2 * (syr (syrIter j n) + 1) ≤ 3 * (syrIter j n + 1) := by
        have hspec := (syrC_spec_21e (c := 3) (x := syrIter j n)).1
        have hmul : 2 * syr (syrIter j n) ≤ 2 ^ syrVal (syrIter j n) * syr (syrIter j n) :=
          Nat.mul_le_mul_right _ h2_le
        change 2 ^ syrVal (syrIter j n) * syr (syrIter j n) = 3 * syrIter j n + 1 at hspec
        omega
      rw [hstep_eq, pow_succ', pow_succ']
      calc 2 * 2 ^ j * (syr (syrIter j n) + 1)
          = 2 ^ j * (2 * (syr (syrIter j n) + 1)) := by ring
        _ ≤ 2 ^ j * (3 * (syrIter j n + 1)) := Nat.mul_le_mul_left _ h1step
        _ = 3 * (2 ^ j * (syrIter j n + 1)) := by ring
        _ ≤ 3 * (3 ^ j * (n + 1)) := Nat.mul_le_mul_left 3 ih
        _ = 3 * 3 ^ j * (n + 1) := by ring
  exact ⟨hsingle, hmulti, hlin⟩

/-- Even-to-odd lifting for `DropsWithBoundedPeak p q a b` (`b ≤ a`):
halving `n = 2^v * m` to odd `m` only decreases `n` at steps `0..v`, so `DropsWithBoundedPeak` for `m`
automatically implies `DropsWithBoundedPeak` for `n`! -/
private theorem boundedPeakBadCount_of_odd_bound_21e {p q a b : ℕ} (hba : b ≤ a) {C η : ℝ}
    (hC : 0 ≤ C) (hη : η ≤ 1 / 2)
    (hodd : ∀ X : ℕ, 1 ≤ X → (boundedPeakBadOddCount p q a b X : ℝ) ≤ C * (X : ℝ) ^ (1 - η))
    {N : ℕ} (hN : 1 ≤ N) :
    (boundedPeakBadCount p q a b N : ℝ) ≤ 4 * C * (N : ℝ) ^ (1 - η) := by
  classical
  have hodd_of_bad : ∀ n : ℕ, 1 ≤ n → ¬ DropsWithBoundedPeak p q a b n →
      ¬ DropsWithBoundedPeak p q a b (n / 2 ^ twoVal n) := by
    intro n hn hnot ⟨k, hk_drop, hk_peak⟩
    have hspec := twoVal_spec_21e hn
    have hm_le : n / 2 ^ twoVal n ≤ n := Nat.div_le_self n _
    refine hnot ⟨twoVal n + k, ?_, ?_⟩
    · rw [iter_add_21e]
      have hhalve : Collatz.iter (twoVal n) n = n / 2 ^ twoVal n := by
        have h := iter_halve_21e (twoVal n) (n / 2 ^ twoVal n)
        rwa [hspec.1] at h
      rw [hhalve]
      exact lt_of_lt_of_le hk_drop (Nat.pow_le_pow_left hm_le p)
    · intro t ht
      by_cases htv : t ≤ twoVal n
      · have hsplit : n = 2 ^ t * (2 ^ (twoVal n - t) * (n / 2 ^ twoVal n)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le htv, hspec.1]
        have hit : Collatz.iter t n = 2 ^ (twoVal n - t) * (n / 2 ^ twoVal n) := by
          conv_lhs => rw [hsplit]
          exact iter_halve_21e t _
        have hle_n : Collatz.iter t n ≤ n := by
          rw [hit]
          have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          calc 2 ^ (twoVal n - t) * (n / 2 ^ twoVal n)
              = 1 * (2 ^ (twoVal n - t) * (n / 2 ^ twoVal n)) := (one_mul _).symm
            _ ≤ 2 ^ t * (2 ^ (twoVal n - t) * (n / 2 ^ twoVal n)) := Nat.mul_le_mul_right _ h1
            _ = n := hsplit.symm
        calc (Collatz.iter t n) ^ b ≤ n ^ b := Nat.pow_le_pow_left hle_n b
          _ ≤ n ^ a := Nat.pow_le_pow_right hn hba
      · set u := t - twoVal n
        have hu_le : u ≤ k := by omega
        have ht_eq : t = twoVal n + u := by omega
        rw [ht_eq, iter_add_21e]
        have hhalve : Collatz.iter (twoVal n) n = n / 2 ^ twoVal n := by
          have h := iter_halve_21e (twoVal n) (n / 2 ^ twoVal n)
          rwa [hspec.1] at h
        rw [hhalve]
        exact (hk_peak u hu_le).trans (Nat.pow_le_pow_left hm_le a)
  have hsum_nat : boundedPeakBadCount p q a b N ≤
      ∑ j ∈ Finset.range (Nat.log 2 N + 1), boundedPeakBadOddCount p q a b (N / 2 ^ j) := by
    let T := (Finset.range (Nat.log 2 N + 1)).sigma fun j =>
      (Finset.Icc 1 (N / 2 ^ j)).filter (fun m => m % 2 = 1 ∧ ¬ DropsWithBoundedPeak p q a b m)
    have hcardT : T.card = ∑ j ∈ Finset.range (Nat.log 2 N + 1), boundedPeakBadOddCount p q a b (N / 2 ^ j) := by
      simp [T, boundedPeakBadOddCount, Finset.card_sigma]
    rw [← hcardT]
    unfold boundedPeakBadCount
    refine Finset.card_le_card_of_injOn (fun n => ⟨twoVal n, n / 2 ^ twoVal n⟩) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      have hspec := twoVal_spec_21e hn.1.1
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
      have h1 := (twoVal_spec_21e hn₁.1.1).1
      have h2 := (twoVal_spec_21e hn₂.1.1).1
      have hfst : twoVal n₁ = twoVal n₂ := congrArg Sigma.fst heq
      have hsnd : n₁ / 2 ^ twoVal n₁ = n₂ / 2 ^ twoVal n₂ := congrArg Sigma.snd heq
      calc n₁ = 2 ^ twoVal n₁ * (n₁ / 2 ^ twoVal n₁) := h1.symm
        _ = 2 ^ twoVal n₂ * (n₂ / 2 ^ twoVal n₂) := by rw [hsnd, hfst]
        _ = n₂ := h2
  have hsum_R : (boundedPeakBadCount p q a b N : ℝ) ≤
      ∑ j ∈ Finset.range (Nat.log 2 N + 1), (boundedPeakBadOddCount p q a b (N / 2 ^ j) : ℝ) := by
    exact_mod_cast hsum_nat
  have h1mη : (1 / 2 : ℝ) ≤ 1 - η := by linarith
  have hterm : ∀ j ∈ Finset.range (Nat.log 2 N + 1),
      (boundedPeakBadOddCount p q a b (N / 2 ^ j) : ℝ) ≤ C * (N : ℝ) ^ (1 - η) * (3 / 4 : ℝ) ^ j := by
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
      pow_le_pow_left₀ (by positivity) (two_rpow_neg_le_three_quarters_21e h1mη) j
    calc (boundedPeakBadOddCount p q a b (N / 2 ^ j) : ℝ)
        ≤ C * ((N / 2 ^ j : ℕ) : ℝ) ^ (1 - η) := hodd _ hdiv_pos
      _ ≤ C * ((N : ℝ) / (2 : ℝ) ^ j) ^ (1 - η) := mul_le_mul_of_nonneg_left hpow_le hC
      _ = C * (N : ℝ) ^ (1 - η) * ((2 : ℝ) ^ (-(1 - η))) ^ j := by rw [hsplit]; ring
      _ ≤ C * (N : ℝ) ^ (1 - η) * (3 / 4 : ℝ) ^ j := mul_le_mul_of_nonneg_left h34 (by positivity)
  calc (boundedPeakBadCount p q a b N : ℝ)
      ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1), (boundedPeakBadOddCount p q a b (N / 2 ^ j) : ℝ) := hsum_R
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1), C * (N : ℝ) ^ (1 - η) * (3 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum hterm
    _ = C * (N : ℝ) ^ (1 - η) * ∑ j ∈ Finset.range (Nat.log 2 N + 1), (3 / 4 : ℝ) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ C * (N : ℝ) ^ (1 - η) * 4 :=
        mul_le_mul_of_nonneg_left (sum_three_quarters_pow_le_four_21e _) (by positivity)
    _ = 4 * C * (N : ℝ) ^ (1 - η) := by ring

/-- Core algebraic criterion for `DropsWithBoundedPeak p q a b n` on an odd integer `n`:
given `K ≥ 1`, `j₀ ≤ K`, `M < syrValSum n K` (ensuring the Korec drop at `k = syrValSum n K + K`),
and `∀ j ∈ [j₀, K), (8 * j) / 5 < syrValSum n j`, together with the deterministic small-`j` and
medium-`j` peak conditions, `DropsWithBoundedPeak p q a b n` holds! -/
private theorem dropsWithBoundedPeak_of_valSums_21e {p q a b K M j₀ n : ℕ}
    (hq : 0 < q) (hpq : p ≤ q) (_hb : 0 < b) (hba : b < a) (hK1 : 1 ≤ K)
    (hodd : n % 2 = 1) (_hn1 : 1 ≤ n)
    (hS_drop : M < syrValSum n K)
    (hcondA : n ^ (q - p) * 3 ^ (q * K) ≤ 2 ^ (q * M))
    (hcondB : 2 ^ q * 3 ^ (q * K) ≤ 2 ^ (q * K) * n ^ p)
    (hsmall_j : ∀ j < j₀, 6 ^ b * 3 ^ (b * j) ≤ 2 ^ (b * j) * n ^ (a - b))
    (hcarry_n : 3 ^ K ≤ 2 ^ K * n)
    (h6_le : 6 ^ b ≤ n ^ (a - b))
    (hmed_S : ∀ j : ℕ, j₀ ≤ j → j < K → (8 * j) / 5 < syrValSum n j) :
    DropsWithBoundedPeak p q a b n := by
  have haff := syracuse_affine_identity hodd K
  have hcar := (syracuse_carry_upper_bound hodd K).2.2
  -- Step 1: Korec drop `(syrIter K n)^q < n^p`
  have hdrop : (syrIter K n) ^ q < n ^ p := by
    have hS_ge : M + 1 ≤ syrValSum n K := by omega
    have h2M1_le_2S : 2 ^ (M + 1) ≤ 2 ^ syrValSum n K := Nat.pow_le_pow_right (by decide) hS_ge
    have h3sub_lt : 3 ^ K - 2 ^ K < 3 ^ K := by
      have : 0 < 2 ^ K := by positivity
      have : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
      omega
    have hterm1 : 2 ^ q * (2 ^ K * (3 ^ K * n)) ^ q ≤ (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
      have hpow_M : 2 ^ (q * (M + 1)) ≤ 2 ^ (q * syrValSum n K) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left q hS_ge)
      have hA' : n ^ q * 3 ^ (q * K) ≤ 2 ^ (q * M) * n ^ p := by
        calc n ^ q * 3 ^ (q * K)
            = n ^ p * (n ^ (q - p) * 3 ^ (q * K)) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq]
          _ ≤ n ^ p * 2 ^ (q * M) := Nat.mul_le_mul_left _ hcondA
          _ = 2 ^ (q * M) * n ^ p := by ring
      calc 2 ^ q * (2 ^ K * (3 ^ K * n)) ^ q
          = 2 ^ (q * K) * (2 ^ q * (n ^ q * 3 ^ (q * K))) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm K q]; ring
        _ ≤ 2 ^ (q * K) * (2 ^ q * (2 ^ (q * M) * n ^ p)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA')
        _ = 2 ^ (q * K) * (2 ^ (q * (M + 1)) * n ^ p) := by
            rw [Nat.mul_add, mul_one, pow_add]; ring
        _ ≤ 2 ^ (q * K) * (2 ^ (q * syrValSum n K) * n ^ p) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_M)
        _ = (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K q, mul_comm (syrValSum n K) q]; ring
    have hterm2 : 2 ^ q * (2 ^ syrValSum n K * (3 ^ K - 2 ^ K)) ^ q <
        (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
      have hstrict : (3 ^ K - 2 ^ K) ^ q < 3 ^ (q * K) := by
        rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left h3sub_lt (by omega)
      calc 2 ^ q * (2 ^ syrValSum n K * (3 ^ K - 2 ^ K)) ^ q
          = (2 ^ syrValSum n K) ^ q * (2 ^ q * (3 ^ K - 2 ^ K) ^ q) := by rw [mul_pow]; ring
        _ < (2 ^ syrValSum n K) ^ q * (2 ^ q * 3 ^ (q * K)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hstrict (by positivity)) (by positivity)
        _ ≤ (2 ^ syrValSum n K) ^ q * (2 ^ (q * K) * n ^ p) :=
            Nat.mul_le_mul_left _ hcondB
        _ = (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K q, mul_comm (syrValSum n K) q]; ring
    have h2ab : ∀ u v : ℕ, (u + v) ^ q ≤ 2 ^ q * u ^ q + 2 ^ q * v ^ q := by
      intro u v
      by_cases huv : u ≤ v
      · have h1 : (u + v) ^ q ≤ (2 * v) ^ q := Nat.pow_le_pow_left (by omega) q
        rw [mul_pow] at h1; omega
      · have h1 : (u + v) ^ q ≤ (2 * u) ^ q := Nat.pow_le_pow_left (by omega) q
        rw [mul_pow] at h1; omega
    have hsum_lt : (2 ^ K * (2 ^ syrValSum n K * syrIter K n)) ^ q <
        2 * ((2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p) := by
      calc (2 ^ K * (2 ^ syrValSum n K * syrIter K n)) ^ q
          ≤ (2 ^ K * (3 ^ K * n) + 2 ^ syrValSum n K * (3 ^ K - 2 ^ K)) ^ q :=
            Nat.pow_le_pow_left hcar q
        _ ≤ 2 ^ q * (2 ^ K * (3 ^ K * n)) ^ q + 2 ^ q * (2 ^ syrValSum n K * (3 ^ K - 2 ^ K)) ^ q :=
            h2ab _ _
        _ < (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p + (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
            omega
        _ = 2 * ((2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p) := by ring
    -- Wait: refine by using `u < c` and `v ≤ c` with `(u + v) < 2 * c` via `u` and `v` before power `q`!
    -- Actually, we can simply prove `2 * (2^K * (3^K * n)) ≤ (2^K * 2^S) * n^(p/q)` in `ℕ^q` directly!
    -- Even better: `a^q ≤ c` and `b^q < c` ⇒ `(a + b)^q < (2 * c^(1/q))^q = 2^q * c`, wait we already have `2^q` in `hterm1` and `hterm2`!
    have hhalf1 : (2 * (2 ^ K * (3 ^ K * n))) ^ q ≤ (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
      rw [mul_pow]; exact hterm1
    have hhalf2 : (2 * (2 ^ syrValSum n K * (3 ^ K - 2 ^ K))) ^ q <
        (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
      rw [mul_pow]; exact hterm2
    have hcombine : ∀ A B T : ℕ, (2 * A) ^ q ≤ T → (2 * B) ^ q < T → (A + B) ^ q < T := by
      intro A B T hA hB
      by_cases hAB : A ≤ B
      · exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : A + B ≤ 2 * B) q) hB
      · have hstrict : A + B < 2 * A := by omega
        exact lt_of_lt_of_le (Nat.pow_lt_pow_left hstrict (by omega)) hA
    have hlt_pow := hcombine _ _ _ hhalf1 hhalf2
    have hle_pow : ((2 ^ K * 2 ^ syrValSum n K) * syrIter K n) ^ q <
        (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := by
      calc ((2 ^ K * 2 ^ syrValSum n K) * syrIter K n) ^ q
          = (2 ^ K * (2 ^ syrValSum n K * syrIter K n)) ^ q := by ring_nf
        _ ≤ (2 ^ K * (3 ^ K * n) + 2 ^ syrValSum n K * (3 ^ K - 2 ^ K)) ^ q :=
            Nat.pow_le_pow_left hcar q
        _ < (2 ^ K * 2 ^ syrValSum n K) ^ q * n ^ p := hlt_pow
    rw [mul_pow] at hle_pow
    exact Nat.lt_of_mul_lt_mul_left hle_pow
  -- Step 2: Peak bound `(3 * syrIter j n + 1)^b ≤ n^a` for EVERY `j < K`!
  have hpeak_j : ∀ j < K, (3 * syrIter j n + 1) ^ b ≤ n ^ a := by
    intro j hjK
    by_cases hlt : j < j₀
    · -- Deterministic small-`j` regime: `2^j * (3 * syrIter j n + 1) ≤ 6 * 3^j * n`
      have hlin := syrIter_intermediate_iter_bound.2.2 n j hodd
      have h31 : 2 ^ j * (3 * syrIter j n + 1) ≤ 6 * 3 ^ j * n := by
        have h1 : 3 * syrIter j n + 1 ≤ 3 * (syrIter j n + 1) := by omega
        have h2 : n + 1 ≤ 2 * n := by omega
        calc 2 ^ j * (3 * syrIter j n + 1)
            ≤ 2 ^ j * (3 * (syrIter j n + 1)) := Nat.mul_le_mul_left _ h1
          _ = 3 * (2 ^ j * (syrIter j n + 1)) := by ring
          _ ≤ 3 * (3 ^ j * (n + 1)) := Nat.mul_le_mul_left 3 hlin
          _ ≤ 3 * (3 ^ j * (2 * n)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ h2)
          _ = 6 * 3 ^ j * n := by ring
      have hpow_mul : 2 ^ (b * j) * (3 * syrIter j n + 1) ^ b ≤ 2 ^ (b * j) * n ^ a := by
        calc 2 ^ (b * j) * (3 * syrIter j n + 1) ^ b
            = (2 ^ j * (3 * syrIter j n + 1)) ^ b := by rw [mul_pow, ← pow_mul, mul_comm j b]
          _ ≤ (6 * 3 ^ j * n) ^ b := Nat.pow_le_pow_left h31 b
          _ = (6 ^ b * 3 ^ (b * j)) * n ^ b := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm j b]
          _ ≤ (2 ^ (b * j) * n ^ (a - b)) * n ^ b := Nat.mul_le_mul_right _ (hsmall_j j hlt)
          _ = 2 ^ (b * j) * (n ^ (a - b) * n ^ b) := by ring
          _ = 2 ^ (b * j) * n ^ a := by rw [← pow_add, Nat.sub_add_cancel hba.le]
      exact Nat.le_of_mul_le_mul_left hpow_mul (by positivity)
    · -- Medium/large `j ∈ [j₀, K)`: `(8 * j) / 5 < syrValSum n j` ⇒ `syrIter j n < 2 * n` ⇒ `3 * syrIter j n + 1 ≤ 6 * n`
      have hS_gt := hmed_S j (by omega) hjK
      have h3j_le_2S : 3 ^ j ≤ 2 ^ syrValSum n j := by
        have h5S : 8 * j < 5 * syrValSum n j := by omega
        have hpow5 : (3 ^ j) ^ 5 ≤ (2 ^ syrValSum n j) ^ 5 := by
          calc (3 ^ j) ^ 5 = (3 ^ 5) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ (2 ^ 8) ^ j := Nat.pow_le_pow_left (by decide) j
            _ = 2 ^ (8 * j) := by rw [← pow_mul]
            _ ≤ 2 ^ (5 * syrValSum n j) := Nat.pow_le_pow_right (by decide) h5S.le
            _ = (2 ^ syrValSum n j) ^ 5 := by rw [← pow_mul, mul_comm]
        exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) (by exact_mod_cast hpow5 : (3 ^ j : ℝ) ^ 5 ≤ (2 ^ syrValSum n j : ℝ) ^ 5) |> fun h => by exact_mod_cast h
      have h3j_le_2jn : 3 ^ j ≤ 2 ^ j * n := by
        have hmul : 3 ^ j * 2 ^ (K - j) ≤ 3 ^ K := by
          calc 3 ^ j * 2 ^ (K - j) ≤ 3 ^ j * 3 ^ (K - j) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
            _ = 3 ^ K := by rw [← pow_add, Nat.add_sub_of_le hjK.le]
        have h2split : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by rw [← pow_add, Nat.add_sub_of_le hjK.le]
        have h1 : 3 ^ j * 2 ^ (K - j) ≤ (2 ^ j * n) * 2 ^ (K - j) := by
          calc 3 ^ j * 2 ^ (K - j) ≤ 3 ^ K := hmul
            _ ≤ 2 ^ K * n := hcarry_n
            _ = (2 ^ j * n) * 2 ^ (K - j) := by rw [h2split]; ring
        exact Nat.le_of_mul_le_mul_right h1 (by positivity)
      have hcar_j := (syracuse_carry_upper_bound hodd j).2.2
      have hlt_2n : syrIter j n < 2 * n := by
        have h3sub : 3 ^ j - 2 ^ j < 3 ^ j := by
          have : 0 < 2 ^ j := by positivity
          have : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
          omega
        have h1 : 2 ^ j * (3 ^ j * n) ≤ 2 ^ j * (2 ^ syrValSum n j * n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3j_le_2S)
        have h2 : 2 ^ syrValSum n j * (3 ^ j - 2 ^ j) < 2 ^ j * (2 ^ syrValSum n j * n) := by
          calc 2 ^ syrValSum n j * (3 ^ j - 2 ^ j)
              < 2 ^ syrValSum n j * 3 ^ j := Nat.mul_lt_mul_of_pos_left h3sub (by positivity)
            _ ≤ 2 ^ syrValSum n j * (2 ^ j * n) := Nat.mul_le_mul_left _ h3j_le_2jn
            _ = 2 ^ j * (2 ^ syrValSum n j * n) := by ring
        have hsum : 2 ^ j * (2 ^ syrValSum n j * syrIter j n) <
            2 ^ j * (2 ^ syrValSum n j * (2 * n)) := by
          have hdouble : 2 ^ j * (2 ^ syrValSum n j * (2 * n)) =
              2 ^ j * (2 ^ syrValSum n j * n) + 2 ^ j * (2 ^ syrValSum n j * n) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hsum)
      have h31_le : 3 * syrIter j n + 1 ≤ 6 * n := by omega
      calc (3 * syrIter j n + 1) ^ b ≤ (6 * n) ^ b := Nat.pow_le_pow_left h31_le b
        _ = 6 ^ b * n ^ b := mul_pow 6 n b
        _ ≤ n ^ (a - b) * n ^ b := Nat.mul_le_mul_right _ h6_le
        _ = n ^ a := by rw [← pow_add, Nat.sub_add_cancel hba.le]
  -- Step 3: Lift from odd Syracuse steps `j < K` to EVERY intermediate frozen `Collatz.iter t n` (`t ≤ syrValSum n K + K`)!
  refine ⟨syrValSum n K + K, by rw [← haff.2.2]; exact hdrop, ?_⟩
  intro t ht
  have hex_j : ∃ j < K, Collatz.iter t n ≤ 3 * syrIter j n + 1 := by
    have h := (syrIter_intermediate_iter_bound.2.1 n K hodd t ht).2.2 hK1
    have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK1⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range K) (fun j => syrIter j n) hne
    exact ⟨j, Finset.mem_range.mp hj, h (syrIter j n) (fun i hi => hmax i (Finset.mem_range.mpr hi))⟩
  obtain ⟨j, hjK, hbd⟩ := hex_j
  exact (Nat.pow_le_pow_left hbd b).trans (hpeak_j j hjK)

/-- Single-step `8/5` Terras Chernoff bound on `syrShortCount 3 j ((8*j)/5) / 2^((8*j)/5) ≤ (24/25)^j`. -/
private theorem syrShortCount_terras_24_25 {j : ℕ} (hj : 1 ≤ j) :
    (syrShortCount 3 j ((8 * j) / 5) : ℝ) / (2 : ℝ) ^ ((8 * j) / 5) ≤ (24 / 25 : ℝ) ^ j := by
  have h5 := syracuse_short_sum_general_chernoff.2.2.1 3 j ((8 * j) / 5) (by decide) hj (by omega)
  have hpow5 : ((syrShortCount 3 j ((8 * j) / 5) : ℝ) / (2 : ℝ) ^ ((8 * j) / 5)) ^ 5 ≤
      ((24 / 25 : ℝ) ^ j) ^ 5 :=
    h5.trans (by
      rw [← pow_mul, mul_comm j 5, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) j)
  exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hpow5

/-- Union bound over `j ∈ Finset.Ico j₀ K` of odd `n ∈ Icc 1 X` with `syrValSum n j ≤ (8 * j) / 5`:
when `1 ≤ j₀` and `∀ j < K, 2 ^ ((8 * j) / 5 + 1) ≤ X`, total count is `≤ 25 * (24 / 25)^j₀ * X`. -/
private theorem peak_union_bound_21e {j₀ K X : ℕ} (hj₀ : 1 ≤ j₀)
    (h2M : ∀ j < K, 2 ^ ((8 * j) / 5 + 1) ≤ X) :
    (((Finset.Icc 1 X).filter (fun n =>
        n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ) ≤
      25 * (24 / 25 : ℝ) ^ j₀ * (X : ℝ) := by
  have hsub : (Finset.Icc 1 X).filter (fun n =>
      n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5) ⊆
      (Finset.Ico j₀ K).biUnion (fun j =>
        (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n j ≤ (8 * j) / 5)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hn ⊢
    obtain ⟨j, hj, hS⟩ := hn.2.2
    exact ⟨j, hj, hn.1, hn.2.1, hS⟩
  have hcard_le : ((Finset.Icc 1 X).filter (fun n =>
      n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card ≤
      ∑ j ∈ Finset.Ico j₀ K,
        ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n j ≤ (8 * j) / 5)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcast : (((Finset.Icc 1 X).filter (fun n =>
      n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ) ≤
      ∑ j ∈ Finset.Ico j₀ K,
        (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n j ≤ (8 * j) / 5)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hterm : ∀ j ∈ Finset.Ico j₀ K,
      (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n j ≤ (8 * j) / 5)).card : ℝ) ≤
        (24 / 25 : ℝ) ^ j * (X : ℝ) := by
    intro j hj
    have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have hper := card_odd_periodic_le_real_21e (M := (8 * j) / 5) (N := X)
      (P := fun n => syrValSum n j ≤ (8 * j) / 5)
      (fun n₁ n₂ h1 h2 hm => syrCValSum_le_mod_iff_21e (by decide) h1 h2 hm) (h2M j hhi)
    have hch := syrShortCount_terras_24_25 (j := j) (by omega)
    exact hper.trans (mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg X))
  have hsum_geom : ∑ j ∈ Finset.Ico j₀ K, (24 / 25 : ℝ) ^ j ≤ 25 * (24 / 25 : ℝ) ^ j₀ := by
    by_cases hle : j₀ ≤ K
    · have hbij : ∑ j ∈ Finset.Ico j₀ K, (24 / 25 : ℝ) ^ j =
          (24 / 25 : ℝ) ^ j₀ * ∑ t ∈ Finset.range (K - j₀), (24 / 25 : ℝ) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - j₀) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro t ht; refine ⟨j₀ + t, ?_, by omega⟩
          simp only [Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega
        · intro j hj
          have hj_ge : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
          rw [← pow_add, Nat.add_sub_of_le hj_ge]
      rw [hbij, mul_comm (25 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_24_25_pow_le_25_21e _) (by positivity)
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  calc (((Finset.Icc 1 X).filter (fun n =>
        n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ)
      ≤ ∑ j ∈ Finset.Ico j₀ K, (24 / 25 : ℝ) ^ j * (X : ℝ) := hcast.trans (Finset.sum_le_sum hterm)
    _ = (∑ j ∈ Finset.Ico j₀ K, (24 / 25 : ℝ) ^ j) * (X : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ (25 * (24 / 25 : ℝ) ^ j₀) * (X : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_geom (Nat.cast_nonneg X)

/-- Elementary `3^K ≤ 2^K * 2^(L / 2)` whenever `4 * K ≤ 3 * (L - 1)` (uses `3^3 < 2^5`). -/
private theorem three_pow_le_two_pow_mul_half_log {K L : ℕ} (hKL : 4 * K ≤ 3 * (L - 1)) :
    3 ^ K ≤ 2 ^ K * 2 ^ (L / 2) := by
  have h1 : 5 * K ≤ 3 * K + 3 * (L / 2) := by omega
  have hpow3 : (3 ^ K) ^ 3 ≤ (2 ^ K * 2 ^ (L / 2)) ^ 3 := by
    calc (3 ^ K) ^ 3 = (3 ^ 3) ^ K := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ 5) ^ K := Nat.pow_le_pow_left (by decide) K
      _ = 2 ^ (5 * K) := by rw [← pow_mul]
      _ ≤ 2 ^ (3 * K + 3 * (L / 2)) := Nat.pow_le_pow_right (by decide) h1
      _ = (2 ^ K * 2 ^ (L / 2)) ^ 3 := by
          rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm K 3, mul_comm (L / 2) 3]
  have hR : (3 ^ K : ℝ) ^ 3 ≤ (2 ^ K * 2 ^ (L / 2) : ℝ) ^ 3 := by exact_mod_cast hpow3
  have h := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hR
  exact_mod_cast h

/-- **Pillar 3.2 Flagship — Explicit Power-Saving Converse to Wave 19D (`n^{4/5}` Drop With Peak `≤ n^{6/5}`):**
For EVERY positive integer `N ≥ 1` (covering BOTH even and odd `n ∈ Finset.Icc 1 N`):
`(boundedPeakBadCount 4 5 6 5 N : ℝ) ≤ 12 * (N : ℝ) ^ ((24999 : ℝ) / 25000)`!
Directly on frozen `Collatz.iter`, all but `O(N^{24999/25000})` positive integers `n ≤ N` drop
strictly below `n^{4/5}` WHILE staying `≤ n^{6/5}` at EVERY single intermediate step! -/
theorem almost_all_korec_4_5_with_peak_6_5 {N : ℕ} (hN : 1 ≤ N) :
    (boundedPeakBadCount 4 5 6 5 N : ℝ) ≤ 12 * (N : ℝ) ^ ((24999 : ℝ) / 25000) := by
  classical
  have hodd_bound : ∀ X : ℕ, 1 ≤ X →
      (boundedPeakBadOddCount 4 5 6 5 X : ℝ) ≤ 3 * (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    by_cases hsmall : Nat.log 2 X < 20321
    · have hcard_le : boundedPeakBadOddCount 4 5 6 5 X ≤ X := by
        unfold boundedPeakBadOddCount
        calc ((Finset.Icc 1 X).filter _).card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
          _ = X := by simp
      set E : ℕ := 20321
      have hX_lt : X < 2 ^ E :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) X)
          (Nat.pow_le_pow_right (by decide) (by omega))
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
        rw [← Real.rpow_add hXpos]; norm_num
      calc (boundedPeakBadOddCount 4 5 6 5 X : ℝ)
          ≤ (X : ℝ) := by exact_mod_cast hcard_le
        _ = (X : ℝ) ^ ((1 : ℝ) / 25000) * (X : ℝ) ^ ((24999 : ℝ) / 25000) := hsplit
        _ ≤ 2 * (X : ℝ) ^ ((24999 : ℝ) / 25000) := mul_le_mul_of_nonneg_right hX_pow (by positivity)
        _ ≤ 3 * (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
            have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((24999 : ℝ) / 25000) := by positivity
            linarith
    · push Not at hsmall
      set L := Nat.log 2 X
      have h2L_le : 2 ^ L ≤ X := Nat.pow_log_le_self 2 (by omega)
      have hX_lt : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
      set r := (L - 1) / 127
      have hr_ge : 160 ≤ r := by omega
      set K := 64 * r
      set M := 127 * r
      set j₀ := (L / 2 - 15) / 5
      have hj₀_ge : 1 ≤ j₀ := by dsimp only [j₀]; omega
      have hM1_le_L : M + 1 ≤ L := by omega
      have hL1_le : L + 1 ≤ M + 128 := by omega
      have h2M1_le : 2 ^ (M + 1) ≤ X :=
        (Nat.pow_le_pow_right (by decide) hM1_le_L).trans h2L_le
      have hX_lt_M : X < 2 ^ (M + 128) :=
        lt_of_lt_of_le hX_lt (Nat.pow_le_pow_right (by decide) hL1_le)
      -- Condition A: `X * 3^(5*K) ≤ 2^(5*M)`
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
          push_cast; nlinarith only [hcoeff, h128, hrR]
        have hpowR : (2 : ℝ) ^ (M + 128) * (3 : ℝ) ^ (5 * K) ≤ (2 : ℝ) ^ (5 * M) := by
          apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
          have h5K : 5 * K = 320 * r := by dsimp only [K]; omega
          have h5M : 5 * M = M + 508 * r := by dsimp only [M]; omega
          rw [h5K, h5M]; push_cast at hlog_ineq ⊢; linarith
        have hpow_nat : 2 ^ (M + 128) * 3 ^ (5 * K) ≤ 2 ^ (5 * M) := by exact_mod_cast hpowR
        exact (Nat.mul_le_mul_right _ hX_lt_M.le).trans hpow_nat
      have h320_lt : 3 ^ 320 < 2 ^ 508 := by
        have hR : (3 : ℝ) ^ 320 < (2 : ℝ) ^ 508 := by
          apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
          rw [Real.log_pow, Real.log_pow]
          have hl2 := Real.log_two_gt_d9
          have hu3 := Real.log_three_lt_d9
          norm_num; linarith
        exact_mod_cast hR
      -- Sufficient condition for `DropsWithBoundedPeak 4 5 6 5 n` when `n ≥ 2^(L / 2)`
      have hgood : ∀ n : ℕ, 1 ≤ n → n ≤ X → n % 2 = 1 → 2 ^ (L / 2) ≤ n →
          M < syrValSum n K → (∀ j ∈ Finset.Ico j₀ K, (8 * j) / 5 < syrValSum n j) →
          DropsWithBoundedPeak 4 5 6 5 n := by
        intro n hn1 hnX hodd hn_big hS_drop hmed
        have hA : n ^ (5 - 4) * 3 ^ (5 * K) ≤ 2 ^ (5 * M) := by
          simpa using (Nat.mul_le_mul_right (3 ^ (5 * K)) hnX).trans hcondA_X
        have hB : 2 ^ 5 * 3 ^ (5 * K) ≤ 2 ^ (5 * K) * n ^ 4 := by
          have h3K_le : 3 ^ (5 * K) ≤ 2 ^ (508 * r) := by
            rw [show 5 * K = 320 * r by dsimp only [K]; omega, pow_mul, pow_mul]
            exact Nat.pow_le_pow_left h320_lt.le r
          have hn_ge48 : 2 * 2 ^ (48 * r) ≤ n := by
            have : 1 + 48 * r ≤ L / 2 := by omega
            calc 2 * 2 ^ (48 * r) = 2 ^ (1 + 48 * r) := by rw [pow_add, pow_one]
              _ ≤ 2 ^ (L / 2) := Nat.pow_le_pow_right (by decide) this
              _ ≤ n := hn_big
          have hn4 : (2 * 2 ^ (48 * r)) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn_ge48 4
          have h5K : 5 * K = 320 * r := by dsimp only [K]; omega
          calc 2 ^ 5 * 3 ^ (5 * K)
              ≤ 2 ^ 5 * 2 ^ (508 * r) := Nat.mul_le_mul_left _ h3K_le
            _ = 2 ^ (5 + 508 * r) := (pow_add 2 5 (508 * r)).symm
            _ ≤ 2 ^ (4 + 512 * r) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 2 ^ (320 * r) * (2 * 2 ^ (48 * r)) ^ 4 := by
                rw [mul_pow, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (5 * K) * n ^ 4 := by rw [h5K]; exact Nat.mul_le_mul_left _ hn4
        have hsmall_j : ∀ j < j₀, 6 ^ 5 * 3 ^ (5 * j) ≤ 2 ^ (5 * j) * n ^ (6 - 5) := by
          intro j hj
          have hexp : 15 + 5 * j ≤ L / 2 := by dsimp only [j₀] at hj; omega
          have h65 : 6 ^ 5 ≤ 2 ^ 15 := by norm_num
          have h34 : 3 ^ (5 * j) ≤ 2 ^ (5 * j) * 2 ^ (5 * j) := by
            rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
          calc 6 ^ 5 * 3 ^ (5 * j)
              ≤ 2 ^ 15 * (2 ^ (5 * j) * 2 ^ (5 * j)) := Nat.mul_le_mul h65 h34
            _ = 2 ^ (5 * j) * 2 ^ (15 + 5 * j) := by rw [pow_add]; ring
            _ ≤ 2 ^ (5 * j) * 2 ^ (L / 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
            _ ≤ 2 ^ (5 * j) * n ^ (6 - 5) := by simpa using Nat.mul_le_mul_left (2 ^ (5 * j)) hn_big
        have hcarry_n : 3 ^ K ≤ 2 ^ K * n :=
          (three_pow_le_two_pow_mul_half_log (K := K) (L := L) (by dsimp only [K, M] at *; omega)).trans
            (Nat.mul_le_mul_left _ hn_big)
        have h6_le : 6 ^ 5 ≤ n ^ (6 - 5) := by
          have h65 : 6 ^ 5 ≤ 2 ^ 15 := by norm_num
          have h15 : 15 ≤ L / 2 := by omega
          simpa using h65.trans ((Nat.pow_le_pow_right (by decide) h15).trans hn_big)
        exact dropsWithBoundedPeak_of_valSums_21e (by decide) (by decide) (by decide) (by decide)
          (by dsimp only [K]; omega) hodd hn1 hS_drop hA hB hsmall_j hcarry_n h6_le
          (fun j hj1 hj2 => hmed j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩))
      -- Split odd bad set into 3 pieces: `< 2^(L/2)`, `syrValSum n K ≤ M`, and `∃ j ∈ [j₀, K), syrValSum n j ≤ (8*j)/5`
      have hsub : (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ ¬ DropsWithBoundedPeak 4 5 6 5 n) ⊆
          (Finset.range (2 ^ (L / 2))) ∪
          ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)) ∪
          ((Finset.Icc 1 X).filter (fun n =>
            n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        by_cases hlt : n < 2 ^ (L / 2)
        · exact Or.inl (Or.inl hlt)
        · by_cases hS : syrValSum n K ≤ M
          · exact Or.inl (Or.inr ⟨hn.1, hn.2.1, hS⟩)
          · right
            refine ⟨hn.1, hn.2.1, ?_⟩
            by_contra hno
            push Not at hno
            exact hn.2.2 (hgood n hn.1.1 hn.1.2 hn.2.1 (by omega) (by omega) hno)
      have hcard_le : boundedPeakBadOddCount 4 5 6 5 X ≤ 2 ^ (L / 2) +
          ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card +
          ((Finset.Icc 1 X).filter (fun n =>
            n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card := by
        unfold boundedPeakBadOddCount
        calc _ ≤ (Finset.range (2 ^ (L / 2)) ∪ _ ∪ _).card := Finset.card_le_card hsub
          _ ≤ (Finset.range (2 ^ (L / 2)) ∪ _).card + _ := Finset.card_union_le _ _
          _ ≤ (Finset.range (2 ^ (L / 2))).card + _ + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = 2 ^ (L / 2) + _ + _ := by rw [Finset.card_range]
      -- Part 1: `2^(L / 2) ≤ X^(24999/25000)`
      have hpart1 : ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
        have hsq : (2 ^ (L / 2)) ^ 2 ≤ X := by
          calc (2 ^ (L / 2)) ^ 2 = 2 ^ (2 * (L / 2)) := by rw [← pow_mul, mul_comm]
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ X := h2L_le
        have hhalf : ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          have hpow2 : ((2 ^ (L / 2) : ℕ) : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2,
              ← Real.rpow_mul (Nat.cast_nonneg X), show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num,
              Real.rpow_one]
            exact_mod_cast hsq
          exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow2
        exact hhalf.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num))
      -- Part 2: Korec `4/5` tail `≤ X^(24999/25000)`
      have hpart2 : (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) ≤
          (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
        have h1 := card_odd_periodic_le_real_21e (M := M) (N := X)
          (P := fun n => syrValSum n K ≤ M)
          (fun n₁ n₂ h1 h2 hm => syrCValSum_le_mod_iff_21e (by decide) h1 h2 hm) h2M1_le
        have hch := syracuse_short_sum_general_chernoff.2.2.2.2 3 r (by decide) (by omega)
        have hexp_le : Real.exp (-(125 / 32004 : ℝ) * (r : ℝ)) ≤ (X : ℝ) ^ (-(1 / 25000 : ℝ)) := by
          rw [Real.rpow_def_of_pos hXpos]
          refine Real.exp_le_exp.mpr ?_
          have hlogX_lt : Real.log (X : ℝ) ≤ ((M + 128 : ℕ) : ℝ) * Real.log 2 := by
            have := Real.log_le_log hXpos (by exact_mod_cast hX_lt_M.le : (X : ℝ) ≤ (2 : ℝ) ^ (M + 128))
            rwa [Real.log_pow] at this
          have hu2 := Real.log_two_lt_d9
          have hrR : (160 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
          dsimp only [M] at hlogX_lt; push_cast at hlogX_lt
          have hlin : (127 * (r : ℝ) + 128) * Real.log 2 ≤ (127 * (r : ℝ) + 128) * (70 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hu2]) (by linarith only [hrR])
          linarith only [hlogX_lt, hlin, hrR]
        have hsplit : (X : ℝ) ^ (-(1 / 25000 : ℝ)) * (X : ℝ) = (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_add hXpos]; norm_num
        calc (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ)
            ≤ ((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) * (X : ℝ) := h1
          _ ≤ Real.exp (-(125 / 32004 : ℝ) * (r : ℝ)) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right hch hXpos.le
          _ ≤ (X : ℝ) ^ (-(1 / 25000 : ℝ)) * (X : ℝ) := mul_le_mul_of_nonneg_right hexp_le hXpos.le
          _ = (X : ℝ) ^ ((24999 : ℝ) / 25000) := hsplit
      -- Part 3: Peak union bound `25 * (24/25)^j₀ * X ≤ X^(24999/25000)`!
      have hpart3 : (((Finset.Icc 1 X).filter (fun n =>
          n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ) ≤
          (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
        have h2Mj : ∀ j < K, 2 ^ ((8 * j) / 5 + 1) ≤ X := by
          intro j hjK
          have hle_M : (8 * j) / 5 ≤ M := by dsimp only [K, M] at *; omega
          exact (Nat.pow_le_pow_right (by decide) (by omega : (8 * j) / 5 + 1 ≤ M + 1)).trans h2M1_le
        have hu := peak_union_bound_21e hj₀_ge h2Mj
        -- Show `25 * (24/25)^j₀ ≤ X^(-1/25000)` via `(24/25)^j₀ ≤ exp(-j₀ / 25)` and `j₀ ≥ L / 11`!
        have hj₀_ge_L11 : (L : ℝ) / 11 ≤ (j₀ : ℝ) := by
          have hnat : L ≤ 11 * j₀ := by dsimp only [j₀]; omega
          have hR : (L : ℝ) ≤ 11 * (j₀ : ℝ) := by exact_mod_cast hnat
          linarith
        have h2425_exp : (24 / 25 : ℝ) ^ j₀ ≤ Real.exp (-(j₀ : ℝ) / 25) := by
          have h1 : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
            have := Real.add_one_le_exp (-(1 / 25 : ℝ)); linarith only [this]
          calc (24 / 25 : ℝ) ^ j₀ ≤ (Real.exp (-(1 / 25 : ℝ))) ^ j₀ :=
                pow_le_pow_left₀ (by norm_num) h1 j₀
            _ = Real.exp (-(j₀ : ℝ) / 25) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h25_le_exp : (25 : ℝ) ≤ Real.exp 4 := by
          have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
            have := Real.exp_one_gt_d9; linarith only [this]
          calc (25 : ℝ) ≤ (5 / 2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        have hcoef_le : 25 * (24 / 25 : ℝ) ^ j₀ ≤ (X : ℝ) ^ (-(1 / 25000 : ℝ)) := by
          have h1 : 25 * (24 / 25 : ℝ) ^ j₀ ≤ Real.exp (4 - (j₀ : ℝ) / 25) := by
            rw [sub_eq_add_neg, Real.exp_add]
            exact mul_le_mul h25_le_exp (by simpa [neg_div] using h2425_exp) (by positivity) (by positivity)
          refine h1.trans ?_
          rw [Real.rpow_def_of_pos hXpos]
          refine Real.exp_le_exp.mpr ?_
          have hlogX : Real.log (X : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
            have := Real.log_le_log hXpos (by exact_mod_cast hX_lt.le : (X : ℝ) ≤ (2 : ℝ) ^ (L + 1))
            rwa [Real.log_pow] at this
          have hu2 := Real.log_two_lt_d9
          have hLR : (20321 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsmall
          push_cast at hlogX
          have hlin : ((L : ℝ) + 1) * Real.log 2 ≤ ((L : ℝ) + 1) * (70 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hu2]) (by linarith only [hLR])
          linarith only [hlogX, hlin, hj₀_ge_L11, hLR]
        have hsplit : (X : ℝ) ^ (-(1 / 25000 : ℝ)) * (X : ℝ) = (X : ℝ) ^ ((24999 : ℝ) / 25000) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_add hXpos]; norm_num
        calc (((Finset.Icc 1 X).filter (fun n =>
              n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ)
            ≤ 25 * (24 / 25 : ℝ) ^ j₀ * (X : ℝ) := hu
          _ ≤ (X : ℝ) ^ (-(1 / 25000 : ℝ)) * (X : ℝ) := mul_le_mul_of_nonneg_right hcoef_le hXpos.le
          _ = (X : ℝ) ^ ((24999 : ℝ) / 25000) := hsplit
      have hcast : (boundedPeakBadOddCount 4 5 6 5 X : ℝ) ≤ ((2 ^ (L / 2) : ℕ) : ℝ) +
          (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) +
          (((Finset.Icc 1 X).filter (fun n =>
            n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ) := by
        exact_mod_cast hcard_le
      linarith only [hcast, hpart1, hpart2, hpart3]
  have hfin := boundedPeakBadCount_of_odd_bound_21e (p := 4) (q := 5) (a := 6) (b := 5)
    (by decide) (C := 3) (η := 1 / 25000) (by norm_num) (by norm_num)
    (fun X hX => by
      have h := hodd_bound X hX
      rwa [show (1 : ℝ) - 1 / 25000 = 24999 / 25000 by norm_num]) hN
  rw [show (4 : ℝ) * 3 = 12 by norm_num, show (1 : ℝ) - 1 / 25000 = 24999 / 25000 by norm_num] at hfin
  exact hfin

/-- **Pillar 3.3 Flagship — Full General `ε > 0` Bounded-Peak Converse to Wave 19D (Power-Saving + Natural Density `0` + Logarithmic Density `0`):**
For EVERY Korec drop exponent `p / q > log₂(3) / 2` (`0 < q`, `3 ^ q < 2 ^ (2 * p)`) AND EVERY
peak exponent `a / b > 1` (`0 < b`, `b < a`, i.e., ANY `n^{1 + ε}`!):
1. **Explicit power-saving bound:** there exist `η ∈ (0, 1/2]` and `C > 0` such that for ALL `N ≥ 1`
   (covering BOTH even and odd `n ∈ Icc 1 N`),
   `(boundedPeakBadCount p q a b N : ℝ) ≤ C * (N : ℝ) ^ (1 - η)`!
2. **Natural density `0`:** `HasNatDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n)`.
3. **Logarithmic density `0`:** `HasLogDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n)`! -/
theorem almost_all_bounded_glide_arbitrary_eps {p q a b : ℕ}
    (hq : 0 < q) (hpq : 3 ^ q < 2 ^ (2 * p)) (hb : 0 < b) (hba : b < a) :
    (∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → (boundedPeakBadCount p q a b N : ℝ) ≤ C * (N : ℝ) ^ (1 - η)) ∧
    (∀ [DecidablePred (fun n => ¬ DropsWithBoundedPeak p q a b n)],
      HasNatDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n)) ∧
    (∀ [DecidablePred (fun n => ¬ DropsWithBoundedPeak p q a b n)],
      HasLogDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n)) := by
  classical
  -- Core proof of power-saving when `p < q`
  have hps_lt : ∀ p' q' : ℕ, 0 < q' → p' < q' → 3 ^ q' < 2 ^ (2 * p') →
      ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
        ∀ N : ℕ, 1 ≤ N → (boundedPeakBadCount p' q' a b N : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
    intro p' q' hq' hlt_pq hpq'
    have hp'_pos : 0 < p' := by
      by_contra hp0
      have hz : p' = 0 := by omega
      subst hz
      have h3 : 3 ≤ 3 ^ q' := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ q' := Nat.pow_le_pow_right (by decide) hq'
      simp at hpq'
    have hpR : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'_pos
    have hqR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
    have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hgap_pos : 0 < 2 * (p' : ℝ) * Real.log 2 - (q' : ℝ) * Real.log 3 := by
      have hR : (3 : ℝ) ^ q' < (2 : ℝ) ^ (2 * p') := by exact_mod_cast hpq'
      have hlog := Real.log_lt_log (by positivity) hR
      rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
    -- Choose `bK ≥ 3` so that `p' * (2*bK - 1) * log 2 > q' * bK * log 3` AND `8*bK ≤ 5*(2*bK - 1)`!
    obtain ⟨b0, hb0⟩ := exists_nat_gt ((p' : ℝ) * Real.log 2 / (2 * (p' : ℝ) * Real.log 2 - (q' : ℝ) * Real.log 3))
    set bK := max b0 3
    have hbK3 : 3 ≤ bK := le_max_right _ _
    have hbK2 : 2 ≤ bK := by omega
    have hbK_gt : (p' : ℝ) * Real.log 2 / (2 * (p' : ℝ) * Real.log 2 - (q' : ℝ) * Real.log 3) < (bK : ℝ) :=
      lt_of_lt_of_le hb0 (by exact_mod_cast le_max_left b0 3)
    set aK := 2 * bK - 1
    have haK_pos : 0 < aK := by omega
    have haK_eq : (aK : ℝ) = 2 * (bK : ℝ) - 1 := by
      have : 1 ≤ 2 * bK := by omega
      push_cast [aK, Nat.cast_sub this]; ring
    set δ : ℝ := (p' : ℝ) * (aK : ℝ) * Real.log 2 - (q' : ℝ) * (bK : ℝ) * Real.log 3
    have hδ_pos : 0 < δ := by
      have h1 := (div_lt_iff₀ hgap_pos).mp hbK_gt
      dsimp only [δ]; rw [haK_eq]; nlinarith
    -- Korec decay rate `cb` and peak union-bound decay rate
    set cb : ℝ := ((2 * bK - 3 : ℕ) : ℝ) / (4 * ((bK - 1 : ℕ) : ℝ) * ((2 * bK - 1 : ℕ) : ℝ))
    have hcb_pos : 0 < cb := by
      dsimp only [cb]
      have h1 : (0 : ℝ) < ((2 * bK - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * bK - 3)
      have h2 : (0 : ℝ) < ((bK - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < bK - 1)
      have h3 : (0 : ℝ) < ((2 * bK - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * bK - 1)
      positivity
    -- Peak exponent rate: `j₀ = ((a - b) * (L / 2) - 3 * b) / b ≥ L / (4 * b)` for large `L`,
    -- giving `(24 / 25)^j₀ ≤ exp(-j₀ / 25) ≤ exp(-L / (100 * b))`!
    set η_korec : ℝ := cb / ((aK : ℝ) * Real.log 2)
    set η_peak : ℝ := 1 / (200 * (b : ℝ) * Real.log 2)
    have hηk_pos : 0 < η_korec := by positivity
    have hηp_pos : 0 < η_peak := by positivity
    set η : ℝ := min (1 / 2) (min η_korec η_peak)
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hηk_pos hηp_pos)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    have hη_le_cb : η * ((aK : ℝ) * Real.log 2) ≤ cb :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (aK : ℝ) * Real.log 2)).mp
        ((min_le_right _ _).trans (min_le_left _ _))
    have hη_le_peak : η * (200 * (b : ℝ) * Real.log 2) ≤ 1 := by
      have h1 : η ≤ 1 / (200 * (b : ℝ) * Real.log 2) := (min_le_right _ _).trans (min_le_right _ _)
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * (b : ℝ) * Real.log 2)).mp h1
    -- Threshold `r₀` for Conditions A, B, and `j₀ ≥ L / (4 * b)`
    obtain ⟨rA, hrA⟩ := exists_nat_gt (((q' - p' : ℕ) : ℝ) * ((aK + 1 : ℕ) : ℝ) * Real.log 2 / δ)
    set r₀ := max (max rA 1) (max (2 * q' + 1) (20 * b))
    have hr₀_pos : 1 ≤ r₀ := le_trans (le_max_right rA 1) (le_max_left _ _)
    set L₀ := aK * r₀ + 1
    set C_odd : ℝ := max ((2 : ℝ) ^ L₀) (1 + Real.exp (2 * cb) + 25)
    have hC_odd_pos : 0 < C_odd := lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ L₀) (le_max_left _ _)
    have hodd_bound : ∀ X : ℕ, 1 ≤ X →
        (boundedPeakBadOddCount p' q' a b X : ℝ) ≤ C_odd * (X : ℝ) ^ (1 - η) := by
      intro X hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      by_cases hsmall : Nat.log 2 X < L₀
      · have hcard_le : boundedPeakBadOddCount p' q' a b X ≤ X := by
          unfold boundedPeakBadOddCount
          exact (Finset.card_filter_le _ _).trans_eq (by simp)
        have hX_lt : X < 2 ^ L₀ :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) X)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hX_η : (X : ℝ) ^ η ≤ (2 : ℝ) ^ L₀ := by
          calc (X : ℝ) ^ η ≤ (X : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by linarith)
            _ = (X : ℝ) := Real.rpow_one _
            _ ≤ (2 : ℝ) ^ L₀ := by exact_mod_cast hX_lt.le
        have hsplit : (X : ℝ) = (X : ℝ) ^ η * (X : ℝ) ^ (1 - η) := by
          rw [← Real.rpow_add hXpos, add_sub_cancel, Real.rpow_one]
        calc (boundedPeakBadOddCount p' q' a b X : ℝ)
            ≤ (X : ℝ) := by exact_mod_cast hcard_le
          _ = (X : ℝ) ^ η * (X : ℝ) ^ (1 - η) := hsplit
          _ ≤ (2 : ℝ) ^ L₀ * (X : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right hX_η (by positivity)
          _ ≤ C_odd * (X : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · push Not at hsmall
        set L := Nat.log 2 X
        have h2L_le : 2 ^ L ≤ X := Nat.pow_log_le_self 2 (by omega)
        have hX_lt : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
        set r := (L - 1) / aK
        have hr_ge : r₀ ≤ r := by
          have : aK * r₀ ≤ L - 1 := by omega
          exact (Nat.le_div_iff_mul_le haK_pos).mpr (by simpa [mul_comm] using this)
        have hr_pos : 1 ≤ r := le_trans hr₀_pos hr_ge
        have hr_q : 2 * q' + 1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr_ge
        have hr_b : 20 * b ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr_ge
        set K := bK * r
        set M := aK * r
        set j₀ := ((a - b) * (L / 2) - 3 * b) / b
        have hM1_le_L : M + 1 ≤ L := by
          have := Nat.mul_div_le (L - 1) aK
          dsimp only [M, r]; omega
        have hL1_le : L + 1 ≤ M + (aK + 1) := by
          have hrem : (L - 1) % aK < aK := Nat.mod_lt _ haK_pos
          have hdiv := Nat.div_add_mod (L - 1) aK
          dsimp only [M, r]; omega
        have h2M1_le : 2 ^ (M + 1) ≤ X :=
          (Nat.pow_le_pow_right (by decide) hM1_le_L).trans h2L_le
        have hX_lt_M : X < 2 ^ (M + (aK + 1)) :=
          lt_of_lt_of_le hX_lt (Nat.pow_le_pow_right (by decide) hL1_le)
        -- Check `L ≥ 5 * r ≥ 100 * b`, so `j₀ ≥ L / (4 * b)` and `1 ≤ j₀`
        have hL_ge_5r : 5 * r ≤ L := by
          have h5a : 5 ≤ aK := by dsimp only [aK]; omega
          have h1 : 5 * r ≤ aK * r := Nat.mul_le_mul_right r h5a
          dsimp only [M] at hM1_le_L; omega
        have hL_ge_100b : 100 * b ≤ L := by omega
        have hj₀_ge_div : L ≤ 4 * b * j₀ := by
          have h1 : 1 ≤ a - b := by omega
          have h2 : L / 2 ≤ (a - b) * (L / 2) := Nat.le_mul_of_pos_left _ h1
          have hrem := Nat.div_add_mod ((a - b) * (L / 2) - 3 * b) b
          have hmod : ((a - b) * (L / 2) - 3 * b) % b < b := Nat.mod_lt _ hb
          have hmul : L / 2 - 3 * b ≤ b * j₀ + b := by
            dsimp only [j₀]; omega
          have h4 : 4 * (L / 2 - 3 * b) ≤ 4 * (b * j₀ + b) := Nat.mul_le_mul_left 4 hmul
          rw [Nat.mul_add, ← mul_assoc] at h4
          omega
        have hj₀_pos : 1 ≤ j₀ := by
          by_contra h0
          have hz : j₀ = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hj₀_ge_div
          omega
        -- Condition A: `X^(q' - p') * 3^(q' * K) ≤ 2^(q' * M)`
        have hcondA_X : X ^ (q' - p') * 3 ^ (q' * K) ≤ 2 ^ (q' * M) := by
          have hr_gt : ((q' - p' : ℕ) : ℝ) * ((aK + 1 : ℕ) : ℝ) * Real.log 2 / δ < (r : ℝ) :=
            lt_of_lt_of_le hrA (by
              exact_mod_cast le_trans (le_trans (le_max_left rA 1) (le_max_left _ _)) hr_ge)
          have hmul_δ : ((q' - p' : ℕ) : ℝ) * ((aK + 1 : ℕ) : ℝ) * Real.log 2 < (r : ℝ) * δ :=
            (div_lt_iff₀ hδ_pos).mp hr_gt
          have hpowR : ((2 : ℝ) ^ (M + (aK + 1))) ^ (q' - p') * (3 : ℝ) ^ (q' * K) ≤ (2 : ℝ) ^ (q' * M) := by
            apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
                Real.log_pow, Real.log_pow]
            have hqp_eq : ((q' - p' : ℕ) : ℝ) = (q' : ℝ) - (p' : ℝ) := by exact_mod_cast Nat.cast_sub hlt_pq.le
            dsimp only [M, K, δ] at hmul_δ ⊢; push_cast at hmul_δ ⊢; rw [hqp_eq] at hmul_δ ⊢
            linarith only [hmul_δ]
          have hpow_nat : (2 ^ (M + (aK + 1))) ^ (q' - p') * 3 ^ (q' * K) ≤ 2 ^ (q' * M) := by
            exact_mod_cast hpowR
          exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX_lt_M.le _)).trans hpow_nat
        -- Condition B for `n ≥ 2^(L / 2)`: since `q' + (aK - bK) * r ≤ L / 2`!
        have hcondB_base : 2 ^ q' * 3 ^ (q' * K) ≤ 2 ^ (q' * K) * (2 ^ (L / 2)) ^ p' := by
          have hle_L2 : q' + (aK - bK) * r ≤ L / 2 := by
            have h1 : 2 * (aK - bK) = aK - 1 := by dsimp only [aK]; omega
            have h2 : 2 * q' + 2 * ((aK - bK) * r) ≤ aK * r := by
              have : 2 * ((aK - bK) * r) = (aK - 1) * r := by
                rw [← mul_assoc, h1]
              have h3 : (aK - 1) * r + r = aK * r := by
                have hrew : (aK - 1) * r + r = (aK - 1) * r + 1 * r := by ring
                rw [hrew, ← Nat.add_mul, Nat.sub_add_cancel haK_pos]
              omega
            dsimp only [M] at hM1_le_L; omega
          have h2_le : 2 ^ q' * 2 ^ ((aK - bK) * r) ≤ 2 ^ (L / 2) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hle_L2
          have hbase_small : 2 ^ q' * 3 ^ (q' * K) ≤ 2 ^ (q' * K) * (2 ^ q' * 2 ^ ((aK - bK) * r)) ^ p' := by
            have hR : (2 : ℝ) ^ q' * (3 : ℝ) ^ (q' * K) ≤
                (2 : ℝ) ^ (q' * K) * ((2 : ℝ) ^ q' * (2 : ℝ) ^ ((aK - bK) * r)) ^ p' := by
              apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
              rw [Real.log_mul (by positivity) (by positivity),
                  Real.log_mul (by positivity) (by positivity),
                  Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
                  Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
              have hab_eq : ((aK - bK : ℕ) : ℝ) = (aK : ℝ) - (bK : ℝ) := by
                exact_mod_cast Nat.cast_sub (by dsimp only [aK]; omega : bK ≤ aK)
              have h1p : (1 : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hp'_pos
              have hpqR : (p' : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hlt_pq.le
              have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              dsimp only [K, δ] at hδ_pos ⊢; push_cast; rw [hab_eq]
              have h1 : (q' : ℝ) * Real.log 2 ≤ (p' : ℝ) * (q' : ℝ) * Real.log 2 := by
                have hnn : 0 ≤ (q' : ℝ) * Real.log 2 := by positivity
                nlinarith only [h1p, hnn]
              have h2 : (p' : ℝ) * (bK : ℝ) * Real.log 2 ≤ (q' : ℝ) * (bK : ℝ) * Real.log 2 := by
                have hnn : 0 ≤ (bK : ℝ) * Real.log 2 := by positivity
                nlinarith only [hpqR, hnn]
              have h3 : (q' : ℝ) * (bK : ℝ) * Real.log 3 ≤ (p' : ℝ) * (aK : ℝ) * Real.log 2 := by
                linarith only [hδ_pos]
              have h4 : (q' : ℝ) * (bK : ℝ) * (Real.log 3 - Real.log 2) ≤
                  (p' : ℝ) * ((aK : ℝ) - (bK : ℝ)) * Real.log 2 := by linarith only [h2, h3]
              have h5 := mul_le_mul_of_nonneg_right h4 hr_nn
              linarith only [h1, h5]
            exact_mod_cast hR
          exact hbase_small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2_le p'))
        -- Sufficient condition for `DropsWithBoundedPeak p' q' a b n`
        have hgood : ∀ n : ℕ, 1 ≤ n → n ≤ X → n % 2 = 1 → 2 ^ (L / 2) ≤ n →
            M < syrValSum n K → (∀ j ∈ Finset.Ico j₀ K, (8 * j) / 5 < syrValSum n j) →
            DropsWithBoundedPeak p' q' a b n := by
          intro n hn1 hnX hodd hn_big hS_drop hmed
          have hA := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnX _)).trans hcondA_X
          have hB := hcondB_base.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_big p'))
          have hsmall_j : ∀ j < j₀, 6 ^ b * 3 ^ (b * j) ≤ 2 ^ (b * j) * n ^ (a - b) := by
            intro j hj
            have hexp : 3 * b + b * j ≤ (a - b) * (L / 2) := by
              have h1 : b * j₀ ≤ (a - b) * (L / 2) - 3 * b := Nat.mul_div_le _ b
              have h2 : b * j ≤ b * j₀ := Nat.mul_le_mul_left b hj.le
              have h3 : 3 * b ≤ (a - b) * (L / 2) := by
                have : 1 ≤ a - b := by omega
                have : L / 2 ≤ (a - b) * (L / 2) := Nat.le_mul_of_pos_left _ this
                omega
              omega
            have h6b : 6 ^ b ≤ 2 ^ (3 * b) := by
              rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 6 ≤ 2 ^ 3) b
            have h34 : 3 ^ (b * j) ≤ 2 ^ (b * j) * 2 ^ (b * j) := by
              rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
            calc 6 ^ b * 3 ^ (b * j)
                ≤ 2 ^ (3 * b) * (2 ^ (b * j) * 2 ^ (b * j)) := Nat.mul_le_mul h6b h34
              _ = 2 ^ (b * j) * 2 ^ (3 * b + b * j) := by rw [pow_add]; ring
              _ ≤ 2 ^ (b * j) * 2 ^ ((a - b) * (L / 2)) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
              _ = 2 ^ (b * j) * (2 ^ (L / 2)) ^ (a - b) := by rw [← pow_mul, mul_comm (L / 2)]
              _ ≤ 2 ^ (b * j) * n ^ (a - b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_big _)
          have hcarry_n : 3 ^ K ≤ 2 ^ K * n := by
            have h4K : 4 * K ≤ 3 * (L - 1) := by
              have h1 : 4 * bK ≤ 3 * aK := by dsimp only [aK]; omega
              have h2 : 4 * K ≤ 3 * M := by
                calc 4 * K = (4 * bK) * r := by dsimp only [K]; ring
                  _ ≤ (3 * aK) * r := Nat.mul_le_mul_right r h1
                  _ = 3 * M := by dsimp only [M]; ring
              omega
            exact (three_pow_le_two_pow_mul_half_log h4K).trans (Nat.mul_le_mul_left _ hn_big)
          have h6_le : 6 ^ b ≤ n ^ (a - b) := by
            have h6b : 6 ^ b ≤ 2 ^ (3 * b) := by
              rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 6 ≤ 2 ^ 3) b
            have h3b : 3 * b ≤ (a - b) * (L / 2) := by
              have : 1 ≤ a - b := by omega
              have : L / 2 ≤ (a - b) * (L / 2) := Nat.le_mul_of_pos_left _ this
              omega
            calc 6 ^ b ≤ 2 ^ (3 * b) := h6b
              _ ≤ 2 ^ ((a - b) * (L / 2)) := Nat.pow_le_pow_right (by decide) h3b
              _ = (2 ^ (L / 2)) ^ (a - b) := by rw [← pow_mul, mul_comm (L / 2)]
              _ ≤ n ^ (a - b) := Nat.pow_le_pow_left hn_big _
          exact dropsWithBoundedPeak_of_valSums_21e hq' hlt_pq.le hb hba
            (Nat.mul_pos (by omega) hr_pos) hodd hn1 hS_drop hA hB hsmall_j hcarry_n h6_le
            (fun j hj1 hj2 => hmed j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩))
        -- Split bad odd set into 3 pieces
        have hsub : (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ ¬ DropsWithBoundedPeak p' q' a b n) ⊆
            Finset.range (2 ^ (L / 2)) ∪
            ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)) ∪
            ((Finset.Icc 1 X).filter (fun n =>
              n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
          by_cases hlt : n < 2 ^ (L / 2)
          · exact Or.inl (Or.inl hlt)
          · by_cases hS : syrValSum n K ≤ M
            · exact Or.inl (Or.inr ⟨hn.1, hn.2.1, hS⟩)
            · right; refine ⟨hn.1, hn.2.1, ?_⟩
              by_contra hno; push Not at hno
              exact hn.2.2 (hgood n hn.1.1 hn.1.2 hn.2.1 (by omega) (by omega) hno)
        have hcard_le : boundedPeakBadOddCount p' q' a b X ≤ 2 ^ (L / 2) +
            ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card +
            ((Finset.Icc 1 X).filter (fun n =>
              n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card := by
          unfold boundedPeakBadOddCount
          calc _ ≤ (Finset.range (2 ^ (L / 2)) ∪ _ ∪ _).card := Finset.card_le_card hsub
            _ ≤ (Finset.range (2 ^ (L / 2)) ∪ _).card + _ := Finset.card_union_le _ _
            _ ≤ (Finset.range (2 ^ (L / 2))).card + _ + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ = 2 ^ (L / 2) + _ + _ := by rw [Finset.card_range]
        -- Part 1: `2^(L / 2) ≤ X^(1 - η)`
        have hpart1 : ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - η) := by
          have hsq : (2 ^ (L / 2)) ^ 2 ≤ X := by
            calc (2 ^ (L / 2)) ^ 2 = 2 ^ (2 * (L / 2)) := by rw [← pow_mul, mul_comm]
              _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
              _ ≤ X := h2L_le
          have hhalf : ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
            have hpow2 : ((2 ^ (L / 2) : ℕ) : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2,
                ← Real.rpow_mul (Nat.cast_nonneg X), show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num,
                Real.rpow_one]
              exact_mod_cast hsq
            exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow2
          exact hhalf.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by linarith))
        -- Part 2: Korec Chernoff decay `≤ exp(2 * cb) * X^(1 - η)`
        have hpart2 : (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) ≤
            Real.exp (2 * cb) * (X : ℝ) ^ (1 - η) := by
          have h1 := card_odd_periodic_le_real_21e (M := M) (N := X)
            (P := fun n => syrValSum n K ≤ M)
            (fun n₁ n₂ h1 h2 hm => syrCValSum_le_mod_iff_21e (by decide) h1 h2 hm) h2M1_le
          have hch_b := syracuse_short_sum_general_chernoff.2.1 bK 3 K M hbK2 (by decide)
            (Nat.mul_pos (by omega) hr_pos) (by dsimp only [K, M, aK]; exact le_of_eq (by ring))
          have hch : (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ Real.exp (-cb * (r : ℝ)) := by
            have hrhs : Real.exp (-cb * (K : ℝ)) = (Real.exp (-cb * (r : ℝ))) ^ bK := by
              rw [← Real.exp_nat_mul]; congr 1; dsimp only [K]; push_cast; ring
            dsimp only [cb] at hrhs ⊢
            rw [hrhs] at hch_b
            exact le_of_pow_le_pow_left₀ (by omega : bK ≠ 0) (by positivity) hch_b
          have hlogX_le : Real.log (X : ℝ) ≤ ((M + (aK + 1) : ℕ) : ℝ) * Real.log 2 := by
            have := Real.log_le_log hXpos (by exact_mod_cast hX_lt_M.le : (X : ℝ) ≤ (2 : ℝ) ^ (M + (aK + 1)))
            rwa [Real.log_pow] at this
          have hma2 : ((M + (aK + 1) : ℕ) : ℝ) ≤ ((r : ℝ) + 2) * (aK : ℝ) := by
            have ha1 : (1 : ℝ) ≤ (aK : ℝ) := by exact_mod_cast haK_pos
            dsimp only [M]; push_cast; linarith only [ha1]
          have hexp_le : Real.exp (-cb * (r : ℝ)) ≤ Real.exp (2 * cb) * (X : ℝ) ^ (-η) := by
            rw [Real.rpow_def_of_pos hXpos, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hmul1 : η * Real.log (X : ℝ) ≤ η * (((r : ℝ) + 2) * (aK : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left (hlogX_le.trans (mul_le_mul_of_nonneg_right hma2 hln2.le)) hη_pos.le
            have hmul2 : η * (((r : ℝ) + 2) * (aK : ℝ) * Real.log 2) ≤ cb * ((r : ℝ) + 2) := by
              have : η * (((r : ℝ) + 2) * (aK : ℝ) * Real.log 2) =
                  (η * ((aK : ℝ) * Real.log 2)) * ((r : ℝ) + 2) := by ring
              rw [this]; exact mul_le_mul_of_nonneg_right hη_le_cb (by positivity)
            linarith only [hmul1, hmul2]
          have hsplit : (X : ℝ) ^ (-η) * (X : ℝ) = (X : ℝ) ^ (1 - η) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_add hXpos]; ring_nf
          calc (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ)
              ≤ ((syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M) * (X : ℝ) := h1
            _ ≤ Real.exp (-cb * (r : ℝ)) * (X : ℝ) := mul_le_mul_of_nonneg_right hch hXpos.le
            _ ≤ (Real.exp (2 * cb) * (X : ℝ) ^ (-η)) * (X : ℝ) := mul_le_mul_of_nonneg_right hexp_le hXpos.le
            _ = Real.exp (2 * cb) * (X : ℝ) ^ (1 - η) := by rw [mul_assoc, hsplit]
        -- Part 3: Peak union bound `25 * (24/25)^j₀ * X ≤ 25 * X^(1 - η)`!
        have hpart3 : (((Finset.Icc 1 X).filter (fun n =>
            n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ) ≤
            25 * (X : ℝ) ^ (1 - η) := by
          have h2Mj : ∀ j < K, 2 ^ ((8 * j) / 5 + 1) ≤ X := by
            intro j hjK
            have h85 : 8 * bK ≤ 5 * aK := by dsimp only [aK]; omega
            have hle_M : (8 * j) / 5 ≤ M := by
              have h1 : 8 * j ≤ 8 * K := Nat.mul_le_mul_left 8 hjK.le
              have h2 : 8 * K ≤ 5 * M := by
                calc 8 * K = (8 * bK) * r := by dsimp only [K]; ring
                  _ ≤ (5 * aK) * r := Nat.mul_le_mul_right r h85
                  _ = 5 * M := by dsimp only [M]; ring
              omega
            exact (Nat.pow_le_pow_right (by decide) (by omega : (8 * j) / 5 + 1 ≤ M + 1)).trans h2M1_le
          have hu := peak_union_bound_21e hj₀_pos h2Mj
          have h2425_le : (24 / 25 : ℝ) ^ j₀ ≤ (X : ℝ) ^ (-η) := by
            have h1 : (24 / 25 : ℝ) ^ j₀ ≤ Real.exp (-(j₀ : ℝ) / 25) := by
              have hb1 : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
                have := Real.add_one_le_exp (-(1 / 25 : ℝ)); linarith only [this]
              calc (24 / 25 : ℝ) ^ j₀ ≤ (Real.exp (-(1 / 25 : ℝ))) ^ j₀ :=
                    pow_le_pow_left₀ (by norm_num) hb1 j₀
                _ = Real.exp (-(j₀ : ℝ) / 25) := by rw [← Real.exp_nat_mul]; congr 1; ring
            refine h1.trans ?_
            rw [Real.rpow_def_of_pos hXpos]
            refine Real.exp_le_exp.mpr ?_
            have hlogX : Real.log (X : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
              have := Real.log_le_log hXpos (by exact_mod_cast hX_lt.le : (X : ℝ) ≤ (2 : ℝ) ^ (L + 1))
              rwa [Real.log_pow] at this
            have hL1_le_2L : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
              have : L + 1 ≤ 2 * L := by omega
              exact_mod_cast this
            have hLR_le : (L : ℝ) ≤ 4 * (b : ℝ) * (j₀ : ℝ) := by exact_mod_cast hj₀_ge_div
            have hmul1 : η * Real.log (X : ℝ) ≤ η * (2 * (L : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left (hlogX.trans (mul_le_mul_of_nonneg_right hL1_le_2L hln2.le)) hη_pos.le
            have hmul2 : η * (2 * (L : ℝ) * Real.log 2) ≤ (j₀ : ℝ) / 25 := by
              have hstep : η * (2 * (L : ℝ) * Real.log 2) ≤
                  η * (2 * (4 * (b : ℝ) * (j₀ : ℝ)) * Real.log 2) := by
                refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
                have h2ln : 0 ≤ 2 * Real.log 2 := by positivity
                nlinarith only [hLR_le, h2ln]
              have hrew : η * (2 * (4 * (b : ℝ) * (j₀ : ℝ)) * Real.log 2) =
                  (η * (200 * (b : ℝ) * Real.log 2)) * ((j₀ : ℝ) / 25) := by ring
              rw [hrew] at hstep
              have hle1 : (η * (200 * (b : ℝ) * Real.log 2)) * ((j₀ : ℝ) / 25) ≤ 1 * ((j₀ : ℝ) / 25) :=
                mul_le_mul_of_nonneg_right hη_le_peak (by positivity)
              linarith only [hstep, hle1]
            linarith only [hmul1, hmul2]
          have hsplit : (X : ℝ) ^ (-η) * (X : ℝ) = (X : ℝ) ^ (1 - η) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_add hXpos]; ring_nf
          calc (((Finset.Icc 1 X).filter (fun n =>
                n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ)
              ≤ 25 * (24 / 25 : ℝ) ^ j₀ * (X : ℝ) := hu
            _ ≤ 25 * (X : ℝ) ^ (-η) * (X : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2425_le (by norm_num : (0 : ℝ) ≤ 25)) hXpos.le
            _ = 25 * (X : ℝ) ^ (1 - η) := by rw [mul_assoc, hsplit]
        have hcast : (boundedPeakBadOddCount p' q' a b X : ℝ) ≤ ((2 ^ (L / 2) : ℕ) : ℝ) +
            (((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ syrValSum n K ≤ M)).card : ℝ) +
            (((Finset.Icc 1 X).filter (fun n =>
              n % 2 = 1 ∧ ∃ j ∈ Finset.Ico j₀ K, syrValSum n j ≤ (8 * j) / 5)).card : ℝ) := by
          exact_mod_cast hcard_le
        have hsum_le : (boundedPeakBadOddCount p' q' a b X : ℝ) ≤
            (1 + Real.exp (2 * cb) + 25) * (X : ℝ) ^ (1 - η) := by
          linarith only [hcast, hpart1, hpart2, hpart3]
        exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine ⟨η, 4 * C_odd, hη_pos, hη_le, by positivity, ?_⟩
    intro N hN
    exact boundedPeakBadCount_of_odd_bound_21e hba.le hC_odd_pos.le hη_le hodd_bound hN
  -- Combine `p < q` and `q ≤ p` (reducing `q ≤ p` to `(4, 5)`!)
  have hps : ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → (boundedPeakBadCount p q a b N : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
    by_cases hqp : q ≤ p
    · obtain ⟨η, C, hη_pos, hη_le, hC_pos, hbound⟩ := hps_lt 4 5 (by decide) (by decide) (by decide)
      refine ⟨η, C, hη_pos, hη_le, hC_pos, fun N hN => ?_⟩
      have hle : boundedPeakBadCount p q a b N ≤ boundedPeakBadCount 4 5 a b N := by
        unfold boundedPeakBadCount
        refine Finset.card_le_card fun n hn => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨hn.1, fun ⟨k, hk_drop, hk_peak⟩ => hn.2 ⟨k, ?_, hk_peak⟩⟩
        have hlt_n : Collatz.iter k n < n := by
          by_contra hge
          have h1 : n ^ 5 ≤ (Collatz.iter k n) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          have h2 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn.1.1 (by decide)
          omega
        calc (Collatz.iter k n) ^ q < n ^ q := Nat.pow_lt_pow_left hlt_n (by omega)
          _ ≤ n ^ p := Nat.pow_le_pow_right hn.1.1 hqp
      exact (by exact_mod_cast hle : (boundedPeakBadCount p q a b N : ℝ) ≤ _).trans (hbound N hN)
    · exact hps_lt p q hq (by omega) hpq
  -- Derive natural density 0 and logarithmic density 0 directly from power saving!
  have hnat_zero : ∀ [DecidablePred (fun n => ¬ DropsWithBoundedPeak p q a b n)],
      HasNatDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n) := by
    intro inst ε hε
    obtain ⟨η, C, hη_pos, _, hC_pos, hbound⟩ := hps
    obtain ⟨N₀, hN₀⟩ := density_zero_of_power_saving_21e hC_pos hη_pos hbound hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hEq : ((Finset.Icc 1 N).filter (fun n => ¬ DropsWithBoundedPeak p q a b n)).card =
        boundedPeakBadCount p q a b N := by
      unfold boundedPeakBadCount; congr 1; ext n; simp only [Finset.mem_filter]
    rw [hEq]
    exact hN₀ N hN
  have hlog_zero : ∀ [DecidablePred (fun n => ¬ DropsWithBoundedPeak p q a b n)],
      HasLogDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n) :=
    fun {_} => natural_density_zero_implies_log_density_zero _ hnat_zero
  exact ⟨hps, hnat_zero, hlog_zero⟩

/-- **Pillar 3.4 Flagship — Almost-All Bounded Peak Glide Before Dropping Below `n^{4/5}` (Sharp Almost-All Converse to Wave 19D's `unbounded_collatz_glide_ratio`):**
Unifies all Pillar 3 results directly on frozen `Collatz.iter`:
1. Explicit concrete power-saving: `∀ N ≥ 1, (boundedPeakBadCount 4 5 6 5 N : ℝ) ≤ 12 * N^(24999/25000)`
   (all but `O(N^{24999/25000})` integers `n ∈ Icc 1 N` drop below `n^{4/5}` with EVERY intermediate
   frozen `Collatz.iter` step bounded by `n^{6/5}`!).
2. Arbitrary `ε = (a - b) / b > 0` and arbitrary Korec exponent `p / q > log₂(3) / 2`: explicit
   power saving `O(N^{1 - η})`, natural density `0` (`HasNatDensityZero`), AND logarithmic density `0`
   (`HasLogDensityZero`)! -/
theorem almost_all_bounded_glide_before_korec_drop :
    (∀ N : ℕ, 1 ≤ N → (boundedPeakBadCount 4 5 6 5 N : ℝ) ≤ 12 * (N : ℝ) ^ ((24999 : ℝ) / 25000)) ∧
    (∀ p q a b : ℕ, 0 < q → 3 ^ q < 2 ^ (2 * p) → 0 < b → b < a →
      (∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
        ∀ N : ℕ, 1 ≤ N → (boundedPeakBadCount p q a b N : ℝ) ≤ C * (N : ℝ) ^ (1 - η)) ∧
      (∀ [DecidablePred (fun n => ¬ DropsWithBoundedPeak p q a b n)],
        HasNatDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n)) ∧
      (∀ [DecidablePred (fun n => ¬ DropsWithBoundedPeak p q a b n)],
        HasLogDensityZero (fun n => ¬ DropsWithBoundedPeak p q a b n))) :=
  ⟨fun _ hN => almost_all_korec_4_5_with_peak_6_5 hN,
   fun _ _ _ _ hq hpq hb hba => almost_all_bounded_glide_arbitrary_eps hq hpq hb hba⟩

end Pillar3BoundedPeakGlides

end Collatz.Wave21.SyracuseConcentrationAndBoundedGlides

/-! ## Public Theorem Axiom Audit (Every Public Theorem in Wave 21E) -/

#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_valuations_exact_joint_and_pairwise_indep
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_valuation_sum_exact_pmf
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_exact_moments_mean_and_variance
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_upper_tail_chernoff_bound
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_two_sided_concentration
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_general_affine_and_carry
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_two_sided_drift_lln_3n1
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syracuse_two_sided_drift_separation_3n1_vs_5n1
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.syrIter_intermediate_iter_bound
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.almost_all_korec_4_5_with_peak_6_5
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.almost_all_bounded_glide_arbitrary_eps
#print axioms Collatz.Wave21.SyracuseConcentrationAndBoundedGlides.almost_all_bounded_glide_before_korec_drop
