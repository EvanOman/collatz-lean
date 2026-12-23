import Collatz.Wave241.UniformUnitAtomFloor
import Collatz.Wave248.AllOddQSyracuseDimension
import Collatz.Wave249.AllOddQSyracuseLkDimension
import Collatz.Wave250.UnconditionalLowerNatDensityB1Pos

/-!
# Wave 251 — Unconditional All-Real-Exponent Multifractal Closure, Valley Explosion, & Zero Fourier Dimension

This standalone module (`Collatz/Wave251/AllRealMultifractalAndUniversalRajchman.lean`) builds
directly on the unconditional discharge of `TaoProp114` (`Wave 250`) and the zero-exception
all-odd-`q` entropy and `L^k`-dimension theorems (`Wave 248`, `Wave 249`) to formalize three
100% unconditional landmark theorem families (complete proofs, zero external hypotheses, standard
Lean axioms only):

1. **Part 1 — Complete All-Real-Exponent `k ∈ ℝ` Multifractal Closure at `q = 3` & Universal
   `α_min(q) = log_q 2`:**
   - `theorem_unconditional_uniform_unit_atom_floor`: Unconditional uniform lower floor
     `∃ β > 0, ∀ m ≥ 1, ∀ a : ZMod (3 ^ m), ¬ 3 ∣ a.val → β ≤ Syracuse3Adic.h_m m a`.
   - `theorem_universal_alpha_min_all_odd`: For every odd integer `q ≥ 3`,
     `-Real.log (syrMax q m) / (m * Real.log q) → Real.log 2 / Real.log q`.
   - `theorem_collatz_3adic_supp_eq_units`, `theorem_collatz_3adic_supp_card`,
     `theorem_collatz_3adic_negative_moment_plateau`, `theorem_collatz_3adic_complete_all_real_Dk`,
     and `theorem_collatz_3adic_alpha_max_eq_one`: Exact full-unit support cardinality
     `2 * 3 ^ (m - 1)`, exact Rényi dimension `D_k(μ_3) = 1` for all `k ≤ 1` (covering `k < 0`,
     `k = 0`, `0 < k < 1`, and `k = 1`), `D_k(μ_3) = min 1 (log_3(2^k - 1) / (k - 1))` for all
     `k > 1`, and exact maximal singularity exponent `α_max(3) = 1`.

2. **Part 2 — Unconditional Valley Explosion & Refutation of Uniform Unit-Atom Floors for ALL
   Odd Integers `q ≥ 5` (Prime Powers AND Composites):**
   - `lemma_support_card_linear_growth_all_odd` & `theorem_box_dimension_D0_eq_one_all_odd`:
     Elementary LTE + coset-order proof that `|supp_m(q)| ≥ c_q * q ^ m` and `D_0(μ_q) = 1` for
     every odd `q ≥ 3`.
   - `lemma_subadditive_Zk_upper_bound`: Exact sub-unit upper bound
     `syrPartitionZ q m k ≤ ((2 ^ k - 1) ^ m)⁻¹` for all `k ∈ (0, 1)`.
   - `theorem_valley_explosion_all_odd_ge_5` & `corollary_no_uniform_unit_atom_floor_all_odd_ge_5`:
     Exponentially thin valleys (`liminf -log(syrMin q m) / (m log q) ≥ α_crit_lb q k₀ > 1`),
     negative-moment explosion (`liminf D_m(q, k) > 1` for all `k < 0`), and unconditional
     refutation of uniform unit-atom floors for every odd `q ≥ 5`.

3. **Part 3 — Unconditional `dim_F(μ_q) = 0` & Refutation of `TaoProp114` for ALL Odd `q ≥ 5`:**
   - `theorem_fourier_slow_decay_all_odd_ge_5`: Elementary Fejér-kernel + exact negative-binomial
     central-weight + `1/4`-moment proof yielding explicit slow-decaying level-`m'` frequencies
     `‖syrHat q m' ξ‖ ≥ c_q / (m') ^ (gammaQ q)` with `¬ q ∣ ξ.val` for every odd `q ≥ 5`.
   - `corollary_no_exponential_fourier_decay_all_odd_ge_5`,
     `corollary_no_exponential_fourier_decay_odd_prime_ge_5`,
     `corollary_no_rapid_poly_fourier_decay_all_odd_ge_5`: Exact `dim_F(μ_q) = 0` and sharp
     refutation of super-polynomial Fourier decay `O(m ^ (-A))` (`A > gammaQ q`) for every odd
     `q ≥ 5`.
   - `corollary_no_L1_density_cauchy_all_odd_ge_5` & `corollary_no_TaoProp114_all_odd_ge_5`:
     Direct entropy-gap refutation of `L^1`-Cauchy convergence and `TaoProp114` for every odd
     `q ≥ 5`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave251.AllRealMultifractalAndUniversalRajchman

open scoped BigOperators
open Classical
open Filter
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave247.UltrametricSyracuseDimension.ProbDist
open Collatz.Wave248.AllOddQSyracuseDimension
open Collatz.Wave249.AllOddQSyracuseLkDimension

/-! ## Section 1: Bridge, Support, Uniform Unit-Atom Floor, & All-Real Multifractal Closure -/

/-- Exact bridge between `Syracuse3Adic.wordY` and `wordResidue 3 (3 ^ m)` via `natEquivPNat`. -/
private def natToPnatWordEquiv (m : ℕ) : (Fin m → ℕ) ≃ (Fin m → ℕ+) where
  toFun u i := natEquivPNat (u i)
  invFun v i := natEquivPNat.symm (v i)
  left_inv u := by ext i; exact natEquivPNat.left_inv (u i)
  right_inv v := by ext i; exact natEquivPNat.right_inv (v i)

private lemma wordTotalSum_natToPnatWordEquiv {m : ℕ} (u : Fin m → ℕ) :
    wordTotalSum (natToPnatWordEquiv m u) = Syracuse3Adic.wordSum u := rfl

private lemma wordPrefixSum_natToPnatWordEquiv {m : ℕ} (u : Fin m → ℕ) (i : Fin m) :
    wordPrefixSum (natToPnatWordEquiv m u) (i.1 + 1) = Syracuse3Adic.prefixSum u i := by
  unfold wordPrefixSum Syracuse3Adic.prefixSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : j.1 < i.1 + 1 ↔ j ≤ i := by
    change j.1 < i.1 + 1 ↔ j.1 ≤ i.1
    omega
  by_cases h : j ≤ i
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma wordNum_natToPnatWordEquiv {m : ℕ} (u : Fin m → ℕ) :
    wordNum 3 (natToPnatWordEquiv m u) = Syracuse3Adic.wordC u := by
  unfold wordNum Syracuse3Adic.wordC
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wordTotalSum_natToPnatWordEquiv, wordPrefixSum_natToPnatWordEquiv]
  have hps := Syracuse3Adic.prefixSum_add_suffixSum u i
  have hsub : Syracuse3Adic.wordSum u - Syracuse3Adic.prefixSum u i = Syracuse3Adic.suffixSum u i := by
    omega
  rw [hsub]

private lemma syrInvTwo_eq_invTwo_pow_three (m : ℕ) :
    (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) = invTwo (3 ^ m) := by
  have h3 : Odd 3 := ⟨1, by decide⟩
  have h3odd : Odd (3 ^ m) := h3.pow
  have h1 : (2 : ZMod (3 ^ m)) * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) = 1 :=
    Syracuse3Adic.two_mul_syrInvTwo_zmod m
  have h2 : (2 : ZMod (3 ^ m)) * invTwo (3 ^ m) = 1 := two_mul_invTwo h3odd
  calc (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m))
      = 1 * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) := (one_mul _).symm
    _ = (invTwo (3 ^ m) * 2) * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) := by
        rw [mul_comm (invTwo (3 ^ m)) 2, h2]
    _ = invTwo (3 ^ m) * (2 * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m))) := by ring
    _ = invTwo (3 ^ m) * 1 := by rw [h1]
    _ = invTwo (3 ^ m) := mul_one _

private lemma wordResidue_natToPnatWordEquiv {m : ℕ} (u : Fin m → ℕ) :
    wordResidue 3 (3 ^ m) (natToPnatWordEquiv m u) = Syracuse3Adic.wordY m u := by
  unfold wordResidue Syracuse3Adic.wordY
  rw [wordNum_natToPnatWordEquiv, wordTotalSum_natToPnatWordEquiv, syrInvTwo_eq_invTwo_pow_three]

/-- Exact bridge identity: `Syracuse3Adic.h_m m y = 3 ^ m * syrDist 3 m y`. -/
theorem h_m_eq_three_pow_mul_syrDist (m : ℕ) (y : ZMod (3 ^ m)) :
    Syracuse3Adic.h_m m y = (3 : ℝ) ^ m * syrDist 3 m y := by
  unfold Syracuse3Adic.h_m
  rw [syrDist_apply]
  congr 1
  rw [← (natToPnatWordEquiv m).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [wordResidue_natToPnatWordEquiv]
  rfl

/-- **Headline Theorem 1.1 (`theorem_unconditional_uniform_unit_atom_floor`):**
100% unconditional uniform ternary unit-atom lower floor (zero `TaoProp114` assumption!). -/
theorem theorem_unconditional_uniform_unit_atom_floor :
    ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m → ∀ a : ZMod (3 ^ m), ¬ 3 ∣ a.val →
      β ≤ Syracuse3Adic.h_m m a :=
  Syracuse3Adic.theorem_2A_uniform_unit_atom_floor
    Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.theorem_unconditional_taoProp114

lemma unconditional_syrDist_three_unit_floor :
    ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (3 ^ m), ¬ 3 ∣ y.val →
      β * ((3 : ℝ) ^ m)⁻¹ ≤ syrDist 3 m y := by
  obtain ⟨β, hβ, hfloor⟩ := theorem_unconditional_uniform_unit_atom_floor
  refine ⟨β, hβ, fun m hm y hy => ?_⟩
  have h1 := hfloor m hm y hy
  rw [h_m_eq_three_pow_mul_syrDist] at h1
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  calc β * ((3 : ℝ) ^ m)⁻¹
      ≤ ((3 : ℝ) ^ m * syrDist 3 m y) * ((3 : ℝ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = syrDist 3 m y := by field_simp [h3pos.ne']

/-- Level-`m` positive support `supp_m(q) = { y : ZMod (q ^ m) | 0 < syrDist q m y }`. -/
noncomputable def syrSupp (q m : ℕ) [NeZero q] : Finset (ZMod (q ^ m)) :=
  Finset.univ.filter (fun y => 0 < syrDist q m y)

lemma syrDist_ge_wordWeight {q m : ℕ} [NeZero q] (u : Fin m → ℕ+) :
    pnatWordWeight u ≤ syrDist q m (wordResidue q (q ^ m) u) := by
  rw [syrDist_apply]
  have hsum := summable_pnatWordWeight_ite m (fun v => wordResidue q (q ^ m) v = wordResidue q (q ^ m) u)
  have hle := hsum.le_tsum u (fun v _ => by split_ifs; exact pnatWordWeight_nonneg v; exact le_rfl)
  simpa using hle

lemma wordResidue_mem_syrSupp {q m : ℕ} [NeZero q] (u : Fin m → ℕ+) :
    wordResidue q (q ^ m) u ∈ syrSupp q m := by
  rw [syrSupp, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hpos : (0 : ℝ) < pnatWordWeight u := by unfold pnatWordWeight; positivity
  exact lt_of_lt_of_le hpos (syrDist_ge_wordWeight u)

lemma syrSupp_nonempty (q m : ℕ) [NeZero q] : (syrSupp q m).Nonempty :=
  ⟨wordResidue q (q ^ m) (fun _ => 1), wordResidue_mem_syrSupp (fun _ => 1)⟩

lemma sum_syrSupp_eq_one (q m : ℕ) [NeZero q] :
    ∑ y ∈ syrSupp q m, syrDist q m y = 1 := by
  rw [← (syrDist q m).sum_eq_one]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  simp only [syrSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
  exact le_antisymm hy ((syrDist q m).nonneg y)

/-- Maximum atom mass `μ_{q, max}(m) = sup_{y ∈ ZMod (q^m)} syrDist q m y`. -/
noncomputable def syrMax (q m : ℕ) [NeZero q] : ℝ :=
  (syrSupp q m).sup' (syrSupp_nonempty q m) (fun y => syrDist q m y)

/-- Minimum positive atom mass `μ_{q, min}(m) = inf_{y ∈ supp_m(q)} syrDist q m y`. -/
noncomputable def syrMin (q m : ℕ) [NeZero q] : ℝ :=
  (syrSupp q m).inf' (syrSupp_nonempty q m) (fun y => syrDist q m y)

lemma syrMax_pos (q m : ℕ) [NeZero q] : 0 < syrMax q m := by
  obtain ⟨y, hy⟩ := syrSupp_nonempty q m
  have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
  exact lt_of_lt_of_le hy_pos (Finset.le_sup' (f := fun x => syrDist q m x) hy)

lemma syrMin_pos (q m : ℕ) [NeZero q] : 0 < syrMin q m := by
  unfold syrMin
  rw [Finset.lt_inf'_iff]
  intro y hy
  exact (Finset.mem_filter.mp hy).2

lemma le_syrMax (q m : ℕ) [NeZero q] (y : ZMod (q ^ m)) : syrDist q m y ≤ syrMax q m := by
  by_cases hy : 0 < syrDist q m y
  · exact Finset.le_sup' (f := fun x => syrDist q m x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  · have h0 : syrDist q m y = 0 := le_antisymm (not_lt.mp hy) ((syrDist q m).nonneg y)
    rw [h0]; exact (syrMax_pos q m).le

lemma syrMin_le (q m : ℕ) [NeZero q] {y : ZMod (q ^ m)} (hy : y ∈ syrSupp q m) :
    syrMin q m ≤ syrDist q m y :=
  Finset.inf'_le (f := fun x => syrDist q m x) hy

lemma exists_syrMax_eq (q m : ℕ) [NeZero q] :
    ∃ y ∈ syrSupp q m, syrDist q m y = syrMax q m := by
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_sup' (syrSupp_nonempty q m) (fun y => syrDist q m y)
  exact ⟨y, hy, heq.symm⟩

/-- All-real-exponent Rényi partition function on positive support:
`Z_m^{(q)}(k) = ∑_{y ∈ supp_m(q)} (syrDist q m y) ^ k` (`k : ℝ`). -/
noncomputable def syrPartitionZ (q m : ℕ) [NeZero q] (k : ℝ) : ℝ :=
  ∑ y ∈ syrSupp q m, (syrDist q m y) ^ k

/-- All-real-exponent Rényi pressure `ψ_m(q, k) = log Z_m^{(q)}(k) / (m * log q)`. -/
noncomputable def syrPressure (q m : ℕ) [NeZero q] (k : ℝ) : ℝ :=
  Real.log (syrPartitionZ q m k) / ((m : ℝ) * Real.log (q : ℝ))

/-- All-real-exponent Rényi dimension `D_m(q, k) = ψ_m(q, k) / (1 - k)` (for `k ≠ 1`). -/
noncomputable def syrRenyiD (q m : ℕ) [NeZero q] (k : ℝ) : ℝ :=
  syrPressure q m k / (1 - k)

lemma syrPartitionZ_pos (q m : ℕ) [NeZero q] (k : ℝ) : 0 < syrPartitionZ q m k := by
  obtain ⟨y₀, hy₀⟩ := syrSupp_nonempty q m
  have hy₀_pos : 0 < syrDist q m y₀ := (Finset.mem_filter.mp hy₀).2
  have hle : (syrDist q m y₀) ^ k ≤ syrPartitionZ q m k :=
    Finset.single_le_sum (fun y hy => Real.rpow_nonneg ((Finset.mem_filter.mp hy).2.le) k) hy₀
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hy₀_pos k) hle

lemma syrPartitionZ_zero (q m : ℕ) [NeZero q] :
    syrPartitionZ q m 0 = ((syrSupp q m).card : ℝ) := by
  unfold syrPartitionZ
  simp

lemma syrPartitionZ_eq_momentZ_of_pos (q m : ℕ) [NeZero q] {k : ℝ} (hk : 0 < k) :
    syrPartitionZ q m k = momentZ q m k := by
  unfold syrPartitionZ momentZ
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  simp only [syrSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
  have h0 : (syrDist q m).pmf y = 0 := le_antisymm hy ((syrDist q m).nonneg y)
  rw [h0, Real.zero_rpow hk.ne']

lemma syrMax_ge_two_inv_pow (q m : ℕ) [NeZero q] :
    (2 : ℝ)⁻¹ ^ m ≤ syrMax q m := by
  let u₁ : Fin m → ℕ+ := fun _ => 1
  have hS : wordTotalSum u₁ = m := by simp [u₁, wordTotalSum]
  have hw : pnatWordWeight u₁ = (2 : ℝ)⁻¹ ^ m := by unfold pnatWordWeight; rw [hS]
  calc (2 : ℝ)⁻¹ ^ m = pnatWordWeight u₁ := hw.symm
    _ ≤ syrDist q m (wordResidue q (q ^ m) u₁) := syrDist_ge_wordWeight u₁
    _ ≤ syrMax q m := le_syrMax q m _

/-- **Headline Theorem 1.2 (`theorem_universal_alpha_min_all_odd`):**
For EVERY odd integer `q ≥ 3` (prime, prime power, or composite),
`-Real.log (syrMax q m) / (m * Real.log q) → Real.log 2 / Real.log q`. -/
theorem theorem_universal_alpha_min_all_odd {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    Tendsto
      (fun m : ℕ => -Real.log (syrMax q m) / ((m : ℝ) * Real.log (q : ℝ)))
      atTop (nhds (Real.log 2 / Real.log (q : ℝ))) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set k : ℝ := max 3 (2 * (Real.log 2 / Real.log (q : ℝ)) / ε + 1)
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk1 : 1 < k := by linarith
  have hk0 : 0 < k := by linarith
  have hk_big : 2 * (Real.log 2 / Real.log (q : ℝ)) / ε < k := by
    have : 2 * (Real.log 2 / Real.log (q : ℝ)) / ε + 1 ≤ k := le_max_right _ _
    linarith
  have h2k_pos : 0 < (2 : ℝ) ^ k - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ k := Real.one_lt_rpow (by norm_num) hk0
    linarith
  -- For `k ≥ 3` and `q ≥ 3`, `2^k - 1 < q^(k - 1)` so `min 1 (log(2^k - 1) / ((k - 1) log q))` simplifies.
  have hmin_eq : min (1 : ℝ) (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ))) =
      Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ)) := by
    refine min_eq_right ((div_le_one (mul_pos (by linarith) hlogq)).mpr ?_)
    have h2_lt_q : (2 : ℝ) ^ k < (q : ℝ) ^ (k - 1) := by
      have h3q : (3 : ℝ) ^ (k - 1) ≤ (q : ℝ) ^ (k - 1) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq3) (by linarith)
      have hratio : (2 : ℝ) < (3 / 2 : ℝ) ^ (k - 1) := by
        have hsq : (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        have hmono : (3 / 2 : ℝ) ^ (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (k - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        linarith
      have h32 : (3 / 2 : ℝ) ^ (k - 1) = (3 : ℝ) ^ (k - 1) / (2 : ℝ) ^ (k - 1) :=
        Real.div_rpow (by norm_num) (by norm_num) (k - 1)
      have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := Real.rpow_pos_of_pos (by norm_num) _
      rw [h32, lt_div_iff₀ h2pos] at hratio
      linarith
    have hlog := Real.log_le_log h2k_pos (by linarith : (2 : ℝ) ^ k - 1 ≤ (q : ℝ) ^ (k - 1))
    rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < q))] at hlog
  have hLk := theorem_exact_syracuse_Lk_dimension_all_odd hq_odd hq3 hk1
  rw [hmin_eq] at hLk
  have hscaled : Tendsto
      (fun m : ℕ => ((k - 1) / k) * (-Real.log (momentZ q m k) / ((k - 1) * (m : ℝ) * Real.log (q : ℝ))))
      atTop (nhds (((k - 1) / k) * (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ))))) :=
    hLk.const_mul ((k - 1) / k)
  have hlim_simp : ((k - 1) / k) * (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ))) =
      Real.log ((2 : ℝ) ^ k - 1) / (k * Real.log (q : ℝ)) := by
    have hk1ne : k - 1 ≠ 0 := by linarith
    field_simp [hk1ne, hk0.ne', hlogq.ne']
  rw [hlim_simp] at hscaled
  -- Lower bound `log(2^k - 1) / (k log q) > log 2 / log q - ε / 2`
  have hlim_ge : Real.log 2 / Real.log (q : ℝ) - ε / 2 < Real.log ((2 : ℝ) ^ k - 1) / (k * Real.log (q : ℝ)) := by
    have h2km1 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k - 1 := by
      have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    have hlog_ge : (k - 1) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ k - 1) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) h2km1
      rwa [Real.log_rpow (by norm_num)] at h
    have hdiv_ge : ((k - 1) / k) * (Real.log 2 / Real.log (q : ℝ)) ≤
        Real.log ((2 : ℝ) ^ k - 1) / (k * Real.log (q : ℝ)) := by
      have hrew : ((k - 1) / k) * (Real.log 2 / Real.log (q : ℝ)) =
          ((k - 1) * Real.log 2) / (k * Real.log (q : ℝ)) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hlog_ge (by positivity)
    have herr : (Real.log 2 / Real.log (q : ℝ)) / k < ε / 2 := by
      rw [div_lt_iff₀ hk0]
      have hmul := (div_lt_iff₀ hε).mp hk_big
      linarith
    have hrew2 : ((k - 1) / k) * (Real.log 2 / Real.log (q : ℝ)) =
        Real.log 2 / Real.log (q : ℝ) - (Real.log 2 / Real.log (q : ℝ)) / k := by
      field_simp [hk0.ne', hlogq.ne']
    linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hscaled) (ε / 2) (by linarith)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hclose := hN m hmN
  rw [Real.dist_eq, abs_lt] at hclose
  -- Upper bound on `-log(syrMax q m) / (m log q)` from `syrMax q m ≥ 2^(-m)`
  have hub : -Real.log (syrMax q m) / ((m : ℝ) * Real.log (q : ℝ)) ≤ Real.log 2 / Real.log (q : ℝ) := by
    have hlog := Real.log_le_log (by positivity) (syrMax_ge_two_inv_pow q m)
    rw [Real.log_pow, Real.log_inv] at hlog
    rw [div_le_div_iff₀ (mul_pos hm_pos hlogq) hlogq]
    nlinarith
  -- Lower bound on `-log(syrMax q m) / (m log q)` from `(syrMax q m)^k ≤ momentZ q m k`
  have hlb : ((k - 1) / k) * (-Real.log (momentZ q m k) / ((k - 1) * (m : ℝ) * Real.log (q : ℝ))) ≤
      -Real.log (syrMax q m) / ((m : ℝ) * Real.log (q : ℝ)) := by
    obtain ⟨y₀, _, hy₀⟩ := exists_syrMax_eq q m
    have hpow_le : (syrMax q m) ^ k ≤ momentZ q m k := by
      rw [← hy₀]
      exact Finset.single_le_sum (f := fun y : ZMod (q ^ m) => ((syrDist q m).pmf y) ^ k)
        (fun y _ => Real.rpow_nonneg ((syrDist q m).nonneg y) k) (Finset.mem_univ y₀)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (syrMax_pos q m) k) hpow_le
    rw [Real.log_rpow (syrMax_pos q m)] at hlog
    have hrew : ((k - 1) / k) * (-Real.log (momentZ q m k) / ((k - 1) * (m : ℝ) * Real.log (q : ℝ))) =
        (-Real.log (momentZ q m k) / k) / ((m : ℝ) * Real.log (q : ℝ)) := by
      have hk1ne : k - 1 ≠ 0 := by linarith
      field_simp [hk1ne, hk0.ne', hm_pos.ne', hlogq.ne']
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hm_pos hlogq).le
    rw [div_le_iff₀ hk0]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Headline Theorem 1.3 (`theorem_collatz_3adic_supp_eq_units`):**
At `q = 3`, for every `m ≥ 1`, `syrSupp 3 m` equals the exact set of ternary units
`{ y : ZMod (3 ^ m) | ¬ 3 ∣ y.val }`. -/
theorem theorem_collatz_3adic_supp_eq_units {m : ℕ} (hm : 1 ≤ m) :
    syrSupp 3 m = Finset.univ.filter (fun y : ZMod (3 ^ m) => ¬ 3 ∣ y.val) := by
  obtain ⟨β, hβ, hfloor⟩ := unconditional_syrDist_three_unit_floor
  ext y
  simp only [syrSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hpos h3
    have hz := Syracuse3Adic.h_m_zero_mod_three hm h3
    rw [h_m_eq_three_pow_mul_syrDist] at hz
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    nlinarith
  · intro hy
    exact lt_of_lt_of_le (by positivity) (hfloor m hm y hy)

/-- **Headline Theorem 1.4 (`theorem_collatz_3adic_supp_card`):**
At `q = 3`, for every `m ≥ 1`, `(syrSupp 3 m).card = 2 * 3 ^ (m - 1)`. -/
theorem theorem_collatz_3adic_supp_card {m : ℕ} (hm : 1 ≤ m) :
    (syrSupp 3 m).card = 2 * 3 ^ (m - 1) := by
  rw [theorem_collatz_3adic_supp_eq_units hm]
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' => rw [Nat.add_sub_cancel, pow_succ']
  have hdvd_card : (Finset.univ.filter (fun x : ZMod (3 ^ m) => 3 ∣ x.val)).card = 3 ^ (m - 1) := by
    have hbij : Finset.univ.filter (fun x : ZMod (3 ^ m) => 3 ∣ x.val) =
        (Finset.range (3 ^ (m - 1))).image (fun k => ((3 * k : ℕ) : ZMod (3 ^ m))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h3
        refine ⟨x.val / 3, ?_, ?_⟩
        · have hxlt : x.val < 3 * 3 ^ (m - 1) := hpow ▸ ZMod.val_lt x
          omega
        · rw [Nat.mul_div_cancel' h3, ZMod.natCast_zmod_val]
      · rintro ⟨k, hk, rfl⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact dvd_mul_right 3 k
    rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod (3 ^ m) => 3 ∣ x.val))
      (Finset.univ.filter (fun x : ZMod (3 ^ m) => ¬ 3 ∣ x.val)) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
  have hunion : Finset.univ.filter (fun x : ZMod (3 ^ m) => 3 ∣ x.val) ∪
      Finset.univ.filter (fun x : ZMod (3 ^ m) => ¬ 3 ∣ x.val) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em _
  have htot : (Finset.univ.filter (fun x : ZMod (3 ^ m) => 3 ∣ x.val)).card +
      (Finset.univ.filter (fun x : ZMod (3 ^ m) => ¬ 3 ∣ x.val)).card = 3 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  omega

/-- Hölder lower bound on negative moments `k < 0`: `(|supp|)^(1 - k) ≤ Z_m(k)`. -/
private lemma syrPartitionZ_ge_card_rpow_of_neg (q m : ℕ) [NeZero q] {k : ℝ} (hk : k < 0) :
    ((syrSupp q m).card : ℝ) ^ (1 - k) ≤ syrPartitionZ q m k := by
  set S := syrSupp q m
  set p : ℝ := (1 - k) / (-k)
  set r : ℝ := 1 - k
  have hp1 : 1 < p := by
    dsimp only [p]
    rw [one_lt_div (by linarith)]
    linarith
  have hconj : p.HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    dsimp only [p, r]
    have h1k : 1 - k ≠ 0 := by linarith
    have hnk : -k ≠ 0 := by linarith
    field_simp [h1k, hnk]
    ring
  have hhold := Real.inner_le_Lp_mul_Lq S
    (fun y => (syrDist q m y) ^ ((-k) / (1 - k)))
    (fun y => (syrDist q m y) ^ (k / (1 - k))) hconj
  have hlhs : ∑ y ∈ S, (syrDist q m y) ^ ((-k) / (1 - k)) * (syrDist q m y) ^ (k / (1 - k)) =
      (S.card : ℝ) := by
    have hterm : ∀ y ∈ S, (syrDist q m y) ^ ((-k) / (1 - k)) * (syrDist q m y) ^ (k / (1 - k)) = 1 := by
      intro y hy
      have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
      rw [← Real.rpow_add hy_pos]
      have hexp : (-k) / (1 - k) + k / (1 - k) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrhs1 : ∑ y ∈ S, |(syrDist q m y) ^ ((-k) / (1 - k))| ^ p = 1 := by
    have hterm : ∀ y ∈ S, |(syrDist q m y) ^ ((-k) / (1 - k))| ^ p = syrDist q m y := by
      intro y hy
      have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
      rw [abs_of_pos (Real.rpow_pos_of_pos hy_pos _), ← Real.rpow_mul hy_pos.le]
      have hexp : (-k) / (1 - k) * p = 1 := by
        dsimp only [p]
        have h1k : 1 - k ≠ 0 := by linarith
        have hk_ne : k ≠ 0 := hk.ne
        field_simp [h1k, hk_ne]
      rw [hexp, Real.rpow_one]
    rw [Finset.sum_congr rfl hterm]
    exact sum_syrSupp_eq_one q m
  have hrhs2 : ∑ y ∈ S, |(syrDist q m y) ^ (k / (1 - k))| ^ r = syrPartitionZ q m k := by
    unfold syrPartitionZ
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
    rw [abs_of_pos (Real.rpow_pos_of_pos hy_pos _), ← Real.rpow_mul hy_pos.le]
    have hexp : k / (1 - k) * r = k := by
      dsimp only [r]
      have h1k : 1 - k ≠ 0 := by linarith
      field_simp [h1k]
    rw [hexp]
  rw [hlhs, hrhs1, Real.one_rpow, one_mul, hrhs2] at hhold
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hhold (by linarith : (0 : ℝ) ≤ 1 - k)
  rwa [← Real.rpow_mul (syrPartitionZ_pos q m k).le,
      one_div_mul_cancel (by linarith : r ≠ 0), Real.rpow_one] at hpow

/-- Hölder upper bound on sub-unit moments `0 < k < 1`: `Z_m(k) ≤ (|supp|)^(1 - k)`. -/
private lemma syrPartitionZ_le_card_rpow_of_Ioo (q m : ℕ) [NeZero q] {k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) :
    syrPartitionZ q m k ≤ ((syrSupp q m).card : ℝ) ^ (1 - k) := by
  set S := syrSupp q m
  set p : ℝ := 1 / k
  set r : ℝ := 1 / (1 - k)
  have hp1 : 1 < p := by dsimp only [p]; exact one_lt_one_div hk0 hk1
  have hconj : p.HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    dsimp only [p, r]
    have h1k : 1 - k ≠ 0 := by linarith
    field_simp [hk0.ne', h1k]
    ring
  have hhold := Real.inner_le_Lp_mul_Lq S (fun y => (syrDist q m y) ^ k) (fun _ => (1 : ℝ)) hconj
  have hlhs : ∑ y ∈ S, (syrDist q m y) ^ k * 1 = syrPartitionZ q m k := by
    unfold syrPartitionZ; dsimp only [S]; simp
  have hrhs1 : ∑ y ∈ S, |(syrDist q m y) ^ k| ^ p = 1 := by
    have hterm : ∀ y ∈ S, |(syrDist q m y) ^ k| ^ p = syrDist q m y := by
      intro y hy
      have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
      rw [abs_of_pos (Real.rpow_pos_of_pos hy_pos _), ← Real.rpow_mul hy_pos.le]
      dsimp only [p]
      rw [mul_one_div_cancel hk0.ne', Real.rpow_one]
    rw [Finset.sum_congr rfl hterm]
    exact sum_syrSupp_eq_one q m
  have hrhs2 : (∑ _y ∈ S, |(1 : ℝ)| ^ r) ^ (1 / r) = (S.card : ℝ) ^ (1 - k) := by
    simp only [abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; dsimp only [r]; rw [one_div_one_div]
  rw [hlhs, hrhs1, Real.one_rpow, one_mul, hrhs2] at hhold
  exact hhold

/-- Utility: `c / (m * log q) → 0` as `m → ∞` for any constant `c : ℝ` and `q ≥ 3`. -/
private lemma tendsto_const_div_mul_log {q : ℕ} (hq3 : 3 ≤ q) (c : ℝ) :
    Tendsto (fun m : ℕ => c / ((m : ℝ) * Real.log (q : ℝ))) atTop (nhds 0) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have h1 : Tendsto (fun m : ℕ => (c / Real.log (q : ℝ)) * ((m : ℝ)⁻¹)) atTop (nhds ((c / Real.log (q : ℝ)) * 0)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h1
  refine h1.congr fun m => ?_
  ring

/-- **Headline Theorem 1.5 (`theorem_collatz_3adic_negative_moment_plateau`):**
At Collatz `q = 3`, for **EVERY** real `k < 1` (covering `k < 0`, `k = 0`, AND `0 < k < 1`!),
`syrRenyiD 3 m k → 1` unconditionally. -/
theorem theorem_collatz_3adic_negative_moment_plateau {k : ℝ} (hk : k < 1) :
    Tendsto (fun m : ℕ => syrRenyiD 3 m k) atTop (nhds 1) := by
  obtain ⟨β, hβ, hfloor⟩ := unconditional_syrDist_three_unit_floor
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have h1k : 0 < 1 - k := by linarith
  have hcard_real : ∀ m : ℕ, 1 ≤ m → ((syrSupp 3 m).card : ℝ) = (2 / 3 : ℝ) * (3 : ℝ) ^ m := by
    intro m hm
    rw [theorem_collatz_3adic_supp_card hm]
    push_cast
    have hpow : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ m' => rw [Nat.add_sub_cancel, pow_succ']
    rw [hpow]; ring
  have hfloor_supp : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ syrSupp 3 m, β * ((3 : ℝ) ^ m)⁻¹ ≤ syrDist 3 m y := by
    intro m hm y hy
    rw [theorem_collatz_3adic_supp_eq_units hm, Finset.mem_filter] at hy
    exact hfloor m hm y hy.2
  -- Prove `syrPressure 3 m k → 1 - k`, then divide by `1 - k > 0`.
  have hpress : Tendsto (fun m : ℕ => syrPressure 3 m k) atTop (nhds (1 - k)) := by
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · -- Case `k < 0`: `N_m^(1-k) ≤ Z_m(k) ≤ (2/3 * β^k) * (3^m)^(1-k)`
      have hlo : Tendsto (fun m : ℕ => (1 - k) + (1 - k) * Real.log (2 / 3 : ℝ) / ((m : ℝ) * Real.log (3 : ℝ)))
          atTop (nhds (1 - k)) := by
        simpa using (tendsto_const_div_mul_log (q := 3) (by decide) ((1 - k) * Real.log (2 / 3 : ℝ))).const_add (1 - k)
      have hhi : Tendsto (fun m : ℕ => (1 - k) + Real.log ((2 / 3 : ℝ) * β ^ k) / ((m : ℝ) * Real.log (3 : ℝ)))
          atTop (nhds (1 - k)) := by
        simpa using (tendsto_const_div_mul_log (q := 3) (by decide) (Real.log ((2 / 3 : ℝ) * β ^ k))).const_add (1 - k)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩) (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hZ := syrPartitionZ_ge_card_rpow_of_neg 3 m hk_neg
        rw [hcard_real m hm] at hZ
        have hlog := Real.log_le_log (by positivity) hZ
        rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
        unfold syrPressure
        rw [Nat.cast_ofNat]
        have hden : 0 < (m : ℝ) * Real.log 3 := mul_pos hm_pos hlog3
        have hrew : (1 - k) + (1 - k) * Real.log (2 / 3 : ℝ) / ((m : ℝ) * Real.log 3) =
            ((1 - k) * (Real.log (2 / 3 : ℝ) + (m : ℝ) * Real.log 3)) / ((m : ℝ) * Real.log 3) := by
          field_simp [hm_pos.ne', hlog3.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hlog hden.le
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hZ_ub : syrPartitionZ 3 m k ≤ ((2 / 3 : ℝ) * β ^ k) * ((3 : ℝ) ^ m) ^ (1 - k) := by
          unfold syrPartitionZ
          have hterm : ∀ y ∈ syrSupp 3 m, (syrDist 3 m y) ^ k ≤ β ^ k * ((3 : ℝ) ^ m) ^ (-k) := by
            intro y hy
            have hle := hfloor_supp m hm y hy
            have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle hk_neg.le
            rw [Real.mul_rpow hβ.le (by positivity), Real.inv_rpow (by positivity),
                ← Real.rpow_neg (by positivity)] at hrpow
            exact hrpow
          calc ∑ y ∈ syrSupp 3 m, (syrDist 3 m y) ^ k
              ≤ ∑ _y ∈ syrSupp 3 m, (β ^ k * ((3 : ℝ) ^ m) ^ (-k)) := Finset.sum_le_sum hterm
            _ = ((syrSupp 3 m).card : ℝ) * (β ^ k * ((3 : ℝ) ^ m) ^ (-k)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((2 / 3 : ℝ) * β ^ k) * ((3 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ (-k)) := by
                rw [hcard_real m hm]; ring
            _ = ((2 / 3 : ℝ) * β ^ k) * ((3 : ℝ) ^ m) ^ (1 - k) := by
                congr 1
                conv_lhs => arg 1; rw [← Real.rpow_one ((3 : ℝ) ^ m)]
                rw [← Real.rpow_add (by positivity)]; rfl
        have hlog := Real.log_le_log (syrPartitionZ_pos 3 m k) hZ_ub
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity), Real.log_pow] at hlog
        unfold syrPressure
        rw [Nat.cast_ofNat]
        have hden : 0 < (m : ℝ) * Real.log 3 := mul_pos hm_pos hlog3
        have hrew : (1 - k) + Real.log ((2 / 3 : ℝ) * β ^ k) / ((m : ℝ) * Real.log 3) =
            (Real.log ((2 / 3 : ℝ) * β ^ k) + (1 - k) * ((m : ℝ) * Real.log 3)) / ((m : ℝ) * Real.log 3) := by
          field_simp [hm_pos.ne', hlog3.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hlog hden.le
    · -- Case `k = 0`: `Z_m(0) = (2/3) * 3^m`
      have hlim : Tendsto (fun m : ℕ => 1 + Real.log (2 / 3 : ℝ) / ((m : ℝ) * Real.log (3 : ℝ))) atTop (nhds 1) := by
        simpa using (tendsto_const_div_mul_log (q := 3) (by decide) (Real.log (2 / 3 : ℝ))).const_add 1
      rw [sub_zero]
      refine hlim.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      dsimp only
      unfold syrPressure
      rw [syrPartitionZ_zero, hcard_real m hm, Nat.cast_ofNat,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      field_simp [hm_pos.ne', hlog3.ne']; ring
    · -- Case `0 < k < 1`: `(2/3 * β^k) * (3^m)^(1-k) ≤ Z_m(k) ≤ ((2/3) * 3^m)^(1-k)`
      have hlo : Tendsto (fun m : ℕ => (1 - k) + Real.log ((2 / 3 : ℝ) * β ^ k) / ((m : ℝ) * Real.log (3 : ℝ)))
          atTop (nhds (1 - k)) := by
        simpa using (tendsto_const_div_mul_log (q := 3) (by decide) (Real.log ((2 / 3 : ℝ) * β ^ k))).const_add (1 - k)
      have hhi : Tendsto (fun m : ℕ => (1 - k) + (1 - k) * Real.log (2 / 3 : ℝ) / ((m : ℝ) * Real.log (3 : ℝ)))
          atTop (nhds (1 - k)) := by
        simpa using (tendsto_const_div_mul_log (q := 3) (by decide) ((1 - k) * Real.log (2 / 3 : ℝ))).const_add (1 - k)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩) (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hZ_lb : ((2 / 3 : ℝ) * β ^ k) * ((3 : ℝ) ^ m) ^ (1 - k) ≤ syrPartitionZ 3 m k := by
          unfold syrPartitionZ
          have hterm : ∀ y ∈ syrSupp 3 m, β ^ k * ((3 : ℝ) ^ m) ^ (-k) ≤ (syrDist 3 m y) ^ k := by
            intro y hy
            have hle := hfloor_supp m hm y hy
            have hrpow := Real.rpow_le_rpow (by positivity) hle hk_pos.le
            rw [Real.mul_rpow hβ.le (by positivity), Real.inv_rpow (by positivity),
                ← Real.rpow_neg (by positivity)] at hrpow
            exact hrpow
          calc ((2 / 3 : ℝ) * β ^ k) * ((3 : ℝ) ^ m) ^ (1 - k)
              = ((2 / 3 : ℝ) * β ^ k) * ((3 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ (-k)) := by
                congr 1
                conv_rhs => arg 1; rw [← Real.rpow_one ((3 : ℝ) ^ m)]
                rw [← Real.rpow_add (by positivity)]; rfl
            _ = ((syrSupp 3 m).card : ℝ) * (β ^ k * ((3 : ℝ) ^ m) ^ (-k)) := by
                rw [hcard_real m hm]; ring
            _ = ∑ _y ∈ syrSupp 3 m, (β ^ k * ((3 : ℝ) ^ m) ^ (-k)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ syrSupp 3 m, (syrDist 3 m y) ^ k := Finset.sum_le_sum hterm
        have hlog := Real.log_le_log (by positivity) hZ_lb
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity), Real.log_pow] at hlog
        unfold syrPressure
        rw [Nat.cast_ofNat]
        have hden : 0 < (m : ℝ) * Real.log 3 := mul_pos hm_pos hlog3
        have hrew : (1 - k) + Real.log ((2 / 3 : ℝ) * β ^ k) / ((m : ℝ) * Real.log 3) =
            (Real.log ((2 / 3 : ℝ) * β ^ k) + (1 - k) * ((m : ℝ) * Real.log 3)) / ((m : ℝ) * Real.log 3) := by
          field_simp [hm_pos.ne', hlog3.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hlog hden.le
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hZ := syrPartitionZ_le_card_rpow_of_Ioo 3 m hk_pos hk
        rw [hcard_real m hm] at hZ
        have hlog := Real.log_le_log (syrPartitionZ_pos 3 m k) hZ
        rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
        unfold syrPressure
        rw [Nat.cast_ofNat]
        have hden : 0 < (m : ℝ) * Real.log 3 := mul_pos hm_pos hlog3
        have hrew : (1 - k) + (1 - k) * Real.log (2 / 3 : ℝ) / ((m : ℝ) * Real.log 3) =
            ((1 - k) * (Real.log (2 / 3 : ℝ) + (m : ℝ) * Real.log 3)) / ((m : ℝ) * Real.log 3) := by
          field_simp [hm_pos.ne', hlog3.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hlog hden.le
  have hdiv := hpress.div_const (1 - k)
  rw [div_self h1k.ne'] at hdiv
  exact hdiv

/-- **Headline Theorem 1.6 (`theorem_collatz_3adic_complete_all_real_Dk`):**
Complete 100% unconditional all-real-exponent `k ∈ ℝ` Rényi dimension closure at Collatz `q = 3`:
- `∀ k < 1`, `syrRenyiD 3 m k → 1`,
- `k = 1`, `shannonH (syrDist 3 m) / (m * Real.log 3) → 1`,
- `∀ k > 1`, `syrRenyiD 3 m k → min 1 (Real.log (2 ^ k - 1) / ((k - 1) * Real.log 3))`. -/
theorem theorem_collatz_3adic_complete_all_real_Dk :
    (∀ k : ℝ, k < 1 → Tendsto (fun m : ℕ => syrRenyiD 3 m k) atTop (nhds 1)) ∧
    Tendsto (fun m : ℕ => shannonH (syrDist 3 m) / ((m : ℝ) * Real.log 3)) atTop (nhds 1) ∧
    (∀ k : ℝ, 1 < k →
      Tendsto (fun m : ℕ => syrRenyiD 3 m k) atTop
        (nhds (min 1 (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log 3))))) := by
  refine ⟨fun k hk => theorem_collatz_3adic_negative_moment_plateau hk, ?_, ?_⟩
  · have h := theorem_exact_syracuse_entropy_dimension_all_odd (q := 3) ⟨1, by decide⟩ (by decide)
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hmin : min (1 : ℝ) (Real.log 4 / Real.log ((3 : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_ofNat]
      exact min_eq_left ((one_le_div hlog3).mpr (Real.log_le_log (by norm_num) (by norm_num)))
    rw [hmin, Nat.cast_ofNat] at h
    exact h
  · intro k hk
    have h := theorem_exact_syracuse_Lk_dimension_all_odd (q := 3) ⟨1, by decide⟩ (by decide) hk
    rw [Nat.cast_ofNat] at h
    refine h.congr fun m => ?_
    unfold syrRenyiD syrPressure
    rw [syrPartitionZ_eq_momentZ_of_pos 3 m (by linarith), Nat.cast_ofNat]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hk1_ne : k - 1 ≠ 0 := by linarith
      have h1k_ne : 1 - k ≠ 0 := by linarith
      field_simp [hm_ne, hlog3_ne, hk1_ne, h1k_ne]
      ring

/-- **Headline Theorem 1.7 (`theorem_collatz_3adic_alpha_max_eq_one`):**
At Collatz `q = 3`, `-Real.log (syrMin 3 m) / (m * Real.log 3) → 1` unconditionally. -/
theorem theorem_collatz_3adic_alpha_max_eq_one :
    Tendsto (fun m : ℕ => -Real.log (syrMin 3 m) / ((m : ℝ) * Real.log 3)) atTop (nhds 1) := by
  obtain ⟨β, hβ, hfloor⟩ := unconditional_syrDist_three_unit_floor
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlo : Tendsto (fun m : ℕ => 1 + Real.log (2 / 3 : ℝ) / ((m : ℝ) * Real.log (3 : ℝ))) atTop (nhds 1) := by
    simpa using (tendsto_const_div_mul_log (q := 3) (by decide) (Real.log (2 / 3 : ℝ))).const_add 1
  have hhi : Tendsto (fun m : ℕ => 1 + (-Real.log β) / ((m : ℝ) * Real.log (3 : ℝ))) atTop (nhds 1) := by
    simpa using (tendsto_const_div_mul_log (q := 3) (by decide) (-Real.log β)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩) (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcard_real : ((syrSupp 3 m).card : ℝ) = (2 / 3 : ℝ) * (3 : ℝ) ^ m := by
      rw [theorem_collatz_3adic_supp_card hm]; push_cast
      have hpow : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
        cases m with | zero => omega | succ m' => rw [Nat.add_sub_cancel, pow_succ']
      rw [hpow]; ring
    have hmin_le : ((syrSupp 3 m).card : ℝ) * syrMin 3 m ≤ 1 := by
      calc ((syrSupp 3 m).card : ℝ) * syrMin 3 m
          = ∑ _y ∈ syrSupp 3 m, syrMin 3 m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ syrSupp 3 m, syrDist 3 m y := Finset.sum_le_sum fun y hy => syrMin_le 3 m hy
        _ = 1 := sum_syrSupp_eq_one 3 m
    rw [hcard_real] at hmin_le
    have hmin_pos := syrMin_pos 3 m
    have hlog := Real.log_le_log (by positivity) hmin_le
    rw [Real.log_one, Real.log_mul (by positivity) hmin_pos.ne',
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    have hrew : 1 + Real.log (2 / 3 : ℝ) / ((m : ℝ) * Real.log 3) =
        ((m : ℝ) * Real.log 3 + Real.log (2 / 3 : ℝ)) / ((m : ℝ) * Real.log 3) := by
      field_simp [hm_pos.ne', hlog3.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hm_pos hlog3).le
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmin_ge : β * ((3 : ℝ) ^ m)⁻¹ ≤ syrMin 3 m := by
      unfold syrMin
      rw [Finset.le_inf'_iff]
      intro y hy
      rw [theorem_collatz_3adic_supp_eq_units hm, Finset.mem_filter] at hy
      exact hfloor m hm y hy.2
    have hlog := Real.log_le_log (by positivity) hmin_ge
    rw [Real.log_mul hβ.ne' (by positivity), Real.log_inv, Real.log_pow] at hlog
    have hrew : 1 + (-Real.log β) / ((m : ℝ) * Real.log 3) =
        ((m : ℝ) * Real.log 3 - Real.log β) / ((m : ℝ) * Real.log 3) := by
      field_simp [hm_pos.ne', hlog3.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hm_pos hlog3).le

/-! ## Section 2: Unconditional Valley Explosion & Floor Refutation for ALL Odd `q ≥ 5` -/

/-- Every element of `syrSupp q m` (`m ≥ 1`) is coprime to `q`. -/
lemma coprime_of_mem_syrSupp {q m : ℕ} [NeZero q] (hq_odd : Odd q) (hm : 1 ≤ m)
    {y : ZMod (q ^ m)} (hy : y ∈ syrSupp q m) : Nat.Coprime y.val q := by
  have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
  by_contra hnot
  have hzero : ∀ u : Fin m → ℕ+, wordResidue q (q ^ m) u ≠ y := by
    intro u heq
    cases m with
    | zero => omega
    | succ m' =>
      have hqm : Odd (q ^ (m' + 1)) := hq_odd.pow
      have hcons : wordResidue q (q ^ (m' + 1)) u =
          (invTwo (q ^ (m' + 1))) ^ (u 0 : ℕ) * (1 + (q : ZMod (q ^ (m' + 1))) * wordResidue q (q ^ (m' + 1)) (Fin.tail u)) := by
        conv_lhs => rw [← Fin.cons_self_tail u]
        exact wordResidue_cons hqm (u 0) (Fin.tail u)
      have h2unit : IsUnit ((invTwo (q ^ (m' + 1))) ^ (u 0 : ℕ)) :=
        isUnit_pow_invTwo hqm (u 0 : ℕ)
      have h1unit : IsUnit (1 + (q : ZMod (q ^ (m' + 1))) * wordResidue q (q ^ (m' + 1)) (Fin.tail u)) := by
        set z := wordResidue q (q ^ (m' + 1)) (Fin.tail u)
        have hnat : ((1 + q * z.val : ℕ) : ZMod (q ^ (m' + 1))) =
            1 + (q : ZMod (q ^ (m' + 1))) * z := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [← hnat, ZMod.isUnit_iff_coprime]
        have hcop1 : Nat.Coprime (1 + q * z.val) q := by
          rw [Nat.coprime_comm]
          simp
        exact hcop1.pow_right (m' + 1)
      have hy_unit : IsUnit y := by rw [← heq, hcons]; exact h2unit.mul h1unit
      have hcop_qm : Nat.Coprime y.val (q ^ (m' + 1)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hy_unit
      exact hnot (hcop_qm.coprime_dvd_right (dvd_pow_self q (by omega)))
  have hsum0 : syrDist q m y = 0 := by
    rw [syrDist_apply]
    have hfun0 : (fun u : Fin m → ℕ+ => if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0) =
        fun _ => 0 :=
      funext fun u => ite_eq_right (hzero u)
    rw [hfun0, tsum_zero]
  linarith

/-- Prime LTE upper bound for `2 ^ D - 1`, extracted directly from `Wave 246`. -/
private lemma multiplicity_two_pow_sub_one_le {p D : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hD : 1 ≤ D) :
    multiplicity p (2 ^ D - 1) ≤ multiplicity p (2 ^ (orderOf (2 : ZMod p)) - 1) + multiplicity p D := by
  let u : Fin 1 → ℕ+ := fun _ => ⟨D + 1, Nat.succ_pos D⟩
  let v : Fin 1 → ℕ+ := fun _ => 1
  have hSu : wordTotalSum u = D + 1 := by simp [u, wordTotalSum]
  have hSv : wordTotalSum v = 1 := by simp [v, wordTotalSum]
  have hne : wordTotalSum u ≠ wordTotalSum v := by omega
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hLTE := syracuse_IFS_linear_part_LTE_separation hp hp_mod hne
  have hD_eq : ((wordTotalSum u : ℤ) - (wordTotalSum v : ℤ)).natAbs = D := by
    rw [hSu, hSv]; omega
  dsimp only at hLTE
  rw [hD_eq] at hLTE
  have h1 := hLTE.2.1
  have h2 := hLTE.2.2.2.2.1
  omega

/-- Lower bound on `|supp_m(q)|` by the multiplicative order `orderOf (2 : ZMod (q ^ m))`. -/
private lemma orderOf_two_le_card_syrSupp {q m : ℕ} [NeZero q] (hq_odd : Odd q) (hm : 1 ≤ m) :
    orderOf (2 : ZMod (q ^ m)) ≤ (syrSupp q m).card := by
  cases m with
  | zero => omega
  | succ m' =>
    set N := q ^ (m' + 1)
    have hN_odd : Odd N := hq_odd.pow
    set v : Fin m' → ℕ+ := fun _ => 1
    let y₀ : ZMod N := wordResidue q N (Fin.cons 1 v)
    have hy₀_unit : IsUnit y₀ := by
      have hcons : y₀ = invTwo N * (1 + (q : ZMod N) * wordResidue q N v) := by
        simpa [y₀] using wordResidue_cons hN_odd 1 v
      rw [hcons]
      refine (isUnit_invTwo hN_odd).mul ?_
      set z := wordResidue q N v
      have hnat : ((1 + q * z.val : ℕ) : ZMod N) = 1 + (q : ZMod N) * z := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hnat, ZMod.isUnit_iff_coprime]
      have hcop1 : Nat.Coprime (1 + q * z.val) q := by
        rw [Nat.coprime_comm]
        simp
      exact hcop1.pow_right (m' + 1)
    let f : ℕ → ZMod N := fun t => (invTwo N) ^ t * y₀
    have hf_mem : ∀ t : ℕ, f t ∈ syrSupp q (m' + 1) := by
      intro t
      let b : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
      have hres : wordResidue q N (Fin.cons b v) = f t := by
        rw [wordResidue_cons hN_odd b v]
        have hcons1 : y₀ = invTwo N * (1 + (q : ZMod N) * wordResidue q N v) := by
          simpa [y₀] using wordResidue_cons hN_odd 1 v
        dsimp only [f, b]
        rw [hcons1, PNat.mk_coe, pow_succ]
        ring
      rw [← hres]
      exact wordResidue_mem_syrSupp _
    have h2_inv : (2 : ZMod N) * invTwo N = 1 := two_mul_invTwo hN_odd
    have hunit2 : IsUnit (2 : ZMod N) := isUnit_iff_exists_inv.mpr ⟨invTwo N, h2_inv⟩
    obtain ⟨u2, hu2⟩ := hunit2
    have hinv_eq : (↑u2⁻¹ : ZMod N) = invTwo N := by
      calc (↑u2⁻¹ : ZMod N) = (↑u2⁻¹ : ZMod N) * ((2 : ZMod N) * invTwo N) := by rw [h2_inv, mul_one]
        _ = ((↑u2⁻¹ : ZMod N) * (u2 : ZMod N)) * invTwo N := by rw [← hu2]; ring
        _ = invTwo N := by rw [Units.inv_mul, one_mul]
    have hord_eq : orderOf (u2⁻¹) = orderOf (2 : ZMod N) := by
      rw [← hu2, orderOf_units, orderOf_inv]
    have hinj : Set.InjOn f (Finset.range (orderOf (2 : ZMod N))) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      rw [← hord_eq] at ha hb
      have hpow_eq : (invTwo N) ^ a = (invTwo N) ^ b := hy₀_unit.mul_right_cancel hab
      have hu_eq : (u2⁻¹) ^ a = (u2⁻¹) ^ b := by
        apply Units.ext
        simpa [Units.val_pow_eq_pow_val, hinv_eq] using hpow_eq
      have hle_eq : ∀ x y : ℕ, x ≤ y → y < orderOf (u2⁻¹) → (u2⁻¹) ^ x = (u2⁻¹) ^ y → x = y := by
        intro x y hxy hylt hxy_eq
        have h1 : (u2⁻¹) ^ (y - x) = 1 := by
          have hmul : (u2⁻¹) ^ x * (u2⁻¹) ^ (y - x) = (u2⁻¹) ^ x * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hxy, mul_one, hxy_eq]
          exact mul_left_cancel hmul
        have hdvd : orderOf (u2⁻¹) ∣ y - x := orderOf_dvd_of_pow_eq_one h1
        have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      rcases le_total a b with h1 | h2
      · exact hle_eq a b h1 hb hu_eq
      · exact (hle_eq b a h2 ha hu_eq.symm).symm
    have hsub : (Finset.range (orderOf (2 : ZMod N))).image f ⊆ syrSupp q (m' + 1) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
      exact hf_mem t
    calc orderOf (2 : ZMod N)
        = (Finset.range (orderOf (2 : ZMod N))).card := (Finset.card_range _).symm
      _ = ((Finset.range (orderOf (2 : ZMod N))).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (syrSupp q (m' + 1)).card := Finset.card_le_card hsub

/-- **Headline Theorem 2.1 (`lemma_support_card_linear_growth_all_odd`):**
For EVERY odd integer `q ≥ 3` (prime, prime power, or composite — including base-2 Wieferich primes!),
there exists `c > 0` such that `c * q ^ m ≤ (syrSupp q m).card` for every `m ≥ 1`. -/
theorem lemma_support_card_linear_growth_all_odd {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * (q : ℝ) ^ m ≤ ((syrSupp q m).card : ℝ) := by
  let D : ℕ := ∏ p ∈ q.primeFactors, p ^ (multiplicity p (2 ^ (orderOf (2 : ZMod p)) - 1))
  have hD_pos : 0 < D := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨(D : ℝ)⁻¹, by positivity, fun m hm => ?_⟩
  set d := orderOf (2 : ZMod (q ^ m))
  have h2unit : IsUnit (2 : ZMod (q ^ m)) :=
    isUnit_iff_exists_inv.mpr ⟨invTwo (q ^ m), two_mul_invTwo hq_odd.pow⟩
  obtain ⟨u2, hu2⟩ := h2unit
  have hd_pos : 0 < d := by
    dsimp only [d]
    rw [← hu2, orderOf_units]
    exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u2)
  have hpow1 : (2 : ZMod (q ^ m)) ^ d = 1 := pow_orderOf_eq_one _
  have hqm_dvd : q ^ m ∣ 2 ^ d - 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow1, sub_self]
  have h2d_ne : 2 ^ d - 1 ≠ 0 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
    omega
  -- Prove `q ^ m ∣ D * d` via prime factorizations
  have hqm_dvd_Dd : q ^ m ∣ D * d := by
    rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
    intro p
    by_cases hp : p ∈ q.primeFactors
    · have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      have hp_odd : Odd p := hq_odd.of_dvd_nat hp_dvd
      have hfac_eq : ∀ n : ℕ, n.factorization p = multiplicity p n := fun n =>
        Nat.factorization_def n hprime
      have hle_2d : (q ^ m).factorization p ≤ (2 ^ d - 1).factorization p :=
        (Nat.factorization_le_iff_dvd (by positivity) h2d_ne).mpr hqm_dvd p
      have hmult_le : multiplicity p (2 ^ d - 1) ≤
          multiplicity p (2 ^ (orderOf (2 : ZMod p)) - 1) + multiplicity p d :=
        multiplicity_two_pow_sub_one_le hprime hp_odd hd_pos
      have hpe_dvd_D : p ^ (multiplicity p (2 ^ (orderOf (2 : ZMod p)) - 1)) ∣ D :=
        Finset.dvd_prod_of_mem _ hp
      have he_le_D : multiplicity p (2 ^ (orderOf (2 : ZMod p)) - 1) ≤ D.factorization p := by
        have hpe_ne : p ^ (multiplicity p (2 ^ (orderOf (2 : ZMod p)) - 1)) ≠ 0 :=
          (pow_pos hprime.pos _).ne'
        have h1 := (Nat.factorization_le_iff_dvd hpe_ne hD_pos.ne').mpr hpe_dvd_D p
        rwa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hprime.factorization_self, mul_one] at h1
      rw [Nat.factorization_mul hD_pos.ne' hd_pos.ne', Finsupp.add_apply]
      rw [hfac_eq (2 ^ d - 1)] at hle_2d
      rw [hfac_eq d]
      omega
    · have h0 : (q ^ m).factorization p = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : q.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [this, mul_zero]
      rw [h0]; exact Nat.zero_le _
  have hqm_le : q ^ m ≤ D * d := Nat.le_of_dvd (by positivity) hqm_dvd_Dd
  have hd_le : d ≤ (syrSupp q m).card := orderOf_two_le_card_syrSupp hq_odd hm
  have hqm_le_R : (q : ℝ) ^ m ≤ (D : ℝ) * ((syrSupp q m).card : ℝ) := by
    have : q ^ m ≤ D * (syrSupp q m).card := le_trans hqm_le (Nat.mul_le_mul_left D hd_le)
    exact_mod_cast this
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  calc (D : ℝ)⁻¹ * (q : ℝ) ^ m
      ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ((syrSupp q m).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hqm_le_R (by positivity)
    _ = ((syrSupp q m).card : ℝ) := by field_simp [hDposR.ne']

/-- **Headline Theorem 2.2 (`theorem_box_dimension_D0_eq_one_all_odd`):**
For EVERY odd integer `q ≥ 3`, `D_0(μ_q) = dim_B(supp μ_q) = 1` unconditionally. -/
theorem theorem_box_dimension_D0_eq_one_all_odd {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    Tendsto
      (fun m : ℕ => Real.log ((syrSupp q m).card : ℝ) / ((m : ℝ) * Real.log (q : ℝ)))
      atTop (nhds 1) := by
  obtain ⟨c, hc, hlin⟩ := lemma_support_card_linear_growth_all_odd hq_odd hq3
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlo : Tendsto (fun m : ℕ => 1 + Real.log c / ((m : ℝ) * Real.log (q : ℝ))) atTop (nhds 1) := by
    simpa using (tendsto_const_div_mul_log hq3 (Real.log c)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩) (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlog := Real.log_le_log (by positivity) (hlin m hm)
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at hlog
    have hrew : 1 + Real.log c / ((m : ℝ) * Real.log (q : ℝ)) =
        (Real.log c + (m : ℝ) * Real.log (q : ℝ)) / ((m : ℝ) * Real.log (q : ℝ)) := by
      field_simp [hm_pos.ne', hlogq.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hlog (mul_pos hm_pos hlogq).le
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcard_le : ((syrSupp q m).card : ℝ) ≤ (q : ℝ) ^ m := by
      have h1 : (syrSupp q m).card ≤ Fintype.card (ZMod (q ^ m)) := Finset.card_le_univ _
      rw [ZMod.card] at h1
      exact_mod_cast h1
    have hcard_pos : (0 : ℝ) < ((syrSupp q m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (syrSupp_nonempty q m))
    have hlog := Real.log_le_log hcard_pos hcard_le
    rw [Real.log_pow] at hlog
    exact (div_le_one (mul_pos hm_pos hlogq)).mpr hlog

/-- Finite subadditivity of `t ↦ t ^ k` for `0 < k < 1` on nonnegative reals. -/
lemma rpow_sum_le_sum_rpow {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    (∑ x ∈ s, a x) ^ k ≤ ∑ x ∈ s, (a x) ^ k := by
  set S := ∑ x ∈ s, a x
  have hS0 : 0 ≤ S := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · rw [← hS_eq, Real.zero_rpow hk0.ne']
    exact Finset.sum_nonneg fun x hx => Real.rpow_nonneg (ha x hx) k
  · have hterm : ∀ x ∈ s, (a x / S) * S ^ k ≤ (a x) ^ k := by
      intro x hx
      have hax := ha x hx
      by_cases hax0 : a x = 0
      · rw [hax0, zero_div, zero_mul, Real.zero_rpow hk0.ne']
      · have hax_pos : 0 < a x := lt_of_le_of_ne hax (Ne.symm hax0)
        have hdiv_le1 : a x / S ≤ 1 := (div_le_one hS_pos).mpr (Finset.single_le_sum ha hx)
        have hdiv_pos : 0 < a x / S := div_pos hax_pos hS_pos
        have hrpow_ge : a x / S ≤ (a x / S) ^ k := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le1 hk1
        have hmul := mul_le_mul_of_nonneg_right hrpow_ge (Real.rpow_nonneg hS_pos.le k)
        rwa [Real.div_rpow hax hS_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos k).ne'] at hmul
    calc S ^ k = (S / S) * S ^ k := by rw [div_self hS_pos.ne', one_mul]
      _ = (∑ x ∈ s, a x / S) * S ^ k := by rw [← Finset.sum_div]
      _ = ∑ x ∈ s, (a x / S) * S ^ k := Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ s, (a x) ^ k := Finset.sum_le_sum hterm

/-- Countable subadditivity `(∑' u, f u) ^ k ≤ ∑' u, (f u) ^ k` for `0 < k < 1` and `f ≥ 0`. -/
private lemma rpow_tsum_le_tsum_rpow {ι : Type*} (f : ι → ℝ) (hf0 : ∀ u, 0 ≤ f u)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hs1 : Summable f) (hsk : Summable (fun u => (f u) ^ k)) :
    (∑' u, f u) ^ k ≤ ∑' u, (f u) ^ k := by
  have htend : Tendsto (fun F : Finset ι => (∑ u ∈ F, f u) ^ k) atTop (nhds ((∑' u, f u) ^ k)) :=
    ((Real.continuous_rpow_const hk0.le).tendsto _).comp hs1.hasSum
  refine le_of_tendsto htend (Eventually.of_forall fun F => ?_)
  exact le_trans (rpow_sum_le_sum_rpow F f (fun u _ => hf0 u) hk0 hk1)
    (hsk.sum_le_tsum F fun u _ => Real.rpow_nonneg (hf0 u) k)

/-- **Headline Theorem 2.3 (`lemma_subadditive_Zk_upper_bound`):**
For EVERY odd `q ≥ 3`, EVERY `m ≥ 1`, and EVERY real `k ∈ (0, 1)`,
`syrPartitionZ q m k ≤ (((2 : ℝ) ^ k - 1) ^ m)⁻¹`. -/
theorem lemma_subadditive_Zk_upper_bound {q m : ℕ} [NeZero q]
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    syrPartitionZ q m k ≤ (((2 : ℝ) ^ k - 1) ^ m)⁻¹ := by
  have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := by
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk0
  set t : ℝ := (2 : ℝ) ^ (1 - k)
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t < 2 := by
    dsimp only [t]
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : 1 - k < 1)
  have hrpow_w : ∀ u : Fin m → ℕ+, (pnatWordWeight u) ^ k = pnatWordWeight u * t ^ (wordTotalSum u) := by
    intro u
    unfold pnatWordWeight
    dsimp only [t]
    have h2inv : (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    rw [h2inv, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 - k)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hsum_all : Summable (fun u : Fin m → ℕ+ => (pnatWordWeight u) ^ k) := by
    simp_rw [hrpow_w]; exact summable_pnatWordWeight_mul_pow ht0 ht2
  have hsum_val : ∑' u : Fin m → ℕ+, (pnatWordWeight u) ^ k = (((2 : ℝ) ^ k - 1) ^ m)⁻¹ := by
    simp_rw [hrpow_w]
    rw [pnatWordWeight_mgf ht0 ht2]
    have hfrac : t / (2 - t) = ((2 : ℝ) ^ k - 1)⁻¹ := by
      dsimp only [t]
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by linarith
      have h2k1_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
      have h21k : (2 : ℝ) ^ (1 - k) = 2 / (2 : ℝ) ^ k := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [h21k]
      field_simp [h2k_ne, h2k1_ne]
    rw [hfrac, inv_pow]
  have hterm_y : ∀ y : ZMod (q ^ m),
      (syrDist q m y) ^ k ≤ ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = y then (pnatWordWeight u) ^ k else 0 := by
    intro y
    rw [syrDist_apply]
    have hs_y : Summable (fun u : Fin m → ℕ+ => if wordResidue q (q ^ m) u = y then (pnatWordWeight u) ^ k else 0) :=
      Summable.of_nonneg_of_le
        (fun u => by split_ifs; exact Real.rpow_nonneg (pnatWordWeight_nonneg u) k; exact le_rfl)
        (fun u => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (pnatWordWeight_nonneg u) k)
        hsum_all
    have hrpow_ite : ∀ u : Fin m → ℕ+,
        (if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0) ^ k =
        if wordResidue q (q ^ m) u = y then (pnatWordWeight u) ^ k else 0 := by
      intro u; split_ifs; rfl; exact Real.zero_rpow hk0.ne'
    have hsub := rpow_tsum_le_tsum_rpow
      (fun u => if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0)
      (fun u => by split_ifs; exact pnatWordWeight_nonneg u; exact le_rfl)
      hk0 hk1.le (summable_pnatWordWeight_ite m _) (by simp_rw [hrpow_ite]; exact hs_y)
    simpa only [hrpow_ite] using hsub
  have hs_y_all : ∀ y : ZMod (q ^ m),
      Summable (fun u : Fin m → ℕ+ => if wordResidue q (q ^ m) u = y then (pnatWordWeight u) ^ k else 0) := fun y =>
    Summable.of_nonneg_of_le
      (fun u => by split_ifs; exact Real.rpow_nonneg (pnatWordWeight_nonneg u) k; exact le_rfl)
      (fun u => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (pnatWordWeight_nonneg u) k)
      hsum_all
  calc syrPartitionZ q m k
      = ∑ y : ZMod (q ^ m), (syrDist q m y) ^ k := syrPartitionZ_eq_momentZ_of_pos q m hk0
    _ ≤ ∑ y : ZMod (q ^ m), ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = y then (pnatWordWeight u) ^ k else 0 :=
        Finset.sum_le_sum fun y _ => hterm_y y
    _ = ∑' u : Fin m → ℕ+, ∑ y : ZMod (q ^ m), if wordResidue q (q ^ m) u = y then (pnatWordWeight u) ^ k else 0 :=
        (Summable.tsum_finsetSum fun y _ => hs_y_all y).symm
    _ = ∑' u : Fin m → ℕ+, (pnatWordWeight u) ^ k := by
        refine tsum_congr fun u => ?_
        rw [Finset.sum_eq_single (wordResidue q (q ^ m) u)]
        · simp
        · intro y _ hne; exact ite_eq_right (Ne.symm hne)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    _ = (((2 : ℝ) ^ k - 1) ^ m)⁻¹ := hsum_val

/-- Valley-explosion slope lower bound `α_crit_lb(q, k₀) = (1 + log(2^k₀ - 1) / log q) / k₀`. -/
noncomputable def alphaCritLB (q : ℕ) (k₀ : ℝ) : ℝ :=
  (1 + Real.log ((2 : ℝ) ^ k₀ - 1) / Real.log (q : ℝ)) / k₀

/-- Elementary witness `k₀ = 4 / 5 ∈ (0, 1)` gives `1 < alphaCritLB q (4 / 5)` for ALL `q ≥ 5`. -/
lemma exists_k0_alphaCritLB_gt_one {q : ℕ} (hq5 : 5 ≤ q) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ k₀ < 1 ∧ 1 < alphaCritLB q k₀ := by
  refine ⟨4 / 5, by norm_num, by norm_num, ?_⟩
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  -- `(174/100)^5 < 16 = 2^4` implies `174/100 < 2^(4/5)`
  have h2_lb : (174 / 100 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) := by
    have hpow : ((174 / 100 : ℝ) ^ (5 : ℕ)) < ((2 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (4 / 5 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 5
    linarith
  -- `(137/100)^5 < 5 ≤ q` implies `137/100 < q^(1/5)`
  have hq_lb : (137 / 100 : ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := by
    have hpow : ((137 / 100 : ℝ) ^ (5 : ℕ)) < ((q : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 5 : ℝ)), ← Real.rpow_mul (by linarith)]
      have h1 : (1 / 5 : ℝ) * (5 : ℕ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
      have : (137 / 100 : ℝ) ^ (5 : ℕ) < 5 := by norm_num
      linarith
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 5
    linarith
  have hprod_gt1 : (1 : ℝ) < ((2 : ℝ) ^ (4 / 5 : ℝ) - 1) * (q : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 : (74 / 100 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) - 1 := by linarith
    nlinarith
  have hlog_pos : 0 < Real.log (((2 : ℝ) ^ (4 / 5 : ℝ) - 1) * (q : ℝ) ^ (1 / 5 : ℝ)) :=
    Real.log_pos hprod_gt1
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at hlog_pos
  unfold alphaCritLB
  rw [one_lt_div (by norm_num)]
  have hdiv : (1 : ℝ) / 5 * Real.log (q : ℝ) + Real.log ((2 : ℝ) ^ (4 / 5 : ℝ) - 1) > 0 := by linarith
  have hdiv2 : (0 : ℝ) < (1 / 5 * Real.log (q : ℝ) + Real.log ((2 : ℝ) ^ (4 / 5 : ℝ) - 1)) / Real.log (q : ℝ) :=
    div_pos hdiv hlogq
  have hrew : (1 / 5 * Real.log (q : ℝ) + Real.log ((2 : ℝ) ^ (4 / 5 : ℝ) - 1)) / Real.log (q : ℝ) =
      1 / 5 + Real.log ((2 : ℝ) ^ (4 / 5 : ℝ) - 1) / Real.log (q : ℝ) := by
    field_simp [hlogq.ne']
  linarith

/-- Hölder convexity anchoring `k < 0` to `k = 0` and `k₀ > 0`:
`N_m ^ (k₀ - k) ≤ Z_m(k) ^ k₀ * Z_m(k₀) ^ (-k)`. -/
private lemma syrPartitionZ_holder_neg (q m : ℕ) [NeZero q] {k k₀ : ℝ}
    (hk : k < 0) (hk₀ : 0 < k₀) :
    ((syrSupp q m).card : ℝ) ≤
      (syrPartitionZ q m k) ^ (k₀ / (k₀ - k)) * (syrPartitionZ q m k₀) ^ ((-k) / (k₀ - k)) := by
  set S := syrSupp q m
  set θ : ℝ := k₀ / (k₀ - k)
  set p : ℝ := (k₀ - k) / k₀
  set r : ℝ := (k₀ - k) / (-k)
  have hkk : 0 < k₀ - k := by linarith
  have hp1 : 1 < p := by dsimp only [p]; rw [one_lt_div hk₀]; linarith
  have hconj : p.HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    dsimp only [p, r]
    have hnk : -k ≠ 0 := by linarith
    field_simp [hk₀.ne', hnk, hkk.ne']
    ring
  have hhold := Real.inner_le_Lp_mul_Lq S
    (fun y => (syrDist q m y) ^ (k * θ))
    (fun y => (syrDist q m y) ^ (k₀ * (1 - θ))) hconj
  have hlhs : ∑ y ∈ S, (syrDist q m y) ^ (k * θ) * (syrDist q m y) ^ (k₀ * (1 - θ)) = (S.card : ℝ) := by
    have hterm : ∀ y ∈ S, (syrDist q m y) ^ (k * θ) * (syrDist q m y) ^ (k₀ * (1 - θ)) = 1 := by
      intro y hy
      have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
      rw [← Real.rpow_add hy_pos]
      have hexp : k * θ + k₀ * (1 - θ) = 0 := by
        dsimp only [θ]; field_simp [hkk.ne']; ring
      rw [hexp, Real.rpow_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrhs1 : ∑ y ∈ S, |(syrDist q m y) ^ (k * θ)| ^ p = syrPartitionZ q m k := by
    unfold syrPartitionZ
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
    rw [abs_of_pos (Real.rpow_pos_of_pos hy_pos _), ← Real.rpow_mul hy_pos.le]
    have hexp : k * θ * p = k := by dsimp only [θ, p]; field_simp [hk₀.ne', hkk.ne']
    rw [hexp]
  have hrhs2 : ∑ y ∈ S, |(syrDist q m y) ^ (k₀ * (1 - θ))| ^ r = syrPartitionZ q m k₀ := by
    unfold syrPartitionZ
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_pos : 0 < syrDist q m y := (Finset.mem_filter.mp hy).2
    rw [abs_of_pos (Real.rpow_pos_of_pos hy_pos _), ← Real.rpow_mul hy_pos.le]
    have hexp : k₀ * (1 - θ) * r = k₀ := by
      dsimp only [θ, r]
      have hk_ne : k ≠ 0 := hk.ne
      field_simp [hkk.ne', hk_ne]; ring
    rw [hexp]
  rw [hlhs, hrhs1, hrhs2] at hhold
  have h1p : 1 / p = k₀ / (k₀ - k) := by dsimp only [p]; rw [one_div_div]
  have h1r : 1 / r = (-k) / (k₀ - k) := by dsimp only [r]; rw [one_div_div]
  rwa [h1p, h1r] at hhold

/-- **Headline Theorem 2.4 (`theorem_valley_explosion_all_odd_ge_5`):**
For EVERY odd integer `q ≥ 5` (prime power OR composite):
1. There exists `k₀ ∈ (0, 1)` with `alphaCritLB q k₀ > 1`;
2. For every `k₀ ∈ (0, 1)` and every `k < 0`, eventually in `m`,
   `1 - alphaCritLB q k₀ * k - ε ≤ syrPressure q m k` and
   `(1 - alphaCritLB q k₀ * k) / (1 - k) - ε ≤ syrRenyiD q m k`;
3. For every `k₀ ∈ (0, 1)`, eventually in `m`,
   `alphaCritLB q k₀ - ε ≤ -Real.log (syrMin q m) / (m * Real.log q)` (exponentially thin valleys!). -/
theorem theorem_valley_explosion_all_odd_ge_5 {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    (∃ k₀ : ℝ, 0 < k₀ ∧ k₀ < 1 ∧ 1 < alphaCritLB q k₀) ∧
    (∀ k₀ : ℝ, 0 < k₀ → k₀ < 1 → ∀ k : ℝ, k < 0 → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ m : ℕ in atTop, 1 - alphaCritLB q k₀ * k - ε ≤ syrPressure q m k) ∧
      (∀ᶠ m : ℕ in atTop, (1 - alphaCritLB q k₀ * k) / (1 - k) - ε ≤ syrRenyiD q m k)) ∧
    (∀ k₀ : ℝ, 0 < k₀ → k₀ < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, alphaCritLB q k₀ - ε ≤ -Real.log (syrMin q m) / ((m : ℝ) * Real.log (q : ℝ))) := by
  have hq3 : 3 ≤ q := by omega
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  obtain ⟨c, hc, hlin⟩ := lemma_support_card_linear_growth_all_odd hq_odd hq3
  refine ⟨exists_k0_alphaCritLB_gt_one hq5, ?_, ?_⟩
  · intro k₀ hk₀0 hk₀1 k hk ε hε
    have h2k_pos : 0 < (2 : ℝ) ^ k₀ - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ k₀ := by
        simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk₀0
      linarith
    have h1k : 0 < 1 - k := by linarith
    have hkk : 0 < k₀ - k := by linarith
    have hpress_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
        1 - alphaCritLB q k₀ * k - δ ≤ syrPressure q m k := by
      intro δ hδ
      have herr_t := tendsto_const_div_mul_log hq3 (((k₀ - k) / k₀) * Real.log c)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_t) δ hδ
      refine eventually_atTop.mpr ⟨max N 1, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hclose := hN m (le_trans (le_max_left _ _) hm)
      rw [Real.dist_eq, sub_zero, abs_lt] at hclose
      have hhold := syrPartitionZ_holder_neg q m hk hk₀0
      have hcard_pos : (0 : ℝ) < ((syrSupp q m).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (syrSupp_nonempty q m))
      have hlog_hold := Real.log_le_log hcard_pos hhold
      rw [Real.log_mul (Real.rpow_pos_of_pos (syrPartitionZ_pos q m k) _).ne'
            (Real.rpow_pos_of_pos (syrPartitionZ_pos q m k₀) _).ne',
          Real.log_rpow (syrPartitionZ_pos q m k),
          Real.log_rpow (syrPartitionZ_pos q m k₀)] at hlog_hold
      have hlog_card : Real.log c + (m : ℝ) * Real.log (q : ℝ) ≤ Real.log ((syrSupp q m).card : ℝ) := by
        have h := Real.log_le_log (by positivity) (hlin m hm1)
        rwa [Real.log_mul hc.ne' (by positivity), Real.log_pow] at h
      have hlog_Zk0 : Real.log (syrPartitionZ q m k₀) ≤ -((m : ℝ) * Real.log ((2 : ℝ) ^ k₀ - 1)) := by
        have h := Real.log_le_log (syrPartitionZ_pos q m k₀) (lemma_subadditive_Zk_upper_bound (q := q) (m := m) hk₀0 hk₀1)
        rwa [Real.log_inv, Real.log_pow] at h
      have hmul := mul_le_mul_of_nonneg_left hlog_hold (by positivity : 0 ≤ (k₀ - k) / k₀)
      have hZ_log_lb : ((k₀ - k) / k₀) * (Real.log c + (m : ℝ) * Real.log (q : ℝ)) +
          ((-k) / k₀) * ((m : ℝ) * Real.log ((2 : ℝ) ^ k₀ - 1)) ≤ Real.log (syrPartitionZ q m k) := by
        have h1 : (k₀ - k) / k₀ * (k₀ / (k₀ - k) * Real.log (syrPartitionZ q m k)) =
            Real.log (syrPartitionZ q m k) := by field_simp [hk₀0.ne', hkk.ne']
        have h2 : (k₀ - k) / k₀ * ((-k) / (k₀ - k) * Real.log (syrPartitionZ q m k₀)) =
            ((-k) / k₀) * Real.log (syrPartitionZ q m k₀) := by field_simp [hk₀0.ne', hkk.ne']
        rw [mul_add, h1, h2] at hmul
        have h3 : ((k₀ - k) / k₀) * (Real.log c + (m : ℝ) * Real.log (q : ℝ)) ≤
            ((k₀ - k) / k₀) * Real.log ((syrSupp q m).card : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_card (by positivity)
        have h4 : ((-k) / k₀) * Real.log (syrPartitionZ q m k₀) ≤
            ((-k) / k₀) * (-((m : ℝ) * Real.log ((2 : ℝ) ^ k₀ - 1))) :=
          mul_le_mul_of_nonneg_left hlog_Zk0 (div_nonneg (by linarith) hk₀0.le)
        linarith
      have hdiv := div_le_div_of_nonneg_right hZ_log_lb (mul_pos hm_pos hlogq).le
      have hrew : (((k₀ - k) / k₀) * (Real.log c + (m : ℝ) * Real.log (q : ℝ)) +
            ((-k) / k₀) * ((m : ℝ) * Real.log ((2 : ℝ) ^ k₀ - 1))) / ((m : ℝ) * Real.log (q : ℝ)) =
          1 - alphaCritLB q k₀ * k + (((k₀ - k) / k₀) * Real.log c) / ((m : ℝ) * Real.log (q : ℝ)) := by
        unfold alphaCritLB
        field_simp [hm_pos.ne', hlogq.ne', hk₀0.ne']
        ring
      unfold syrPressure
      rw [hrew] at hdiv
      linarith
    refine ⟨hpress_ev ε hε, ?_⟩
    filter_upwards [hpress_ev (ε * (1 - k)) (mul_pos hε h1k)] with m hm
    unfold syrRenyiD
    have hdiv := div_le_div_of_nonneg_right hm h1k.le
    have hrew : (1 - alphaCritLB q k₀ * k - ε * (1 - k)) / (1 - k) =
        (1 - alphaCritLB q k₀ * k) / (1 - k) - ε := by
      field_simp [h1k.ne']
    rwa [hrew] at hdiv
  · intro k₀ hk₀0 hk₀1 ε hε
    have h2k_pos : 0 < (2 : ℝ) ^ k₀ - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ k₀ := by
        simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk₀0
      linarith
    have herr_t := tendsto_const_div_mul_log hq3 (Real.log c / k₀)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_t) ε hε
    refine eventually_atTop.mpr ⟨max N 1, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hclose := hN m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_lt] at hclose
    have hchain : c * (q : ℝ) ^ m * (syrMin q m) ^ k₀ ≤ (((2 : ℝ) ^ k₀ - 1) ^ m)⁻¹ := by
      have h1 : ((syrSupp q m).card : ℝ) * (syrMin q m) ^ k₀ ≤ syrPartitionZ q m k₀ := by
        calc ((syrSupp q m).card : ℝ) * (syrMin q m) ^ k₀
            = ∑ _y ∈ syrSupp q m, (syrMin q m) ^ k₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ syrSupp q m, (syrDist q m y) ^ k₀ :=
              Finset.sum_le_sum fun y hy => Real.rpow_le_rpow (syrMin_pos q m).le (syrMin_le q m hy) hk₀0.le
      exact le_trans (mul_le_mul_of_nonneg_right (hlin m hm1) (Real.rpow_nonneg (syrMin_pos q m).le k₀))
        (le_trans h1 (lemma_subadditive_Zk_upper_bound hk₀0 hk₀1))
    have hmin_pos := syrMin_pos q m
    have hlog := Real.log_le_log (by positivity) hchain
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (syrMin_pos q m) k₀).ne',
        Real.log_mul hc.ne' (by positivity), Real.log_pow,
        Real.log_rpow (syrMin_pos q m), Real.log_inv, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right (show Real.log c + (m : ℝ) * Real.log (q : ℝ) +
        (m : ℝ) * Real.log ((2 : ℝ) ^ k₀ - 1) ≤ k₀ * (-Real.log (syrMin q m)) by linarith)
      (mul_pos hk₀0 (mul_pos hm_pos hlogq)).le
    have hlhs_rew : (Real.log c + (m : ℝ) * Real.log (q : ℝ) + (m : ℝ) * Real.log ((2 : ℝ) ^ k₀ - 1)) /
        (k₀ * ((m : ℝ) * Real.log (q : ℝ))) =
        alphaCritLB q k₀ + (Real.log c / k₀) / ((m : ℝ) * Real.log (q : ℝ)) := by
      unfold alphaCritLB
      field_simp [hk₀0.ne', hm_pos.ne', hlogq.ne']; ring
    have hrhs_rew : (k₀ * (-Real.log (syrMin q m))) / (k₀ * ((m : ℝ) * Real.log (q : ℝ))) =
        -Real.log (syrMin q m) / ((m : ℝ) * Real.log (q : ℝ)) := by
      field_simp [hk₀0.ne', hm_pos.ne', hlogq.ne']
    rw [hlhs_rew, hrhs_rew] at hdiv
    linarith

/-- **Headline Theorem 2.5 (`corollary_no_uniform_unit_atom_floor_all_odd_ge_5`):**
For EVERY odd integer `q ≥ 5` (prime power or composite), there is NO uniform lower floor
`β > 0` on `(q : ℝ) ^ m * syrDist q m y` over `y ∈ syrSupp q m` (nor over units `Nat.Coprime y.val q`). -/
theorem corollary_no_uniform_unit_atom_floor_all_odd_ge_5 {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    (¬ ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m → ∀ y ∈ syrSupp q m, β ≤ (q : ℝ) ^ m * syrDist q m y) ∧
    (¬ ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (q ^ m), Nat.Coprime y.val q →
      β ≤ (q : ℝ) ^ m * syrDist q m y) := by
  have hno_supp : ¬ ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m → ∀ y ∈ syrSupp q m, β ≤ (q : ℝ) ^ m * syrDist q m y := by
    rintro ⟨β, hβ, hfloor⟩
    have hq3 : 3 ≤ q := by omega
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    obtain ⟨⟨k₀, hk₀0, hk₀1, hα_gt1⟩, _, hmin_ev⟩ := theorem_valley_explosion_all_odd_ge_5 hq_odd hq5
    set ε : ℝ := (alphaCritLB q k₀ - 1) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev1 := hmin_ev k₀ hk₀0 hk₀1 ε hε
    have herr := tendsto_const_div_mul_log hq3 (-Real.log β)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr) ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev1
    set m := max (max M N) 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlb := hM m (le_trans (le_max_left _ _) (le_max_left _ _))
    have hclose := hN m (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_lt] at hclose
    have hmin_ge : β * ((q : ℝ) ^ m)⁻¹ ≤ syrMin q m := by
      unfold syrMin
      rw [Finset.le_inf'_iff]
      intro y hy
      have h1 := hfloor m hm1 y hy
      have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
      calc β * ((q : ℝ) ^ m)⁻¹ ≤ ((q : ℝ) ^ m * syrDist q m y) * ((q : ℝ) ^ m)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = syrDist q m y := by field_simp [hqm_pos.ne']
    have hlog := Real.log_le_log (by positivity) hmin_ge
    rw [Real.log_mul hβ.ne' (by positivity), Real.log_inv, Real.log_pow] at hlog
    have hub : -Real.log (syrMin q m) / ((m : ℝ) * Real.log (q : ℝ)) ≤
        1 + (-Real.log β) / ((m : ℝ) * Real.log (q : ℝ)) := by
      have hrew : 1 + (-Real.log β) / ((m : ℝ) * Real.log (q : ℝ)) =
          ((m : ℝ) * Real.log (q : ℝ) - Real.log β) / ((m : ℝ) * Real.log (q : ℝ)) := by
        field_simp [hm_pos.ne', hlogq.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hm_pos hlogq).le
    dsimp only [ε] at hlb hclose
    linarith
  refine ⟨hno_supp, fun h => hno_supp ?_⟩
  obtain ⟨β, hβ, hf⟩ := h
  exact ⟨β, hβ, fun m hm y hy => hf m hm y (coprime_of_mem_syrSupp hq_odd hm hy)⟩

/-! ## Section 3: Unconditional `dim_F(μ_q) = 0` & Refutation of `TaoProp114` for ALL Odd `q ≥ 5` -/

/-- Additive complex character `eReal x = exp(2π i x)` (reusing `Wave 250`'s definition). -/
noncomputable abbrev eReal := Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal

/-- Level-`m` `q`-adic additive character on `ZMod (q ^ m)`. -/
noncomputable def eQ (q m : ℕ) (x : ZMod (q ^ m)) : ℂ :=
  eReal ((x.val : ℝ) / (q : ℝ) ^ m)

/-- Level-`m` `q`-adic Syracuse Fourier transform on `ZMod (q ^ m)`. -/
noncomputable def syrHat (q m : ℕ) [NeZero q] (ξ : ZMod (q ^ m)) : ℂ :=
  ∑ y : ZMod (q ^ m),
    (syrDist q m y : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((q : ℝ) ^ m : ℂ))

private lemma eQ_natCast {q m : ℕ} [NeZero q] (n : ℕ) :
    eQ q m (n : ZMod (q ^ m)) = eReal ((n : ℝ) / (q : ℝ) ^ m) := by
  unfold eQ
  rw [ZMod.val_natCast]
  set k : ℕ := n / q ^ m
  set r : ℕ := n % q ^ m
  have hnat : n = r + q ^ m * k := (Nat.mod_add_div n (q ^ m)).symm
  have hreal : (n : ℝ) = (r : ℝ) + (q : ℝ) ^ m * (k : ℝ) := by exact_mod_cast hnat
  have hqne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hdiv : (n : ℝ) / (q : ℝ) ^ m = (r : ℝ) / (q : ℝ) ^ m + ((k : ℤ) : ℝ) := by
    rw [hreal, Int.cast_natCast]; field_simp [hqne]
  rw [hdiv]
  exact (Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal_add_int ((r : ℝ) / (q : ℝ) ^ m) k).symm

private lemma eQ_intCast {q m : ℕ} [NeZero q] (z : ℤ) :
    eQ q m (z : ZMod (q ^ m)) = eReal ((z : ℝ) / (q : ℝ) ^ m) := by
  have hqm_pos : 0 < q ^ m := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) m
  set k : ℤ := z / (q ^ m : ℕ)
  set r : ℤ := z % (q ^ m : ℕ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg z (by exact_mod_cast hqm_pos.ne')
  have hz_eq : z = r + (q ^ m : ℕ) * k := (Int.emod_add_mul_ediv z (q ^ m : ℕ)).symm
  have hcast : (z : ZMod (q ^ m)) = (r.toNat : ZMod (q ^ m)) := by
    have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
    conv_lhs => rw [hz_eq, ← hr_eq]
    rw [Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  rw [hcast, eQ_natCast]
  have hqne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hreal : (z : ℝ) = (r.toNat : ℝ) + (q : ℝ) ^ m * (k : ℝ) := by
    have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
    have hz' : z = (r.toNat : ℤ) + (q ^ m : ℕ) * k := by rw [hr_eq]; exact hz_eq
    exact_mod_cast hz'
  have hdiv : (z : ℝ) / (q : ℝ) ^ m = (r.toNat : ℝ) / (q : ℝ) ^ m + (k : ℝ) := by
    rw [hreal]; field_simp [hqne]
  rw [hdiv]
  exact (Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal_add_int ((r.toNat : ℝ) / (q : ℝ) ^ m) k).symm

private lemma eQ_mul_eq {q m : ℕ} [NeZero q] (ξ y : ZMod (q ^ m)) :
    Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((q : ℝ) ^ m : ℂ)) =
      eQ q m (ξ * y) := by
  have h1 : ((ξ.val * y.val : ℕ) : ZMod (q ^ m)) = ξ * y := by push_cast; simp
  rw [← h1, eQ_natCast]
  unfold eReal Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
  congr 1; push_cast; ring

private lemma syrHat_eq_sum_eQ {q m : ℕ} [NeZero q] (ξ : ZMod (q ^ m)) :
    syrHat q m ξ = ∑ y : ZMod (q ^ m), (syrDist q m y : ℂ) * eQ q m (ξ * y) := by
  unfold syrHat
  exact Finset.sum_congr rfl fun y _ => by rw [eQ_mul_eq]

private lemma syrHat_zero (q m : ℕ) [NeZero q] : syrHat q m 0 = 1 := by
  rw [syrHat_eq_sum_eQ]
  have hterm : ∀ y : ZMod (q ^ m), (syrDist q m y : ℂ) * eQ q m (0 * y) = (syrDist q m y : ℂ) := fun y => by
    rw [zero_mul]
    unfold eQ
    simp [Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal_zero]
  simp_rw [hterm, ← Complex.ofReal_sum, (syrDist q m).sum_eq_one, Complex.ofReal_one]

private lemma syrHat_neg {q m : ℕ} [NeZero q] (ξ : ZMod (q ^ m)) :
    syrHat q m (-ξ) = starRingEnd ℂ (syrHat q m ξ) := by
  rw [syrHat_eq_sum_eQ, syrHat_eq_sum_eQ, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have h1 : (-ξ) * y = (((-(ξ.val * y.val : ℤ)) : ℤ) : ZMod (q ^ m)) := by
    push_cast; simp
  rw [h1, eQ_intCast]
  have h2 : ξ * y = ((ξ.val * y.val : ℕ) : ZMod (q ^ m)) := by push_cast; simp
  rw [h2, eQ_natCast, Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.star_eReal]
  congr 1; push_cast; ring

private lemma syrHat_eq_tsum {q m : ℕ} [NeZero q] (ξ : ZMod (q ^ m)) :
    syrHat q m ξ = ∑' u : Fin m → ℕ+, (pnatWordWeight u : ℂ) * eQ q m (ξ * wordResidue q (q ^ m) u) := by
  rw [syrHat_eq_sum_eQ]
  have hsumm_y : ∀ y : ZMod (q ^ m),
      Summable (fun u : Fin m → ℕ+ =>
        ((if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0 : ℝ) : ℂ) * eQ q m (ξ * y)) := fun y =>
    (Complex.ofRealCLM.summable (summable_pnatWordWeight_ite m _)).mul_right _
  have hterm : ∀ y : ZMod (q ^ m),
      (syrDist q m y : ℂ) * eQ q m (ξ * y) =
        ∑' u : Fin m → ℕ+, ((if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0 : ℝ) : ℂ) *
          eQ q m (ξ * y) := by
    intro y
    rw [syrDist_apply, Complex.ofReal_tsum, ← tsum_mul_right]
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum fun y _ => hsumm_y y]
  refine tsum_congr fun u => ?_
  rw [Finset.sum_eq_single (wordResidue q (q ^ m) u)]
  · simp
  · intro y _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Projection invariance of `syrHat`: scaling frequency by `q ^ v` reduces level from `m` to `m - v`. -/
private lemma syrHat_mul_pow_eq {q m v : ℕ} [NeZero q] (hq_odd : Odd q) (hv : v ≤ m) (a : ℕ) :
    syrHat q m (((q ^ v * a : ℕ) : ZMod (q ^ m))) =
      syrHat q (m - v) ((a : ZMod (q ^ (m - v)))) := by
  rw [syrHat_eq_sum_eQ, syrHat_eq_sum_eQ]
  have hle : m - v ≤ m := Nat.sub_le m v
  have hproj := projDist_syrDist hq_odd hle
  rw [← hproj]
  have hreal_eq : ∀ y : ZMod (q ^ m),
      eQ q m (((q ^ v * a : ℕ) : ZMod (q ^ m)) * y) =
        eQ q (m - v) ((a : ZMod (q ^ (m - v))) * projHom q hle y) := by
    intro y
    have h1 : ((q ^ v * a : ℕ) : ZMod (q ^ m)) * y = ((q ^ v * a * y.val : ℕ) : ZMod (q ^ m)) := by
      push_cast; simp
    have h2 : (a : ZMod (q ^ (m - v))) * projHom q hle y = ((a * y.val : ℕ) : ZMod (q ^ (m - v))) := by
      have hp : projHom q hle y = (y.val : ZMod (q ^ (m - v))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        rw [map_natCast]
      rw [hp]; push_cast; rfl
    rw [h1, eQ_natCast, h2, eQ_natCast]
    congr 1
    have hpow : (q : ℝ) ^ m = (q : ℝ) ^ v * (q : ℝ) ^ (m - v) := by
      rw [← pow_add, Nat.add_sub_of_le hv]
    have hqv : (q : ℝ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr (NeZero.ne q))
    push_cast
    rw [hpow]
    field_simp [hqv]
  simp_rw [hreal_eq]
  -- Change of variables via `projDist q hle (syrDist q m) = mapDist (projHom q hle) (syrDist q m)`
  have hmap : ∀ z : ZMod (q ^ (m - v)),
      (projDist q hle (syrDist q m) z : ℂ) =
        ∑ y : ZMod (q ^ m), if projHom q hle y = z then (syrDist q m y : ℂ) else 0 := fun z => by
    change ((∑ y : ZMod (q ^ m), if projHom q hle y = z then syrDist q m y else 0 : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  conv_rhs =>
    arg 2; ext z; rw [hmap z, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (projHom q hle y)]
  · simp
  · intro z _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-! ### Nonnegative Fejér Kernel `fejerK` -/

/-- Exact nonnegative Fejér kernel `K_R(x) = (1 / R) * ‖∑_{j < R} eReal(j x)‖^2`. -/
private noncomputable def fejerK (R : ℕ) (x : ℝ) : ℝ :=
  ((R : ℝ)⁻¹) * ‖∑ j ∈ Finset.range R, eReal ((j : ℝ) * x)‖ ^ 2

private lemma fejerK_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerK R x := by
  unfold fejerK; positivity

private lemma fejerK_add_int (R : ℕ) (x : ℝ) (k : ℤ) : fejerK R (x + k) = fejerK R x := by
  unfold fejerK
  have hsum : ∑ j ∈ Finset.range R, eReal ((j : ℝ) * (x + (k : ℝ))) =
      ∑ j ∈ Finset.range R, eReal ((j : ℝ) * x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (j : ℝ) * (x + (k : ℝ)) = (j : ℝ) * x + (((j : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
    rw [h]
    exact Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal_add_int ((j : ℝ) * x) ((j : ℤ) * k)
  rw [hsum]

/-- Exact Fourier expansion of `fejerK`:
`fejerK R x = ∑ c ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ), (1 - |c| / R) * (eReal (c * x)).re`. -/
private lemma fejerK_eq_sum_cos {R : ℕ} (hR : 1 ≤ R) (x : ℝ) :
    fejerK R x = ∑ c ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
      (1 - (|c| : ℝ) / (R : ℝ)) * (eReal ((c : ℝ) * x)).re := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set S : ℂ := ∑ j ∈ Finset.range R, eReal ((j : ℝ) * x)
  have hnorm_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre_sq : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [← hnorm_sq, Complex.ofReal_re]
  have hprod : (S * starRingEnd ℂ S).re =
      ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R, (eReal ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * x)).re := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.star_eReal,
        ← Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal_add]
    congr 2; push_cast; ring
  -- Group pairs `(j, k) ∈ [0, R)^2` by `c = (j : ℤ) - (k : ℤ) ∈ (-R, R)`
  have hgroup : (∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R,
        (eReal ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * x)).re) =
      ∑ c ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
        (((R : ℤ) - |c| : ℤ) : ℝ) * (eReal ((c : ℝ) * x)).re := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ (Finset.range R) ×ˢ (Finset.range R),
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ) := by
      rintro ⟨j, k⟩ hjk
      simp only [Finset.mem_product, Finset.mem_range] at hjk
      simp only [Finset.mem_Ioo]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hconst : ∀ p ∈ ((Finset.range R) ×ˢ (Finset.range R)).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = c),
        (eReal ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x)).re = (eReal ((c : ℝ) * x)).re := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp only [Finset.mem_Ioo] at hc
    have hcard_eq : (((Finset.range R) ×ˢ (Finset.range R)).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = c)).card =
        R - c.natAbs := by
      by_cases hc0 : 0 ≤ c
      · set a : ℕ := c.toNat
        have ha : (a : ℤ) = c := Int.toNat_of_nonneg hc0
        have ha_abs : c.natAbs = a := by omega
        have hbij : ((Finset.range R) ×ˢ (Finset.range R)).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = c) =
            (Finset.range (R - a)).image (fun k => (k + a, k)) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨⟨hj, hk⟩, hdiff⟩
            exact ⟨k, by omega, Prod.ext (by omega) rfl⟩
          · rintro ⟨k', hk', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h => (Prod.mk.inj h).2),
            Finset.card_range, ha_abs]
      · set a : ℕ := (-c).toNat
        have ha : (a : ℤ) = -c := Int.toNat_of_nonneg (by omega)
        have ha_abs : c.natAbs = a := by omega
        have hbij : ((Finset.range R) ×ˢ (Finset.range R)).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = c) =
            (Finset.range (R - a)).image (fun j => (j, j + a)) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨⟨hj, hk⟩, hdiff⟩
            exact ⟨j, by omega, Prod.ext rfl (by omega)⟩
          · rintro ⟨j', hj', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).1),
            Finset.card_range, ha_abs]
    rw [hcard_eq]
    have hnat_le : c.natAbs ≤ R := by omega
    rw [Nat.cast_sub hnat_le]
    push_cast
    have habs : (c.natAbs : ℝ) = |(c : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]
  unfold fejerK
  rw [hre_sq, hprod, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (R : ℝ)⁻¹ * (((R : ℤ) - |c| : ℤ) : ℝ) = 1 - (|(c : ℝ)|) / (R : ℝ) := by
    push_cast; field_simp [hR_pos.ne']
  rw [← mul_assoc, h1]

/-- Lower bound `fejerK R x ≥ R / 4` whenever `|x - n| ≤ 1 / (6 R)` for some integer `n`. -/
private lemma fejerK_ge_quarter_of_near_int {R : ℕ} (hR : 1 ≤ R) {x : ℝ} {n : ℤ}
    (hnear : |x - (n : ℝ)| ≤ 1 / (6 * (R : ℝ))) :
    (R : ℝ) / 4 ≤ fejerK R x := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set δ := x - (n : ℝ)
  have hx : x = δ + (n : ℝ) := by ring
  rw [hx, fejerK_add_int]
  unfold fejerK
  have hre_ge : (R : ℝ) / 2 ≤ (∑ j ∈ Finset.range R, eReal ((j : ℝ) * δ)).re := by
    rw [Complex.re_sum]
    have hterm : ∀ j ∈ Finset.range R, (1 / 2 : ℝ) ≤ (eReal ((j : ℝ) * δ)).re := by
      intro j hj
      have hjR : (j : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hre : (eReal ((j : ℝ) * δ)).re = Real.cos (2 * Real.pi * ((j : ℝ) * δ)) := by
        unfold eReal Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((j : ℝ) * δ : ℝ) : ℂ) =
            ((2 * Real.pi * ((j : ℝ) * δ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      rw [hre]
      have habs : |2 * Real.pi * ((j : ℝ) * δ)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg j)]
        have h1 : (j : ℝ) * |δ| ≤ (R : ℝ) * (1 / (6 * (R : ℝ))) :=
          mul_le_mul hjR hnear (abs_nonneg δ) hR_pos.le
        have h2 : (R : ℝ) * (1 / (6 * (R : ℝ))) = 1 / 6 := by field_simp [hR_pos.ne']
        nlinarith [Real.pi_pos]
      rw [← Real.cos_abs]
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos |2 * Real.pi * ((j : ℝ) * δ)| :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
      rwa [Real.cos_pi_div_three] at hcos
    calc (R : ℝ) / 2 = ∑ _j ∈ Finset.range R, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range R, (eReal ((j : ℝ) * δ)).re := Finset.sum_le_sum hterm
  have hnorm_ge : (R : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range R, eReal ((j : ℝ) * δ)‖ :=
    le_trans hre_ge (Complex.re_le_norm _)
  have hsq : ((R : ℝ) / 2) ^ 2 ≤ ‖∑ j ∈ Finset.range R, eReal ((j : ℝ) * δ)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_ge 2
  calc (R : ℝ) / 4 = (R : ℝ)⁻¹ * ((R : ℝ) / 2) ^ 2 := by field_simp [hR_pos.ne']; ring
    _ ≤ (R : ℝ)⁻¹ * ‖∑ j ∈ Finset.range R, eReal ((j : ℝ) * δ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ### Exact Negative-Binomial Central Bounds (Zero Stirling!) -/

private lemma centralBinom_sq_bounds (r : ℕ) :
    1 / ((4 * r + 1 : ℕ) : ℝ) ≤ ((Nat.centralBinom r : ℝ) / (4 : ℝ) ^ r) ^ 2 ∧
    ((Nat.centralBinom r : ℝ) / (4 : ℝ) ^ r) ^ 2 ≤ 1 / ((2 * r + 1 : ℕ) : ℝ) := by
  induction r with
  | zero => norm_num [Nat.centralBinom]
  | succ r ih =>
    have hstep_nat : (r + 1) * Nat.centralBinom (r + 1) = 2 * (2 * r + 1) * Nat.centralBinom r := by
      have h := Nat.succ_mul_centralBinom_succ r
      linarith
    have hstep : (Nat.centralBinom (r + 1) : ℝ) / (4 : ℝ) ^ (r + 1) =
        ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) * ((Nat.centralBinom r : ℝ) / (4 : ℝ) ^ r) := by
      have hR : ((r + 1 : ℕ) : ℝ) * (Nat.centralBinom (r + 1) : ℝ) =
          (2 * (2 * (r : ℝ) + 1)) * (Nat.centralBinom r : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hstep_nat
        push_cast at this ⊢; linarith
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      have h4r : (4 : ℝ) ^ r ≠ 0 := by positivity
      rw [pow_succ]
      have h2r2 : 2 * (r : ℝ) + 2 = 2 * ((r : ℝ) + 1) := by ring
      rw [h2r2]
      field_simp [hr1, h4r]
      push_cast at hR
      linarith
    rw [hstep, mul_pow]
    constructor
    · have halg : 1 / ((4 * (r + 1) + 1 : ℕ) : ℝ) ≤
          ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 * (1 / ((4 * r + 1 : ℕ) : ℝ)) := by
        push_cast
        have hd1 : (0 : ℝ) < 4 * ((r : ℝ) + 1) + 1 := by positivity
        have hd2 : (0 : ℝ) < (2 * (r : ℝ) + 2) ^ 2 * (4 * (r : ℝ) + 1) := by positivity
        rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ hd1 hd2]
        nlinarith
      exact le_trans halg (mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _))
    · have halg : ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 * (1 / ((2 * r + 1 : ℕ) : ℝ)) ≤
          1 / ((2 * (r + 1) + 1 : ℕ) : ℝ) := by
        push_cast
        have hd1 : (0 : ℝ) < (2 * (r : ℝ) + 2) ^ 2 * (2 * (r : ℝ) + 1) := by positivity
        have hd2 : (0 : ℝ) < 2 * ((r : ℝ) + 1) + 1 := by positivity
        rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ hd1 hd2]
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)) halg

private lemma negBin1_step_ratio {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    negBin1 n (k + 1) = ((k : ℝ) / (2 * ((k + 1 - n : ℕ) : ℝ))) * negBin1 n k := by
  unfold negBin1
  rw [ite_eq_left (by omega : n ≤ k + 1), ite_eq_left hk]
  have hchoose : (k + 1 - n) * k.choose (n - 1) = k * (k - 1).choose (n - 1) := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ k by omega)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ k - 1 by omega)
    have hsub1 : k - (n - 1) = (k - n) + 1 := by omega
    have hsub2 : k - 1 - (n - 1) = k - n := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hsub1, Nat.factorial_succ] at hfac1
    rw [hsub2] at hfac2
    have hfac_k : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [hk_eq, Nat.factorial_succ]
      rw [← hk_eq]
    have hmul : (k + 1 - n) * k.choose (n - 1) * ((n - 1).factorial * (k - n).factorial) =
        k * (k - 1).choose (n - 1) * ((n - 1).factorial * (k - n).factorial) := by
      have h1 : (k + 1 - n) * k.choose (n - 1) * ((n - 1).factorial * (k - n).factorial) = k.factorial := by
        have hkn : k + 1 - n = k - n + 1 := by omega
        rw [hkn]; linarith
      have h2 : k * (k - 1).choose (n - 1) * ((n - 1).factorial * (k - n).factorial) = k * (k - 1).factorial := by
        calc k * (k - 1).choose (n - 1) * ((n - 1).factorial * (k - n).factorial)
            = k * ((k - 1).choose (n - 1) * (n - 1).factorial * (k - n).factorial) := by ring
          _ = k * (k - 1).factorial := by rw [hfac2]
      rw [h1, h2, hfac_k]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
  have hR : ((k + 1 - n : ℕ) : ℝ) * (k.choose (n - 1) : ℝ) = (k : ℝ) * ((k - 1).choose (n - 1) : ℝ) := by
    exact_mod_cast hchoose
  have hden : ((k + 1 - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, pow_succ]
  field_simp [hden]
  linarith

private lemma negBin1_le_inv_sqrt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    negBin1 n k ≤ 1 / Real.sqrt (n : ℝ) := by
  -- Unimodality: `negBin1 n k ≤ negBin1 n (2 * n - 1)` for all `k`
  have hup : ∀ d k : ℕ, n ≤ k → k + d = 2 * n - 1 → negBin1 n k ≤ negBin1 n (2 * n - 1) := by
    intro d
    induction d with
    | zero => intro k _ hd; simp at hd; rw [hd]
    | succ d ih =>
      intro k hkn hd
      have hstep : negBin1 n k ≤ negBin1 n (k + 1) := by
        rw [negBin1_step_ratio hn hkn]
        have hge1 : (1 : ℝ) ≤ (k : ℝ) / (2 * ((k + 1 - n : ℕ) : ℝ)) := by
          rw [one_le_div (by exact_mod_cast (by omega : 0 < 2 * (k + 1 - n)))]
          have : 2 * (k + 1 - n) ≤ k := by omega
          exact_mod_cast this
        exact le_mul_of_one_le_left (negBin1_nonneg _ _) hge1
      exact le_trans hstep (ih (k + 1) (by omega) (by omega))
  have hdn : ∀ d : ℕ, negBin1 n ((2 * n - 1) + d) ≤ negBin1 n (2 * n - 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk' : n ≤ (2 * n - 1) + d := by omega
      have hstep : negBin1 n ((2 * n - 1) + d + 1) ≤ negBin1 n ((2 * n - 1) + d) := by
        rw [negBin1_step_ratio hn hk']
        have hle1 : (((2 * n - 1) + d : ℕ) : ℝ) / (2 * ((((2 * n - 1) + d + 1 - n : ℕ) : ℝ))) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 * ((2 * n - 1) + d + 1 - n)))]
          have : (2 * n - 1) + d ≤ 2 * ((2 * n - 1) + d + 1 - n) := by omega
          exact_mod_cast this
        exact mul_le_of_le_one_left (negBin1_nonneg _ _) hle1
      rw [← Nat.add_assoc]
      exact le_trans hstep ih
  have hmax : negBin1 n k ≤ negBin1 n (2 * n - 1) := by
    by_cases hkn : k < n
    · unfold negBin1; rw [ite_eq_right (by omega)]; exact negBin1_nonneg _ _
    · push Not at hkn
      rcases le_or_gt k (2 * n - 1) with hle | hgt
      · exact hup (2 * n - 1 - k) k hkn (by omega)
      · have hk_eq : k = (2 * n - 1) + (k - (2 * n - 1)) := by omega
        rw [hk_eq]; exact hdn (k - (2 * n - 1))
  -- Evaluate `negBin1 n (2 * n - 1) = (1 / 2) * (centralBinom (n - 1) / 4 ^ (n - 1))`
  have hpeak : negBin1 n (2 * n - 1) = (1 / 2 : ℝ) * ((Nat.centralBinom (n - 1) : ℝ) / (4 : ℝ) ^ (n - 1)) := by
    unfold negBin1
    rw [ite_eq_left (by omega : n ≤ 2 * n - 1)]
    have hsub : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
    rw [hsub, ← Nat.centralBinom_eq_two_mul_choose]
    have hpow : (2 : ℝ)⁻¹ ^ (2 * n - 1) = (1 / 2 : ℝ) * ((4 : ℝ) ^ (n - 1))⁻¹ := by
      have hexp : 2 * n - 1 = 1 + 2 * (n - 1) := by omega
      rw [hexp, pow_add, pow_one, pow_mul, ← inv_pow]
      norm_num
    rw [hpow, div_eq_mul_inv]; ring
  have hcb := (centralBinom_sq_bounds (n - 1)).2
  have hsq_le : (negBin1 n (2 * n - 1)) ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [hpeak, mul_pow, div_pow (1 : ℝ) (Real.sqrt (n : ℝ)), one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have h1 : (1 / 2 : ℝ) ^ 2 * (1 / ((2 * (n - 1) + 1 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) := by
      have hpos1 : (0 : ℝ) < ((2 * (n - 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos2 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show (1 / 2 : ℝ) ^ 2 * (1 / ((2 * (n - 1) + 1 : ℕ) : ℝ)) = 1 / (4 * ((2 * (n - 1) + 1 : ℕ) : ℝ)) by ring]
      refine one_div_le_one_div_of_le hpos2 ?_
      have : n ≤ 4 * (2 * (n - 1) + 1) := by omega
      exact_mod_cast this
    exact le_trans (mul_le_mul_of_nonneg_left hcb (by positivity)) h1
  have hle_peak : negBin1 n (2 * n - 1) ≤ 1 / Real.sqrt (n : ℝ) := by
    have hnn1 := negBin1_nonneg n (2 * n - 1)
    have hnn2 : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    nlinarith [sq_nonneg (1 / Real.sqrt (n : ℝ) - negBin1 n (2 * n - 1))]
  exact le_trans hmax hle_peak

private lemma negBin1_two_mul_add_ge {n L : ℕ} (hn : 1 ≤ n) (hL : (L + 1) ^ 2 ≤ n) :
    1 / (8 * Real.sqrt (n : ℝ)) ≤ negBin1 n (2 * n + L) := by
  -- Peak lower bound: `1 / (4 * √n) ≤ negBin1 n (2 * n - 1)`
  have hpeak_ge : 1 / (4 * Real.sqrt (n : ℝ)) ≤ negBin1 n (2 * n - 1) := by
    have hpeak : negBin1 n (2 * n - 1) = (1 / 2 : ℝ) * ((Nat.centralBinom (n - 1) : ℝ) / (4 : ℝ) ^ (n - 1)) := by
      unfold negBin1
      rw [ite_eq_left (by omega : n ≤ 2 * n - 1)]
      have hsub : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
      rw [hsub, ← Nat.centralBinom_eq_two_mul_choose]
      have hpow : (2 : ℝ)⁻¹ ^ (2 * n - 1) = (1 / 2 : ℝ) * ((4 : ℝ) ^ (n - 1))⁻¹ := by
        have hexp : 2 * n - 1 = 1 + 2 * (n - 1) := by omega
        rw [hexp, pow_add, pow_one, pow_mul, ← inv_pow]; norm_num
      rw [hpow, div_eq_mul_inv]; ring
    have hcb := (centralBinom_sq_bounds (n - 1)).1
    have hsq_ge : (1 / (4 * Real.sqrt (n : ℝ))) ^ 2 ≤ (negBin1 n (2 * n - 1)) ^ 2 := by
      rw [hpeak, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have h1 : 1 / (4 ^ 2 * (n : ℝ)) ≤ (1 / 2 : ℝ) ^ 2 * (1 / ((4 * (n - 1) + 1 : ℕ) : ℝ)) := by
        rw [show (1 / 2 : ℝ) ^ 2 * (1 / ((4 * (n - 1) + 1 : ℕ) : ℝ)) =
            1 / (4 * ((4 * (n - 1) + 1 : ℕ) : ℝ)) by ring]
        refine one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 4 * (4 * (n - 1) + 1))) ?_
        have : 4 * (4 * (n - 1) + 1) ≤ 16 * n := by omega
        have hR : (4 : ℝ) * ((4 * (n - 1) + 1 : ℕ) : ℝ) ≤ 16 * (n : ℝ) := by exact_mod_cast this
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hcb (by positivity))
    have hnn1 : (0 : ℝ) ≤ 1 / (4 * Real.sqrt (n : ℝ)) := by positivity
    have hnn2 := negBin1_nonneg n (2 * n - 1)
    nlinarith [sq_nonneg (negBin1 n (2 * n - 1) - 1 / (4 * Real.sqrt (n : ℝ)))]
  -- Step ratio from `2n - 1` to `2n + L`: each of the `L + 1` steps multiplies by `≥ 1 - (L + 1) / (2n)`
  have hsteps : ∀ j : ℕ, j ≤ L + 1 →
      (1 - ((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ j * negBin1 n (2 * n - 1) ≤
        negBin1 n (2 * n - 1 + j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hstep := negBin1_step_ratio hn (by omega : n ≤ 2 * n - 1 + j)
      have hrat : 1 - ((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) ≤
          (((2 * n - 1 + j : ℕ) : ℝ) / (2 * (((2 * n - 1 + j + 1 - n : ℕ) : ℝ)))) := by
        have hden1 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        have hden2 : (0 : ℝ) < 2 * (((2 * n - 1 + j + 1 - n : ℕ) : ℝ)) := by
          exact_mod_cast (by omega : 0 < 2 * (2 * n - 1 + j + 1 - n))
        have hsub1 : (2 * n - 1 + j + 1 - n) = n + j := by omega
        rw [hsub1] at hden2 ⊢
        rw [le_div_iff₀ hden2, sub_mul, one_mul]
        have h1 : ((2 * n - 1 + j : ℕ) : ℝ) = 2 * (n : ℝ) - 1 + (j : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
          push_cast; ring
        rw [h1]
        have hjL : (j : ℝ) + 1 ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L + 1)
        have hmul : ((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) * (2 * ((n + j : ℕ) : ℝ)) =
            ((L + 1 : ℕ) : ℝ) * ((n + j : ℕ) : ℝ) / (n : ℝ) := by
          field_simp [hden1.ne']
        have hnj : (n : ℝ) ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + j)
        have hge : ((L + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * ((n + j : ℕ) : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
          exact mul_le_mul_of_nonneg_left hnj (Nat.cast_nonneg _)
        push_cast at hjL hmul hge ⊢
        linarith
      have hbase_nn : (0 : ℝ) ≤ 1 - ((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
        have hLle : L + 1 ≤ n := by nlinarith
        have : ((L + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : L + 1 ≤ 2 * n)
        have := (div_le_one (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mpr this
        linarith
      have hrec : 2 * n - 1 + (j + 1) = (2 * n - 1 + j) + 1 := by omega
      rw [hrec, hstep, pow_succ', mul_assoc]
      exact mul_le_mul hrat (ih (by omega)) (mul_nonneg (pow_nonneg hbase_nn j) (negBin1_nonneg _ _))
        (by positivity)
  have hbern : (1 / 2 : ℝ) ≤ (1 - ((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (L + 1) := by
    have hLle : L + 1 ≤ n := by nlinarith
    have hneg_ge : -2 ≤ -(((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) := by
      have : ((L + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : L + 1 ≤ 2 * n)
      have := (div_le_one (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mpr this
      linarith
    have hb := one_add_mul_le_pow hneg_ge (L + 1)
    have hsq : (((L + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hL
      linarith
    have hrew : 1 + ((L + 1 : ℕ) : ℝ) * -(((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) =
        1 - (((L + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ)) := by ring
    have hrew2 : 1 + -(((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) = 1 - ((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by ring
    rw [hrew, hrew2] at hb
    linarith
  have h2nL : 2 * n - 1 + (L + 1) = 2 * n + L := by omega
  have hfinal := hsteps (L + 1) le_rfl
  rw [h2nL] at hfinal
  calc 1 / (8 * Real.sqrt (n : ℝ))
      = (1 / 2 : ℝ) * (1 / (4 * Real.sqrt (n : ℝ))) := by ring
    _ ≤ (1 - ((L + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (L + 1) * negBin1 n (2 * n - 1) :=
        mul_le_mul hbern hpeak_ge (by positivity) (by positivity)
    _ ≤ negBin1 n (2 * n + L) := hfinal

/-! ### Reversed Tail Series `revTailX` & Universal `1/4`-Moment Bound on Fixed-Sum Slices -/

/-- Reversed tail series `X_n(c) = ∑_{t < n} q^{-(t + 1)} * 2^{c_0 + ⋯ + c_{t - 1}}`. -/
private noncomputable def revTailX (q : ℕ) {n : ℕ} (c : Fin n → ℕ+) : ℝ :=
  ∑ t : Fin n, ((q : ℝ) ^ (t.1 + 1))⁻¹ * (2 : ℝ) ^ (wordPrefixSum c t.1)

private lemma revTailX_nonneg (q : ℕ) {n : ℕ} (c : Fin n → ℕ+) : 0 ≤ revTailX q c :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Exact relation between `wordNum q u / q ^ m` and `revTailX q (u ∘ Fin.rev)`. -/
private lemma wordNum_div_pow_eq_revTailX {q m : ℕ} [NeZero q] (u : Fin m → ℕ+) :
    (wordNum q u : ℝ) / (q : ℝ) ^ m = revTailX q (u ∘ Fin.rev) := by
  unfold wordNum revTailX
  rw [Nat.cast_sum, Finset.sum_div]
  refine Fintype.sum_equiv (Fin.revPerm (n := m)) _ _ fun i => ?_
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsum_eq : wordTotalSum u - wordPrefixSum u (i.1 + 1) =
      wordPrefixSum (u ∘ Fin.rev) (Fin.rev i).1 := by
    unfold wordTotalSum wordPrefixSum
    have htot : ∑ k : Fin m, (u k : ℕ) =
        (∑ k : Fin m, if k.1 < i.1 + 1 then (u k : ℕ) else 0) +
        (∑ k : Fin m, if ¬ k.1 < i.1 + 1 then (u k : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> omega
    have hsub : (∑ k : Fin m, (u k : ℕ)) - (∑ k : Fin m, if k.1 < i.1 + 1 then (u k : ℕ) else 0) =
        ∑ k : Fin m, if ¬ k.1 < i.1 + 1 then (u k : ℕ) else 0 := by omega
    rw [hsub]
    refine Fintype.sum_equiv (Fin.revPerm (n := m)) _ _ fun k => ?_
    simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, Fin.val_rev]
    have hiff : ¬ k.1 < i.1 + 1 ↔ m - (k.1 + 1) < m - (i.1 + 1) := by omega
    by_cases h : ¬ k.1 < i.1 + 1
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hsum_eq]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hpow : (q : ℝ) ^ m = (q : ℝ) ^ i.1 * (q : ℝ) ^ (m - (i.1 + 1) + 1) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [hpow, div_eq_mul_inv, mul_inv]
  have hqi : (q : ℝ) ^ i.1 ≠ 0 := by positivity
  field_simp [hqi]

/-- Exact splitting of `(q - 2) * revTailX q (Fin.append (fun _ => 1) c)` at prefix length `L`. -/
private lemma revTailX_append_ones {q L n : ℕ} (hq3 : 3 ≤ q) (c : Fin n → ℕ+) :
    ((q : ℝ) - 2) * revTailX q (Fin.append (fun _ : Fin L => (1 : ℕ+)) c) - 1 =
      (2 / (q : ℝ)) ^ L * (((q : ℝ) - 2) * revTailX q c - 1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq2ne : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  unfold revTailX
  rw [Fin.sum_univ_add]
  have hleft : ∑ i : Fin L,
      ((q : ℝ) ^ ((Fin.castAdd n i).1 + 1))⁻¹ *
        (2 : ℝ) ^ wordPrefixSum (Fin.append (fun _ : Fin L => (1 : ℕ+)) c) (Fin.castAdd n i).1 =
      (1 - (2 / (q : ℝ)) ^ L) / ((q : ℝ) - 2) := by
    have hterm : ∀ i : Fin L,
        ((q : ℝ) ^ ((Fin.castAdd n i).1 + 1))⁻¹ *
          (2 : ℝ) ^ wordPrefixSum (Fin.append (fun _ : Fin L => (1 : ℕ+)) c) (Fin.castAdd n i).1 =
        (q : ℝ)⁻¹ * (2 / (q : ℝ)) ^ i.1 := by
      intro i
      have hpre : wordPrefixSum (Fin.append (fun _ : Fin L => (1 : ℕ+)) c) i.1 = i.1 := by
        unfold wordPrefixSum
        rw [Fin.sum_univ_add]
        have hr : ∑ j : Fin n, (if (Fin.natAdd L j).1 < i.1 then
            ((Fin.append (fun _ : Fin L => (1 : ℕ+)) c (Fin.natAdd L j) : ℕ+) : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ite_eq_right (by simp only [Fin.val_natAdd]; omega)
        rw [hr, add_zero]
        have hl : ∑ j : Fin L, (if (Fin.castAdd n j).1 < i.1 then
            ((Fin.append (fun _ : Fin L => (1 : ℕ+)) c (Fin.castAdd n j) : ℕ+) : ℕ) else 0) =
            ∑ j : Fin L, if j.1 < i.1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_left]
        rw [hl, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hbij : (Finset.univ.filter (fun j : Fin L => j.1 < i.1)).card = (Finset.range i.1).card := by
          refine Finset.card_bij (fun j _ => j.1)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun a ha => ⟨⟨a, lt_trans (Finset.mem_range.mp ha) i.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      simp only [Fin.val_castAdd, hpre, pow_succ', mul_inv, div_eq_mul_inv, mul_pow]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have h2qne : (2 / (q : ℝ)) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hqpos.ne']
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    have h2subq : (2 : ℝ) - (q : ℝ) ≠ 0 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    rw [geom_sum_eq h2qne]
    field_simp [hqpos.ne', hq2ne, h2subq]
    ring
  have hright : ∑ j : Fin n,
      ((q : ℝ) ^ ((Fin.natAdd L j).1 + 1))⁻¹ *
        (2 : ℝ) ^ wordPrefixSum (Fin.append (fun _ : Fin L => (1 : ℕ+)) c) (Fin.natAdd L j).1 =
      (2 / (q : ℝ)) ^ L * ∑ j : Fin n, ((q : ℝ) ^ (j.1 + 1))⁻¹ * (2 : ℝ) ^ wordPrefixSum c j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpre : wordPrefixSum (Fin.append (fun _ : Fin L => (1 : ℕ+)) c) (L + j.1) = L + wordPrefixSum c j.1 := by
      unfold wordPrefixSum
      rw [Fin.sum_univ_add]
      congr 1
      · have hl : ∀ i : Fin L, (if (Fin.castAdd n i).1 < L + j.1 then
            ((Fin.append (fun _ : Fin L => (1 : ℕ+)) c (Fin.castAdd n i) : ℕ+) : ℕ) else 0) = 1 := fun i => by
          rw [ite_eq_left (by simp only [Fin.val_castAdd]; omega), Fin.append_left]; rfl
        simp_rw [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.append_right]
        simp only [Fin.val_natAdd]
        have hiff : L + k.1 < L + j.1 ↔ k.1 < j.1 := by omega
        by_cases h : k.1 < j.1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    simp only [Fin.val_natAdd, hpre]
    rw [show L + j.1 + 1 = L + (j.1 + 1) by omega, pow_add, mul_inv, pow_add, div_eq_mul_inv, mul_pow]
    ring
  rw [hleft, hright]
  field_simp [hq2ne]
  ring

/-- Exact geometric-ratio bound `(2^(1/4) / (2 - 2^(1/4))) / q^(1/4) ≤ 99 / 100` for ALL `q ≥ 5`. -/
private lemma quarter_moment_ratio_le {q : ℕ} (hq5 : 5 ≤ q) :
    ((2 : ℝ) ^ (1 / 4 : ℝ) / (2 - (2 : ℝ) ^ (1 / 4 : ℝ))) * ((q : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ 99 / 100 := by
  have h2_ub : (2 : ℝ) ^ (1 / 4 : ℝ) < 119 / 100 := by
    have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (119 / 100 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have hq_lb : (149 / 100 : ℝ) < (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    have hpow : (149 / 100 : ℝ) ^ (4 : ℕ) < ((q : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by linarith)]
      have h1 : (1 / 4 : ℝ) * (4 : ℕ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
      have : (149 / 100 : ℝ) ^ (4 : ℕ) < 5 := by norm_num
      linarith
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 4
    linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hden1 : 0 < 2 - (2 : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hq_pos : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := by linarith
  rw [← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos hden1 hq_pos)]
  nlinarith

/-- Uniform `1/4`-moment bound on fixed-sum slices for ALL `q ≥ 5`, `n ≥ 1`, `N : ℕ`:
`∑_{c ∈ fixedSumBlock n N} pnatWordWeight c * (revTailX q c) ^ (1/4) ≤ 1200 / √n`. -/
private lemma fixedSum_quarter_moment_le {q n N : ℕ} (hq5 : 5 ≤ q) (hn : 1 ≤ n) :
    ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * (revTailX q c) ^ (1 / 4 : ℝ) ≤
      1200 / Real.sqrt (n : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set a : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a < 2 := by
    dsimp only [a]
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 / 4 : ℝ) < 1)
  have hratio : (a / (2 - a)) * ((q : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ 99 / 100 := quarter_moment_ratio_le hq5
  -- Apply `1/4`-subadditivity to `revTailX q c`
  have hsub_pt : ∀ c : Fin n → ℕ+,
      (revTailX q c) ^ (1 / 4 : ℝ) ≤
        ∑ t : Fin n, (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ * a ^ (wordPrefixSum c t.1) := by
    intro c
    unfold revTailX
    refine le_trans (rpow_sum_le_sum_rpow Finset.univ _ (fun _ _ => by positivity) (by norm_num) (by norm_num)) ?_
    refine Finset.sum_le_sum fun t _ => ?_
    apply le_of_eq
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity)]
    congr 1
    dsimp only [a]
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num), mul_comm]
  have hswap : ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * (revTailX q c) ^ (1 / 4 : ℝ) ≤
      ∑ t : Fin n, (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ *
        ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * a ^ (wordPrefixSum c t.1) := by
    calc ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * (revTailX q c) ^ (1 / 4 : ℝ)
        ≤ ∑ c ∈ fixedSumBlock n N, pnatWordWeight c *
            ∑ t : Fin n, (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ * a ^ (wordPrefixSum c t.1) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hsub_pt c) (pnatWordWeight_nonneg c)
      _ = ∑ c ∈ fixedSumBlock n N, ∑ t : Fin n,
            (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ * (pnatWordWeight c * a ^ (wordPrefixSum c t.1)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin n, (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ *
            ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * a ^ (wordPrefixSum c t.1) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  -- Split each `t`-term into prefix `Fin t.1 → ℕ+` and suffix `Fin (n - t.1) → ℕ+`
  have ht_bound : ∀ t : Fin n,
      ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * a ^ (wordPrefixSum c t.1) ≤
        (a / (2 - a)) ^ t.1 * (if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1) := by
    intro t
    have hsplit_eq : n = t.1 + (n - t.1) := (Nat.add_sub_of_le t.2.le).symm
    have hnt_pos : 1 ≤ n - t.1 := by omega
    let e : (Fin t.1 → ℕ+) × (Fin (n - t.1) → ℕ+) ≃ (Fin n → ℕ+) :=
      { toFun := fun p => (Fin.append p.1 p.2) ∘ Fin.cast hsplit_eq
        invFun := fun c =>
          (fun i => c ⟨i.1, lt_trans i.2 t.2⟩, fun j => c ⟨t.1 + j.1, by omega⟩)
        left_inv := fun ⟨u, v⟩ => Prod.ext
          (by ext i; change Fin.append u v (Fin.castAdd (n - t.1) i) = u i; exact Fin.append_left u v i)
          (by ext j; change Fin.append u v (Fin.natAdd t.1 j) = v j; exact Fin.append_right u v j)
        right_inv := fun c => by
          ext i
          change Fin.append (fun i => c ⟨i.1, lt_trans i.2 t.2⟩) (fun j => c ⟨t.1 + j.1, by omega⟩) (Fin.cast hsplit_eq i) = c i
          by_cases hi : i.1 < t.1
          · have hcast : Fin.cast hsplit_eq i = Fin.castAdd (n - t.1) ⟨i.1, hi⟩ := Fin.ext rfl
            rw [hcast, Fin.append_left]
          · have hcast : Fin.cast hsplit_eq i = Fin.natAdd t.1 ⟨i.1 - t.1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hcast, Fin.append_right]
            congr 1; exact Fin.ext (by simp; omega) }
    have hsum_e : ∀ p : (Fin t.1 → ℕ+) × (Fin (n - t.1) → ℕ+),
        wordTotalSum (e p) = wordTotalSum p.1 + wordTotalSum p.2 := fun ⟨u, v⟩ => by
      change wordTotalSum (Fin.append u v ∘ Fin.cast hsplit_eq) = wordTotalSum u + wordTotalSum v
      rw [wordTotalSum_cast hsplit_eq.symm, wordTotalSum_append]
    have hpre_e : ∀ p : (Fin t.1 → ℕ+) × (Fin (n - t.1) → ℕ+),
        wordPrefixSum (e p) t.1 = wordTotalSum p.1 := fun ⟨u, v⟩ => by
      change wordPrefixSum (Fin.append u v ∘ Fin.cast hsplit_eq) t.1 = wordTotalSum u
      unfold wordPrefixSum wordTotalSum
      refine Eq.trans (Fintype.sum_equiv (Fin.castOrderIso hsplit_eq).toEquiv _
        (fun i : Fin (t.1 + (n - t.1)) => if i.1 < t.1 then ((Fin.append u v i : ℕ+) : ℕ) else 0)
        (fun _ => rfl)) ?_
      rw [Fin.sum_univ_add]
      have hr : ∑ j : Fin (n - t.1), (if (Fin.natAdd t.1 j).1 < t.1 then
          ((Fin.append u v (Fin.natAdd t.1 j) : ℕ+) : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (by simp only [Fin.val_natAdd]; omega)
      rw [hr, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (by simp only [Fin.val_castAdd]; exact i.2), Fin.append_left]
    -- Upper bound finite sum over `fixedSumBlock n N` by `tsum` over `u : Fin t.1 → ℕ+`
    set B := if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1
    have hB_ge : ∀ S : ℕ, negBin1 (n - t.1) S ≤ B := by
      intro S
      dsimp only [B]
      split_ifs with hhalf
      · have hle := negBin1_le_inv_sqrt hnt_pos S
        have h2nt : (n : ℝ) ≤ 2 * ((n - t.1 : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - t.1) := by omega
          exact_mod_cast this
        have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((n - t.1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt h2nt
        refine le_trans hle ?_
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnt_pos))
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
        linarith
      · have hle := negBin1_le_inv_sqrt hnt_pos S
        have h1 : (1 : ℝ) ≤ Real.sqrt ((n - t.1 : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
          exact_mod_cast hnt_pos
        exact le_trans hle ((div_le_one (by linarith)).mpr h1)
    have hpre_proj : ∀ u : Fin t.1 → ℕ+,
        ∑ v ∈ fixedSumBlock (n - t.1) (N - wordTotalSum u), pnatWordWeight v ≤ B := by
      intro u
      by_cases hle : n - t.1 ≤ N - wordTotalSum u
      · have hterm : ∀ v ∈ fixedSumBlock (n - t.1) (N - wordTotalSum u),
            pnatWordWeight v = (2 : ℝ)⁻¹ ^ (N - wordTotalSum u) := fun v hv => by
          unfold pnatWordWeight; rw [mem_fixedSumBlock.mp hv]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fixedSumBlock hnt_pos hle, nsmul_eq_mul]
        have heq : (((N - wordTotalSum u - 1).choose (n - t.1 - 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (N - wordTotalSum u) =
            negBin1 (n - t.1) (N - wordTotalSum u) := by
          unfold negBin1; rw [ite_eq_left hle]
        rw [heq]; exact hB_ge _
      · have hemp : fixedSumBlock (n - t.1) (N - wordTotalSum u) = ∅ := by
          ext v; simp only [mem_fixedSumBlock, Finset.notMem_empty, iff_false]
          have := wordTotalSum_ge_len v; omega
        rw [hemp, Finset.sum_empty]
        dsimp only [B]; split_ifs <;> positivity
    set Ufin : Finset (Fin t.1 → ℕ+) := (fixedSumBlock n N).image (fun c => (e.symm c).1)
    have hle_Ufin : ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * a ^ (wordPrefixSum c t.1) ≤
        ∑ u ∈ Ufin, (pnatWordWeight u * a ^ (wordTotalSum u)) * B := by
      have hmaps : ∀ c ∈ fixedSumBlock n N, (e.symm c).1 ∈ Ufin := fun c hc => Finset.mem_image_of_mem _ hc
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun u _ => ?_
      have hsub_v : ∀ c ∈ (fixedSumBlock n N).filter (fun c => (e.symm c).1 = u),
          (e.symm c).2 ∈ fixedSumBlock (n - t.1) (N - wordTotalSum u) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [mem_fixedSumBlock]
        have htot := mem_fixedSumBlock.mp hc.1
        have hsum := hsum_e (e.symm c)
        rw [e.apply_symm_apply, hc.2] at hsum
        omega
      have hinj_v : Set.InjOn (fun c => (e.symm c).2)
          ((fixedSumBlock n N).filter (fun c => (e.symm c).1 = u)) := by
        intro c₁ hc₁ c₂ hc₂ hEq
        have h1 : (e.symm c₁).1 = u := (Finset.mem_filter.mp hc₁).2
        have h2 : (e.symm c₂).1 = u := (Finset.mem_filter.mp hc₂).2
        exact e.symm.injective (Prod.ext (by rw [h1, h2]) hEq)
      have hterm_c : ∀ c ∈ (fixedSumBlock n N).filter (fun c => (e.symm c).1 = u),
          pnatWordWeight c * a ^ (wordPrefixSum c t.1) =
            (pnatWordWeight u * a ^ (wordTotalSum u)) * pnatWordWeight (e.symm c).2 := by
        intro c hc
        have hu1 : (e.symm c).1 = u := (Finset.mem_filter.mp hc).2
        have htot := hsum_e (e.symm c)
        have hpre := hpre_e (e.symm c)
        rw [e.apply_symm_apply, hu1] at htot hpre
        unfold pnatWordWeight
        rw [htot, hpre, pow_add]; ring
      rw [Finset.sum_congr rfl hterm_c, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pnatWordWeight_nonneg u) (pow_nonneg ha0 _))
      calc ∑ c ∈ (fixedSumBlock n N).filter (fun c => (e.symm c).1 = u), pnatWordWeight (e.symm c).2
          = ∑ v ∈ ((fixedSumBlock n N).filter (fun c => (e.symm c).1 = u)).image (fun c => (e.symm c).2),
              pnatWordWeight v := (Finset.sum_image hinj_v).symm
        _ ≤ ∑ v ∈ fixedSumBlock (n - t.1) (N - wordTotalSum u), pnatWordWeight v :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun v hv => by rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩; exact hsub_v c hc)
              (fun _ _ _ => pnatWordWeight_nonneg _)
        _ ≤ B := hpre_proj u
    calc ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * a ^ (wordPrefixSum c t.1)
        ≤ (∑ u ∈ Ufin, pnatWordWeight u * a ^ (wordTotalSum u)) * B := by
          rwa [← Finset.sum_mul] at hle_Ufin
      _ ≤ (∑' u : Fin t.1 → ℕ+, pnatWordWeight u * a ^ (wordTotalSum u)) * B :=
          mul_le_mul_of_nonneg_right
            ((summable_pnatWordWeight_mul_pow ha0 ha2).sum_le_tsum Ufin fun u _ =>
              mul_nonneg (pnatWordWeight_nonneg u) (pow_nonneg ha0 _))
            (by dsimp only [B]; split_ifs <;> positivity)
      _ = (a / (2 - a)) ^ t.1 * B := by rw [pnatWordWeight_mgf ha0 ha2]
  -- Combine `hswap` + `ht_bound` + geometric sum
  have hterm_all : ∀ t : Fin n,
      (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ *
        ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * a ^ (wordPrefixSum c t.1) ≤
      (99 / 100 : ℝ) ^ t.1 * (if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1) := by
    intro t
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) (by norm_num)
    have hq_inv : (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ ≤ (((q : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ t.1 := by
      rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hqpos.le, inv_pow,
          ← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hqpos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hqpos _) ?_
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_
      push_cast; linarith
    have hpow_le : (((q : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ t.1 * (a / (2 - a)) ^ t.1 ≤ (99 / 100 : ℝ) ^ t.1 := by
      rw [← mul_pow, mul_comm]
      exact pow_le_pow_left₀ (by positivity) hratio t.1
    calc (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ *
            ∑ c ∈ fixedSumBlock n N, pnatWordWeight c * a ^ (wordPrefixSum c t.1)
        ≤ (((q : ℝ) ^ (t.1 + 1)) ^ (1 / 4 : ℝ))⁻¹ *
            ((a / (2 - a)) ^ t.1 * (if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1)) :=
          mul_le_mul_of_nonneg_left (ht_bound t) (by positivity)
      _ ≤ ((((q : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ t.1 * (a / (2 - a)) ^ t.1) *
            (if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hq_inv (by positivity)) (by split_ifs <;> positivity)
      _ ≤ (99 / 100 : ℝ) ^ t.1 * (if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1) :=
          mul_le_mul_of_nonneg_right hpow_le (by split_ifs <;> positivity)
  have hgeom_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, (99 / 100 : ℝ) ^ i ≤ 100 := fun k => by
    rw [geom_sum_eq (by norm_num : (99 / 100 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ k := by positivity
    linarith [show ((99 / 100 : ℝ) ^ k - 1) / (99 / 100 - 1) = 100 * (1 - (99 / 100 : ℝ) ^ k) by ring]
  have htail_bern : (99 / 100 : ℝ) ^ (n / 2) ≤ 10 / Real.sqrt (n : ℝ) := by
    have hb := one_add_mul_le_pow (a := (1 / 99 : ℝ)) (by norm_num) (2 * (n / 2))
    have h100 : (1 : ℝ) + 1 / 99 = 100 / 99 := by norm_num
    rw [h100] at hb
    have hsq : ((99 / 100 : ℝ) ^ (n / 2)) ^ 2 ≤ (10 / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [← pow_mul, mul_comm (n / 2) 2, div_pow (10 : ℝ), Real.sq_sqrt (Nat.cast_nonneg n)]
      have hinv : (99 / 100 : ℝ) ^ (2 * (n / 2)) = ((100 / 99 : ℝ) ^ (2 * (n / 2)))⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv]
      have hge : (n : ℝ) / 100 ≤ (100 / 99 : ℝ) ^ (2 * (n / 2)) := by
        have hnat : n ≤ 2 * (n / 2) + 1 := by omega
        have hR : (n : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have h1 := inv_anti₀ (by positivity : 0 < (n : ℝ) / 100) hge
      rw [inv_div] at h1
      linarith
    have hnn1 : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ (n / 2) := by positivity
    have hnn2 : (0 : ℝ) ≤ 10 / Real.sqrt (n : ℝ) := by positivity
    nlinarith [sq_nonneg (10 / Real.sqrt (n : ℝ) - (99 / 100 : ℝ) ^ (n / 2))]
  have hsum_split : ∑ t : Fin n, (99 / 100 : ℝ) ^ t.1 * (if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1) ≤
      1200 / Real.sqrt (n : ℝ) := by
    have hpt : ∀ t : Fin n,
        (99 / 100 : ℝ) ^ t.1 * (if t.1 ≤ n / 2 then Real.sqrt 2 / Real.sqrt (n : ℝ) else 1) ≤
        (99 / 100 : ℝ) ^ t.1 * (Real.sqrt 2 / Real.sqrt (n : ℝ)) +
        (if n / 2 < t.1 then (99 / 100 : ℝ) ^ t.1 else 0) := by
      intro t
      by_cases h : t.1 ≤ n / 2
      · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right h, ite_eq_left (by omega), mul_one]
        linarith [show (0 : ℝ) ≤ (99 / 100 : ℝ) ^ t.1 * (Real.sqrt 2 / Real.sqrt (n : ℝ)) by positivity]
    calc ∑ t : Fin n, _
        ≤ (∑ t : Fin n, (99 / 100 : ℝ) ^ t.1 * (Real.sqrt 2 / Real.sqrt (n : ℝ))) +
          (∑ t : Fin n, if n / 2 < t.1 then (99 / 100 : ℝ) ^ t.1 else 0) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t _ => hpt t
      _ ≤ 100 * (Real.sqrt 2 / Real.sqrt (n : ℝ)) + (99 / 100 : ℝ) ^ (n / 2) * 100 := by
          refine add_le_add ?_ ?_
          · rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
            exact mul_le_mul_of_nonneg_right (hgeom_le n) (by positivity)
          · have h2 : ∑ t : Fin n, (if n / 2 < t.1 then (99 / 100 : ℝ) ^ t.1 else 0) ≤
                (99 / 100 : ℝ) ^ (n / 2) * ∑ j ∈ Finset.range n, (99 / 100 : ℝ) ^ j := by
              rw [← Finset.sum_filter]
              set S := Finset.univ.filter (fun t : Fin n => n / 2 < t.1)
              have hrew : ∑ t ∈ S, (99 / 100 : ℝ) ^ t.1 =
                  (99 / 100 : ℝ) ^ (n / 2) * ∑ t ∈ S, (99 / 100 : ℝ) ^ (t.1 - n / 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t ht => ?_
                have hgt : n / 2 < t.1 := (Finset.mem_filter.mp ht).2
                rw [← pow_add, Nat.add_sub_of_le hgt.le]
              rw [hrew]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hinj : Set.InjOn (fun t : Fin n => t.1 - n / 2) S := by
                intro t₁ ht₁ t₂ ht₂ hEq
                have h1 : n / 2 < t₁.1 := (Finset.mem_filter.mp ht₁).2
                have h2 : n / 2 < t₂.1 := (Finset.mem_filter.mp ht₂).2
                dsimp only at hEq
                exact Fin.ext (by omega)
              rw [← Finset.sum_image hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj => by
                  rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
                  exact Finset.mem_range.mpr (by omega))
                (fun _ _ _ => by positivity)
            exact le_trans h2 (mul_le_mul_of_nonneg_left (hgeom_le n) (by positivity))
      _ ≤ 100 * (2 / Real.sqrt (n : ℝ)) + (10 / Real.sqrt (n : ℝ)) * 100 := by
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact add_le_add
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq2 (Real.sqrt_nonneg _)) (by norm_num))
            (mul_le_mul_of_nonneg_right htail_bern (by norm_num))
      _ = 1200 / Real.sqrt (n : ℝ) := by ring
  exact le_trans hswap (le_trans (Finset.sum_le_sum fun t _ => hterm_all t) hsum_split)

/-- Exact slow-decay exponent `γ_q = log(q / 2) / (2 * log(q / 4))` (`> 1/2` for all odd `q ≥ 5`). -/
noncomputable def gammaQ (q : ℕ) : ℝ :=
  Real.log ((q : ℝ) / 2) / (2 * Real.log ((q : ℝ) / 4))

lemma gammaQ_pos {q : ℕ} (hq5 : 5 ≤ q) : 0 < gammaQ q := by
  unfold gammaQ
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have h1 : 0 < Real.log ((q : ℝ) / 2) := Real.log_pos (by linarith)
  have h2 : 0 < Real.log ((q : ℝ) / 4) := Real.log_pos (by linarith)
  positivity

/-- Self-contained limit `C / n ^ α → 0` for `α > 0`. -/
private lemma tendsto_div_rpow_zero {α : ℝ} (hα : 0 < α) (C : ℝ) :
    Tendsto (fun n : ℕ => C / (n : ℝ) ^ α) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => C * (((n : ℝ) ^ α)⁻¹)) atTop (nhds (C * 0)) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)).const_mul C
  rw [mul_zero] at h1
  exact h1.congr fun n => (div_eq_mul_inv C _).symm

/-- Self-contained limit `n ^ γ / exp(n * c) → 0` for any `γ : ℝ` and `c > 0`. -/
private lemma tendsto_rpow_div_exp_mul_zero (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ γ / Real.exp ((n : ℝ) * c)) atTop (nhds 0) := by
  set k : ℕ := Nat.ceil (max γ 0) + 1
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hγ_le : γ ≤ ((k - 1 : ℕ) : ℝ) := by
    dsimp only [k]; rw [Nat.add_sub_cancel]
    exact le_trans (le_max_left γ 0) (Nat.le_ceil _)
  have hlim : Tendsto (fun n : ℕ => ((Nat.factorial k : ℝ) / c ^ k) / (n : ℝ)) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((Nat.factorial k : ℝ) / c ^ k)
    rw [mul_zero] at h
    exact h.congr fun n => (div_eq_mul_inv _ _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨1, fun n _ => by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : (0 : ℝ) < (n : ℝ) := by linarith
  have hfac := Real.pow_div_factorial_le_exp ((n : ℝ) * c) (by positivity) k
  have hnrpow : (n : ℝ) ^ γ ≤ (n : ℝ) ^ (k - 1) := by
    rw [← Real.rpow_natCast (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hγ_le
  have hpowk : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [div_le_div_iff₀ (Real.exp_pos _) hnp]
  have h1 : (n : ℝ) ^ γ * (n : ℝ) ≤ (n : ℝ) ^ k := by
    rw [hpowk]; exact mul_le_mul_of_nonneg_right hnrpow hnp.le
  have h2 : (n : ℝ) ^ k ≤ ((Nat.factorial k : ℝ) / c ^ k) * Real.exp ((n : ℝ) * c) := by
    rw [mul_pow] at hfac
    have hmul := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ (Nat.factorial k : ℝ) / c ^ k)
    have hcancel : (Nat.factorial k : ℝ) / c ^ k * ((n : ℝ) ^ k * c ^ k / (Nat.factorial k : ℝ)) = (n : ℝ) ^ k := by
      have hfn : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hcn : c ^ k ≠ 0 := by positivity
      field_simp [hfn, hcn]
    linarith
  exact le_trans h1 h2

/-- Maximum power of `q` dividing `c ≥ 1` (`q ≥ 2`): returns `(v, c')` with `c = q ^ v * c'` and `¬ q ∣ c'`. -/
private lemma exists_pow_factor_not_dvd {q c : ℕ} (hq2 : 2 ≤ q) (hc : 1 ≤ c) :
    ∃ v c' : ℕ, c = q ^ v * c' ∧ ¬ q ∣ c' ∧ 1 ≤ c' := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases h : q ∣ c
    · obtain ⟨c₁, rfl⟩ := h
      have hc₁ : 1 ≤ c₁ := Nat.pos_of_mul_pos_left hc
      have hlt : c₁ < q * c₁ := by nlinarith
      obtain ⟨v, c', heq, hnd, hc'⟩ := ih c₁ hlt hc₁
      refine ⟨v + 1, c', ?_, hnd, hc'⟩
      rw [pow_succ', mul_assoc, ← heq]
    · exact ⟨0, c, by simp, h, hc⟩

/-- **Headline Theorem 3.1 (`theorem_fourier_slow_decay_all_odd_ge_5`):**
For EVERY odd integer `q ≥ 5` (prime, prime power, or composite), there exist `c > 0` and `M₀ : ℕ`
such that for EVERY `m ≥ M₀`, there exist `m' ∈ [m / 2, m]` and a genuine level-`m'` frequency
`ξ : ZMod (q ^ m')` (`¬ q ∣ ξ.val`) satisfying
`c / (m' : ℝ) ^ (gammaQ q) ≤ ‖syrHat q m' ξ‖`! -/
theorem theorem_fourier_slow_decay_all_odd_ge_5 {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ∃ m' : ℕ, m / 2 ≤ m' ∧ m' ≤ m ∧
        ∃ ξ : ZMod (q ^ m'), ¬ q ∣ ξ.val ∧
          c / (m' : ℝ) ^ (gammaQ q) ≤ ‖syrHat q m' ξ‖ := by
  have hq3 : 3 ≤ q := by omega
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq2 : 0 < Real.log ((q : ℝ) / 2) := Real.log_pos (by linarith)
  have hlogq4 : 0 < Real.log ((q : ℝ) / 4) := Real.log_pos (by linarith)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  set θ : ℝ := Real.log 2 / Real.log ((q : ℝ) / 2)
  have hθ0 : 0 < θ := div_pos hlog2 hlogq2
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one hlogq2]
    exact Real.log_lt_log (by norm_num) (by linarith)
  have h1θ : 1 - θ = Real.log ((q : ℝ) / 4) / Real.log ((q : ℝ) / 2) := by
    dsimp only [θ]
    have hsub : Real.log ((q : ℝ) / 2) - Real.log 2 = Real.log ((q : ℝ) / 4) := by
      rw [← Real.log_div (by linarith) (by norm_num)]; congr 1; ring
    field_simp [hlogq2.ne']
    linarith
  have hγ_eq : gammaQ q = 1 / (2 * (1 - θ)) := by
    unfold gammaQ; rw [h1θ]; field_simp [hlogq2.ne', hlogq4.ne']
  have hγ_pos : 0 < gammaQ q := gammaQ_pos hq5
  set B : ℝ := (19200 : ℝ) ^ (4 : ℕ)
  have hB1 : 1 ≤ B := by dsimp only [B]; norm_num
  set K₀ : ℝ := 512 * (6 * (q : ℝ) * B) ^ θ
  have hK₀_pos : 0 < K₀ := by positivity
  -- Define `R m` and `L m`
  let R : ℕ → ℕ := fun m => Nat.ceil ((K₀ * Real.sqrt (m : ℝ)) ^ (1 / (1 - θ))) + 2
  let L : ℕ → ℕ := fun m => Nat.ceil (Real.log (6 * (q : ℝ) * B * (R m : ℝ)) / Real.log ((q : ℝ) / 2)) + 1
  -- Growth bounds on `R m` and `L m` for large `m`
  set C_R : ℝ := K₀ ^ (1 / (1 - θ)) + 3
  have hC_R_pos : 0 < C_R := by positivity
  have hR_ub : ∀ m : ℕ, 1 ≤ m → (R m : ℝ) ≤ C_R * (m : ℝ) ^ (gammaQ q) := by
    intro m hm
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow_m : (Real.sqrt (m : ℝ)) ^ (1 / (1 - θ)) = (m : ℝ) ^ (gammaQ q) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), hγ_eq]
      congr 1
      have h1θ_ne : 1 - θ ≠ 0 := by linarith
      field_simp [h1θ_ne]
    have hceil : (R m : ℝ) ≤ (K₀ * Real.sqrt (m : ℝ)) ^ (1 / (1 - θ)) + 3 := by
      dsimp only [R]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (K₀ * Real.sqrt (m : ℝ)) ^ (1 / (1 - θ)))]
    rw [Real.mul_rpow hK₀_pos.le (Real.sqrt_nonneg _), hpow_m] at hceil
    have hmγ_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (gammaQ q) := Real.one_le_rpow hmR hγ_pos.le
    dsimp only [C_R]; nlinarith
  -- Eventually `(L m + 1)^2 + L m + 2 ≤ m` and `R m < q ^ (m / 2)`
  have hL_small : ∀ᶠ m : ℕ in atTop, (L m + 1) ^ 2 + L m + 2 ≤ m := by
    -- `L m ≤ C_L * (1 + log m)` and `(1 + log m)^2 / m → 0`
    have ht1 : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
      tendsto_div_rpow_zero (by norm_num : (0 : ℝ) < 1 / 4) 1
    set c₁ : ℝ := Real.log (6 * (q : ℝ) * B * C_R) / Real.log ((q : ℝ) / 2) + 3
    set c₂ : ℝ := gammaQ q / Real.log ((q : ℝ) / 2)
    have hcomb : Tendsto (fun m : ℕ => (c₁ + c₂ * Real.log (m : ℝ)) / (m : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
      have h := (ht2.const_mul c₁).add (ht1.const_mul c₂)
      rw [mul_zero, mul_zero, add_zero] at h
      refine h.congr fun m => by ring
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcomb) (1 / 4 : ℝ) (by norm_num)
    refine eventually_atTop.mpr ⟨max N 64, fun m hm => ?_⟩
    have hm64 : 64 ≤ m := le_trans (le_max_right _ _) hm
    have hm1 : 1 ≤ m := by omega
    have hclose := hN m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_lt] at hclose
    have hR2 : (2 : ℝ) ≤ (R m : ℝ) := by
      have : 2 ≤ R m := Nat.le_add_left 2 _
      exact_mod_cast this
    have hL_ub : ((L m + 1 : ℕ) : ℝ) ≤ c₁ + c₂ * Real.log (m : ℝ) := by
      have hceil : (L m : ℝ) ≤ Real.log (6 * (q : ℝ) * B * (R m : ℝ)) / Real.log ((q : ℝ) / 2) + 2 := by
        dsimp only [L]; push_cast
        have hpos : 0 ≤ Real.log (6 * (q : ℝ) * B * (R m : ℝ)) / Real.log ((q : ℝ) / 2) := by
          refine div_nonneg (Real.log_nonneg ?_) hlogq2.le
          nlinarith
        linarith [Nat.ceil_lt_add_one hpos]
      have hlog_R : Real.log (6 * (q : ℝ) * B * (R m : ℝ)) ≤
          Real.log (6 * (q : ℝ) * B * C_R) + gammaQ q * Real.log (m : ℝ) := by
        have hmul : 6 * (q : ℝ) * B * (R m : ℝ) ≤ (6 * (q : ℝ) * B * C_R) * (m : ℝ) ^ (gammaQ q) := by
          have := hR_ub m hm1; nlinarith
        have hlog := Real.log_le_log (by positivity) hmul
        rwa [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm1) _).ne',
            Real.log_rpow (Nat.cast_pos.mpr hm1)] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog_R hlogq2.le
      rw [add_div, mul_div_assoc] at hdiv
      have hrew : gammaQ q * (Real.log (m : ℝ) / Real.log ((q : ℝ) / 2)) = c₂ * Real.log (m : ℝ) := by
        dsimp only [c₂]; ring
      dsimp only [c₁]; push_cast; linarith
    have hm14_pos : (0 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm1) _
    have hL_m14 : ((L m + 1 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h2 := (div_lt_iff₀ hm14_pos).mp hclose.2
      linarith
    have hsq : ((L m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / 16 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      calc ((L m + 1 : ℕ) : ℝ) ^ 2
          ≤ ((1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_m14 2
        _ = (1 / 16 : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        _ = (1 / 16 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
    have hm12_le : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
    have hR_ineq : ((L m + 1) ^ 2 + L m + 2 : ℝ) ≤ (m : ℝ) := by
      have h1 : ((L m + 1 : ℕ) : ℝ) ≤ ((L m + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((L m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L m + 1)
        nlinarith
      have hmR : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm64
      push_cast at hsq h1 ⊢
      linarith
    exact_mod_cast hR_ineq
  have hR_lt_qpow : ∀ᶠ m : ℕ in atTop, R m < q ^ (m / 2) := by
    have ht : Tendsto (fun m : ℕ => (C_R * (m : ℝ) ^ (gammaQ q)) / ((q : ℝ) ^ ((m : ℝ) / 4))) atTop (nhds 0) := by
      have h2 := (tendsto_rpow_div_exp_mul_zero (gammaQ q) (by positivity : 0 < Real.log (q : ℝ) / 4)).const_mul C_R
      rw [mul_zero] at h2
      refine h2.congr fun m => ?_
      have hqexp : (q : ℝ) ^ ((m : ℝ) / 4) = Real.exp ((m : ℝ) * (Real.log (q : ℝ) / 4)) := by
        rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
      rw [hqexp]; ring
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
    refine eventually_atTop.mpr ⟨max N 4, fun m hm => ?_⟩
    have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
    have hclose := hN m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_lt] at hclose
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (q : ℝ)) _)).mp hclose.2
    have h2 : (q : ℝ) ^ ((m : ℝ) / 4) ≤ (q : ℝ) ^ (m / 2) := by
      rw [← Real.rpow_natCast (q : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : m ≤ 4 * (m / 2) := by omega
      have hR : (m : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h3 : (R m : ℝ) < ((q ^ (m / 2) : ℕ) : ℝ) := by
      push_cast; linarith [hR_ub m (by omega)]
    exact_mod_cast h3
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hL_small
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hR_lt_qpow
  refine ⟨C_R⁻¹ * (2 : ℝ) ^ (-gammaQ q), by positivity, max (max M₁ M₂) 4, fun m hm => ?_⟩
  have hmM₁ : M₁ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hm
  have hmM₂ : M₂ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hm
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hLm := hM₁ m hmM₁
  have hRm_lt := hM₂ m hmM₂
  set Rm := R m
  set Lm := L m
  set n := m - Lm
  have hRm2 : 2 ≤ Rm := by dsimp only [Rm, R]; omega
  have hRm1 : 1 ≤ Rm := by omega
  have hn1 : 1 ≤ n := by omega
  have hLm_sq : (Lm + 1) ^ 2 ≤ n := by omega
  -- Base frequency `ξ₀ = (q - 2) * 2 ^ (2 * m)` in `ZMod (q ^ m)`
  set ξ₀_nat : ℕ := (q - 2) * 2 ^ (2 * m)
  set ξ₀ : ZMod (q ^ m) := (ξ₀_nat : ZMod (q ^ m))
  -- Step 1: Fejér identity connecting `syrHat` to expectation of `fejerK Rm`
  have hfejer_id :
      ∑ c ∈ Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ),
        (1 - (|c| : ℝ) / (Rm : ℝ)) * (syrHat q m ((c : ZMod (q ^ m)) * ξ₀)).re =
      ∑ y : ZMod (q ^ m), syrDist q m y * fejerK Rm (((ξ₀ * y).val : ℝ) / (q : ℝ) ^ m) := by
    have hterm_c : ∀ c ∈ Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ),
        (syrHat q m ((c : ZMod (q ^ m)) * ξ₀)).re =
          ∑ y : ZMod (q ^ m), syrDist q m y * (eReal ((c : ℝ) * (((ξ₀ * y).val : ℝ) / (q : ℝ) ^ m))).re := by
      intro c _
      rw [syrHat_eq_sum_eQ, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.re_ofReal_mul]
      congr 1
      have harg : (c : ZMod (q ^ m)) * ξ₀ * y = ((c * ((ξ₀ * y).val : ℤ) : ℤ) : ZMod (q ^ m)) := by
        rw [mul_assoc]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [harg, eQ_intCast]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl fun (c : ℤ) hc => congrArg ((1 - (|c| : ℝ) / (Rm : ℝ)) * ·) (hterm_c c hc)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [fejerK_eq_sum_cos hRm1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  -- Step 2: Lower bound the RHS using the good event `𝒜` on `wordTotalSum u = 2 * m`
  let goodTail : Finset (Fin n → ℕ+) :=
    (fixedSumBlock n (2 * n + Lm)).filter (fun c => revTailX q c ≤ B)
  have hgoodTail_mass : 1 / (16 * Real.sqrt (n : ℝ)) ≤ ∑ c ∈ goodTail, pnatWordWeight c := by
    -- Total mass of `fixedSumBlock n (2n + L)` is `negBin1 n (2n + L) ≥ 1 / (8 √n)`
    have htot : negBin1 n (2 * n + Lm) = ∑ c ∈ fixedSumBlock n (2 * n + Lm), pnatWordWeight c := by
      have hterm : ∀ c ∈ fixedSumBlock n (2 * n + Lm), pnatWordWeight c = (2 : ℝ)⁻¹ ^ (2 * n + Lm) := fun c hc => by
        unfold pnatWordWeight; rw [mem_fixedSumBlock.mp hc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fixedSumBlock hn1 (by omega), nsmul_eq_mul]
      unfold negBin1; rw [ite_eq_left (by omega)]
    -- Bad mass `{c | B < revTailX q c}` is `≤ (1200 / √n) / 19200 = 1 / (16 √n)` by Markov
    let badTail : Finset (Fin n → ℕ+) :=
      (fixedSumBlock n (2 * n + Lm)).filter (fun c => B < revTailX q c)
    have hbad : ∑ c ∈ badTail, pnatWordWeight c ≤ 1 / (16 * Real.sqrt (n : ℝ)) := by
      have hB14 : B ^ (1 / 4 : ℝ) = 19200 := by
        dsimp only [B]
        rw [← Real.rpow_natCast (19200 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hmarkov : 19200 * ∑ c ∈ badTail, pnatWordWeight c ≤
          ∑ c ∈ fixedSumBlock n (2 * n + Lm), pnatWordWeight c * (revTailX q c) ^ (1 / 4 : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ c ∈ badTail, 19200 * pnatWordWeight c
            ≤ ∑ c ∈ badTail, pnatWordWeight c * (revTailX q c) ^ (1 / 4 : ℝ) := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hBc : B < revTailX q c := (Finset.mem_filter.mp hc).2
              have hrpow : 19200 ≤ (revTailX q c) ^ (1 / 4 : ℝ) := by
                rw [← hB14]; exact Real.rpow_le_rpow (by positivity) hBc.le (by norm_num)
              have := mul_le_mul_of_nonneg_left hrpow (pnatWordWeight_nonneg c)
              linarith
          _ ≤ ∑ c ∈ fixedSumBlock n (2 * n + Lm), pnatWordWeight c * (revTailX q c) ^ (1 / 4 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun c _ _ => mul_nonneg (pnatWordWeight_nonneg c) (Real.rpow_nonneg (revTailX_nonneg q c) _))
      have hmom := fixedSum_quarter_moment_le (q := q) (n := n) (N := 2 * n + Lm) hq5 hn1
      have h16 : (1200 : ℝ) / Real.sqrt (n : ℝ) = 19200 * (1 / (16 * Real.sqrt (n : ℝ))) := by ring
      linarith
    have hpart : ∑ c ∈ goodTail, pnatWordWeight c + ∑ c ∈ badTail, pnatWordWeight c =
        ∑ c ∈ fixedSumBlock n (2 * n + Lm), pnatWordWeight c := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext c; simp only [goodTail, badTail, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => by
          rcases le_or_gt (revTailX q c) B with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩⟩
      · rw [Finset.disjoint_filter]; intro c _ h1 h2; linarith
    have hge8 := negBin1_two_mul_add_ge hn1 hLm_sq
    have h8 : (1 : ℝ) / (8 * Real.sqrt (n : ℝ)) = 2 * (1 / (16 * Real.sqrt (n : ℝ))) := by ring
    linarith
  -- Map each `c ∈ goodTail` to a length-`m` word `u(c) := (Fin.append 1^L c) ∘ Fin.rev`
  have hm_eq_Ln : m = Lm + n := by omega
  let mkWord : (Fin n → ℕ+) → (Fin m → ℕ+) :=
    fun c => (Fin.append (fun _ : Fin Lm => (1 : ℕ+)) c) ∘ Fin.cast hm_eq_Ln ∘ Fin.rev
  have hmkWord_inj : Function.Injective mkWord := by
    intro c₁ c₂ hEq
    funext j
    have h := congrFun hEq (Fin.rev (Fin.cast hm_eq_Ln.symm (Fin.natAdd Lm j)))
    dsimp only [mkWord, Function.comp_apply] at h
    have hcast_id : Fin.cast hm_eq_Ln (Fin.cast hm_eq_Ln.symm (Fin.natAdd Lm j)) = Fin.natAdd Lm j := Fin.ext rfl
    rw [Fin.rev_rev, hcast_id, Fin.append_right, Fin.append_right] at h
    exact h
  have hmkWord_sum : ∀ c ∈ goodTail, wordTotalSum (mkWord c) = 2 * m := by
    intro c hc
    have hc_sum : wordTotalSum c = 2 * n + Lm := mem_fixedSumBlock.mp (Finset.mem_filter.mp hc).1
    unfold mkWord
    have hrev : wordTotalSum ((Fin.append (fun _ : Fin Lm => (1 : ℕ+)) c ∘ Fin.cast hm_eq_Ln) ∘ Fin.rev) =
        wordTotalSum (Fin.append (fun _ : Fin Lm => (1 : ℕ+)) c ∘ Fin.cast hm_eq_Ln) := by
      unfold wordTotalSum
      exact Fintype.sum_equiv (Fin.revPerm (n := m)) _ _ fun _ => rfl
    change wordTotalSum ((Fin.append (fun _ : Fin Lm => (1 : ℕ+)) c ∘ Fin.cast hm_eq_Ln) ∘ Fin.rev) = 2 * m
    rw [hrev, wordTotalSum_cast hm_eq_Ln.symm, wordTotalSum_append, hc_sum]
    have h1 : wordTotalSum (fun _ : Fin Lm => (1 : ℕ+)) = Lm := by simp [wordTotalSum]
    rw [h1]; omega
  have hmkWord_fejer : ∀ c ∈ goodTail,
      (Rm : ℝ) / 4 ≤ fejerK Rm (((ξ₀ * wordResidue q (q ^ m) (mkWord c)).val : ℝ) / (q : ℝ) ^ m) := by
    intro c hc
    have hsum2m := hmkWord_sum c hc
    have hXle : revTailX q c ≤ B := (Finset.mem_filter.mp hc).2
    -- `ξ₀ * wordResidue q (q^m) (mkWord c) = ((q - 2) * wordNum q (mkWord c) : ZMod (q^m))`
    have hprod_eq : ξ₀ * wordResidue q (q ^ m) (mkWord c) =
        (((q - 2) * wordNum q (mkWord c) : ℕ) : ZMod (q ^ m)) := by
      dsimp only [ξ₀, ξ₀_nat]; unfold wordResidue
      rw [hsum2m]
      push_cast
      calc ((q - 2 : ℕ) : ZMod (q ^ m)) * (2 : ZMod (q ^ m)) ^ (2 * m) *
            ((wordNum q (mkWord c) : ZMod (q ^ m)) * (invTwo (q ^ m)) ^ (2 * m))
          = ((q - 2 : ℕ) : ZMod (q ^ m)) * (wordNum q (mkWord c) : ZMod (q ^ m)) *
            ((2 : ZMod (q ^ m)) ^ (2 * m) * (invTwo (q ^ m)) ^ (2 * m)) := by ring
        _ = ((q - 2 : ℕ) : ZMod (q ^ m)) * (wordNum q (mkWord c) : ZMod (q ^ m)) := by
            rw [pow_two_mul_pow_invTwo hq_odd.pow, mul_one]
    -- `((ξ₀ * y).val : ℝ) / q^m` differs by an integer from `((q - 2) * wordNum q (mkWord c)) / q^m`
    set M_num : ℕ := (q - 2) * wordNum q (mkWord c)
    have hdiv_int : ∃ k : ℤ,
        (((ξ₀ * wordResidue q (q ^ m) (mkWord c)).val : ℝ) / (q : ℝ) ^ m) + (k : ℝ) =
        ((M_num : ℝ) / (q : ℝ) ^ m) := by
      rw [hprod_eq, ZMod.val_natCast]
      refine ⟨(M_num / q ^ m : ℕ), ?_⟩
      have hnat : M_num = M_num % q ^ m + q ^ m * (M_num / q ^ m) := (Nat.mod_add_div M_num (q ^ m)).symm
      have hR : (M_num : ℝ) = ((M_num % q ^ m : ℕ) : ℝ) + (q : ℝ) ^ m * ((M_num / q ^ m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hqne : (q : ℝ) ^ m ≠ 0 := by positivity
      rw [hR, Int.cast_natCast]; field_simp [hqne]
    obtain ⟨k_int, hk_int⟩ := hdiv_int
    rw [← fejerK_add_int Rm _ k_int, hk_int]
    -- Rewrite `M_num / q^m = (q - 2) * revTailX q (Fin.append 1^L c)`
    have hM_eq : (M_num : ℝ) / (q : ℝ) ^ m =
        ((q : ℝ) - 2) * revTailX q (Fin.append (fun _ : Fin Lm => (1 : ℕ+)) c) := by
      dsimp only [M_num]
      rw [Nat.cast_mul, mul_div_assoc, wordNum_div_pow_eq_revTailX]
      have hq2cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [hq2cast]
      congr 1
      have hcomp : mkWord c ∘ Fin.rev = (Fin.append (fun _ : Fin Lm => (1 : ℕ+)) c) ∘ Fin.cast hm_eq_Ln := by
        funext i; simp [mkWord]
      rw [hcomp]
      unfold revTailX
      refine Fintype.sum_equiv (Fin.castOrderIso hm_eq_Ln).toEquiv _ _ fun i => ?_
      congr 2
      unfold wordPrefixSum
      exact Fintype.sum_equiv (Fin.castOrderIso hm_eq_Ln).toEquiv _ _ fun j => rfl
    rw [hM_eq]
    -- Show `|(q - 2) * revTailX q (1^L ++ c) - 1| ≤ 1 / (6 * Rm)`
    refine fejerK_ge_quarter_of_near_int hRm1 (n := 1) ?_
    rw [Int.cast_one, revTailX_append_ones hq3 c, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 / (q : ℝ)) ^ Lm)]
    have habs_le : |((q : ℝ) - 2) * revTailX q c - 1| ≤ (q : ℝ) * B := by
      have hnn := revTailX_nonneg q c
      rw [abs_le]; constructor <;> nlinarith
    have h2q_pow : (2 / (q : ℝ)) ^ Lm ≤ 1 / (6 * (q : ℝ) * B * (Rm : ℝ)) := by
      have hq2_ge : 6 * (q : ℝ) * B * (Rm : ℝ) ≤ ((q : ℝ) / 2) ^ Lm := by
        have hLm_ge : Real.log (6 * (q : ℝ) * B * (Rm : ℝ)) / Real.log ((q : ℝ) / 2) ≤ (Lm : ℝ) := by
          dsimp only [Lm, L]; push_cast
          linarith [Nat.le_ceil (Real.log (6 * (q : ℝ) * B * (Rm : ℝ)) / Real.log ((q : ℝ) / 2))]
        have hmul := (div_le_iff₀ hlogq2).mp hLm_ge
        have hexp := Real.exp_le_exp.mpr hmul
        have hRm_pos : (0 : ℝ) < (Rm : ℝ) := Nat.cast_pos.mpr hRm1
        rw [mul_comm (Lm : ℝ), Real.exp_log (by positivity),
            ← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (q : ℝ) / 2), Real.rpow_natCast] at hexp
        exact hexp
      have hinv := inv_anti₀ (by positivity : 0 < 6 * (q : ℝ) * B * (Rm : ℝ)) hq2_ge
      rw [← inv_pow, inv_div] at hinv
      rwa [one_div]
    calc (2 / (q : ℝ)) ^ Lm * |((q : ℝ) - 2) * revTailX q c - 1|
        ≤ (1 / (6 * (q : ℝ) * B * (Rm : ℝ))) * ((q : ℝ) * B) :=
          mul_le_mul h2q_pow habs_le (abs_nonneg _) (by positivity)
      _ = 1 / (6 * (Rm : ℝ)) := by
          have hRm_pos : (0 : ℝ) < (Rm : ℝ) := Nat.cast_pos.mpr hRm1
          field_simp [hRm_pos.ne']
  -- Step 3: Push the finite lower bound into the `syrDist` expectation on RHS of `hfejer_id`
  have hrhs_ge : (Rm : ℝ) / 4 * ((2 : ℝ)⁻¹ ^ Lm * (1 / (16 * Real.sqrt (m : ℝ)))) ≤
      ∑ y : ZMod (q ^ m), syrDist q m y * fejerK Rm (((ξ₀ * y).val : ℝ) / (q : ℝ) ^ m) := by
    set A : Finset (Fin m → ℕ+) := goodTail.image mkWord
    have hA_mass : (2 : ℝ)⁻¹ ^ Lm * (1 / (16 * Real.sqrt (m : ℝ))) ≤ ∑ u ∈ A, pnatWordWeight u := by
      rw [Finset.sum_image (fun c₁ _ c₂ _ h => hmkWord_inj h)]
      have hterm : ∀ c ∈ goodTail, pnatWordWeight (mkWord c) = (2 : ℝ)⁻¹ ^ Lm * pnatWordWeight c := by
        intro c hc
        have hsum2m := hmkWord_sum c hc
        have hc_sum : wordTotalSum c = 2 * n + Lm := mem_fixedSumBlock.mp (Finset.mem_filter.mp hc).1
        unfold pnatWordWeight
        rw [hsum2m, hc_sum, ← pow_add]
        congr 1; omega
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ m by omega))
      have hdiv_le : 1 / (16 * Real.sqrt (m : ℝ)) ≤ 1 / (16 * Real.sqrt (n : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
      exact le_trans hdiv_le hgoodTail_mass
    have hsum_y_ge : ∑ u ∈ A, pnatWordWeight u * fejerK Rm (((ξ₀ * wordResidue q (q ^ m) u).val : ℝ) / (q : ℝ) ^ m) ≤
        ∑ y : ZMod (q ^ m), syrDist q m y * fejerK Rm (((ξ₀ * y).val : ℝ) / (q : ℝ) ^ m) := by
      have hsplit : ∑ u ∈ A, pnatWordWeight u * fejerK Rm (((ξ₀ * wordResidue q (q ^ m) u).val : ℝ) / (q : ℝ) ^ m) =
          ∑ y : ZMod (q ^ m), (∑ u ∈ A.filter (fun u => wordResidue q (q ^ m) u = y), pnatWordWeight u) *
            fejerK Rm (((ξ₀ * y).val : ℝ) / (q : ℝ) ^ m) := by
        have h1 : ∀ y : ZMod (q ^ m),
            (∑ u ∈ A.filter (fun u => wordResidue q (q ^ m) u = y), pnatWordWeight u) *
              fejerK Rm (((ξ₀ * y).val : ℝ) / (q : ℝ) ^ m) =
            ∑ u ∈ A, if wordResidue q (q ^ m) u = y then
              pnatWordWeight u * fejerK Rm (((ξ₀ * wordResidue q (q ^ m) u).val : ℝ) / (q : ℝ) ^ m) else 0 := by
          intro y
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by split_ifs with h <;> simp [h]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by simp
      rw [hsplit]
      refine Finset.sum_le_sum fun y _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (fejerK_nonneg _ _)
      rw [Finset.sum_filter, syrDist_apply]
      exact (summable_pnatWordWeight_ite m _).sum_le_tsum A
        (fun u _ => by split_ifs; exact pnatWordWeight_nonneg u; exact le_rfl)
    calc (Rm : ℝ) / 4 * ((2 : ℝ)⁻¹ ^ Lm * (1 / (16 * Real.sqrt (m : ℝ))))
        ≤ (Rm : ℝ) / 4 * ∑ u ∈ A, pnatWordWeight u := mul_le_mul_of_nonneg_left hA_mass (by positivity)
      _ = ∑ u ∈ A, pnatWordWeight u * ((Rm : ℝ) / 4) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ u ∈ A, pnatWordWeight u * fejerK Rm (((ξ₀ * wordResidue q (q ^ m) u).val : ℝ) / (q : ℝ) ^ m) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
          exact mul_le_mul_of_nonneg_left (hmkWord_fejer c hc) (pnatWordWeight_nonneg _)
      _ ≤ ∑ y : ZMod (q ^ m), syrDist q m y * fejerK Rm (((ξ₀ * y).val : ℝ) / (q : ℝ) ^ m) := hsum_y_ge
  -- Step 4: Verify `(Rm / 4) * 2^{-Lm} / (16 √m) ≥ 2` from our choice of `Rm` and `Lm`!
  have hrhs_ge2 : (2 : ℝ) ≤ (Rm : ℝ) / 4 * ((2 : ℝ)⁻¹ ^ Lm * (1 / (16 * Real.sqrt (m : ℝ)))) := by
    have hRm_pos : (0 : ℝ) < (Rm : ℝ) := Nat.cast_pos.mpr hRm1
    -- `2 ^ Lm ≤ 4 * (6 * q * B * Rm) ^ θ`
    have h2Lm_le : (2 : ℝ) ^ Lm ≤ 4 * (6 * (q : ℝ) * B * (Rm : ℝ)) ^ θ := by
      have hLm_le : (Lm : ℝ) ≤ Real.log (6 * (q : ℝ) * B * (Rm : ℝ)) / Real.log ((q : ℝ) / 2) + 2 := by
        dsimp only [Lm, L]; push_cast
        have hpos : 0 ≤ Real.log (6 * (q : ℝ) * B * (Rm : ℝ)) / Real.log ((q : ℝ) / 2) := by
          refine div_nonneg (Real.log_nonneg ?_) hlogq2.le
          have hR2 : (2 : ℝ) ≤ (Rm : ℝ) := by exact_mod_cast hRm2
          nlinarith
        linarith [Nat.ceil_lt_add_one hpos]
      have hpow : (2 : ℝ) ^ Lm ≤ (2 : ℝ) ^ (Real.log (6 * (q : ℝ) * B * (Rm : ℝ)) / Real.log ((q : ℝ) / 2) + 2) := by
        rw [← Real.rpow_natCast (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLm_le
      have hrew : (2 : ℝ) ^ (Real.log (6 * (q : ℝ) * B * (Rm : ℝ)) / Real.log ((q : ℝ) / 2) + 2) =
          4 * (6 * (q : ℝ) * B * (Rm : ℝ)) ^ θ := by
        rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, mul_comm]
        congr 1
        rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by positivity)]
        congr 1; dsimp only [θ]; ring
      rwa [hrew] at hpow
    have h2inv_ge : (4 * (6 * (q : ℝ) * B * (Rm : ℝ)) ^ θ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ Lm := by
      rw [inv_pow]
      exact inv_anti₀ (by positivity) h2Lm_le
    -- `(Rm : ℝ) ^ (1 - θ) ≥ K₀ * √m = 512 * (6 * q * B) ^ θ * √m`
    have hRm_pow : K₀ * Real.sqrt (m : ℝ) ≤ (Rm : ℝ) ^ (1 - θ) := by
      have hge : (K₀ * Real.sqrt (m : ℝ)) ^ (1 / (1 - θ)) ≤ (Rm : ℝ) := by
        dsimp only [Rm, R]; push_cast
        linarith [Nat.le_ceil ((K₀ * Real.sqrt (m : ℝ)) ^ (1 / (1 - θ)))]
      have hpow := Real.rpow_le_rpow (by positivity) hge (by linarith : 0 ≤ 1 - θ)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1 - θ ≠ 0), Real.rpow_one] at hpow
    have hmul_eq : (Rm : ℝ) / 4 * ((4 * (6 * (q : ℝ) * B * (Rm : ℝ)) ^ θ)⁻¹ * (1 / (16 * Real.sqrt (m : ℝ)))) =
        (Rm : ℝ) ^ (1 - θ) / (256 * (6 * (q : ℝ) * B) ^ θ * Real.sqrt (m : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hRm_pos.le, Real.rpow_sub hRm_pos, Real.rpow_one]
      have h1 : (6 * (q : ℝ) * B) ^ θ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h2 : (Rm : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hRm_pos _).ne'
      have h3 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))).ne'
      field_simp [h1, h2, h3]; ring
    have hge2' : (2 : ℝ) ≤ (Rm : ℝ) ^ (1 - θ) / (256 * (6 * (q : ℝ) * B) ^ θ * Real.sqrt (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp only [K₀] at hRm_pow; linarith
    calc (2 : ℝ) ≤ (Rm : ℝ) ^ (1 - θ) / (256 * (6 * (q : ℝ) * B) ^ θ * Real.sqrt (m : ℝ)) := hge2'
      _ = (Rm : ℝ) / 4 * ((4 * (6 * (q : ℝ) * B * (Rm : ℝ)) ^ θ)⁻¹ * (1 / (16 * Real.sqrt (m : ℝ)))) := hmul_eq.symm
      _ ≤ (Rm : ℝ) / 4 * ((2 : ℝ)⁻¹ ^ Lm * (1 / (16 * Real.sqrt (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2inv_ge (by positivity)) (by positivity)
  -- Step 5: Pigeonhole on `c ∈ {1, ..., Rm - 1}`
  have hexists_c : ∃ c : ℕ, 1 ≤ c ∧ c < Rm ∧ (Rm : ℝ)⁻¹ ≤ ‖syrHat q m ((c : ZMod (q ^ m)) * ξ₀)‖ := by
    by_contra hall
    push Not at hall
    have hlhs_lt : ∑ c ∈ Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ),
        (1 - (|c| : ℝ) / (Rm : ℝ)) * (syrHat q m ((c : ZMod (q ^ m)) * ξ₀)).re < 2 := by
      -- Split `c = 0` (value `1`) from `c ≠ 0` (weights sum to `Rm - 1`, each norm `< Rm⁻¹`)
      have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ) := by
        simp only [Finset.mem_Ioo]; omega
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0val : (1 - (|(0 : ℤ)| : ℝ) / (Rm : ℝ)) * (syrHat q m (((0 : ℤ) : ZMod (q ^ m)) * ξ₀)).re = 1 := by
        simp [syrHat_zero]
      rw [h0val]
      have hrest_le : ∑ c ∈ (Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ)).erase 0,
            (1 - (|c| : ℝ) / (Rm : ℝ)) * (syrHat q m ((c : ZMod (q ^ m)) * ξ₀)).re <
          ∑ c ∈ (Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ)).erase 0, (1 - (|c| : ℝ) / (Rm : ℝ)) * (Rm : ℝ)⁻¹ := by
        refine Finset.sum_lt_sum_of_nonempty ?_ fun c hc => ?_
        · exact ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_Ioo.mpr (by omega)⟩⟩
        · have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
          have hc_ioo := Finset.mem_Ioo.mp (Finset.mem_erase.mp hc).2
          have hwt_pos : 0 < 1 - (|c| : ℝ) / (Rm : ℝ) := by
            rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hRm1)]
            have : |c| < (Rm : ℤ) := abs_lt.mpr hc_ioo
            exact_mod_cast this
          have hnorm_lt : ‖syrHat q m ((c : ZMod (q ^ m)) * ξ₀)‖ < (Rm : ℝ)⁻¹ := by
            have hcnat_pos : 1 ≤ c.natAbs := by omega
            have hcnat_lt : c.natAbs < Rm := by omega
            have hcnat_lt' := hall c.natAbs hcnat_pos hcnat_lt
            by_cases hc0 : 0 ≤ c
            · have hceq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc0
              have hcast : (c : ZMod (q ^ m)) = (c.natAbs : ZMod (q ^ m)) := by
                conv_lhs => rw [← hceq]
                rw [Int.cast_natCast]
              rwa [hcast]
            · have hceq : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (by omega)
              have hcast : (c : ZMod (q ^ m)) * ξ₀ = -((c.natAbs : ZMod (q ^ m)) * ξ₀) := by
                have hc_neg : (c : ZMod (q ^ m)) = -(c.natAbs : ZMod (q ^ m)) := by
                  conv_lhs => rw [show c = -(c.natAbs : ℤ) by omega]
                  rw [Int.cast_neg, Int.cast_natCast]
                rw [hc_neg, neg_mul]
              rw [hcast, syrHat_neg, Complex.norm_conj]
              exact hcnat_lt'
          exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (Complex.re_le_norm _) hnorm_lt) hwt_pos
      have hwt_sum : ∑ c ∈ (Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ)).erase 0, (1 - (|c| : ℝ) / (Rm : ℝ)) = (Rm : ℝ) - 1 := by
        have htot : ∑ c ∈ Finset.Ioo (-(Rm : ℤ)) (Rm : ℤ), (1 - (|c| : ℝ) / (Rm : ℝ)) = (Rm : ℝ) := by
          have h0 := fejerK_eq_sum_cos hRm1 0
          have hfejer0 : fejerK Rm 0 = (Rm : ℝ) := by
            unfold fejerK
            simp only [mul_zero, Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal_zero,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, norm_natCast]
            have hRm_ne : (Rm : ℝ) ≠ 0 := (Nat.cast_pos.mpr hRm1).ne'
            field_simp [hRm_ne]
          rw [hfejer0] at h0
          simpa [Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal_zero] using h0.symm
        rw [← Finset.add_sum_erase _ _ h0mem] at htot
        simp only [abs_zero, Int.cast_zero, zero_div, sub_zero] at htot
        linarith
      rw [← Finset.sum_mul, hwt_sum] at hrest_le
      have hRm_ne : (Rm : ℝ) ≠ 0 := (Nat.cast_pos.mpr hRm1).ne'
      have hle1 : ((Rm : ℝ) - 1) * (Rm : ℝ)⁻¹ ≤ 1 := by
        rw [sub_mul, mul_inv_cancel₀ hRm_ne, one_mul]
        linarith [show (0 : ℝ) < (Rm : ℝ)⁻¹ by positivity]
      linarith
    linarith [hfejer_id, hrhs_ge, hrhs_ge2]
  -- Step 6: Factor out powers of `q` from `c` to get a genuine level-`m'` frequency `ξ'` with `¬ q ∣ ξ'.val`!
  obtain ⟨c, hc1, hc_lt, hc_norm⟩ := hexists_c
  obtain ⟨v, c', hc_eq, hq_ndvd_c', hc'1⟩ := exists_pow_factor_not_dvd (by omega : 2 ≤ q) hc1
  have hv_lt : v < m / 2 := by
    by_contra hge
    push Not at hge
    have hqv_ge : q ^ (m / 2) ≤ q ^ v := Nat.pow_le_pow_right (by omega) hge
    have hqv_le_c : q ^ v ≤ c := by rw [hc_eq]; exact Nat.le_mul_of_pos_right _ hc'1
    omega
  set m' : ℕ := m - v
  have hm'_ge : m / 2 ≤ m' := by omega
  have hm'_le : m' ≤ m := Nat.sub_le m v
  have hm'_pos : 1 ≤ m' := by omega
  set a : ℕ := c' * ξ₀_nat
  set ξ' : ZMod (q ^ m') := (a : ZMod (q ^ m'))
  have hhat_eq : syrHat q m ((c : ZMod (q ^ m)) * ξ₀) = syrHat q m' ξ' := by
    have h1 : (c : ZMod (q ^ m)) * ξ₀ = ((q ^ v * a : ℕ) : ZMod (q ^ m)) := by
      dsimp only [ξ₀, a]
      rw [hc_eq]; push_cast; ring
    rw [h1]
    exact syrHat_mul_pow_eq hq_odd (by omega) a
  have hndvd_ξ' : ¬ q ∣ ξ'.val := by
    intro hdvd
    have hq_dvd_qm' : q ∣ q ^ m' := dvd_pow_self q (by omega)
    have hq_dvd_a : q ∣ a := by
      have hmod : a % q = (a % q ^ m') % q := (Nat.mod_mod_of_dvd a hq_dvd_qm').symm
      have hval : ξ'.val = a % q ^ m' := ZMod.val_natCast (n := q ^ m') a
      rw [hval] at hdvd
      exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd hdvd)
    have hcop_2 : Nat.Coprime q (2 ^ (2 * m)) := (Nat.odd_iff.mp hq_odd |> fun h =>
      Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h)).pow_right (2 * m)
    have hcop_q2 : Nat.Coprime q (q - 2) := by
      rw [Nat.coprime_comm]
      conv_rhs => rw [show q = (q - 2) + 2 by omega]
      rw [Nat.coprime_self_add_right]
      exact Nat.coprime_two_right.mpr (by obtain ⟨t, ht⟩ := hq_odd; exact ⟨t - 1, by omega⟩)
    have hcop_ξ₀ : Nat.Coprime q ξ₀_nat := hcop_q2.mul_right hcop_2
    exact hq_ndvd_c' (hcop_ξ₀.dvd_of_dvd_mul_right hq_dvd_a)
  refine ⟨m', hm'_ge, hm'_le, ξ', hndvd_ξ', ?_⟩
  rw [← hhat_eq]
  -- Bound `C_R⁻¹ * 2^(-γ) / (m')^γ ≤ Rm⁻¹` using `Rm ≤ C_R * m^γ` and `m ≤ 2 * m' + 1`? Wait: `m / 2 ≤ m'` and `m ≥ 4`, check `m ≤ 2 * m' + 1`!
  -- Actually `v < m / 2` gives `v + 1 ≤ m / 2`, so `2 * v + 2 ≤ m`, hence `m ≤ 2 * (m - v) = 2 * m'`!!
  have hm_le_2m' : (m : ℝ) ≤ 2 * (m' : ℝ) := by
    have : m ≤ 2 * m' := by omega
    exact_mod_cast this
  have hRm_le' : (Rm : ℝ) ≤ C_R * (2 : ℝ) ^ (gammaQ q) * (m' : ℝ) ^ (gammaQ q) := by
    have hm_pow : (m : ℝ) ^ (gammaQ q) ≤ (2 : ℝ) ^ (gammaQ q) * (m' : ℝ) ^ (gammaQ q) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg m')]
      exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_2m' hγ_pos.le
    calc (Rm : ℝ) ≤ C_R * (m : ℝ) ^ (gammaQ q) := hR_ub m (by omega)
      _ ≤ C_R * ((2 : ℝ) ^ (gammaQ q) * (m' : ℝ) ^ (gammaQ q)) := mul_le_mul_of_nonneg_left hm_pow hC_R_pos.le
      _ = C_R * (2 : ℝ) ^ (gammaQ q) * (m' : ℝ) ^ (gammaQ q) := by ring
  have hinv_le : C_R⁻¹ * (2 : ℝ) ^ (-gammaQ q) / (m' : ℝ) ^ (gammaQ q) ≤ (Rm : ℝ)⁻¹ := by
    have h1 := inv_anti₀ (Nat.cast_pos.mpr hRm1) hRm_le'
    have hrew : (C_R * (2 : ℝ) ^ (gammaQ q) * (m' : ℝ) ^ (gammaQ q))⁻¹ =
        C_R⁻¹ * (2 : ℝ) ^ (-gammaQ q) / (m' : ℝ) ^ (gammaQ q) := by
      rw [Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_inv, mul_inv]
    rwa [hrew] at h1
  exact le_trans hinv_le hc_norm

/-- **Headline Theorem 3.2 (`corollary_no_exponential_fourier_decay_all_odd_ge_5`):**
Exact zero Fourier dimension `dim_F(μ_q) = 0` for EVERY odd integer `q ≥ 5` (prime, prime power,
AND composite): no exponential decay `C * q ^ (-α * m)` holds on level-`m` frequencies (`¬ q ∣ ξ.val`). -/
theorem corollary_no_exponential_fourier_decay_all_odd_ge_5 {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧
      ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (q ^ m), ¬ q ∣ ξ.val →
        ‖syrHat q m ξ‖ ≤ C * (q : ℝ) ^ (-α * (m : ℝ)) := by
  rintro ⟨C, hC, α, hα, hdec⟩
  obtain ⟨c, hc, M₀, hslow⟩ := theorem_fourier_slow_decay_all_odd_ge_5 hq_odd hq5
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  -- `C * q^(-α * n) * n^(gammaQ q) → 0`, contradicting `≥ c > 0`
  have ht : Tendsto (fun n : ℕ => C * (q : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (gammaQ q)) atTop (nhds 0) := by
    have h2 := (tendsto_rpow_div_exp_mul_zero (gammaQ q) (mul_pos hα hlogq)).const_mul C
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    have hqexp : (q : ℝ) ^ (-α * (n : ℝ)) = (Real.exp ((n : ℝ) * (α * Real.log (q : ℝ))))⁻¹ := by
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_neg]; congr 1; ring
    rw [hqexp]; ring
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) c hc
  set m := max M₀ (2 * max N 2)
  obtain ⟨m', hm'_ge, _, ξ, hξ, hlb⟩ := hslow m (le_max_left _ _)
  have hm'N : N ≤ m' := by
    have : 2 * max N 2 ≤ m := le_max_right _ _
    omega
  have hm'1 : 1 ≤ m' := by
    have : 2 * max N 2 ≤ m := le_max_right _ _
    omega
  have hub := hdec m' hm'1 ξ hξ
  have hclose := hN m' hm'N
  rw [Real.dist_eq, sub_zero, abs_lt] at hclose
  have hm'γ_pos : (0 : ℝ) < (m' : ℝ) ^ (gammaQ q) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm'1) _
  have h1 : c ≤ ‖syrHat q m' ξ‖ * (m' : ℝ) ^ (gammaQ q) := (div_le_iff₀ hm'γ_pos).mp hlb
  have h2 : ‖syrHat q m' ξ‖ * (m' : ℝ) ^ (gammaQ q) ≤ C * (q : ℝ) ^ (-α * (m' : ℝ)) * (m' : ℝ) ^ (gammaQ q) :=
    mul_le_mul_of_nonneg_right hub hm'γ_pos.le
  linarith [hclose.2]

/-- **Headline Theorem 3.3 (`corollary_no_exponential_fourier_decay_odd_prime_ge_5`):**
For EVERY odd prime `p ≥ 5`, exact `dim_F(μ_p) = 0` stated with `Nat.Coprime ξ.val p`. -/
theorem corollary_no_exponential_fourier_decay_odd_prime_ge_5 {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hp5 : 5 ≤ p) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧
      ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (p ^ m), Nat.Coprime ξ.val p →
        ‖syrHat p m ξ‖ ≤ C * (p : ℝ) ^ (-α * (m : ℝ)) := by
  rintro ⟨C, hC, α, hα, hdec⟩
  refine corollary_no_exponential_fourier_decay_all_odd_ge_5 hp_odd hp5 ⟨C, hC, α, hα, ?_⟩
  intro m hm ξ hndvd
  exact hdec m hm ξ ((hp.coprime_iff_not_dvd.mpr hndvd).symm)

/-- **Headline Theorem 3.4 (`corollary_no_rapid_poly_fourier_decay_all_odd_ge_5`):**
For EVERY odd integer `q ≥ 5` and EVERY real exponent `A > gammaQ q`, no `O(m ^ (-A))`
Fourier decay holds on level-`m` frequencies (`¬ q ∣ ξ.val`) — sharply refuting super-polynomial
Fourier decay for all odd `q ≥ 5`. -/
theorem corollary_no_rapid_poly_fourier_decay_all_odd_ge_5 {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) {A : ℝ} (hA : gammaQ q < A) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (q ^ m), ¬ q ∣ ξ.val →
        ‖syrHat q m ξ‖ ≤ C / (m : ℝ) ^ A := by
  rintro ⟨C, hC, hdec⟩
  obtain ⟨c, hc, M₀, hslow⟩ := theorem_fourier_slow_decay_all_odd_ge_5 hq_odd hq5
  have hdiff : 0 < A - gammaQ q := by linarith
  have ht : Tendsto (fun n : ℕ => C / (n : ℝ) ^ (A - gammaQ q)) atTop (nhds 0) :=
    tendsto_div_rpow_zero hdiff C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) c hc
  set m := max M₀ (2 * max N 2)
  obtain ⟨m', hm'_ge, _, ξ, hξ, hlb⟩ := hslow m (le_max_left _ _)
  have hm'N : N ≤ m' := by have : 2 * max N 2 ≤ m := le_max_right _ _; omega
  have hm'1 : 1 ≤ m' := by have : 2 * max N 2 ≤ m := le_max_right _ _; omega
  have hm'pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'1
  have hub := hdec m' hm'1 ξ hξ
  have hclose := hN m' hm'N
  rw [Real.dist_eq, sub_zero, abs_lt] at hclose
  have hm'γ_pos : (0 : ℝ) < (m' : ℝ) ^ (gammaQ q) := Real.rpow_pos_of_pos hm'pos _
  have h1 : c ≤ ‖syrHat q m' ξ‖ * (m' : ℝ) ^ (gammaQ q) := (div_le_iff₀ hm'γ_pos).mp hlb
  have h2 : ‖syrHat q m' ξ‖ * (m' : ℝ) ^ (gammaQ q) ≤ C / (m' : ℝ) ^ (A - gammaQ q) := by
    have hmul := mul_le_mul_of_nonneg_right hub hm'γ_pos.le
    have hrew : C / (m' : ℝ) ^ A * (m' : ℝ) ^ (gammaQ q) = C / (m' : ℝ) ^ (A - gammaQ q) := by
      rw [Real.rpow_sub hm'pos]
      have hA_ne : (m' : ℝ) ^ A ≠ 0 := (Real.rpow_pos_of_pos hm'pos _).ne'
      field_simp [hA_ne, hm'γ_pos.ne']
    rwa [hrew] at hmul
  linarith [hclose.2]

/-- General `q`-adic Syracuse normalized density `h_q q m y = q ^ m * syrDist q m y`. -/
noncomputable def hQ (q m : ℕ) [NeZero q] (y : ZMod (q ^ m)) : ℝ :=
  (q : ℝ) ^ m * syrDist q m y

/-- General `q`-adic `L^1` oscillation seminorm between levels `m ≤ n`. -/
noncomputable def oscL1Q (q : ℕ) [NeZero q] {m n : ℕ} (hmn : m ≤ n) : ℝ :=
  ((q : ℝ) ^ n)⁻¹ * ∑ a : ZMod (q ^ n), |hQ q n a - hQ q m (projHom q hmn a)|

/-- **Headline Theorem 3.5 (`corollary_no_L1_density_cauchy_all_odd_ge_5`):**
For EVERY odd integer `q ≥ 5`, the `q`-adic Syracuse density sequence `hQ q m` is NOT `L^1`-Cauchy
(and in fact fails the Cauchy criterion at the explicit entropy gap `(1 - log 4 / log q) / 4 > 0`). -/
theorem corollary_no_L1_density_cauchy_all_odd_ge_5 {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, ∀ hMn : M ≤ n, oscL1Q q hMn ≤ ε := by
  intro hcauchy
  have hq3 : 3 ≤ q := by omega
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hlog4_lt : Real.log 4 / Real.log (q : ℝ) < 1 := by
    rw [div_lt_one hlogq]
    exact Real.log_lt_log (by norm_num) (by linarith)
  set ε : ℝ := (1 - Real.log 4 / Real.log (q : ℝ)) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨M, hM1, hosc⟩ := hcauchy ε hε
  -- Fix `K := sup_{b : ZMod (q^M)} hQ q M b + 1 ≥ 1`
  have hneM : (Finset.univ : Finset (ZMod (q ^ M))).Nonempty := ⟨0, Finset.mem_univ _⟩
  set K : ℝ := (Finset.univ : Finset (ZMod (q ^ M))).sup' hneM (fun b => hQ q M b) + 1
  have hK_ge1 : 1 ≤ K := by
    have h0 : 0 ≤ hQ q M 0 := mul_nonneg (by positivity) ((syrDist q M).nonneg 0)
    have hle := Finset.le_sup' (f := fun b : ZMod (q ^ M) => hQ q M b) (Finset.mem_univ 0)
    dsimp only [K]; linarith
  have hQ_le_K : ∀ b : ZMod (q ^ M), hQ q M b ≤ K := fun b => by
    have hle := Finset.le_sup' (f := fun x : ZMod (q ^ M) => hQ q M x) (Finset.mem_univ b)
    dsimp only [K]; linarith
  -- Compare with `theorem_exact_syracuse_entropy_dimension_all_odd`: `shannonH / (n log q) → log 4 / log q`
  have hH_lim := theorem_exact_syracuse_entropy_dimension_all_odd hq_odd hq3
  have hmin_eq : min (1 : ℝ) (Real.log 4 / Real.log (q : ℝ)) = Real.log 4 / Real.log (q : ℝ) :=
    min_eq_right hlog4_lt.le
  rw [hmin_eq] at hH_lim
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hH_lim) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_const_div_mul_log hq3 (Real.log (2 * K)))) ε hε
  set n := max (max M N₁) (max N₂ 1)
  have hMn : M ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  -- Split `ZMod (q^n)` into `Bad = {a | 2 * K < hQ q n a}` and `Good = {a | hQ q n a ≤ 2 * K}`
  set Bad : Finset (ZMod (q ^ n)) := Finset.univ.filter (fun a => 2 * K < hQ q n a)
  set Good : Finset (ZMod (q ^ n)) := Finset.univ.filter (fun a => hQ q n a ≤ 2 * K)
  have hbad_mass : ∑ a ∈ Bad, syrDist q n a ≤ 2 * ε := by
    have hpt : ∀ a ∈ Bad, syrDist q n a ≤ 2 * ((q : ℝ) ^ n)⁻¹ * |hQ q n a - hQ q M (projHom q hMn a)| := by
      intro a ha
      have hbig : 2 * K < hQ q n a := (Finset.mem_filter.mp ha).2
      have hprojK : hQ q M (projHom q hMn a) ≤ K := hQ_le_K _
      have hdiff : hQ q n a ≤ 2 * |hQ q n a - hQ q M (projHom q hMn a)| := by
        have hpos : 0 ≤ hQ q n a - hQ q M (projHom q hMn a) := by linarith
        rw [abs_of_nonneg hpos]; linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ ((q : ℝ) ^ n)⁻¹)
      have hlhs : ((q : ℝ) ^ n)⁻¹ * hQ q n a = syrDist q n a := by
        unfold hQ; field_simp [hqn_pos.ne']
      rw [hlhs] at hmul; linarith
    calc ∑ a ∈ Bad, syrDist q n a
        ≤ ∑ a ∈ Bad, 2 * ((q : ℝ) ^ n)⁻¹ * |hQ q n a - hQ q M (projHom q hMn a)| := Finset.sum_le_sum hpt
      _ = 2 * (((q : ℝ) ^ n)⁻¹ * ∑ a ∈ Bad, |hQ q n a - hQ q M (projHom q hMn a)|) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * oscL1Q q hMn := by
          unfold oscL1Q
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad) (fun _ _ _ => abs_nonneg _)
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left (hosc n hMn) (by norm_num)
  have hgood_mass : 1 - 2 * ε ≤ ∑ a ∈ Good, syrDist q n a := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_filter]; intro a _ h1 h2; linarith
    have hunion : Good ∪ Bad = Finset.univ := by
      ext a; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have htot : ∑ a ∈ Good, syrDist q n a + ∑ a ∈ Bad, syrDist q n a = 1 := by
      rw [← Finset.sum_union hdisj, hunion, (syrDist q n).sum_eq_one]
    linarith
  -- Lower bound `shannonH (syrDist q n)` using `a ∈ Good`
  have hclose2 := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [Real.dist_eq, sub_zero, abs_lt] at hclose2
  have hlog2K_le : Real.log (2 * K) ≤ (n : ℝ) * Real.log (q : ℝ) := by
    have h1 : Real.log (2 * K) / ((n : ℝ) * Real.log (q : ℝ)) < ε := hclose2.2
    have hε1 : ε ≤ 1 := by dsimp only [ε]; linarith [div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hlogq.le]
    have h2 := (div_lt_iff₀ (mul_pos hn_pos hlogq)).mp (lt_of_lt_of_le h1 hε1)
    linarith
  have hH_ge : (1 - 2 * ε) * ((n : ℝ) * Real.log (q : ℝ) - Real.log (2 * K)) ≤ shannonH (syrDist q n) := by
    have hterm : ∀ a ∈ Good,
        syrDist q n a * ((n : ℝ) * Real.log (q : ℝ) - Real.log (2 * K)) ≤ Real.negMulLog (syrDist q n a) := by
      intro a ha
      have hle2K : hQ q n a ≤ 2 * K := (Finset.mem_filter.mp ha).2
      have hnn := (syrDist q n).nonneg a
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, zero_mul, Real.negMulLog_zero]
      · have hdist_le : syrDist q n a ≤ (2 * K) / (q : ℝ) ^ n := by
          rw [le_div_iff₀ hqn_pos]; unfold hQ at hle2K; linarith
        have hlog := Real.log_le_log hpos hdist_le
        rw [Real.log_div (by positivity) hqn_pos.ne', Real.log_pow] at hlog
        unfold Real.negMulLog
        nlinarith
    calc (1 - 2 * ε) * ((n : ℝ) * Real.log (q : ℝ) - Real.log (2 * K))
        ≤ (∑ a ∈ Good, syrDist q n a) * ((n : ℝ) * Real.log (q : ℝ) - Real.log (2 * K)) :=
          mul_le_mul_of_nonneg_right hgood_mass (by linarith)
      _ = ∑ a ∈ Good, syrDist q n a * ((n : ℝ) * Real.log (q : ℝ) - Real.log (2 * K)) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ Good, Real.negMulLog (syrDist q n a) := Finset.sum_le_sum hterm
      _ ≤ ∑ a : ZMod (q ^ n), Real.negMulLog (syrDist q n a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
            (fun a _ _ => Real.negMulLog_nonneg ((syrDist q n).nonneg a) ((syrDist q n).le_one a))
  have hH_div_ge : (1 - 2 * ε) * (1 - ε) ≤ shannonH (syrDist q n) / ((n : ℝ) * Real.log (q : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hH_ge (mul_pos hn_pos hlogq).le
    have hrew : (1 - 2 * ε) * ((n : ℝ) * Real.log (q : ℝ) - Real.log (2 * K)) / ((n : ℝ) * Real.log (q : ℝ)) =
        (1 - 2 * ε) * (1 - Real.log (2 * K) / ((n : ℝ) * Real.log (q : ℝ))) := by
      field_simp [hn_pos.ne', hlogq.ne']
    rw [hrew] at hdiv
    have h12ε : 0 ≤ 1 - 2 * ε := by
      dsimp only [ε]; linarith [div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hlogq.le]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hclose2.2]) h12ε) hdiv
  have hclose1 := hN₁ n (le_trans (le_max_right _ _) (le_max_left _ _))
  rw [Real.dist_eq, abs_lt] at hclose1
  -- `(1 - 2ε)(1 - ε) = 1 - 3ε + 2ε² > 1 - 3ε = log 4 / log q + ε > shannonH / (n log q)`!
  have hcontra : Real.log 4 / Real.log (q : ℝ) + ε < (1 - 2 * ε) * (1 - ε) := by
    have h1 : Real.log 4 / Real.log (q : ℝ) = 1 - 4 * ε := by dsimp only [ε]; ring
    nlinarith [sq_pos_of_pos hε]
  linarith [hclose1.2]

/-- **Headline Theorem 3.6 (`corollary_no_TaoProp114_all_odd_ge_5`):**
Direct unconditional refutation of Tao Proposition 1.14 (`oscL1Q q hmn ≤ C / m ^ 3`) for EVERY
odd integer `q ≥ 5` (prime, prime power, or composite). -/
theorem corollary_no_TaoProp114_all_odd_ge_5 {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m → ∀ hmn : m ≤ n, oscL1Q q hmn ≤ C / (m : ℝ) ^ 3 := by
  rintro ⟨C, hC, htao⟩
  refine corollary_no_L1_density_cauchy_all_odd_ge_5 hq_odd hq5 fun ε hε => ?_
  set M : ℕ := Nat.ceil (C / ε) + 1
  refine ⟨M, by omega, fun n hMn => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_ge : C / ε ≤ (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Nat.le_ceil (C / ε)]
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith
  have hle : C / (M : ℝ) ^ 3 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hε).mp hM_ge
    nlinarith
  exact le_trans (htao M n (by omega) hMn) hle

end Collatz.Wave251.AllRealMultifractalAndUniversalRajchman

/-! ## Axiom Audit on ALL Headline Public Theorems (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.h_m_eq_three_pow_mul_syrDist
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_unconditional_uniform_unit_atom_floor
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_universal_alpha_min_all_odd
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_collatz_3adic_supp_eq_units
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_collatz_3adic_supp_card
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_collatz_3adic_negative_moment_plateau
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_collatz_3adic_complete_all_real_Dk
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_collatz_3adic_alpha_max_eq_one
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.lemma_support_card_linear_growth_all_odd
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_box_dimension_D0_eq_one_all_odd
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.lemma_subadditive_Zk_upper_bound
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_valley_explosion_all_odd_ge_5
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.corollary_no_uniform_unit_atom_floor_all_odd_ge_5
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.theorem_fourier_slow_decay_all_odd_ge_5
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.corollary_no_exponential_fourier_decay_all_odd_ge_5
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.corollary_no_exponential_fourier_decay_odd_prime_ge_5
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.corollary_no_rapid_poly_fourier_decay_all_odd_ge_5
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.corollary_no_L1_density_cauchy_all_odd_ge_5
#print axioms Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.corollary_no_TaoProp114_all_odd_ge_5
