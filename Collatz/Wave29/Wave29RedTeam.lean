import Collatz.Wave25.Wave25RedTeam
import Collatz.Wave28.SFreeExcursionTailAndForcing
import Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions

/-!
# Wave 29R — Adversarial Red-Team Audit of Waves 26A–29B & Formalizing Tests 16 & 17

This module performs a rigorous, adversarial, and constructive red-team audit of the seven
target modules across Waves `26A`, `26B`, `27A`, `27B`, `28A`, `28B`, and `29B` (`84` audited
public theorems total; without importing or touching Wave 29A) and formalizes two new
acceptance gates — **Test 16 (Dual-Vise Intersection & Arithmetic Gate)** and **Test 17
(`5n + 1` Drift-Sign Separation & `c_∞ = ∞` Gate)** — directly in Lean 4:

1. **Section 1 (Pillar 1 — Frozen `Collatz.iter` Soundness & Edge-Case Audit):**
   - `wave26_to_29b_frozen_iter_anchor_audit`: independently verifies that all 7 audited modules
     anchor directly to frozen `Collatz.iter` (`Collatz/Statement.lean`), upgrades Wave 28A's
     `sturmClusterWord S K m` membership from `CompBin S K` to valley-anchored `ValidCompBin S K`,
     and confirms non-vacuous frozen-`iter` behavior.
   - `wave28a_q17_plus_q15_wave27a_sharper_audit`: formally certifies our subtle audit finding that
     at unconditional `q_17 + q_15 = (182,710,047, 289,588,573)`, Wave 27A's `3 S √S e^{-(7/50) T}`
     bound ALREADY yields `≥ 99.3% CompBin` & `≥ 98.1% ValidCompBin` — strictly sharper than
     Wave 28A's half-rate `O(ln S)` bound (`98.4% / 95.8%`) — isolating `RawFloor 71` `q_37` and
     `q_39 + q_37` as the true breakthrough regime of Wave 28A's `O(ln S)` prefactor.
2. **Section 2 (Pillar 2 — Test 16: Dual-Vise Intersection Gate & Exact `q_n` Shutoff Law):**
   - `dual_vise_full_entropy_survival_wall` (**Test 16A**): proves that for ANY corridor `(S, K)`
     and ANY threshold `m` (`1 ≤ m, 16 * m ≤ K`), concatenating a Sturmian prefix of length `4 * m`
     with ANY `v ∈ RaneyNonpos (S - 4*m) (K - c(4*m))` maps injectively into
     `SurvValid = {b ∈ ValidCompBin S K : m ≤ excursionPot S K b}` with `maxBinDisc = 0`, proving
     BOTH `K' * SurvValid.card ≥ choose(S - 4m - 1, K - cL - 1)` AND
     `K * 4^(4m) * SurvValid.card ≥ choose(S - 1, K - 1)` — so **every sublinear threshold
     `T_0 = o(K)` (including ALL convergents past `q_13`) leaves `2^{(1 - o(1)) H · S}` surviving
     words with FULL asymptotic Shannon entropy rate `H(K/S)`**!
   - `dual_vise_macroscopic_valley_and_subword_avoidance` (**Test 16B**): constructs an explicit
     injective family `dualViseSurvivor S K m : (Fin (K / 4) → Bool) → (Fin S → Bool)` of `2^{K/4}`
     words in `ValidCompBin S K` that SIMULTANEOUSLY satisfy `maxBinDisc = 0`,
     `excursionPot ≥ m` (surviving Waves 26A–28A), macroscopic valley depth `≥ K / 4` (evading
     Waves 24A–24B), AND via Wave 25R's `union_bound_subword_avoidance`, strictly more than
     `2^{K/4 - 1}` of them avoid EVERY forbidden subword family `F` with `(K / 4) * F.card < 2^(L_f - 1)`
     (evading Waves 24D–25A)!
   - `excursion_method_exact_qn_shutoff` (**Test 16C**): proves the exact general shutoff criterion
     `3 x_min (2^S - 3^K) ≤ 2^S ⇒ ExcludedCompBin = ExcludedValidCompBin = ∅`, instantiated on BOTH
     unconditional `q_21` (`T_u < 1`) AND **`RawFloor 71` `q_43`** (`T_71 ≈ 0.6305 < 1`, certified
     via a 46-digit `log_two_three_enclosure 50 56 44`).
3. **Section 3 (Pillar 3 — Test 17: `5n + 1` Divergence Mirror Barrier, Drift-Sign Separation & `c_∞ = ∞` Audit):**
   - `five_n_plus_one_benford_and_sturmian_mirror_barrier` (**Test 17A**): proves that EVERY
     diverging `5n + 1` orbit with `Summable (syr5Term x₀)` (`c_∞^{(5)} < ∞`) satisfies the EXACT
     SAME Euler-product log-phase identity, exact `bitLen` conservation (`bitLen + S_K = bitLen x₀ + 2K + M_K`),
     exact `S_K`-cancelling MSB-carry density `log₂ 5 - 2`, exact Sturmian MSB-carry boundary lock /
     `± 1` balance / `P(L) ≤ L + 1`, exact Benford leading-bit law `log₂(1 + 1 / w)` & syndeticity,
     AND exact zero-density `popcount ≤ B`, `zeroCount ≤ B`, `bitTransitions ≤ B`!
   - `three_vs_five_drift_sign_and_two_adic_separation` (**Test 17B**): proves the exact opposite-sign
     `2`-adic exponential decay laws separating `3n + 1` (`log₂ 3 < 2`, expanding `K`-step weight
     `≤ (19 / 20)^K → 0`) from `5n + 1` (`log₂ 5 > 2`, contracting `K`-step weight `≤ (99 / 100)^K → 0`).
   - `unconditional_benford_and_slow_divergence_audit` (**Constructive Red-Team Discovery + `c_∞ = ∞` Audit**):
     proves that Wave 28B's Benford leading-bit law AND Wave 29B's zero-density low `popcount` /
     `zeroCount` / `bitTransitions` ACTUALLY HOLD **100% UNCONDITIONALLY on EVERY `IsDivergentOrbit x₀`
     (INCLUDING `c_∞ = ∞`)** via uniform-in-`θ` Weyl equidistribution + slowly-varying phase
     `θ_{K+1} - θ_K = log₂(1 + 1/(3 x_K)) → 0`, whereas global single-phase Sturmian `O(1)`
     discrepancy genuinely FAILS when `¬ Summable (syrTerm x₀)` (`M_K - K(log₂ 3 - 1) → +∞`).
4. **Section 4 (Pillar 4 — Sealing Tests 16 & 17 Acceptance Gates for Waves 30–35):**
   - `wave29r_tests_16_and_17_frontier_gate`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave29R

open Collatz
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.CobhamTheorem
open Collatz.Wave14.DilationInvariance (MultIndep)
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
open Collatz.Wave23.HammingWeightStoppingAndBranching (popcount)
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave25R
open Collatz.Wave26.RaneyExcursionTypicalWordCycles
open Collatz.Wave26.GlobalIntegralityAndCarryDivergence
open Collatz.Wave27.ExponentialRaneyExcursionTail
open Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling
open Collatz.Wave28.SFreeExcursionTailAndForcing
open Collatz.Wave28.SturmianMahlerCarryAndMultiDefect
open Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions
open Filter Topology
open scoped Classical

/-! ## Section 1: Pillar 1 — Frozen `Collatz.iter` Soundness & Edge-Case Audit -/

section Pillar1Audit

/-- **Audit 1.1 (`wave26_to_29b_frozen_iter_anchor_audit`) — Direct Frozen `Collatz.iter`
Anchoring, Non-Vacuity & `sturmClusterWord` `ValidCompBin` Upgrade Across Waves 26A–29B:**
1. Every `RealizesBinWord S K n L b` (`b ∈ CompBin S K`) genuinely certifies a nontrivial frozen
   periodic orbit (`1 ≤ L`, `Collatz.iter L n = n`, `0 < n`, `∀ k, Collatz.iter k n ≠ 1`) with
   `3^K < 2^S` and `3 * 6174023681 * (2^S - 3^K) / 2^S ≤ excursionPot S K b`;
2. Wave 28A's `sturmClusterWord S K m` (`Corridor28 S K`, `1 ≤ m`, `16 * m ≤ K`) actually lies
   in valley-anchored `ValidCompBin S K` (`w (S - 1) = false`), not merely `CompBin S K`;
3. Every `IsDivergentOrbit x₀` (`x₀ % 2 = 1`) genuinely has unbounded `Collatz.iter` and never hits
   `1`, while `Collatz.iter 3 1 = 1` confirms non-vacuity of frozen `Collatz.iter`;
4. The headline exclusion & shadow-refutation theorems of Waves 26B, 27B, 28A, and 29B compose
   cleanly with zero circularity. -/
theorem wave26_to_29b_frozen_iter_anchor_audit :
    (∀ {S K n L : ℕ} {b : Fin S → Bool}, b ∈ CompBin S K → RealizesBinWord S K n L b →
      1 ≤ L ∧ Collatz.iter L n = n ∧ 0 < n ∧ (∀ k : ℕ, Collatz.iter k n ≠ 1) ∧
      3 ^ K < 2 ^ S ∧
      3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ excursionPot S K b) ∧
    (∀ {S K m : ℕ}, Corridor28 S K → 1 ≤ m → 16 * m ≤ K →
      sturmClusterWord S K m ∈ ValidCompBin S K) ∧
    ((Collatz.iter 3 1 = 1) ∧
      ∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
        (∀ B : ℕ, ∃ k : ℕ, B < Collatz.iter k x₀) ∧ (∀ k : ℕ, Collatz.iter k x₀ ≠ 1)) ∧
    (UnconditionalTypicalExclusion 182710047 289588573 984 1000 958 1000 ∧
      RawFloorTypicalExclusion 71 4640282259296926456 7354673373747273033 982 1000 952 1000 ∧
      (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 → ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = linGapSeq k)) ∧
      (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 → ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = denseGapSeq k)) ∧
      (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 → ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = critSubSeq k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S K n L b hb hreal
    have hcyc : IsNontrivialFrozenCycle n L := hreal.1
    have hlow := realizesBinWord_excursionPot_lower hb hreal
    exact ⟨hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2, hlow.1, hlow.2.1⟩
  · intro S K m hC hm1 h16m
    have hprop := sturmClusterWord_properties hC hm1 h16m
    have hcomp : sturmClusterWord S K m ∈ CompBin S K := hprop.1
    have hKS : K < S := corridor28_K_lt_S hC
    have hS1 : 1 < S := by rcases hC with ⟨hK, _, _⟩; omega
    have hcomp' := (mem_compBin_iff (by omega)).mp hcomp
    rw [mem_validCompBin_iff hS1]
    refine ⟨hcomp'.1, hcomp'.2, ?_⟩
    unfold sturmClusterWord
    dsimp only
    rcases hC with ⟨hK, hlo, _⟩
    have hL_lt : ¬ (S - 1 < 8 * m) := by omega
    have hMid_lt : ¬ (S - 1 < 8 * m + (K - (8 * m * K + S - 1) / S)) := by
      have hc_le : K - (8 * m * K + S - 1) / S ≤ K := Nat.sub_le _ _
      omega
    simp only [hL_lt, hMid_lt, ↓reduceIte]
  · refine ⟨by decide, fun x₀ hx₀ hdiv => ⟨hdiv, fun k hk => ?_⟩⟩
    have hsplit : ∀ a b n : ℕ, Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
      intro a
      induction a with
      | zero => intro b n; simp [Collatz.iter]
      | succ a iha =>
        intro b n
        rw [Nat.succ_add]
        exact iha b (Collatz.step n)
    have hcyc1 : ∀ t : ℕ, Collatz.iter t 1 ≤ 4 := by
      intro t
      have hmod : Collatz.iter t 1 = Collatz.iter (t % 3) 1 := by
        have hper : ∀ q r : ℕ, Collatz.iter (3 * q + r) 1 = Collatz.iter r 1 := by
          intro q
          induction q with
          | zero => intro r; simp
          | succ q ih =>
            intro r
            have hadd : 3 * (q + 1) + r = 3 + (3 * q + r) := by omega
            rw [hadd, hsplit, show Collatz.iter 3 1 = 1 by decide, ih]
        have hdiv3 : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
        conv_lhs => rw [← hdiv3]
        exact hper (t / 3) (t % 3)
      rw [hmod]
      have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
      interval_cases (t % 3) <;> decide
    let M := ((Finset.range (k + 1)).sup (fun i => Collatz.iter i x₀)) + 4
    obtain ⟨m, hm⟩ := hdiv M
    by_cases hmk : m ≤ k
    · have hle : Collatz.iter m x₀ ≤ (Finset.range (k + 1)).sup (fun i => Collatz.iter i x₀) :=
        Finset.le_sup (f := fun i => Collatz.iter i x₀) (Finset.mem_range.mpr (by omega))
      omega
    · have hm_eq : m = k + (m - k) := by omega
      rw [hm_eq, hsplit, hk] at hm
      have h4 := hcyc1 (m - k)
      omega
  · exact ⟨wave28a_unconditional_q17_plus_q15_exclusion,
      wave28a_barina_q37_and_q39_plus_q37_exclusions.1,
      wave26b_kills_linear_gap_aperiodic_shadows.2.2.2.2.2,
      wave27b_kills_seven_times_denser_aperiodic_shadow.2.2.2.2.2.2,
      wave29b_kills_critical_drift_sublinear_shadow.2.2.2.2.2.2⟩

private lemma q1715_gap_cert :
    182710047 * log3Hi42 < 289588573 * log2Lo42 ∧
    let gN := 289588573 * log2Lo42 - 182710047 * log3Hi42
    255 * (10 ^ 42 + gN) ≤ 3 * 6174023681 * gN ∧
    9 * 289588573 ^ 3 * 1000 ^ 2 ≤ 7 ^ 2 * 2 ^ 102 ∧
    9 * 289588573 ^ 3 * 289588572 ^ 2 * 1000 ^ 2 ≤ 19 ^ 2 * 2 ^ 102 * 106878526 ^ 2 := by
  decide +kernel

/-- **Audit 1.2 (`wave28a_q17_plus_q15_wave27a_sharper_audit`) — Subtle Audit Finding at `q_17 + q_15`:**
Wave 28A introduced `q_17 + q_15 = (182,710,047, 289,588,573)` using its half-rate `O(ln S)` tail
(`≥ 98.4% CompBin` & `≥ 95.8% ValidCompBin`). This audit theorem certifies directly via Wave 27A's
`excursionPot_exponential_tail` (`3 S √S · exp(-(7/50) T)`) that Wave 27A's OLD exponential tail
ALREADY achieves **`≥ 99.3% CompBin` AND `≥ 98.1% ValidCompBin`** at `q_17 + q_15` — strictly
sharper than Wave 28A's half-rate bound! Thus the genuine breakthrough of Wave 28A's `O(ln S)`
prefactor is in the massive-`S` regime (`RawFloor 71` `q_37` and `q_39 + q_37`), where `3 S √S`
exceeds `10^{28}` while `O(ln S)` stays `O(10^8)`. -/
private lemma uncond_exp51_exclusion_of_cert (K S : ℕ)
    (hK16 : 16 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (hpos : K * log3Hi42 < S * log2Lo42)
    (hT255_N : 255 * (10 ^ 42 + (S * log2Lo42 - K * log3Hi42)) ≤ 3 * 6174023681 * (S * log2Lo42 - K * log3Hi42))
    (hComp_N : 9 * S ^ 3 * 1000 ^ 2 ≤ 7 ^ 2 * 2 ^ 102)
    (hValid_N : 9 * S ^ 3 * (S - 1) ^ 2 * 1000 ^ 2 ≤ 19 ^ 2 * 2 ^ 102 * (S - K) ^ 2) :
    UnconditionalTypicalExclusion K S 993 1000 981 1000 := by
  set T : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  obtain ⟨h32, hdiv_ge⟩ := two_pow_sub_three_pow_div_ge hpos
  set gN : ℕ := S * log2Lo42 - K * log3Hi42
  have hden_pos : (0 : ℝ) < (10 : ℝ) ^ 42 + (gN : ℝ) := by positivity
  have hT255 : (255 : ℝ) ≤ T := by
    have hmul : (255 : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ 3 * (6174023681 : ℝ) * (gN : ℝ) := by
      exact_mod_cast hT255_N
    have hfrac : (255 : ℝ) ≤ 3 * (6174023681 : ℝ) * ((gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ hden_pos]; linarith
    have hstep : 3 * (6174023681 : ℝ) * ((gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))) ≤ T := by
      have hT_eq : T = 3 * (6174023681 : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) := by
        dsimp only [T]; rw [mul_div_assoc']
      rw [hT_eq]
      exact mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
    exact le_trans hfrac hstep
  have hexp51 : Real.exp (-(7 / 50 : ℝ) * T) ≤ (2 : ℝ) ^ (-(51 : ℤ)) :=
    exp_neg_seven_fiftieths_le_two_zpow (k2 := 51) (by push_cast; linarith)
  have htail := excursionPot_exponential_tail (S := S) (K := K) hK16 hlo hhi T
  have h2_51_pos : (0 : ℝ) < (2 : ℝ) ^ 51 := by positivity
  have hzpow : (2 : ℝ) ^ (-(51 : ℤ)) = 1 / (2 : ℝ) ^ 51 := by
    norm_num
  have hcoeff_comp : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) ≤ 7 / 1000 := by
    have h1 : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) ≤
        (3 * (S : ℝ) * Real.sqrt (S : ℝ)) / (2 : ℝ) ^ 51 := by
      have hm := mul_le_mul_of_nonneg_left hexp51 (by positivity : (0 : ℝ) ≤ 3 * (S : ℝ) * Real.sqrt (S : ℝ))
      rw [hzpow, mul_one_div] at hm
      exact hm
    have h2 : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) / (2 : ℝ) ^ 51 ≤ 7 / 1000 := by
      rw [div_le_iff₀ h2_51_pos]
      have hsq : (3 * (S : ℝ) * Real.sqrt (S : ℝ) * 1000) ^ 2 ≤ (7 * (2 : ℝ) ^ 51) ^ 2 := by
        have hsr : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt (by positivity)
        have hLHS : (3 * (S : ℝ) * Real.sqrt (S : ℝ) * 1000) ^ 2 = 9 * (S : ℝ) ^ 3 * 1000 ^ 2 := by
          calc (3 * (S : ℝ) * Real.sqrt (S : ℝ) * 1000) ^ 2
              = 9 * (S : ℝ) ^ 2 * (Real.sqrt (S : ℝ)) ^ 2 * 1000 ^ 2 := by ring
            _ = 9 * (S : ℝ) ^ 2 * (S : ℝ) * 1000 ^ 2 := by rw [hsr]
            _ = 9 * (S : ℝ) ^ 3 * 1000 ^ 2 := by ring
        have hRHS : (7 * (2 : ℝ) ^ 51) ^ 2 = 7 ^ 2 * (2 : ℝ) ^ 102 := by ring
        rw [hLHS, hRHS]
        exact_mod_cast hComp_N
      have hlin := le_of_sq_le_sq hsq (by positivity)
      linarith
    exact le_trans h1 h2
  have hSK_posN : 0 < S - K := by omega
  have hcoeff_valid :
      (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
        (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) ≤ 19 / 1000 := by
    have hSK_pos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast hSK_posN
    have h1 : (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * Real.exp (-(7 / 50 : ℝ) * T) *
          (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) ≤
        (3 * (S : ℝ) * Real.sqrt (S : ℝ) * ((S - 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ 51 * ((S - K : ℕ) : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hexp51 (by positivity : (0 : ℝ) ≤ 3 * (S : ℝ) * Real.sqrt (S : ℝ))
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))
      rw [hzpow] at hm2
      calc _ ≤ (3 * (S : ℝ) * Real.sqrt (S : ℝ)) * (1 / (2 : ℝ) ^ 51) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) := hm2
        _ = (3 * (S : ℝ) * Real.sqrt (S : ℝ) * ((S - 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ 51 * ((S - K : ℕ) : ℝ)) := by ring
    have h2 : (3 * (S : ℝ) * Real.sqrt (S : ℝ) * ((S - 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ 51 * ((S - K : ℕ) : ℝ)) ≤ 19 / 1000 := by
      rw [div_le_iff₀ (mul_pos h2_51_pos hSK_pos)]
      have hsq : (3 * (S : ℝ) * Real.sqrt (S : ℝ) * ((S - 1 : ℕ) : ℝ) * 1000) ^ 2 ≤
          (19 * ((2 : ℝ) ^ 51 * ((S - K : ℕ) : ℝ))) ^ 2 := by
        have hsr : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt (by positivity)
        have hLHS : (3 * (S : ℝ) * Real.sqrt (S : ℝ) * ((S - 1 : ℕ) : ℝ) * 1000) ^ 2 =
            9 * (S : ℝ) ^ 3 * ((S - 1 : ℕ) : ℝ) ^ 2 * 1000 ^ 2 := by
          calc _ = 9 * (S : ℝ) ^ 2 * (Real.sqrt (S : ℝ)) ^ 2 * ((S - 1 : ℕ) : ℝ) ^ 2 * 1000 ^ 2 := by ring
            _ = 9 * (S : ℝ) ^ 2 * (S : ℝ) * ((S - 1 : ℕ) : ℝ) ^ 2 * 1000 ^ 2 := by rw [hsr]
            _ = 9 * (S : ℝ) ^ 3 * ((S - 1 : ℕ) : ℝ) ^ 2 * 1000 ^ 2 := by ring
        have hRHS : (19 * ((2 : ℝ) ^ 51 * ((S - K : ℕ) : ℝ))) ^ 2 =
            19 ^ 2 * (2 : ℝ) ^ 102 * ((S - K : ℕ) : ℝ) ^ 2 := by ring
        rw [hLHS, hRHS]
        exact_mod_cast hValid_N
      have hlin := le_of_sq_le_sq hsq (by positivity)
      linarith
    exact le_trans h1 h2
  have hpart_comp : ((ExcludedCompBin S K T).card : ℝ) +
      (((CompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) =
      (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hnat : (ExcludedCompBin S K T).card +
        ((CompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card = (CompBin S K).card :=
      Finset.card_filter_add_card_filter_not (s := CompBin S K) (p := fun b => excursionPot S K b < T)
    rw [compBin_card (by omega) (by omega)] at hnat
    exact_mod_cast hnat
  have hpart_valid : ((ExcludedValidCompBin S K T).card : ℝ) +
      (((ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) =
      (Nat.choose (S - 2) (K - 1) : ℝ) := by
    have hnat : (ExcludedValidCompBin S K T).card +
        ((ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card = (ValidCompBin S K).card :=
      Finset.card_filter_add_card_filter_not (s := ValidCompBin S K) (p := fun b => excursionPot S K b < T)
    rw [validCompBin_card (by omega) (by omega)] at hnat
    exact_mod_cast hnat
  have hsurv_comp : (((CompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) ≤
      (7 / 1000 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) :=
    le_trans htail.1 (mul_le_mul_of_nonneg_right hcoeff_comp (Nat.cast_nonneg _))
  have hsurv_valid : (((ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)).card : ℝ) ≤
      (19 / 1000 : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) :=
    le_trans htail.2 (mul_le_mul_of_nonneg_right hcoeff_valid (Nat.cast_nonneg _))
  refine ⟨h32, ?_, ?_, ?_⟩
  · change ((993 : ℝ) / (1000 : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤ ((ExcludedCompBin S K T).card : ℝ)
    linarith
  · change ((981 : ℝ) / (1000 : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤ ((ExcludedValidCompBin S K T).card : ℝ)
    linarith
  · intro b hb n L hreal
    have hbC : b ∈ CompBin S K := (Finset.mem_filter.mp hb).1
    have hlt : excursionPot S K b < T := (Finset.mem_filter.mp hb).2
    have hge : T ≤ excursionPot S K b := (realizesBinWord_excursionPot_lower hbC hreal).2.1
    linarith

theorem wave28a_q17_plus_q15_wave27a_sharper_audit :
    UnconditionalTypicalExclusion 182710047 289588573 993 1000 981 1000 :=
  uncond_exp51_exclusion_of_cert 182710047 289588573
    (by decide) (by decide) (by decide)
    q1715_gap_cert.1 q1715_gap_cert.2.1 q1715_gap_cert.2.2.1 q1715_gap_cert.2.2.2

end Pillar1Audit

/-! ## Section 2: Pillar 2 — Test 16 (Dual-Vise Intersection Gate & Exact `q_n` Shutoff Law) -/

section Pillar2Test16DualVise

/-- Sturmian ceiling step function `c(t) = ⌈t * K / S⌉ = (t * K + S - 1) / S`. -/
def sturmCeil (S K t : ℕ) : ℕ :=
  (t * K + S - 1) / S

private lemma sturmCeil_zero {S K : ℕ} (hS : 1 ≤ S) : sturmCeil S K 0 = 0 := by
  unfold sturmCeil
  exact Nat.div_eq_of_lt (by omega)

private lemma sturmCeil_one {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S) : sturmCeil S K 1 = 1 := by
  unfold sturmCeil
  rw [one_mul]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private lemma sturmCeil_step {S K t : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S) :
    sturmCeil S K (t + 1) = sturmCeil S K t ∨ sturmCeil S K (t + 1) = sturmCeil S K t + 1 := by
  unfold sturmCeil
  have hS : 0 < S := by omega
  have hmul_add : (t + 1) * K = t * K + K := by ring
  have h1 : t * K + S - 1 ≤ (t + 1) * K + S - 1 := by rw [hmul_add]; omega
  have h2 : (t + 1) * K + S - 1 ≤ (t * K + S - 1) + S := by rw [hmul_add]; omega
  have hlo : (t * K + S - 1) / S ≤ ((t + 1) * K + S - 1) / S := Nat.div_le_div_right h1
  have hhi : ((t + 1) * K + S - 1) / S ≤ (t * K + S - 1) / S + 1 := by
    calc ((t + 1) * K + S - 1) / S
        ≤ ((t * K + S - 1) + S) / S := Nat.div_le_div_right h2
      _ = (t * K + S - 1) / S + 1 := Nat.add_div_right _ hS
  omega

private lemma sturmCeil_bounds {S K t : ℕ} (hS : 1 ≤ S) :
    t * K ≤ sturmCeil S K t * S ∧ sturmCeil S K t * S ≤ t * K + S - 1 := by
  unfold sturmCeil
  have hdiv := Nat.div_add_mod (t * K + S - 1) S
  have hmod := Nat.mod_lt (t * K + S - 1) (show 0 < S by omega)
  have hmul : S * ((t * K + S - 1) / S) = ((t * K + S - 1) / S) * S := mul_comm _ _
  omega

private lemma sturmCeil_one_tight {S K i : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    (hstep : sturmCeil S K (i + 1) = sturmCeil S K i + 1) :
    sturmCeil S K i * S < i * K + K := by
  have hS : 1 ≤ S := by omega
  have hge : (sturmCeil S K i + 1) * S ≤ (i + 1) * K + S - 1 := by
    rw [← hstep]
    exact (sturmCeil_bounds hS).2
  have h1 : (sturmCeil S K i + 1) * S = sturmCeil S K i * S + S := by ring
  have h2 : (i + 1) * K = i * K + K := by ring
  omega

private lemma sturmCeil_le_self {S K t : ℕ} (hKS : K ≤ S) (hS : 1 ≤ S) :
    sturmCeil S K t ≤ t := by
  unfold sturmCeil
  have hmul : t * K ≤ t * S := Nat.mul_le_mul_left t hKS
  have h1 : t * K + S - 1 < (t + 1) * S := by
    rw [show (t + 1) * S = t * S + S by ring]; omega
  have h2 : (t * K + S - 1) / S < t + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
  omega

private lemma onesBefore_sturmPrefix {S K L : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    (w : Fin S → Bool) (hL : L ≤ S)
    (hpref : ∀ i : Fin S, i.1 < L → w i = decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1))
    (t : ℕ) (ht : t ≤ L) :
    onesBefore w t = sturmCeil S K t := by
  induction t with
  | zero =>
    rw [onesBefore_zero, sturmCeil_zero (by omega)]
  | succ t ih =>
    rw [onesBefore_succ w (by omega), ih (by omega), hpref ⟨t, by omega⟩ (show t < L by omega)]
    rcases sturmCeil_step (t := t) hK hKS with heq | hinc
    · simp [heq]
    · simp [hinc]

private lemma excursionPot_ge_of_sturmPrefix {S K L : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    (hL : L ≤ S) {w : Fin S → Bool} (hmax0 : maxBinDisc S K w = 0)
    (hpref : ∀ i : Fin S, i.1 < L → w i = decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1)) :
    (sturmCeil S K L : ℝ) / 2 ≤ excursionPot S K w := by
  unfold excursionPot
  set A := (Finset.univ : Finset (Fin S)).filter (fun i => i.1 < L ∧ w i = true)
  set B := (Finset.univ : Finset (Fin S)).filter (fun i => w i = true)
  have hAB : A ⊆ B := fun i hi => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  have hsum_ge : ∑ i ∈ A, (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) ≤
      ∑ i ∈ B, (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ => Real.rpow_nonneg (by norm_num) _
  have hterm : ∀ i ∈ A, (1 / 2 : ℝ) ≤
      (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) := by
    intro i hi
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hstep : sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1 := by
      have hw := hpref i hi.1
      rw [hi.2] at hw
      exact of_decide_eq_true hw.symm
    have htight := sturmCeil_one_tight hK hKS hstep
    have hob : onesBefore w i.1 = sturmCeil S K i.1 :=
      onesBefore_sturmPrefix hK hKS w hL hpref i.1 (le_of_lt hi.1)
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hexp_ge : (-1 : ℝ) ≤ -(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ)) := by
      rw [hmax0, zero_sub]
      unfold binDisc
      rw [hob]
      have hbound : ((sturmCeil S K i.1 : ℤ) * (S : ℤ) - (i.1 : ℤ) * (K : ℤ) : ℤ) ≤ (K : ℤ) := by
        omega
      have hboundR : ((sturmCeil S K i.1 : ℝ) * (S : ℝ) - (i.1 : ℝ) * (K : ℝ)) ≤ (K : ℝ) := by
        exact_mod_cast hbound
      have hdiv : ((sturmCeil S K i.1 : ℝ) * (S : ℝ) - (i.1 : ℝ) * (K : ℝ)) / (K : ℝ) ≤ 1 :=
        (div_le_one hKR).mpr hboundR
      have hcast : (-((i.1 : ℤ) * (K : ℤ) - (sturmCeil S K i.1 : ℤ) * (S : ℤ)) : ℤ) =
          (sturmCeil S K i.1 : ℤ) * (S : ℤ) - (i.1 : ℤ) * (K : ℤ) := by ring
      rw [hcast]
      push_cast
      linarith
    have hpow : (2 : ℝ) ^ (-1 : ℝ) ≤
        (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    have h2m1 : (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) := by norm_num
    linarith
  have hcardA : A.card = sturmCeil S K L := by
    have hob := onesBefore_sturmPrefix hK hKS w hL hpref L le_rfl
    unfold onesBefore at hob
    exact hob
  calc (sturmCeil S K L : ℝ) / 2
      = (A.card : ℝ) * (1 / 2 : ℝ) := by rw [hcardA]; ring
    _ = ∑ _i ∈ A, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ B, (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) := hsum_ge

private lemma maxBinDisc_eq_zero_of_all_nonpos {S K : ℕ} (hS : 0 < S) {w : Fin S → Bool}
    (hall : ∀ t : ℕ, t ≤ S → binDisc S K w t ≤ 0) :
    maxBinDisc S K w = 0 := by
  rw [maxBinDisc_eq_sup' hS]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => hall i.1 (le_of_lt i.2)
  · have h0 : binDisc S K w 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
    rw [← h0]
    exact Finset.le_sup' (f := fun i : Fin S => binDisc S K w i.1) (Finset.mem_univ ⟨0, hS⟩)

/-- Concatenation of the Sturmian prefix of length `4 * m` with a suffix `v : Fin (S - 4*m) → Bool`. -/
def sturmConcat (S K m : ℕ) (v : Fin (S - 4 * m) → Bool) : Fin S → Bool :=
  fun i =>
    if h : i.1 < 4 * m then
      decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1)
    else
      v ⟨i.1 - 4 * m, by omega⟩

private lemma onesBefore_sturmConcat_tail {S K m : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S) (h4m : 4 * m ≤ S)
    (v : Fin (S - 4 * m) → Bool) (j : ℕ) (hj : j ≤ S - 4 * m) :
    onesBefore (sturmConcat S K m v) (4 * m + j) =
      sturmCeil S K (4 * m) + onesBefore v j := by
  induction j with
  | zero =>
    rw [Nat.add_zero, onesBefore_zero, Nat.add_zero]
    exact onesBefore_sturmPrefix hK hKS (sturmConcat S K m v) h4m
      (fun i hi => by unfold sturmConcat; simp [hi]) (4 * m) le_rfl
  | succ j ih =>
    rw [show 4 * m + (j + 1) = (4 * m + j) + 1 by omega,
        onesBefore_succ _ (by omega),
        onesBefore_succ v (by omega), ih (by omega)]
    unfold sturmConcat
    have hnot : ¬ (4 * m + j < 4 * m) := by omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨4 * m + j - 4 * m, by omega⟩ : Fin (S - 4 * m)) = ⟨j, by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx]
    omega

private lemma choose_step_le_four_same (n k : ℕ) (hk : k ≤ n) (h4 : n + 1 ≤ 4 * (n + 1 - k)) :
    Nat.choose (n + 1) k ≤ 4 * Nat.choose n k := by
  have hrec : (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
    have hs1 : Nat.choose (n + 1) k = Nat.choose (n + 1) (n + 1 - k) := (Nat.choose_symm (by omega)).symm
    have hs2 : Nat.choose n k = Nat.choose n (n - k) := (Nat.choose_symm hk).symm
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    rw [hs1, hs2, hsub]
    have := Nat.add_one_mul_choose_eq n (n - k)
    linarith
  have hpos : 0 < n + 1 - k := by omega
  have hmul : (n + 1 - k) * Nat.choose (n + 1) k ≤ (n + 1 - k) * (4 * Nat.choose n k) := by
    calc (n + 1 - k) * Nat.choose (n + 1) k
        = (n + 1) * Nat.choose n k := hrec
      _ ≤ (4 * (n + 1 - k)) * Nat.choose n k := Nat.mul_le_mul_right _ h4
      _ = (n + 1 - k) * (4 * Nat.choose n k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma choose_step_le_four_succ (n k : ℕ) (h4 : n + 1 ≤ 4 * (k + 1)) :
    Nat.choose (n + 1) (k + 1) ≤ 4 * Nat.choose n k := by
  have hrec : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
    have := Nat.add_one_mul_choose_eq n k; linarith
  have hmul : (k + 1) * Nat.choose (n + 1) (k + 1) ≤ (k + 1) * (4 * Nat.choose n k) := by
    calc (k + 1) * Nat.choose (n + 1) (k + 1)
        = (n + 1) * Nat.choose n k := hrec
      _ ≤ (4 * (k + 1)) * Nat.choose n k := Nat.mul_le_mul_right _ h4
      _ = (k + 1) * (4 * Nat.choose n k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma choose_sturm_prefix_ratio {S K L : ℕ} (hC : Corridor28 S K) (h4L : 4 * L ≤ K) :
    Nat.choose (S - 1) (K - 1) ≤ 4 ^ L * Nat.choose (S - L - 1) (K - sturmCeil S K L - 1) := by
  rcases hC with ⟨hK, hlo, hhi⟩
  have hKS : K < S := by omega
  have hS : 1 ≤ S := by omega
  suffices h : ∀ t : ℕ, t ≤ L →
      Nat.choose (S - 1) (K - 1) ≤ 4 ^ t * Nat.choose (S - t - 1) (K - sturmCeil S K t - 1) by
    exact h L le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    rw [sturmCeil_zero hS]
    simp
  | succ t ih =>
    intro ht
    have iht := ih (by omega)
    have hct_le : sturmCeil S K t ≤ t := sturmCeil_le_self (le_of_lt hKS) hS
    have hct_half : t ≤ 2 * sturmCeil S K t := by
      have hb := (sturmCeil_bounds (S := S) (K := K) (t := t) hS).1
      nlinarith
    have hct1_le : sturmCeil S K (t + 1) ≤ t + 1 := sturmCeil_le_self (le_of_lt hKS) hS
    have hstep_ch :
        Nat.choose (S - t - 1) (K - sturmCeil S K t - 1) ≤
          4 * Nat.choose (S - (t + 1) - 1) (K - sturmCeil S K (t + 1) - 1) := by
      have hSsub : S - t - 1 = (S - (t + 1) - 1) + 1 := by omega
      rcases sturmCeil_step (t := t) hK (le_of_lt hKS) with heq | hinc
      · rw [heq, hSsub]
        exact choose_step_le_four_same (S - (t + 1) - 1) (K - sturmCeil S K t - 1)
          (by omega) (by omega)
      · have hKsub : K - sturmCeil S K t - 1 = (K - sturmCeil S K (t + 1) - 1) + 1 := by omega
        rw [hSsub, hKsub]
        exact choose_step_le_four_succ (S - (t + 1) - 1) (K - sturmCeil S K (t + 1) - 1) (by omega)
    calc Nat.choose (S - 1) (K - 1)
        ≤ 4 ^ t * Nat.choose (S - t - 1) (K - sturmCeil S K t - 1) := iht
      _ ≤ 4 ^ t * (4 * Nat.choose (S - (t + 1) - 1) (K - sturmCeil S K (t + 1) - 1)) :=
          Nat.mul_le_mul_left _ hstep_ch
      _ = 4 ^ (t + 1) * Nat.choose (S - (t + 1) - 1) (K - sturmCeil S K (t + 1) - 1) := by
          rw [pow_succ]; ring

/-- **Test 16A (`dual_vise_full_entropy_survival_wall`) — Full Asymptotic Entropy Survival of
Every Sublinear Raney-Excursion Threshold:**
For EVERY `(S, K)` in `Corridor28 S K` and EVERY threshold `m : ℕ` with `1 ≤ m` and `16 * m ≤ K`,
let `L := 4 * m`, `cL := sturmCeil S K L`, `S' := S - L`, `K' := K - cL`, and
`SurvValid := (ValidCompBin S K).filter (fun b => (m : ℝ) ≤ excursionPot S K b)`. Then:
1. Every `v ∈ RaneyNonpos S' K'` maps **injectively** via `sturmConcat S K m v` into `SurvValid`
   with `maxBinDisc S K (sturmConcat S K m v) = 0`;
2. **Exact Combinatorial Cardinality Lower Bounds:**
   `K' * SurvValid.card ≥ choose(S - 4*m - 1, K - cL - 1)` AND
   `K * 4^(4*m) * SurvValid.card ≥ choose(S - 1, K - 1)` (matching Wave 27A/28A's `exp(-λ m)`
   upper bound up to the exponent constant!);
3. **Full-Entropy Survival Law:**
   `log(choose(S - 1, K - 1)) / K - (4 * m * log 4 + log K) / K ≤ log(SurvValid.card) / K`,
   proving that ANY sublinear threshold `m = o(K)` (including ALL convergents past `q_13`) leaves
   **`2^{(1 - o(1)) H · S}` surviving words with ZERO Shannon-entropy-rate loss**! -/
theorem dual_vise_full_entropy_survival_wall {S K m : ℕ} (hC : Corridor28 S K)
    (hm1 : 1 ≤ m) (h16m : 16 * m ≤ K) :
    let L := 4 * m
    let cL := sturmCeil S K L
    let S' := S - L
    let K' := K - cL
    let SurvValid := (ValidCompBin S K).filter (fun b => (m : ℝ) ≤ excursionPot S K b)
    (1 ≤ K' ∧ K' < S') ∧
    (∀ v ∈ RaneyNonpos S' K',
      sturmConcat S K m v ∈ SurvValid ∧ maxBinDisc S K (sturmConcat S K m v) = 0) ∧
    (Function.Injective (sturmConcat S K m)) ∧
    Nat.choose (S' - 1) (K' - 1) ≤ K' * SurvValid.card ∧
    Nat.choose (S - 1) (K - 1) ≤ K * 4 ^ (4 * m) * SurvValid.card ∧
    (Real.log (Nat.choose (S - 1) (K - 1) : ℝ) / (K : ℝ) -
      ((4 * (m : ℝ)) * Real.log 4 + Real.log (K : ℝ)) / (K : ℝ) ≤
      Real.log (SurvValid.card : ℝ) / (K : ℝ)) := by
  dsimp only
  set L := 4 * m
  set cL := sturmCeil S K L
  set S' := S - L
  set K' := K - cL
  set SurvValid := (ValidCompBin S K).filter (fun b => (m : ℝ) ≤ excursionPot S K b)
  rcases hC with ⟨hK, hlo, hhi⟩
  have hKS : K < S := by omega
  have hS : 1 ≤ S := by omega
  have hcL_le : cL ≤ L := sturmCeil_le_self (le_of_lt hKS) hS
  have hcL_half : L ≤ 2 * cL := by
    have hb := (sturmCeil_bounds (S := S) (K := K) (t := L) hS).1
    nlinarith
  have hK'1 : 1 ≤ K' := by omega
  have hK'S' : K' < S' := by omega
  have h4mS : L < S := by omega
  -- 1. Membership & `maxBinDisc = 0` for every `v ∈ RaneyNonpos S' K'`
  have hmem : ∀ v ∈ RaneyNonpos S' K',
      sturmConcat S K m v ∈ SurvValid ∧ maxBinDisc S K (sturmConcat S K m v) = 0 := by
    intro v hv
    rw [mem_raneyNonpos_iff] at hv
    rcases hv with ⟨hv_comp, hv_disc⟩
    have hv_bin : onesCount v = K' := ((mem_compBin_iff (by omega)).mp hv_comp).1
    set w := sturmConcat S K m v
    have hpref : ∀ i : Fin S, i.1 < L →
        w i = decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1) := by
      intro i hi; unfold w sturmConcat
      have hi' : i.1 < 4 * m := hi
      simp only [hi', ↓reduceDIte]
    have hones_w : onesCount w = K := by
      rw [← onesBefore_eq_onesCount w le_rfl]
      have hS_eq : 4 * m + (S - 4 * m) = S := by omega
      have htail := onesBefore_sturmConcat_tail hK (le_of_lt hKS) (le_of_lt h4mS) v (S - 4 * m) le_rfl
      rw [hS_eq] at htail
      have hv_ob : onesBefore v (S - 4 * m) = onesCount v := onesBefore_eq_onesCount v le_rfl
      have hL_eq : sturmCeil S K (4 * m) = cL := rfl
      rw [htail, hv_ob, hv_bin, hL_eq]
      dsimp only [K']; omega
    have hw0 : w ⟨0, by omega⟩ = true := by
      rw [hpref ⟨0, by omega⟩ (show 0 < L by omega), sturmCeil_zero hS, sturmCeil_one hK (le_of_lt hKS)]
      decide
    -- Every `v ∈ RaneyNonpos S' K'` with `K' < S'` MUST end in `false`!
    have hv_last : v ⟨S' - 1, by omega⟩ = false := by
      by_contra htrue
      have hvt : v ⟨S' - 1, by omega⟩ = true := by cases h : v ⟨S' - 1, by omega⟩ <;> simp_all
      have hob_last : onesBefore v (S' - 1) + 1 = K' := by
        have h1 := onesBefore_succ v (t := S' - 1) (by omega)
        have hS'eq : S' - 1 + 1 = S' := by omega
        rw [hS'eq, onesBefore_eq_onesCount v le_rfl, hv_bin, hvt] at h1
        simpa using h1.symm
      have hd := hv_disc (S' - 1) (by omega)
      unfold binDisc at hd
      have hpos : (0 : ℤ) < ((S' - 1 : ℕ) : ℤ) * (K' : ℤ) - (onesBefore v (S' - 1) : ℤ) * (S' : ℤ) := by
        have hS'1 : ((S' - 1 : ℕ) : ℤ) = (S' : ℤ) - 1 := by omega
        have hobZ : (onesBefore v (S' - 1) : ℤ) = (K' : ℤ) - 1 := by omega
        rw [hS'1, hobZ]
        nlinarith
      omega
    have hw_last : w ⟨S - 1, by omega⟩ = false := by
      unfold w sturmConcat
      have hnot : ¬ (S - 1 < 4 * m) := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨S - 1 - 4 * m, by omega⟩ : Fin S') = ⟨S' - 1, by omega⟩ := by ext; dsimp only; omega
      rw [hidx, hv_last]
    have hw_valid : w ∈ ValidCompBin S K := by
      rw [mem_validCompBin_iff (by omega)]
      exact ⟨hones_w, hw0, hw_last⟩
    -- Exact nonpositivity on all `t ≤ S` via the ring identity
    have hall_nonpos : ∀ t : ℕ, t ≤ S → binDisc S K w t ≤ 0 := by
      intro t ht
      by_cases htL : t ≤ L
      · unfold binDisc
        rw [onesBefore_sturmPrefix hK (le_of_lt hKS) w (le_of_lt h4mS) hpref t htL]
        have hb := (sturmCeil_bounds (S := S) (K := K) (t := t) hS).1
        have hbZ : (t : ℤ) * (K : ℤ) ≤ (sturmCeil S K t : ℤ) * (S : ℤ) := by exact_mod_cast hb
        omega
      · set j := t - L
        have hj : j ≤ S' := by omega
        have ht_eq : t = L + j := by omega
        rw [ht_eq]
        have hob := onesBefore_sturmConcat_tail hK (le_of_lt hKS) (le_of_lt h4mS) v j hj
        have hdv : binDisc S' K' v j ≤ 0 := hv_disc j hj
        have hΔ : (0 : ℤ) ≤ (cL : ℤ) * (S : ℤ) - (L : ℤ) * (K : ℤ) := by
          have hb := (sturmCeil_bounds (S := S) (K := K) (t := L) hS).1
          have hbZ : (L : ℤ) * (K : ℤ) ≤ (cL : ℤ) * (S : ℤ) := by exact_mod_cast hb
          omega
        have hS'Z : (S' : ℤ) = (S : ℤ) - (L : ℤ) := by omega
        have hK'Z : (K' : ℤ) = (K : ℤ) - (cL : ℤ) := by omega
        have hid : (S' : ℤ) * binDisc S K w (L + j) =
            (S : ℤ) * binDisc S' K' v j - ((S' : ℤ) - (j : ℤ)) * ((cL : ℤ) * (S : ℤ) - (L : ℤ) * (K : ℤ)) := by
          unfold binDisc
          rw [hob]
          push_cast
          rw [hS'Z, hK'Z]
          ring
        have hprod_le : (S' : ℤ) * binDisc S K w (L + j) ≤ 0 := by
          rw [hid]
          have h1 : (S : ℤ) * binDisc S' K' v j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hdv
          have h2 : 0 ≤ ((S' : ℤ) - (j : ℤ)) * ((cL : ℤ) * (S : ℤ) - (L : ℤ) * (K : ℤ)) :=
            mul_nonneg (by omega) hΔ
          linarith
        have hS'pos : (0 : ℤ) < (S' : ℤ) := by omega
        nlinarith
    have hmax0 : maxBinDisc S K w = 0 := maxBinDisc_eq_zero_of_all_nonpos (by omega) hall_nonpos
    have hpot : (m : ℝ) ≤ excursionPot S K w := by
      have h1 := excursionPot_ge_of_sturmPrefix hK (le_of_lt hKS) (le_of_lt h4mS) hmax0 hpref
      have h2m : (2 * m : ℝ) ≤ (cL : ℝ) := by exact_mod_cast (show 2 * m ≤ cL by omega)
      linarith
    exact ⟨Finset.mem_filter.mpr ⟨hw_valid, hpot⟩, hmax0⟩
  -- 2. Injectivity of `sturmConcat S K m`
  have hinj : Function.Injective (sturmConcat S K m) := by
    intro v₁ v₂ heq
    funext j
    have hj_lt : 4 * m + j.1 < S := by have := j.2; omega
    have hval := congrFun heq ⟨4 * m + j.1, hj_lt⟩
    unfold sturmConcat at hval
    have hnot : ¬ (4 * m + j.1 < 4 * m) := by omega
    simp only [hnot, ↓reduceDIte] at hval
    have hidx : (⟨4 * m + j.1 - 4 * m, by omega⟩ : Fin (S - 4 * m)) = j := by ext; dsimp only; omega
    rwa [hidx] at hval
  -- 3. Cardinality bounds via `sum_compBin_le_mul_raneyNonpos` (Wave 27A)
  have hraney_le_surv : (RaneyNonpos S' K').card ≤ SurvValid.card := by
    have himg : (RaneyNonpos S' K').image (sturmConcat S K m) ⊆ SurvValid := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact (hmem v hv).1
    calc (RaneyNonpos S' K').card
        = ((RaneyNonpos S' K').image (sturmConcat S K m)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ SurvValid.card := Finset.card_le_card himg
  have hcomp_le_raney : Nat.choose (S' - 1) (K' - 1) ≤ K' * (RaneyNonpos S' K').card := by
    have hsum := sum_compBin_le_mul_raneyNonpos (S := S') (K := K') hK'1 (le_of_lt hK'S')
      (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, compBin_card hK'1 (le_of_lt hK'S')] at hsum
    exact_mod_cast hsum
  have hcard1 : Nat.choose (S' - 1) (K' - 1) ≤ K' * SurvValid.card :=
    le_trans hcomp_le_raney (Nat.mul_le_mul_left K' hraney_le_surv)
  have hratio := choose_sturm_prefix_ratio (S := S) (K := K) (L := L) ⟨hK, hlo, hhi⟩ (by omega)
  have hcard2 : Nat.choose (S - 1) (K - 1) ≤ K * 4 ^ (4 * m) * SurvValid.card := by
    calc Nat.choose (S - 1) (K - 1)
        ≤ 4 ^ L * Nat.choose (S' - 1) (K' - 1) := hratio
      _ ≤ 4 ^ L * (K' * SurvValid.card) := Nat.mul_le_mul_left _ hcard1
      _ ≤ 4 ^ L * (K * SurvValid.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = K * 4 ^ (4 * m) * SurvValid.card := by ring
  -- 4. Log-entropy lower bound
  have hch_pos : (0 : ℝ) < (Nat.choose (S - 1) (K - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show K - 1 ≤ S - 1 by omega)
  have hsurv_pos : (0 : ℝ) < (SurvValid.card : ℝ) := by
    have hcard2R : (Nat.choose (S - 1) (K - 1) : ℝ) ≤
        (K : ℝ) * (4 : ℝ) ^ (4 * m) * (SurvValid.card : ℝ) := by exact_mod_cast hcard2
    by_contra hle
    push Not at hle
    have h0 : (SurvValid.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hcard2R
    linarith
  have hlog_ent : Real.log (Nat.choose (S - 1) (K - 1) : ℝ) / (K : ℝ) -
      ((4 * (m : ℝ)) * Real.log 4 + Real.log (K : ℝ)) / (K : ℝ) ≤
      Real.log (SurvValid.card : ℝ) / (K : ℝ) := by
    have hcard2R : (Nat.choose (S - 1) (K - 1) : ℝ) ≤
        ((K : ℝ) * (4 : ℝ) ^ (4 * m)) * (SurvValid.card : ℝ) := by
      have : (Nat.choose (S - 1) (K - 1) : ℝ) ≤ (K : ℝ) * (4 : ℝ) ^ (4 * m) * (SurvValid.card : ℝ) := by
        exact_mod_cast hcard2
      linarith
    have hl := Real.log_le_log hch_pos hcard2R
    rw [Real.log_mul (by positivity) hsurv_pos.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow] at hl
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hdiv := div_le_div_of_nonneg_right hl hKR.le
    rw [add_div, add_div] at hdiv
    have hcast4m : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
    rw [hcast4m] at hdiv
    have h4sub : ((4 * (m : ℝ)) * Real.log 4 + Real.log (K : ℝ)) / (K : ℝ) =
        (4 * (m : ℝ)) * Real.log 4 / (K : ℝ) + Real.log (K : ℝ) / (K : ℝ) := by ring
    linarith
  exact ⟨⟨hK'1, hK'S'⟩, hmem, hinj, hcard1, hcard2, hlog_ent⟩

/-- Explicit dual-vise survivor map embedding ALL `2^{K/4}` arbitrary binary words
`v : Fin (K / 4) → Bool` into `ValidCompBin S K` with `maxBinDisc = 0`, `excursionPot ≥ m`,
and macroscopic valley depth `≥ K / 4`. -/
def dualViseSurvivor (S K m : ℕ) (v : Fin (K / 4) → Bool) : Fin S → Bool :=
  fun i =>
    if i.1 < 4 * m then
      decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1)
    else if h2 : i.1 < 4 * m + K / 2 then
      true
    else if h3 : i.1 < 4 * m + K / 2 + K / 4 then
      v ⟨i.1 - (4 * m + K / 2), by omega⟩
    else if i.1 < 4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v) then
      true
    else
      false

/-- **Test 16B (`dual_vise_macroscopic_valley_and_subword_avoidance`) — Exponentially Many
Macroscopic-Valley, Subword-Avoiding Dual-Vise Survivors in `ValidCompBin S K`:**
For EVERY `(S, K)` in `Corridor28 S K` with `16 ≤ K` and EVERY `m : ℕ` with `1 ≤ m` and `32 * m ≤ K`:
1. `dualViseSurvivor S K m` is **injective** on `Fin (K / 4) → Bool` (`2^{K / 4}` distinct words);
2. Every `w = dualViseSurvivor S K m v` simultaneously satisfies:
   - `w ∈ ValidCompBin S K` (valley-anchored!),
   - `maxBinDisc S K w = 0`,
   - `(m : ℝ) ≤ excursionPot S K w` (survives EVERY Raney-excursion tail of Waves 26A–28A!), AND
   - `∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t` (macroscopic valley depth `≥ K / 4`,
     evading ALL uniform bounded-discrepancy exclusions of Waves 24A–24B!);
3. **Simultaneous Subword Avoidance (Test 14 × Test 16):** For EVERY forbidden subword length
   `1 ≤ L_f ≤ K / 4` and EVERY forbidden family `F : Finset (Fin L_f → Bool)` with
   `(K / 4) * F.card < 2 ^ (L_f - 1)` (covering Wave 24D's `O(log K)` periodic bans and Wave 25A's
   `G_M`-reduced bans!), **strictly more than `2^{K / 4 - 1}`** distinct words in
   `ValidCompBin S K` simultaneously survive the excursion tail, plunge to depth `≥ K / 4`, AND
   avoid EVERY subword in `F` across their entire `K / 4`-bit free valley window! -/
theorem dual_vise_macroscopic_valley_and_subword_avoidance {S K m : ℕ} (hC : Corridor28 S K)
    (hK16 : 16 ≤ K) (hm1 : 1 ≤ m) (h32m : 32 * m ≤ K) :
    Function.Injective (dualViseSurvivor S K m) ∧
    (∀ v : Fin (K / 4) → Bool,
      let w := dualViseSurvivor S K m v
      w ∈ ValidCompBin S K ∧
      maxBinDisc S K w = 0 ∧
      (m : ℝ) ≤ excursionPot S K w ∧
      ∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t) ∧
    (∀ (L_f : ℕ) (hLf : 1 ≤ L_f) (hLK : L_f ≤ K / 4) (F : Finset (Fin L_f → Bool)),
      (K / 4) * F.card < 2 ^ (L_f - 1) →
      let AvoidSurv := (avoidsSubwordFamily (K / 4) L_f (by omega) F).image (dualViseSurvivor S K m)
      2 ^ (K / 4 - 1) < AvoidSurv.card ∧
      ∀ w ∈ AvoidSurv,
        w ∈ ValidCompBin S K ∧
        maxBinDisc S K w = 0 ∧
        (m : ℝ) ≤ excursionPot S K w ∧
        (∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t)) := by
  rcases hC with ⟨hK, hlo, hhi⟩
  have hKS : K < S := by omega
  have hS : 1 ≤ S := by omega
  set L := 4 * m
  set cL := sturmCeil S K L
  set P := K / 2
  set M := K / 4
  have hcL_le : cL ≤ L := sturmCeil_le_self (le_of_lt hKS) hS
  have hcL_half : L ≤ 2 * cL := by
    have hb := (sturmCeil_bounds (S := S) (K := K) (t := L) hS).1
    nlinarith
  have hLPM_lt_S : L + P + M < S := by omega
  -- 1. Injectivity
  have hinj : Function.Injective (dualViseSurvivor S K m) := by
    intro v₁ v₂ heq
    funext j
    have hj_lt : 4 * m + K / 2 + j.1 < S := by have := j.2; omega
    have hval := congrFun heq ⟨4 * m + K / 2 + j.1, hj_lt⟩
    unfold dualViseSurvivor at hval
    have h1 : ¬ (4 * m + K / 2 + j.1 < 4 * m) := by omega
    have h2 : ¬ (4 * m + K / 2 + j.1 < 4 * m + K / 2) := by omega
    have h3 : 4 * m + K / 2 + j.1 < 4 * m + K / 2 + K / 4 := by have := j.2; omega
    simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte] at hval
    have hidx : (⟨4 * m + K / 2 + j.1 - (4 * m + K / 2), by omega⟩ : Fin (K / 4)) = j := by ext; dsimp only; omega
    rwa [hidx] at hval
  -- 2. Properties for every `v : Fin M → Bool`
  have hprop : ∀ v : Fin M → Bool,
      let w := dualViseSurvivor S K m v
      w ∈ ValidCompBin S K ∧
      maxBinDisc S K w = 0 ∧
      (m : ℝ) ≤ excursionPot S K w ∧
      ∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t := by
    intro v
    dsimp only
    set w := dualViseSurvivor S K m v
    set vOnes := onesCount v
    have hvOnes_le : vOnes ≤ M := onesCount_le_len v
    set remOnes := K - cL - P - vOnes
    have hrem_sum : cL + P + vOnes + remOnes = K := by omega
    have hEnd_lt_S : L + P + M + remOnes < S := by omega
    have hpref : ∀ i : Fin S, i.1 < L →
        w i = decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1) := by
      intro i hi; unfold w dualViseSurvivor
      have hi' : i.1 < 4 * m := hi
      simp only [hi', ↓reduceIte]
    -- Exact `onesBefore` on each of the 5 segments
    have hob_seg1 : ∀ t : ℕ, t ≤ L → onesBefore w t = sturmCeil S K t :=
      onesBefore_sturmPrefix hK (le_of_lt hKS) w (by omega) hpref
    have hob_seg2 : ∀ j : ℕ, j ≤ P → onesBefore w (L + j) = cL + j := by
      intro j
      induction j with
      | zero => intro _; rw [Nat.add_zero, Nat.add_zero]; exact hob_seg1 L le_rfl
      | succ j ih =>
        intro hj
        rw [show L + (j + 1) = (L + j) + 1 by omega, onesBefore_succ w (by omega),
            ih (by omega)]
        have hwj : w ⟨L + j, by omega⟩ = true := by
          unfold w dualViseSurvivor
          have h1 : ¬ (4 * m + j < 4 * m) := by omega
          have h2 : 4 * m + j < 4 * m + K / 2 := by omega
          simp only [L]
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rw [hwj]; simp; omega
    have hob_seg3 : ∀ j : ℕ, j ≤ M → onesBefore w (L + P + j) = cL + P + onesBefore v j := by
      intro j
      induction j with
      | zero =>
        intro _; rw [Nat.add_zero, onesBefore_zero, Nat.add_zero]; exact hob_seg2 P le_rfl
      | succ j ih =>
        intro hj
        rw [show L + P + (j + 1) = (L + P + j) + 1 by omega,
            onesBefore_succ w (by omega),
            onesBefore_succ v (by omega), ih (by omega)]
        have hwj : w ⟨L + P + j, by omega⟩ = v ⟨j, by omega⟩ := by
          unfold w dualViseSurvivor
          have h1 : ¬ (4 * m + K / 2 + j < 4 * m) := by omega
          have h2 : ¬ (4 * m + K / 2 + j < 4 * m + K / 2) := by omega
          have h3 : 4 * m + K / 2 + j < 4 * m + K / 2 + K / 4 := by omega
          simp only [L, P, M]
          simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hwj]; omega
    have hob_seg4 : ∀ j : ℕ, j ≤ remOnes →
        onesBefore w (L + P + M + j) = cL + P + vOnes + j := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Nat.add_zero, Nat.add_zero, hob_seg3 M le_rfl, onesBefore_eq_onesCount v le_rfl]
      | succ j ih =>
        intro hj
        rw [show L + P + M + (j + 1) = (L + P + M + j) + 1 by omega,
            onesBefore_succ w (by omega), ih (by omega)]
        have hwj : w ⟨L + P + M + j, by omega⟩ = true := by
          unfold w dualViseSurvivor
          have h1 : ¬ (4 * m + K / 2 + K / 4 + j < 4 * m) := by omega
          have h2 : ¬ (4 * m + K / 2 + K / 4 + j < 4 * m + K / 2) := by omega
          have h3 : ¬ (4 * m + K / 2 + K / 4 + j < 4 * m + K / 2 + K / 4) := by omega
          have h4 : 4 * m + K / 2 + K / 4 + j < 4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v) := by
            dsimp only [remOnes, cL, L, P, vOnes] at hj; omega
          simp only [L, P, M]
          simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
        rw [hwj]; simp; omega
    have hob_seg5 : ∀ j : ℕ, L + P + M + remOnes + j ≤ S →
        onesBefore w (L + P + M + remOnes + j) = K := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Nat.add_zero, hob_seg4 remOnes le_rfl, hrem_sum]
      | succ j ih =>
        intro hj
        rw [show L + P + M + remOnes + (j + 1) = (L + P + M + remOnes + j) + 1 by omega,
            onesBefore_succ w (by omega), ih (by omega)]
        have hwj : w ⟨L + P + M + remOnes + j, by omega⟩ = false := by
          unfold w dualViseSurvivor
          have h1 : ¬ (4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v) + j < 4 * m) := by omega
          have h2 : ¬ (4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v) + j < 4 * m + K / 2) := by omega
          have h3 : ¬ (4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v) + j < 4 * m + K / 2 + K / 4) := by omega
          have h4 : ¬ (4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v) + j <
              4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v)) := by omega
          simp only [L, P, M, remOnes, cL, vOnes]
          simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
        rw [hwj]; simp
    have hones_w : onesCount w = K := by
      rw [← onesBefore_eq_onesCount w le_rfl]
      have hS_split : L + P + M + remOnes + (S - (L + P + M + remOnes)) = S := by omega
      have h5 := hob_seg5 (S - (L + P + M + remOnes)) (by omega)
      rwa [hS_split] at h5
    have hw0 : w ⟨0, by omega⟩ = true := by
      rw [hpref ⟨0, by omega⟩ (show 0 < L by omega), sturmCeil_zero hS, sturmCeil_one hK (le_of_lt hKS)]
      decide
    have hw_last : w ⟨S - 1, by omega⟩ = false := by
      unfold w dualViseSurvivor
      have h1 : ¬ (S - 1 < 4 * m) := by omega
      have h2 : ¬ (S - 1 < 4 * m + K / 2) := by omega
      have h3 : ¬ (S - 1 < 4 * m + K / 2 + K / 4) := by omega
      have h4 : ¬ (S - 1 < 4 * m + K / 2 + K / 4 + (K - sturmCeil S K (4 * m) - K / 2 - onesCount v)) := by
        dsimp only [remOnes, cL, L, P, M, vOnes] at hEnd_lt_S; omega
      simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
    have hw_valid : w ∈ ValidCompBin S K := by
      rw [mem_validCompBin_iff (by omega)]
      exact ⟨hones_w, hw0, hw_last⟩
    -- Nonpositivity on all 5 segments (keeping `K, S, L, cL, P, M, vOnes, remOnes` linear!)
    have hcL_S : (L : ℤ) * (K : ℤ) ≤ (cL : ℤ) * (S : ℤ) := by
      exact_mod_cast (sturmCeil_bounds (S := S) (K := K) (t := L) hS).1
    have hMK_Z : (M : ℤ) * (K : ℤ) ≤ (P : ℤ) * ((S : ℤ) - (K : ℤ)) := by
      have hPM : 2 * M ≤ P := by omega
      have hSK : (K : ℤ) ≤ 2 * ((S : ℤ) - (K : ℤ)) := by omega
      have h1 : (M : ℤ) * (K : ℤ) ≤ (M : ℤ) * (2 * ((S : ℤ) - (K : ℤ))) :=
        mul_le_mul_of_nonneg_left hSK (by positivity)
      have h2 : (2 * (M : ℤ)) * ((S : ℤ) - (K : ℤ)) ≤ (P : ℤ) * ((S : ℤ) - (K : ℤ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hPM) (by omega)
      linarith
    have hall_nonpos : ∀ t : ℕ, t ≤ S → binDisc S K w t ≤ 0 := by
      intro t ht
      by_cases h1 : t ≤ L
      · unfold binDisc; rw [hob_seg1 t h1]
        have hbZ : (t : ℤ) * (K : ℤ) ≤ (sturmCeil S K t : ℤ) * (S : ℤ) := by
          exact_mod_cast (sturmCeil_bounds (S := S) (K := K) (t := t) hS).1
        omega
      · by_cases h2 : t ≤ L + P
        · set j := t - L
          have ht_eq : t = L + j := by omega
          rw [ht_eq]; unfold binDisc; rw [hob_seg2 j (by omega)]
          have hjKS : (j : ℤ) * (K : ℤ) ≤ (j : ℤ) * (S : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hKS)) (by positivity)
          push_cast; linarith only [hcL_S, hjKS]
        · by_cases h3 : t ≤ L + P + M
          · set j := t - (L + P)
            have ht_eq : t = L + P + j := by omega
            rw [ht_eq]; unfold binDisc; rw [hob_seg3 j (by omega)]
            have hjK : (j : ℤ) * (K : ℤ) ≤ (M : ℤ) * (K : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ M by omega)) (by positivity)
            have hobv : (0 : ℤ) ≤ (onesBefore v j : ℤ) * (S : ℤ) := by positivity
            push_cast; linarith only [hcL_S, hMK_Z, hjK, hobv]
          · by_cases h4 : t ≤ L + P + M + remOnes
            · set j := t - (L + P + M)
              have ht_eq : t = L + P + M + j := by omega
              rw [ht_eq]; unfold binDisc; rw [hob_seg4 j (by omega)]
              have hjKS : (j : ℤ) * (K : ℤ) ≤ (j : ℤ) * (S : ℤ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hKS)) (by positivity)
              have hvS : (0 : ℤ) ≤ (vOnes : ℤ) * (S : ℤ) := by positivity
              push_cast; linarith only [hcL_S, hMK_Z, hjKS, hvS]
            · set j := t - (L + P + M + remOnes)
              have ht_eq : t = L + P + M + remOnes + j := by omega
              rw [ht_eq]; unfold binDisc; rw [hob_seg5 j (by omega)]
              have htS : ((L + P + M + remOnes + j : ℕ) : ℤ) * (K : ℤ) ≤ (S : ℤ) * (K : ℤ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : L + P + M + remOnes + j ≤ S)) (by positivity)
              linarith only [htS]
    have hmax0 : maxBinDisc S K w = 0 := maxBinDisc_eq_zero_of_all_nonpos (by omega) hall_nonpos
    have hpot : (m : ℝ) ≤ excursionPot S K w := by
      have h1 := excursionPot_ge_of_sturmPrefix hK (le_of_lt hKS) (by omega) hmax0 hpref
      have h2m : (2 * m : ℝ) ≤ (cL : ℝ) := by exact_mod_cast (show 2 * m ≤ cL by omega)
      linarith
    -- Macroscopic valley depth `≥ K / 4` at `t = ⟨L + P, _⟩`
    have hdepth : ∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t := by
      refine ⟨⟨L + P, by omega⟩, ?_⟩
      unfold depthAt
      rw [hmax0, zero_sub]
      unfold binDisc
      rw [hob_seg2 P le_rfl]
      have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      rw [le_div_iff₀ hKR]
      have hneg : -(((L + P : ℕ) : ℤ) * (K : ℤ) - ((cL + P : ℕ) : ℤ) * (S : ℤ)) =
          ((cL : ℤ) * (S : ℤ) - (L : ℤ) * (K : ℤ)) + (P : ℤ) * ((S : ℤ) - (K : ℤ)) := by
        push_cast; ring
      rw [hneg]
      have hP_ge : (K : ℝ) - 1 ≤ 2 * (P : ℝ) := by exact_mod_cast (show K - 1 ≤ 2 * P by omega)
      have hSK_ge : (584 / 1000 : ℝ) * (K : ℝ) ≤ (S : ℝ) - (K : ℝ) := by
        have : (1584 : ℝ) * (K : ℝ) ≤ (1000 : ℝ) * (S : ℝ) := by exact_mod_cast hlo
        linarith
      have hK16R : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
      have hΔR : (0 : ℝ) ≤ (cL : ℝ) * (S : ℝ) - (L : ℝ) * (K : ℝ) := by
        have : (0 : ℤ) ≤ (cL : ℤ) * (S : ℤ) - (L : ℤ) * (K : ℤ) := by linarith only [hcL_S]
        exact_mod_cast this
      push_cast
      nlinarith only [hP_ge, hSK_ge, hK16R, hΔR]
    exact ⟨hw_valid, hmax0, hpot, hdepth⟩
  -- 3. Subword-avoidance coupling via Wave 25R's `union_bound_subword_avoidance`
  refine ⟨hinj, hprop, fun L_f hLf hLK F hFcard => ?_⟩
  dsimp only
  have hub := (union_bound_subword_avoidance (K / 4) L_f (by omega) hLf hLK F).2.2.1 hFcard
  have hcard_eq : ((avoidsSubwordFamily (K / 4) L_f (by omega) F).image (dualViseSurvivor S K m)).card =
      (avoidsSubwordFamily (K / 4) L_f (by omega) F).card :=
    Finset.card_image_of_injective _ hinj
  refine ⟨by omega, fun w hw => ?_⟩
  rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
  exact hprop v

/-! ### Exact `q_n` Shutoff Law (Unconditional `q_21` & `RawFloor 71` `q_43`) -/

/-- Verified 46-digit upper bound for `10^46 * log 2` (from `log_two_three_enclosure 50 56 44`). -/
def log2Hi46 : ℕ := 6931471805599453094172321214581765680755001344

/-- Verified 46-digit lower bound for `10^46 * log 3` (from `log_two_three_enclosure 50 56 44`). -/
def log3Lo46 : ℕ := 10986122886681096913952452369225257046474905578

private theorem log2Hi46_valid : log2Hi 50 56 44 ≤ 10000 * log2Hi46 := by
  decide +kernel

private theorem log3Lo46_valid : 10000 * log3Lo46 ≤ log3Lo 50 56 44 := by
  decide +kernel

private theorem q43_barina_shutoff_cert :
    let K43 : ℕ := 205632218873398596256
    let S43 : ℕ := 325919355854421968365
    K43 * log3Lo46 ≤ S43 * log2Hi46 ∧
    3 * (2 ^ 71 + 1) * (S43 * log2Hi46 - K43 * log3Lo46) < 10 ^ 46 := by
  decide +kernel

/-- **Test 16C (`excursion_method_exact_qn_shutoff`) — Exact `q_n` Shutoff Law (Unconditional
`q_21` & `RawFloor 71` `q_43`):**
1. **Universal Shutoff Criterion:** For ANY `1 ≤ K < S` and ANY `x_min : ℝ`, whenever
   `T_0 := 3 * x_min * (2^S - 3^K) / 2^S ≤ 1`, BOTH `ExcludedCompBin S K T_0 = ∅` AND
   `ExcludedValidCompBin S K T_0 = ∅` (zero words excluded even under an optimal `O(1)` tail!);
2. **Unconditional Exact Shutoff (`x_min = 6,174,023,681`):** At `q_21 = (6,586,818,670, 10,439,860,591)`,
   `T_u < 1` and `ExcludedCompBin = ExcludedValidCompBin = ∅`;
3. **`RawFloor 71` Exact Shutoff (`x_min = 2^71 + 1`):** At `q_43 = (205,632,218,873,398,596,256,
   325,919,355,854,421,968,365)`, `T_71 < 1` (`≈ 0.6305`) and `ExcludedCompBin = ExcludedValidCompBin = ∅`! -/
private lemma shutoff_of_log46_cert (K S xFloor : ℕ) (hK : 1 ≤ K) (hKS : K < S)
    (hge_gap : K * log3Lo46 ≤ S * log2Hi46)
    (hlt_cert : 3 * xFloor * (S * log2Hi46 - K * log3Lo46) < 10 ^ 46) :
    let T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
    T < 1 ∧ ExcludedCompBin S K T = ∅ ∧ ExcludedValidCompBin S K T = ∅ := by
  dsimp only
  set T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  obtain ⟨_, h2hi50, h3lo50, _⟩ := log_two_three_enclosure 50 56 44
  have h10_46 : (0 : ℝ) < (10 : ℝ) ^ 46 := by positivity
  have h10_50 : (10 : ℝ) ^ 50 = (10000 : ℝ) * (10 : ℝ) ^ 46 := by norm_num
  have h2hi : Real.log 2 ≤ (log2Hi46 : ℝ) / (10 : ℝ) ^ 46 := by
    have hN : (log2Hi 50 56 44 : ℝ) ≤ ((10000 * log2Hi46 : ℕ) : ℝ) := by exact_mod_cast log2Hi46_valid
    push_cast at hN
    rw [le_div_iff₀ h10_46]; linarith only [h2hi50, hN, h10_50]
  have h3lo : (log3Lo46 : ℝ) / (10 : ℝ) ^ 46 ≤ Real.log 3 := by
    have hN : ((10000 * log3Lo46 : ℕ) : ℝ) ≤ (log3Lo 50 56 44 : ℝ) := by exact_mod_cast log3Lo46_valid
    push_cast at hN
    rw [div_le_iff₀ h10_46]; linarith only [h3lo50, hN, h10_50]
  set gap46 : ℕ := S * log2Hi46 - K * log3Lo46
  have hlog_diff : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤ (gap46 : ℝ) / (10 : ℝ) ^ 46 := by
    have h1 : (S : ℝ) * Real.log 2 ≤ (S : ℝ) * ((log2Hi46 : ℝ) / (10 : ℝ) ^ 46) :=
      mul_le_mul_of_nonneg_left h2hi (Nat.cast_nonneg _)
    have h2 : (K : ℝ) * ((log3Lo46 : ℝ) / (10 : ℝ) ^ 46) ≤ (K : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left h3lo (Nat.cast_nonneg _)
    have hcast : (gap46 : ℝ) = (S : ℝ) * (log2Hi46 : ℝ) - (K : ℝ) * (log3Lo46 : ℝ) := by
      have hsub : ((S * log2Hi46 - K * log3Lo46 : ℕ) : ℝ) =
          ((S * log2Hi46 : ℕ) : ℝ) - ((K * log3Lo46 : ℕ) : ℝ) := Nat.cast_sub hge_gap
      simpa [gap46, Nat.cast_mul] using hsub
    rw [hcast, sub_div, mul_div_assoc, mul_div_assoc]
    linarith
  have hratio_le : ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ (gap46 : ℝ) / (10 : ℝ) ^ 46 := by
    by_cases h32 : 3 ^ K ≤ 2 ^ S
    · have hsub : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
        have := Nat.cast_sub (R := ℝ) h32; simpa using this
      rw [hsub, sub_div, div_self (by positivity)]
      have hexp : (3 : ℝ) ^ K / (2 : ℝ) ^ S =
          Real.exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) := by
        have h3p : (3 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 3) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have h2p : (2 : ℝ) ^ S = Real.exp ((S : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h3p, h2p, ← Real.exp_sub]; congr 1; ring
      have h1m : 1 - ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) ≤
          Real.exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) := by
        have := Real.add_one_le_exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3))
        linarith
      rw [hexp]
      linarith
    · have h0 : 2 ^ S - 3 ^ K = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h32)
      rw [h0, Nat.cast_zero, zero_div]
      exact div_nonneg (Nat.cast_nonneg _) h10_46.le
  have hT_lt : T < 1 := by
    have hcertR : 3 * (xFloor : ℝ) * (gap46 : ℝ) < (10 : ℝ) ^ 46 := by
      exact_mod_cast hlt_cert
    have h1 : T ≤ 3 * (xFloor : ℝ) * ((gap46 : ℝ) / (10 : ℝ) ^ 46) := by
      have hTeq : T = 3 * (xFloor : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) := by
        dsimp only [T]; rw [mul_div_assoc']
      rw [hTeq]
      exact mul_le_mul_of_nonneg_left hratio_le (by positivity)
    have h2 : 3 * (xFloor : ℝ) * ((gap46 : ℝ) / (10 : ℝ) ^ 46) < 1 := by
      rw [mul_div_assoc', div_lt_one h10_46]; exact hcertR
    exact lt_of_le_of_lt h1 h2
  have hcomp : ExcludedCompBin S K T = ∅ := wave27a_honest_wall.1 hK (le_of_lt hKS) (le_of_lt hT_lt)
  have hvalid : ExcludedValidCompBin S K T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    have hbV : b ∈ ValidCompBin S K := (Finset.mem_filter.mp hb).1
    have hlt : excursionPot S K b < T := (Finset.mem_filter.mp hb).2
    have hbV' := (mem_validCompBin_iff (by omega)).mp hbV
    have hbC : b ∈ CompBin S K := (mem_compBin_iff (by omega)).mpr ⟨hbV'.1, hbV'.2.1⟩
    have hge1 : 1 ≤ excursionPot S K b := excursionPot_ge_one hK (le_of_lt hKS) hbC
    linarith
  exact ⟨hT_lt, hcomp, hvalid⟩

theorem excursion_method_exact_qn_shutoff :
    (∀ {S K : ℕ} {T : ℝ}, 1 ≤ K → K < S → T ≤ 1 →
      ExcludedCompBin S K T = ∅ ∧ ExcludedValidCompBin S K T = ∅) ∧
    (let K21 := 6586818670
     let S21 := 10439860591
     let T21 : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S21 - 3 ^ K21 : ℕ) : ℝ) / (2 : ℝ) ^ S21
     T21 < 1 ∧ ExcludedCompBin S21 K21 T21 = ∅ ∧ ExcludedValidCompBin S21 K21 T21 = ∅) ∧
    (let K43 := 205632218873398596256
     let S43 := 325919355854421968365
     let T43 : ℝ := 3 * ((2 ^ 71 + 1 : ℕ) : ℝ) * ((2 ^ S43 - 3 ^ K43 : ℕ) : ℝ) / (2 : ℝ) ^ S43
     T43 < 1 ∧ ExcludedCompBin S43 K43 T43 = ∅ ∧ ExcludedValidCompBin S43 K43 T43 = ∅) := by
  have hgen : ∀ {S K : ℕ} {T : ℝ}, 1 ≤ K → K < S → T ≤ 1 →
      ExcludedCompBin S K T = ∅ ∧ ExcludedValidCompBin S K T = ∅ := by
    intro S K T hK hKS hT
    have hcomp : ExcludedCompBin S K T = ∅ := wave27a_honest_wall.1 hK (le_of_lt hKS) hT
    have hvalid : ExcludedValidCompBin S K T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      have hbV : b ∈ ValidCompBin S K := (Finset.mem_filter.mp hb).1
      have hlt : excursionPot S K b < T := (Finset.mem_filter.mp hb).2
      have hbV' := (mem_validCompBin_iff (by omega)).mp hbV
      have hbC : b ∈ CompBin S K := (mem_compBin_iff (by omega)).mpr ⟨hbV'.1, hbV'.2.1⟩
      have hge1 : 1 ≤ excursionPot S K b := excursionPot_ge_one hK (le_of_lt hKS) hbC
      linarith
    exact ⟨hcomp, hvalid⟩
  have hvalid_of_comp : ∀ (K S : ℕ) (T : ℝ), 1 < S → ExcludedCompBin S K T = ∅ →
      ExcludedValidCompBin S K T = ∅ := by
    intro K S T hS1 hcomp
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    have hbV : b ∈ ValidCompBin S K := (Finset.mem_filter.mp hb).1
    have hlt : excursionPot S K b < T := (Finset.mem_filter.mp hb).2
    have hbV' := (mem_validCompBin_iff hS1).mp hbV
    have hbC : b ∈ CompBin S K := (mem_compBin_iff (by omega)).mpr ⟨hbV'.1, hbV'.2.1⟩
    have hbE : b ∈ ExcludedCompBin S K T := Finset.mem_filter.mpr ⟨hbC, hlt⟩
    rw [hcomp] at hbE
    exact Finset.notMem_empty b hbE
  have hvalid_pair : ∀ {K S : ℕ} {T : ℝ}, 1 < S →
      (T < 1 ∧ ExcludedCompBin S K T = ∅) →
      (T < 1 ∧ ExcludedCompBin S K T = ∅ ∧ ExcludedValidCompBin S K T = ∅) := by
    intro K S T hS1 ⟨hT, hcomp⟩
    exact ⟨hT, hcomp, hvalid_of_comp K S T hS1 hcomp⟩
  have hq21 := hvalid_pair (by omega : 1 < 10439860591) wave27a_honest_wall.2.1
  have hq43 := shutoff_of_log46_cert 205632218873398596256 325919355854421968365 (2 ^ 71 + 1)
    (by decide +kernel) (by decide +kernel) q43_barina_shutoff_cert.1 q43_barina_shutoff_cert.2
  exact ⟨hgen, hq21, hq43⟩

end Pillar2Test16DualVise

/-! ## Section 3: Pillar 3 — Test 17 (`5n + 1` Divergence Mirror, Drift-Sign Separation & `c_∞ = ∞` Audit) -/

section Pillar3Test17FiveNPlusOneAndSlowDiv

/-! ### 3.1 Generic Uniform-in-`θ` Irrational Rotation Equidistribution Engine -/

private lemma multIndep_five_two : MultIndep 5 2 := by
  refine ⟨by decide, by decide, fun i j hi hj heq => ?_⟩
  have hodd : ∀ n : ℕ, 5 ^ n % 2 = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hodd_i := hodd i
  have hev : 2 ^ j % 2 = 0 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ]; omega
  omega

private lemma multIndep_three_two : MultIndep 3 2 := by
  refine ⟨by decide, by decide, fun i j hi hj heq => ?_⟩
  have hodd : ∀ n : ℕ, 3 ^ n % 2 = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hodd_i := hodd i
  have hev : 2 ^ j % 2 = 0 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ]; omega
  omega

private lemma rotation_tail_interval_count_bound_gen (α ϕ : ℝ) (m N : ℕ) :
    let γ := Int.fract ((m : ℝ) * α)
    |((((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℝ)) -
      (N : ℝ) * γ| ≤ (m : ℝ) := by
  dsimp only
  set γ : ℝ := Int.fract ((m : ℝ) * α)
  have hind : ∀ k : ℕ,
      (if 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ) then (1 : ℤ) else 0) =
        ⌊((k + m : ℕ) : ℝ) * α + ϕ⌋ - ⌊(k : ℝ) * α + ϕ⌋ - ⌊(m : ℝ) * α⌋ := by
    intro k
    set fk := Int.fract ((k : ℝ) * α + ϕ)
    have hfk0 : 0 ≤ fk := Int.fract_nonneg _
    have hfk1 : fk < 1 := Int.fract_lt_one _
    have hγ0 : 0 ≤ γ := Int.fract_nonneg _
    have hγ1 : γ < 1 := Int.fract_lt_one _
    have hdecomp : ((k + m : ℕ) : ℝ) * α + ϕ =
        (fk + γ) + ((⌊(k : ℝ) * α + ϕ⌋ + ⌊(m : ℝ) * α⌋ : ℤ) : ℝ) := by
      dsimp only [fk, γ]; unfold Int.fract; push_cast; ring
    have hfl : ⌊((k + m : ℕ) : ℝ) * α + ϕ⌋ =
        ⌊fk + γ⌋ + (⌊(k : ℝ) * α + ϕ⌋ + ⌊(m : ℝ) * α⌋) := by
      rw [hdecomp, Int.floor_add_intCast]
    rw [hfl]
    by_cases h : 1 - γ ≤ fk
    · have hfl1 : ⌊fk + γ⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hfl1]; simp only [h, ↓reduceIte]; ring
    · have hfl0 : ⌊fk + γ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hfl0]; simp only [h, ↓reduceIte]; ring
  have hsumZ :
      ((((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℤ)) =
        ∑ k ∈ Finset.range N, (⌊((k + m : ℕ) : ℝ) * α + ϕ⌋ - ⌊(k : ℝ) * α + ϕ⌋ - ⌊(m : ℝ) * α⌋) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hind k
    by_cases h : 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ) <;> simp only [h, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hk ⊢ <;> exact hk
  -- Telescoping `∑_{k < N} (g(k+m) - g(k)) = ∑_{j < m} (g(N+j) - g(j))`
  let g : ℕ → ℤ := fun k => ⌊(k : ℝ) * α + ϕ⌋
  have htele_all : ∀ n : ℕ, ∑ k ∈ Finset.range n, (g (k + m) - g k) =
      ∑ j ∈ Finset.range m, (g (n + j) - g j) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, sub_self, Finset.sum_const_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : ∀ t : ℕ, ∑ j ∈ Finset.range t, (g (n + 1 + j) - g (n + j)) = g (n + t) - g n := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ, iht]
          have h1 : n + 1 + t = n + (t + 1) := by omega
          rw [h1]; ring
      have hdiff : ∑ j ∈ Finset.range m, (g (n + 1 + j) - g j) -
          ∑ j ∈ Finset.range m, (g (n + j) - g j) =
          ∑ j ∈ Finset.range m, (g (n + 1 + j) - g (n + j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hsm := hstep m
      have hsum_eq : ∑ j ∈ Finset.range m, (g (n + 1 + j) - g j) =
          ∑ j ∈ Finset.range m, (g (n + j) - g j) + (g (n + m) - g n) := by linarith
      exact hsum_eq.symm
  have htele := htele_all N
  have hsum_split : ∑ k ∈ Finset.range N, (g (k + m) - g k - ⌊(m : ℝ) * α⌋) =
      (∑ j ∈ Finset.range m, (g (N + j) - g j)) - (N : ℤ) * ⌊(m : ℝ) * α⌋ := by
    rw [Finset.sum_sub_distrib, htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcardR : ((((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℝ)) =
      (∑ j ∈ Finset.range m, ((g (N + j) : ℝ) - (g j : ℝ))) - (N : ℝ) * (⌊(m : ℝ) * α⌋ : ℝ) := by
    have hZ : ((((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℤ)) =
        (∑ j ∈ Finset.range m, (g (N + j) - g j)) - (N : ℤ) * ⌊(m : ℝ) * α⌋ := by
      rw [hsumZ]; exact hsum_split
    have hR : (((((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℤ)) : ℝ) =
        (((∑ j ∈ Finset.range m, (g (N + j) - g j)) - (N : ℤ) * ⌊(m : ℝ) * α⌋ : ℤ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at hR
    exact hR
  have hγ_def : (N : ℝ) * γ = (N : ℝ) * ((m : ℝ) * α) - (N : ℝ) * (⌊(m : ℝ) * α⌋ : ℝ) := by
    dsimp only [γ]; unfold Int.fract; ring
  have hdiff_eq : ((((Finset.range N).filter (fun k : ℕ => 1 - γ ≤ Int.fract ((k : ℝ) * α + ϕ))).card : ℝ)) -
      (N : ℝ) * γ =
      ∑ j ∈ Finset.range m, (((g (N + j) : ℝ) - (g j : ℝ)) - (N : ℝ) * α) := by
    have hRHS : ∑ j ∈ Finset.range m, (((g (N + j) : ℝ) - (g j : ℝ)) - (N : ℝ) * α) =
        (∑ j ∈ Finset.range m, ((g (N + j) : ℝ) - (g j : ℝ))) - (m : ℝ) * ((N : ℝ) * α) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcardR, hγ_def, hRHS]; ring
  rw [hdiff_eq]
  have hterm : ∀ j ∈ Finset.range m, |((g (N + j) : ℝ) - (g j : ℝ)) - (N : ℝ) * α| ≤ 1 := by
    intro j _
    have h1 := Int.floor_le (((N + j : ℕ) : ℝ) * α + ϕ)
    have h2 := Int.lt_floor_add_one (((N + j : ℕ) : ℝ) * α + ϕ)
    have h3 := Int.floor_le ((j : ℝ) * α + ϕ)
    have h4 := Int.lt_floor_add_one ((j : ℝ) * α + ϕ)
    have hcast : ((N + j : ℕ) : ℝ) * α + ϕ = (N : ℝ) * α + ((j : ℝ) * α + ϕ) := by push_cast; ring
    have h1' : (g (N + j) : ℝ) ≤ (N : ℝ) * α + ((j : ℝ) * α + ϕ) := by dsimp only [g]; linarith
    have h2' : (N : ℝ) * α + ((j : ℝ) * α + ϕ) < (g (N + j) : ℝ) + 1 := by dsimp only [g]; linarith
    rw [abs_le]
    exact ⟨by dsimp only [g] at h3 h4 ⊢; linarith, by dsimp only [g] at h3 h4 ⊢; linarith⟩
  calc |∑ j ∈ Finset.range m, (((g (N + j) : ℝ) - (g j : ℝ)) - (N : ℝ) * α)|
      ≤ ∑ j ∈ Finset.range m, |((g (N + j) : ℝ) - (g j : ℝ)) - (N : ℝ) * α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma fract_mem_Ico_iff_shift_gen (u c γ : ℝ) (hc : 0 ≤ c) (hγ : 0 ≤ γ) (hcγ : c + γ ≤ 1) :
    (c ≤ Int.fract u ∧ Int.fract u < c + γ) ↔
      1 - γ ≤ Int.fract (u + (1 - c - γ)) := by
  set x : ℝ := Int.fract u
  set s : ℝ := 1 - c - γ
  have hx0 : 0 ≤ x := Int.fract_nonneg u
  have hx1 : x < 1 := Int.fract_lt_one u
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hrew : Int.fract (u + s) = Int.fract (x + s) := by
    have h : u + s = (x + s) + (⌊u⌋ : ℝ) := by dsimp only [x]; unfold Int.fract; ring
    rw [h, Int.fract_add_intCast]
  rw [hrew]
  by_cases hlt : x + s < 1
  · rw [Int.fract_eq_self.mpr ⟨by linarith, hlt⟩]
    dsimp only [s] at hlt ⊢
    constructor
    · rintro ⟨h1, _⟩; linarith
    · intro h1; exact ⟨by linarith, by linarith⟩
  · have hge : 1 ≤ x + s := le_of_not_gt hlt
    have hlt2 : x + s - 1 < 1 := by linarith
    have hrew2 : Int.fract (x + s) = x + s - 1 := by
      have h : x + s = (x + s - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
      rw [h, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, hlt2⟩]
      ring
    rw [hrew2]
    dsimp only [s] at hge ⊢
    constructor
    · rintro ⟨_, hhi⟩; linarith
    · intro hlo; exact ⟨by linarith, by linarith⟩

private lemma kronecker_fract_dense_gen {a : ℕ} (hmi : MultIndep a 2)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ u < Int.fract ((m : ℝ) * (Real.log (a : ℝ) / Real.log 2)) ∧
      Int.fract ((m : ℝ) * (Real.log (a : ℝ) / Real.log 2)) < v := by
  set α : ℝ := Real.log (a : ℝ) / Real.log 2
  obtain ⟨a₀, b₀, ha₀, _, hδ_pos0, hδ_lt0⟩ :=
    kronecker_small_pos_linear_comb hmi (show 0 < v - u by linarith)
  set δ : ℝ := (a₀ : ℝ) * α - (b₀ : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ, α]; linarith
  have hδ_lt : δ < v - u := by dsimp only [δ, α]; linarith
  set t : ℕ := ⌊u / δ⌋₊ + 1
  have ht1 : 1 ≤ t := by omega
  have ht_gt : u / δ < (t : ℝ) := by
    simpa [t, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (u / δ)
  have ht_le : (t : ℝ) ≤ u / δ + 1 := by
    have hfl := Nat.floor_le (div_nonneg hu hδ_pos.le)
    simpa [t, Nat.cast_add, Nat.cast_one] using add_le_add_right hfl 1
  have htδ_gt : u < (t : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp ht_gt
  have htδ_lt : (t : ℝ) * δ < v := by
    have h1 : (t : ℝ) * δ ≤ u + δ := by
      have := mul_le_mul_of_nonneg_right ht_le hδ_pos.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hδ_pos.ne'] at this
      exact this
    linarith
  have hfr_eq : Int.fract (((t * a₀ : ℕ) : ℝ) * α) = (t : ℝ) * δ := by
    have hrew : ((t * a₀ : ℕ) : ℝ) * α = (t : ℝ) * δ + (((t * b₀ : ℕ) : ℤ) : ℝ) := by
      dsimp only [δ]; push_cast; ring
    rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨t * a₀, Nat.mul_pos ht1 ha₀, by rw [hfr_eq]; exact htδ_gt, by rw [hfr_eq]; exact htδ_lt⟩

/-- **UNIFORM-IN-`θ` Weyl Equidistribution** of `k * log₂ a + θ mod 1` for ANY `MultIndep a 2`
(simultaneously powering both `5n + 1` via `a = 5` and unconditional `c_∞ = ∞` `3n + 1` via `a = 3`!). -/
private theorem uniform_rotation_equidist_gen {a : ℕ} (hmi : MultIndep a 2)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (θ : ℝ) (N : ℕ), N₀ ≤ N →
      |((((Finset.range N).filter (fun k : ℕ =>
          u ≤ Int.fract ((k : ℝ) * (Real.log (a : ℝ) / Real.log 2) + θ) ∧
          Int.fract ((k : ℝ) * (Real.log (a : ℝ) / Real.log 2) + θ) < v)).card : ℝ) / (N : ℝ)) -
        (v - u)| < ε := by
  set α : ℝ := Real.log (a : ℝ) / Real.log 2
  by_cases hfull : u = 0 ∧ v = 1
  · rcases hfull with ⟨rfl, rfl⟩
    refine ⟨1, le_rfl, fun θ N hN => ?_⟩
    have hfilt : (Finset.range N).filter (fun k : ℕ =>
        (0 : ℝ) ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < 1) = Finset.range N := by
      rw [Finset.filter_eq_self]; intro k _; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [hfilt, Finset.card_range, sub_zero]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_self hNpos.ne', sub_self, abs_zero]
    exact hε
  -- Pick `m₁` (lower) and `m₂` (upper) INDEPENDENT of `θ`!
  set lo_target : ℝ := max 0 (v - u - ε / 2)
  have hlo_lt : lo_target < v - u := max_lt (by linarith) (by linarith)
  obtain ⟨m₁, _, hγ1_gt, hγ1_lt⟩ :=
    kronecker_fract_dense_gen hmi (le_max_left 0 _) hlo_lt (by linarith)
  set γ₁ : ℝ := Int.fract ((m₁ : ℝ) * α)
  have hupper_m2 : ∃ m₂ : ℕ, Int.fract ((m₂ : ℝ) * α) < v - u + ε / 2 ∧
      ∀ θ : ℝ, ∃ ϕ₂ : ℝ, ∀ k : ℕ,
        (u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v) →
          1 - Int.fract ((m₂ : ℝ) * α) ≤ Int.fract ((k : ℝ) * α + ϕ₂) := by
    by_cases hv1 : v < 1
    · set hi_target : ℝ := min (1 - u) (v - u + ε / 2)
      have hhi_gt : v - u < hi_target := lt_min (by linarith) (by linarith)
      obtain ⟨m₂, _, hγ2_gt, hγ2_lt⟩ :=
        kronecker_fract_dense_gen hmi (by linarith : 0 ≤ v - u) hhi_gt
          (le_trans (min_le_left _ _) (by linarith))
      refine ⟨m₂, lt_of_lt_of_le hγ2_lt (min_le_right _ _), fun θ =>
        ⟨θ + (1 - u - Int.fract ((m₂ : ℝ) * α)), fun k hk => ?_⟩⟩
      have huc : u + Int.fract ((m₂ : ℝ) * α) ≤ 1 := by
        have := le_trans hγ2_lt.le (min_le_left _ _); linarith
      rw [← add_assoc]
      exact (fract_mem_Ico_iff_shift_gen _ u _ hu (Int.fract_nonneg _) huc).mp
        ⟨hk.1, lt_trans hk.2 (by linarith)⟩
    · have hv_eq : v = 1 := by linarith
      have hu_pos : 0 < u := by
        rcases eq_or_lt_of_le hu with rfl | hpos
        · exact absurd ⟨rfl, hv_eq⟩ hfull
        · exact hpos
      set hi_target : ℝ := min 1 (1 - u + ε / 2)
      have hhi_gt : 1 - u < hi_target := lt_min (by linarith) (by linarith)
      obtain ⟨m₂, _, hγ2_gt, hγ2_lt⟩ :=
        kronecker_fract_dense_gen hmi (by linarith : 0 ≤ 1 - u) hhi_gt (min_le_left _ _)
      refine ⟨m₂, by rw [hv_eq]; exact lt_of_lt_of_le hγ2_lt (min_le_right _ _),
        fun θ => ⟨θ, fun k hk => by linarith [hk.1]⟩⟩
  obtain ⟨m₂, hγ2_lt, hhi_exist⟩ := hupper_m2
  set γ₂ : ℝ := Int.fract ((m₂ : ℝ) * α)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((max (m₁ : ℝ) (m₂ : ℝ)) / (ε / 2))
  refine ⟨max N₁ 1, le_max_right _ _, fun θ N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm_div : max (m₁ : ℝ) (m₂ : ℝ) / (N : ℝ) < ε / 2 := by
    have hN_gt : (max (m₁ : ℝ) (m₂ : ℝ)) / (ε / 2) < (N : ℝ) := by
      have : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
      linarith
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hN_gt
    linarith
  have hm1_div : (m₁ : ℝ) / (N : ℝ) < ε / 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le) hm_div
  have hm2_div : (m₂ : ℝ) / (N : ℝ) < ε / 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right _ _) hNpos.le) hm_div
  set ϕ₁ : ℝ := θ + (1 - u - γ₁)
  have hlo_sub : ∀ k : ℕ, 1 - γ₁ ≤ Int.fract ((k : ℝ) * α + ϕ₁) →
      u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v := by
    intro k hk
    have hmem := (fract_mem_Ico_iff_shift_gen ((k : ℝ) * α + θ) u γ₁ hu (Int.fract_nonneg _)
      (by linarith)).mpr (by simpa [ϕ₁, add_assoc] using hk)
    exact ⟨hmem.1, lt_trans hmem.2 (by linarith)⟩
  obtain ⟨ϕ₂, hhi_sub⟩ := hhi_exist θ
  have hcard_lo : (((Finset.range N).filter (fun k : ℕ => 1 - γ₁ ≤ Int.fract ((k : ℝ) * α + ϕ₁))).card : ℝ) ≤
      (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hlo_sub k hk.2⟩
  have hcard_hi : (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) ≤
      (((Finset.range N).filter (fun k : ℕ => 1 - γ₂ ≤ Int.fract ((k : ℝ) * α + ϕ₂))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hhi_sub k hk.2⟩
  have hb1 := rotation_tail_interval_count_bound_gen α ϕ₁ m₁ N
  have hb2 := rotation_tail_interval_count_bound_gen α ϕ₂ m₂ N
  rw [abs_le] at hb1 hb2
  have hlo_bound : γ₁ - (m₁ : ℝ) / (N : ℝ) ≤
      (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) / (N : ℝ) := by
    have h1 : (N : ℝ) * γ₁ - (m₁ : ℝ) ≤
        (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) := by
      linarith [hb1.1]
    have h2 := div_le_div_of_nonneg_right h1 hNpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hNpos.ne'] at h2; exact h2
  have hhi_bound :
      (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) / (N : ℝ) ≤
      γ₂ + (m₂ : ℝ) / (N : ℝ) := by
    have h1 : (((Finset.range N).filter (fun k : ℕ => u ≤ Int.fract ((k : ℝ) * α + θ) ∧ Int.fract ((k : ℝ) * α + θ) < v)).card : ℝ) ≤
        (N : ℝ) * γ₂ + (m₂ : ℝ) := by
      linarith [hb2.2]
    have h2 := div_le_div_of_nonneg_right h1 hNpos.le
    rw [add_div, mul_div_cancel_left₀ _ hNpos.ne'] at h2; exact h2
  have hγ1_lo : v - u - ε / 2 < γ₁ := lt_of_le_of_lt (le_max_right _ _) hγ1_gt
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem rotation_syndetic_gen {a : ℕ} (hmi : MultIndep a 2)
    (θ u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ G : ℕ, 0 < G ∧ ∀ K : ℕ, ∃ j : ℕ, j < G ∧
      u < Int.fract (((K + j : ℕ) : ℝ) * (Real.log (a : ℝ) / Real.log 2) + θ) ∧
      Int.fract (((K + j : ℕ) : ℝ) * (Real.log (a : ℝ) / Real.log 2) + θ) < v := by
  set α : ℝ := Real.log (a : ℝ) / Real.log 2
  obtain ⟨a₀, b₀, ha₀, _, hδ_pos0, hδ_lt0⟩ :=
    kronecker_small_pos_linear_comb hmi (show 0 < (v - u) / 2 by linarith)
  set δ : ℝ := (a₀ : ℝ) * α - (b₀ : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ, α]; linarith
  have hδ_lt : δ < (v - u) / 2 := by dsimp only [δ, α]; linarith
  set M : ℕ := ⌊1 / δ⌋₊ + 2
  refine ⟨M * a₀, Nat.mul_pos (by omega) ha₀, fun K => ?_⟩
  set x₀ : ℝ := Int.fract ((K : ℝ) * α + θ)
  have hx0_nn : 0 ≤ x₀ := Int.fract_nonneg _
  have hx0_lt : x₀ < 1 := Int.fract_lt_one _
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
  refine ⟨t * a₀, Nat.mul_lt_mul_of_pos_right ht_lt_M ha₀, ?_⟩
  have hfr_eq : Int.fract (((K + t * a₀ : ℕ) : ℝ) * α + θ) = Int.fract (x₀ + (t : ℝ) * δ) := by
    have hrew : ((K + t * a₀ : ℕ) : ℝ) * α + θ =
        (x₀ + (t : ℝ) * δ) + ((⌊(K : ℝ) * α + θ⌋ + (t * b₀ : ℕ) : ℤ) : ℝ) := by
      dsimp only [x₀, δ]; unfold Int.fract; push_cast; ring
    rw [hrew, Int.fract_add_intCast]
  rw [hfr_eq]
  dsimp only [target] at htδ_gt htδ_lt
  split_ifs at htδ_gt htδ_lt with hx_le
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; exact ⟨by linarith, by linarith⟩
  · have hrew2 : x₀ + (t : ℝ) * δ = (x₀ + (t : ℝ) * δ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [hrew2, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩

/-- Leading `b`-bit binary prefix characterization via `Int.fract (log₂ x)`:
valid for EVERY `x ≥ 1`, `1 ≤ b ≤ bitLen x`, `w ∈ [2^{b-1}, 2^b)`. -/
private lemma hasLeadingPrefix_iff_fract_log2 {x b w : ℕ} (hx : 1 ≤ x)
    (hb : 1 ≤ b) (hbx : b ≤ bitLen x) (hw_lo : 2 ^ (b - 1) ≤ w) (_hw_hi : w < 2 ^ b) :
    hasLeadingPrefix x b w = true ↔
      (Real.log ((w : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2 ≤ Int.fract (Real.log (x : ℝ) / Real.log 2) ∧
        Int.fract (Real.log (x : ℝ) / Real.log 2) <
          Real.log (((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hwR : (0 : ℝ) < (w : ℝ) := by
    have : 1 ≤ w := le_trans (Nat.one_le_pow _ _ (by decide)) hw_lo
    exact_mod_cast this
  -- `2^(bitLen x - 1) ≤ x < 2^(bitLen x)`
  have hbl_lo : 2 ^ (bitLen x - 1) ≤ x := two_pow_bitLen_sub_one_le (by omega)
  have hbl_hi : x < 2 ^ (bitLen x) := lt_two_pow_bitLen (by omega)
  have hbl_pos : 1 ≤ bitLen x := bitLen_pos (by omega)
  have hfract : Int.fract (Real.log (x : ℝ) / Real.log 2) =
      Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) := by
    have hl1 : ((bitLen x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hbl_lo : (2 : ℝ) ^ (bitLen x - 1) ≤ (x : ℝ))
      rw [Real.log_pow] at h1; exact h1
    have hl2 : Real.log (x : ℝ) / Real.log 2 < ((bitLen x - 1 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hlog2]
      have h2 := Real.log_lt_log hxR (by exact_mod_cast hbl_hi : (x : ℝ) < (2 : ℝ) ^ (bitLen x))
      rw [Real.log_pow] at h2
      have hcast : (bitLen x : ℝ) = ((bitLen x - 1 : ℕ) : ℝ) + 1 := by
        have : bitLen x = (bitLen x - 1) + 1 := by omega
        exact_mod_cast this
      rw [hcast] at h2; exact h2
    have hfl : ⌊Real.log (x : ℝ) / Real.log 2⌋ = ((bitLen x - 1 : ℕ) : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hl1, by exact_mod_cast hl2⟩
    unfold Int.fract; rw [hfl]; push_cast; rfl
  rw [hfract]
  unfold hasLeadingPrefix
  simp only [decide_eq_true_eq, hbx, true_and]
  have hdiv_iff : x / 2 ^ (bitLen x - b) = w ↔
      w * 2 ^ (bitLen x - b) ≤ x ∧ x < (w + 1) * 2 ^ (bitLen x - b) := by
    constructor
    · intro heq
      have hdm := Nat.div_add_mod x (2 ^ (bitLen x - b))
      have hml := Nat.mod_lt x (Nat.pow_pos (show 0 < 2 by decide) (n := bitLen x - b))
      rw [heq, mul_comm] at hdm
      exact ⟨by omega, by nlinarith⟩
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv_iff]
  have hexp_eq : (bitLen x - 1 : ℕ) = (b - 1) + (bitLen x - b) := by omega
  have hcast_exp : ((bitLen x - 1 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) + ((bitLen x - b : ℕ) : ℝ) := by
    exact_mod_cast hexp_eq
  constructor
  · rintro ⟨h1, h2⟩
    have hl1 := Real.log_le_log (by positivity) (by exact_mod_cast h1 : (w : ℝ) * (2 : ℝ) ^ (bitLen x - b) ≤ (x : ℝ))
    have hl2 := Real.log_lt_log hxR (by exact_mod_cast h2 : (x : ℝ) < ((w + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (bitLen x - b))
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

/-- **Generic Benford-to-Zero-Density Complexity Engine:** For ANY sequence `seq : ℕ → ℕ` with
`Tendsto seq atTop atTop` that satisfies the exact Benford leading-bit density `log₂(1 + 1 / w)`
for all `b ≥ 1`, `w ∈ [2^{b-1}, 2^b)`, EVERY prefix-monotone complexity `f : ℕ → ℕ` with
`≤ ∑_{j ≤ B} choose(b - 1, j)` prefixes of length `b` satisfying `f w ≤ B` has asymptotic natural
density `0` on `{k : f (seq k) ≤ B}`! -/
private theorem benford_implies_low_complexity_zero_density (seq : ℕ → ℕ)
    (hescape : Tendsto seq atTop atTop)
    (hbenf : ∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
      Tendsto (fun N : ℕ =>
        (((Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)).card : ℝ) / (N : ℝ))
        atTop (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2)))
    (f : ℕ → ℕ) (B : ℕ)
    (hmono : ∀ x b : ℕ, 1 ≤ b → b ≤ bitLen x → f (x / 2 ^ (bitLen x - b)) ≤ f x)
    (hcap : ∀ b : ℕ, 1 ≤ b →
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => f w ≤ B)).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun k => f (seq k) ≤ B)).card : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- `∑_{j ≤ B} choose(m, j) ≤ (m + 1)^B` and `(m + 1)^B / 2^m → 0`
  have hsum_ch_le : ∀ m : ℕ, ∑ j ∈ Finset.range (B + 1), Nat.choose m j ≤ (B + 1) * (m + 1) ^ B := by
    intro m
    calc ∑ j ∈ Finset.range (B + 1), Nat.choose m j
        ≤ ∑ _j ∈ Finset.range (B + 1), (m + 1) ^ B := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjB : j ≤ B := by rw [Finset.mem_range] at hj; omega
          have hch : Nat.choose m j ≤ m ^ j := by
            calc Nat.choose m j
                ≤ j.factorial * Nat.choose m j := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
              _ = m.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose m j).symm
              _ ≤ m ^ j := Nat.descFactorial_le_pow m j
          exact le_trans hch (le_trans (Nat.pow_le_pow_left (Nat.le_succ m) j)
            (Nat.pow_le_pow_right (by omega) hjB))
      _ = (B + 1) * (m + 1) ^ B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- Pick `b` large enough that `(2 / log 2) * (B + 1) * b^B / 2^(b - 1) < ε / 2`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_pow : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ B / (2 : ℝ) ^ m) atTop (nhds 0) := by
    have hdesc : ∀ m : ℕ, 2 * (B + 1) ≤ m →
        (m / 2) ^ (B + 1) ≤ (B + 1).factorial * 2 ^ m := by
      intro m hm
      have h1 : (m / 2) ^ (B + 1) ≤ m.descFactorial (B + 1) := by
        have hstep : ∀ k : ℕ, k ≤ B + 1 → (m / 2) ^ k ≤ m.descFactorial k := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [Nat.descFactorial_succ, pow_succ']
            exact Nat.mul_le_mul (by omega) (ih (by omega))
        exact hstep (B + 1) le_rfl
      have h2 : m.descFactorial (B + 1) = (B + 1).factorial * Nat.choose m (B + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      have h3 : Nat.choose m (B + 1) ≤ 2 ^ m := by
        have hsum := Nat.sum_range_choose m
        have hmem : B + 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        calc Nat.choose m (B + 1)
            ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          _ = 2 ^ m := hsum
      calc (m / 2) ^ (B + 1) ≤ (B + 1).factorial * Nat.choose m (B + 1) := by rw [← h2]; exact h1
        _ ≤ (B + 1).factorial * 2 ^ m := Nat.mul_le_mul_left _ h3
    rw [Metric.tendsto_atTop]
    intro η hη
    let C : ℝ := ((B + 1).factorial : ℝ) * (4 : ℝ) ^ (B + 1) * (2 : ℝ) ^ B
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C / η)
    refine ⟨max M₀ (max (2 * (B + 1)) 2), fun m hm => ?_⟩
    have hm1 : 2 * (B + 1) ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpow_bound : ((m + 1 : ℕ) : ℝ) ^ B / (2 : ℝ) ^ m ≤ C / (m : ℝ) := by
      have hhd : ((m / 2 : ℕ) : ℝ) ^ (B + 1) ≤ ((B + 1).factorial : ℝ) * (2 : ℝ) ^ m := by
        exact_mod_cast hdesc m hm1
      have hhalf : (m : ℝ) / 4 ≤ ((m / 2 : ℕ) : ℝ) := by
        have : m ≤ 4 * (m / 2) := by omega
        have hR : (m : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hm4_pow : ((m : ℝ) / 4) ^ (B + 1) ≤ ((B + 1).factorial : ℝ) * (2 : ℝ) ^ m :=
        le_trans (pow_le_pow_left₀ (by positivity) hhalf (B + 1)) hhd
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        have : m + 1 ≤ 2 * m := by omega
        exact_mod_cast this
      have hm1_pow : ((m + 1 : ℕ) : ℝ) ^ B ≤ (2 : ℝ) ^ B * (m : ℝ) ^ B := by
        calc ((m + 1 : ℕ) : ℝ) ^ B ≤ (2 * (m : ℝ)) ^ B := pow_le_pow_left₀ (by positivity) hm1_le B
          _ = (2 : ℝ) ^ B * (m : ℝ) ^ B := mul_pow _ _ _
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      have hmul : (m : ℝ) ^ (B + 1) ≤ ((B + 1).factorial : ℝ) * (4 : ℝ) ^ (B + 1) * (2 : ℝ) ^ m := by
        rw [div_pow] at hm4_pow
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ (B + 1) := by positivity
        have := (div_le_iff₀ h4pos).mp hm4_pow
        linarith
      calc ((m + 1 : ℕ) : ℝ) ^ B * (m : ℝ)
          ≤ ((2 : ℝ) ^ B * (m : ℝ) ^ B) * (m : ℝ) := mul_le_mul_of_nonneg_right hm1_pow hm_pos.le
        _ = (2 : ℝ) ^ B * (m : ℝ) ^ (B + 1) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ B * (((B + 1).factorial : ℝ) * (4 : ℝ) ^ (B + 1) * (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = C * (2 : ℝ) ^ m := by dsimp only [C]; ring
    have hCm_lt : C / (m : ℝ) < η := by
      rw [div_lt_iff₀ hm_pos]
      have hM_le : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hm
      have hC_lt : C < (m : ℝ) * η := by
        have := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hM₀ hM_le)
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt hpow_bound hCm_lt
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hlim_pow) (ε * Real.log 2 / (4 * ((B + 1 : ℕ) : ℝ))) (by positivity)
  set b : ℕ := m₀ + 1
  have hb1 : 1 ≤ b := by omega
  set S_bad := (Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => f w ≤ B)
  -- Bound sum of Benford densities over `S_bad`
  have hbenf_sum_le : ∑ w ∈ S_bad, Real.log (1 + 1 / (w : ℝ)) / Real.log 2 < ε / 2 := by
    have hterm_le : ∀ w ∈ S_bad,
        Real.log (1 + 1 / (w : ℝ)) / Real.log 2 ≤ 1 / ((2 : ℝ) ^ (b - 1) * Real.log 2) := by
      intro w hw
      have hw_lo : 2 ^ (b - 1) ≤ w := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).1
      have hw_pos : (0 : ℝ) < (w : ℝ) := by
        have : 1 ≤ w := le_trans (Nat.one_le_pow _ _ (by decide)) hw_lo
        exact_mod_cast this
      have hlog_le : Real.log (1 + 1 / (w : ℝ)) ≤ 1 / (w : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (w : ℝ) by positivity)
        linarith
      have h1w : 1 / (w : ℝ) ≤ 1 / (2 : ℝ) ^ (b - 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw_lo)
      calc Real.log (1 + 1 / (w : ℝ)) / Real.log 2
          ≤ (1 / (2 : ℝ) ^ (b - 1)) / Real.log 2 := div_le_div_of_nonneg_right (le_trans hlog_le h1w) hlog2.le
        _ = 1 / ((2 : ℝ) ^ (b - 1) * Real.log 2) := by rw [div_div]
    have hsum1 : ∑ w ∈ S_bad, Real.log (1 + 1 / (w : ℝ)) / Real.log 2 ≤
        (S_bad.card : ℝ) / ((2 : ℝ) ^ (b - 1) * Real.log 2) := by
      calc _ ≤ ∑ _w ∈ S_bad, (1 / ((2 : ℝ) ^ (b - 1) * Real.log 2)) := Finset.sum_le_sum hterm_le
        _ = (S_bad.card : ℝ) / ((2 : ℝ) ^ (b - 1) * Real.log 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcard_le : (S_bad.card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * ((m₀ + 1 : ℕ) : ℝ) ^ B := by
      exact_mod_cast le_trans (hcap b hb1) (by simpa [b] using hsum_ch_le m₀)
    have hm₀_lt := hm₀ m₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm₀_lt
    have h2 : (S_bad.card : ℝ) / ((2 : ℝ) ^ (b - 1) * Real.log 2) < ε / 2 := by
      have hbm : b - 1 = m₀ := by omega
      rw [hbm]
      calc (S_bad.card : ℝ) / ((2 : ℝ) ^ m₀ * Real.log 2)
          ≤ (((B + 1 : ℕ) : ℝ) * ((m₀ + 1 : ℕ) : ℝ) ^ B) / ((2 : ℝ) ^ m₀ * Real.log 2) :=
            div_le_div_of_nonneg_right hcard_le (by positivity)
        _ = (((B + 1 : ℕ) : ℝ) / Real.log 2) * (((m₀ + 1 : ℕ) : ℝ) ^ B / (2 : ℝ) ^ m₀) := by ring
        _ < (((B + 1 : ℕ) : ℝ) / Real.log 2) * (ε * Real.log 2 / (4 * ((B + 1 : ℕ) : ℝ))) :=
            mul_lt_mul_of_pos_left hm₀_lt (by positivity)
        _ = ε / 4 := by field_simp
        _ < ε / 2 := by linarith
    exact lt_of_le_of_lt hsum1 h2
  -- Escape index `K₁`: for `k ≥ K₁`, `2^(b - 1) ≤ seq k`, so `b ≤ bitLen (seq k)`
  have hev_big := (tendsto_atTop.mp hescape) (2 ^ (b - 1))
  rw [Filter.eventually_atTop] at hev_big
  obtain ⟨K₁, hK₁⟩ := hev_big
  -- Sum of Benford densities tends to `∑_{w ∈ S_bad} log₂(1 + 1/w)`
  have hsum_tend : Tendsto (fun N : ℕ =>
      ∑ w ∈ S_bad,
        (((Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)).card : ℝ) / (N : ℝ))
      atTop (nhds (∑ w ∈ S_bad, Real.log (1 + 1 / (w : ℝ)) / Real.log 2)) := by
    suffices h : ∀ T : Finset ℕ, T ⊆ S_bad →
        Tendsto (fun N : ℕ =>
          ∑ w ∈ T,
            (((Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)).card : ℝ) / (N : ℝ))
          atTop (nhds (∑ w ∈ T, Real.log (1 + 1 / (w : ℝ)) / Real.log 2)) by
      exact h S_bad (Finset.Subset.refl _)
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert w₀ s hw₀ ih =>
      intro hsub
      have hw₀_mem : w₀ ∈ S_bad := hsub (Finset.mem_insert_self w₀ s)
      have hs_sub : s ⊆ S_bad := Finset.Subset.trans (Finset.subset_insert w₀ s) hsub
      have hwI := Finset.mem_Ico.mp (Finset.mem_filter.mp hw₀_mem).1
      have h1 := hbenf b w₀ hb1 hwI.1 hwI.2
      have h2 := ih hs_sub
      have hadd := h1.add h2
      rw [Finset.sum_insert hw₀]
      exact hadd.congr fun N => (Finset.sum_insert hw₀).symm
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hsum_tend) (ε / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((K₁ : ℝ) / (ε / 4))
  refine ⟨max (max N₂ N₃) 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_N₃ : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  -- Every `k < N` with `f (seq k) ≤ B` either has `k < K₁` or has leading prefix in `S_bad`!
  have hsub : (Finset.range N).filter (fun k => f (seq k) ≤ B) ⊆
      Finset.range K₁ ∪ S_bad.biUnion (fun w => (Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    by_cases hk1 : k < K₁
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hk1)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      have hge : 2 ^ (b - 1) ≤ seq k := hK₁ k (by omega)
      have hxk_pos : 1 ≤ seq k := le_trans (Nat.one_le_pow _ _ (by decide)) hge
      have hbl : b ≤ bitLen (seq k) := by
        have hspec := lt_two_pow_bitLen (show 0 < seq k by omega)
        by_contra hlt
        have hle : bitLen (seq k) ≤ b - 1 := by omega
        have hpow : 2 ^ bitLen (seq k) ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) hle
        omega
      set w := seq k / 2 ^ (bitLen (seq k) - b)
      have hbl_lo : 2 ^ (bitLen (seq k) - 1) ≤ seq k := two_pow_bitLen_sub_one_le (by omega)
      have hbl_hi : seq k < 2 ^ bitLen (seq k) := lt_two_pow_bitLen (by omega)
      have hw_lo : 2 ^ (b - 1) ≤ w := by
        have hmul : 2 ^ (b - 1) * 2 ^ (bitLen (seq k) - b) ≤ seq k := by
          rw [← pow_add, show b - 1 + (bitLen (seq k) - b) = bitLen (seq k) - 1 by omega]
          exact hbl_lo
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hmul
      have hw_hi : w < 2 ^ b := by
        have hmul : seq k < 2 ^ b * 2 ^ (bitLen (seq k) - b) := by
          rw [← pow_add, show b + (bitLen (seq k) - b) = bitLen (seq k) by omega]
          exact hbl_hi
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hmul
      have hfw : f w ≤ B := le_trans (hmono (seq k) b hb1 hbl) hk.2
      have hmem_bad : w ∈ S_bad := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hw_lo, hw_hi⟩, hfw⟩
      have hpref : hasLeadingPrefix (seq k) b w = true := by
        unfold hasLeadingPrefix; simp [hbl, w]
      exact ⟨w, hmem_bad, Finset.mem_filter.mpr ⟨hk.1, hpref⟩⟩
  have hcard_bound : (((Finset.range N).filter (fun k => f (seq k) ≤ B)).card : ℝ) ≤
      (K₁ : ℝ) + ∑ w ∈ S_bad,
        (((Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)).card : ℝ) := by
    have h1 : ((Finset.range N).filter (fun k => f (seq k) ≤ B)).card ≤
        K₁ + ∑ w ∈ S_bad, ((Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)).card := by
      calc _ ≤ (Finset.range K₁ ∪ S_bad.biUnion (fun w =>
              (Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range K₁).card + (S_bad.biUnion (fun w =>
              (Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true))).card :=
            Finset.card_union_le _ _
        _ ≤ K₁ + ∑ w ∈ S_bad, ((Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)).card := by
            rw [Finset.card_range]
            exact Nat.add_le_add_left Finset.card_biUnion_le _
    exact_mod_cast h1
  have hdiv : (((Finset.range N).filter (fun k => f (seq k) ≤ B)).card : ℝ) / (N : ℝ) ≤
      (K₁ : ℝ) / (N : ℝ) + ∑ w ∈ S_bad,
        (((Finset.range N).filter (fun k => hasLeadingPrefix (seq k) b w = true)).card : ℝ) / (N : ℝ) := by
    have h := div_le_div_of_nonneg_right hcard_bound hNpos.le
    rw [add_div, Finset.sum_div] at h; exact h
  have hK1_div : (K₁ : ℝ) / (N : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hNpos]
    have hNgt : (K₁ : ℝ) / (ε / 4) < (N : ℝ) := lt_of_lt_of_le hN₃ (by exact_mod_cast hN_ge_N₃)
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp hNgt
    linarith
  have hN2_dist := hN₂ N hN_ge_N₂
  rw [Real.dist_eq, abs_lt] at hN2_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-! ### 3.2 Test 17A: `5n + 1` Mirror Barrier (`Benford`, `popcount`/`zeroCount`/`bitTransitions`, & `Sturmian` MSB-Carry) -/

/-- `5n + 1` Euler-product limit `c_∞^{(5)} := x₀ + ∑' k, syr5Term x₀ k`. -/
noncomputable def syr5CInfty (x₀ : ℕ) : ℝ :=
  (x₀ : ℝ) + ∑' k : ℕ, syr5Term x₀ k

/-- `5n + 1` logarithmic phase error `ε_K^{(5)} := log₂(c_∞^{(5)} / syr5Scaled x₀ K)`. -/
noncomputable def syr5PhaseErr (x₀ K : ℕ) : ℝ :=
  Real.log (syr5CInfty x₀ / syr5Scaled x₀ K) / Real.log 2

/-- MSB-carry indicator for `5n + 1`: `true` iff `bitLen(5 x + 1) = bitLen x + 3`
(otherwise `bitLen(5 x + 1) = bitLen x + 2`). -/
def isMsbCarry5 (x : ℕ) : Bool :=
  decide (bitLen (5 * x + 1) = bitLen x + 3)

/-- Cumulative MSB-carry count along the `5n + 1` Syracuse orbit of `x₀`. -/
def syr5MsbCount (x₀ K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun j => isMsbCarry5 (syr5Iter j x₀) = true)).card

/-- Exact irrational Sturmian MSB-carry rotation word of slope `log₂ 5 - 2` and phase `θ`. -/
noncomputable def sturmianMsb5 (θ : ℝ) (K : ℕ) : Bool :=
  decide (3 - Real.log 5 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ))

/-- Count of `5n + 1` Syracuse steps `k < N` with leading `b`-bit prefix `w`. -/
def benfordCount5 (x₀ b w N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => hasLeadingPrefix (syr5Iter k x₀) b w = true)).card

/-- Count of `5n + 1` Syracuse steps `k < N` with `popcount ≤ B`. -/
def lowPopcountCount5 (x₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => popcount (syr5Iter k x₀) ≤ B)).card

/-- Count of `5n + 1` Syracuse steps `k < N` with `zeroCount ≤ B`. -/
def lowZeroCount5 (x₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => zeroCount (syr5Iter k x₀) ≤ B)).card

/-- Count of `5n + 1` Syracuse steps `k < N` with `bitTransitions ≤ B`. -/
def lowTransitionCount5 (x₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => bitTransitions (syr5Iter k x₀) ≤ B)).card

private lemma twoVal_spec_29r {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have htv : twoVal (k + 1) = twoVal ((k + 1) / 2) + 1 := by
        conv_lhs => unfold twoVal
        simp only [hev, ↓reduceIte]
      have hhalf_pos : 0 < (k + 1) / 2 := by omega
      have hhalf_lt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨h1, h2⟩ := ih ((k + 1) / 2) hhalf_lt hhalf_pos
      have hdiv_eq : (k + 1) / 2 ^ (twoVal ((k + 1) / 2) + 1) = ((k + 1) / 2) / 2 ^ twoVal ((k + 1) / 2) := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [htv, hdiv_eq, pow_succ']
      refine ⟨?_, h2⟩
      calc 2 * 2 ^ twoVal ((k + 1) / 2) * ((k + 1) / 2 / 2 ^ twoVal ((k + 1) / 2))
          = 2 * (2 ^ twoVal ((k + 1) / 2) * ((k + 1) / 2 / 2 ^ twoVal ((k + 1) / 2))) := by ring
        _ = 2 * ((k + 1) / 2) := by rw [h1]
        _ = k + 1 := by omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hne : (k + 1) % 2 ≠ 0 := by omega
      have htv : twoVal (k + 1) = 0 := by
        conv_lhs => unfold twoVal
        simp only [hne, ↓reduceIte]
      rw [htv, pow_zero, one_mul, Nat.div_one]
      exact ⟨rfl, hodd⟩

private lemma eq_of_two_pow_mul_odd {a b y z : ℕ} (hy : y % 2 = 1) (hz : z % 2 = 1)
    (heq : 2 ^ a * y = 2 ^ b * z) : a = b ∧ y = z := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ a * y = 2 ^ a * (2 ^ (b - a) * z) := by
        rw [← mul_assoc, ← pow_add, show a + (b - a) = b by omega]; exact heq
      have h2 : y = 2 ^ (b - a) * z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
      have h3 : 2 ∣ 2 ^ (b - a) := ⟨2 ^ (b - a - 1), by rw [← pow_succ', show b - a - 1 + 1 = b - a by omega]⟩
      rcases h3 with ⟨c, hc⟩
      have h4 : y = 2 * (c * z) := by rw [h2, hc, mul_assoc]
      omega
    · have h1 : 2 ^ b * (2 ^ (a - b) * y) = 2 ^ b * z := by
        rw [← mul_assoc, ← pow_add, show b + (a - b) = a by omega]; exact heq
      have h2 : 2 ^ (a - b) * y = z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
      have h3 : 2 ∣ 2 ^ (a - b) := ⟨2 ^ (a - b - 1), by rw [← pow_succ', show a - b - 1 + 1 = a - b by omega]⟩
      rcases h3 with ⟨c, hc⟩
      have h4 : z = 2 * (c * y) := by rw [← h2, hc, mul_assoc]
      omega
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq⟩

private lemma syr5_eq_of_mul {x a y : ℕ} (hy : y % 2 = 1) (heq : 2 ^ a * y = 5 * x + 1) :
    syrC 5 x = y := by
  have hsp := twoVal_spec_29r (show 0 < 5 * x + 1 by omega)
  have hcomb : 2 ^ twoVal (5 * x + 1) * ((5 * x + 1) / 2 ^ twoVal (5 * x + 1)) = 2 ^ a * y := by
    rw [hsp.1, heq]
  exact (eq_of_two_pow_mul_odd hsp.2 hy hcomb).2

private lemma syrCIter_succ_eq (c k x : ℕ) :
    syrCIter c (k + 1) x = syrC c (syrCIter c k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (syrC c x)

private lemma syrCValSum_succ_eq (c x k : ℕ) :
    syrCValSum c x (k + 1) = syrCValSum c x k + syrCVal c (syrCIter c k x) := by
  induction k generalizing x with
  | zero => simp [syrCValSum, syrCIter]
  | succ k ih =>
    change syrCVal c x + syrCValSum c (syrC c x) (k + 1) =
      (syrCVal c x + syrCValSum c (syrC c x) k) + syrCVal c (syrCIter c k (syrC c x))
    rw [ih (syrC c x)]; ring

private lemma syr5Iter_odd_and_spec {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (k : ℕ) :
    syr5Iter k x₀ % 2 = 1 ∧ 1 ≤ syr5Iter k x₀ ∧
    2 ^ syr5Val (syr5Iter k x₀) * syr5Iter (k + 1) x₀ = 5 * syr5Iter k x₀ + 1 := by
  have hodd : ∀ n : ℕ, syr5Iter n x₀ % 2 = 1 := by
    intro n
    induction n with
    | zero => simpa [syr5Iter, syrCIter] using hx₀
    | succ n ih =>
      rw [show syr5Iter (n + 1) x₀ = syrC 5 (syr5Iter n x₀) from syrCIter_succ_eq 5 n x₀]
      unfold syrC syrCVal
      have hpos : 0 < 5 * syr5Iter n x₀ + 1 := by omega
      exact (twoVal_spec_29r hpos).2
  have hk_odd := hodd k
  have hk_pos : 1 ≤ syr5Iter k x₀ := by omega
  have hstep : 2 ^ syr5Val (syr5Iter k x₀) * syr5Iter (k + 1) x₀ = 5 * syr5Iter k x₀ + 1 := by
    rw [show syr5Iter (k + 1) x₀ = syrC 5 (syr5Iter k x₀) from syrCIter_succ_eq 5 k x₀]
    unfold syr5Val syrC syrCVal
    exact (twoVal_spec_29r (show 0 < 5 * syr5Iter k x₀ + 1 by omega)).1
  exact ⟨hk_odd, hk_pos, hstep⟩

private lemma bitLen_five_mul_add_one {x : ℕ} (hx : 1 ≤ x) :
    bitLen (5 * x + 1) = bitLen x + 2 + (if isMsbCarry5 x = true then 1 else 0) := by
  have hsp1 := two_pow_bitLen_sub_one_le (show 0 < x by omega)
  have hsp2 := lt_two_pow_bitLen (show 0 < x by omega)
  have hbl_pos : 1 ≤ bitLen x := bitLen_pos (by omega)
  have hlo : 2 ^ (bitLen x + 1) ≤ 5 * x + 1 := by
    have hpow : 2 ^ (bitLen x + 1) = 4 * 2 ^ (bitLen x - 1) := by
      rw [show bitLen x + 1 = (bitLen x - 1) + 2 by omega, pow_add]; ring
    omega
  have hhi : 5 * x + 1 < 2 ^ (bitLen x + 3) := by
    have hpow : 2 ^ (bitLen x + 3) = 8 * 2 ^ (bitLen x) := by rw [pow_add]; ring
    omega
  have hbl_range : bitLen (5 * x + 1) = bitLen x + 2 ∨ bitLen (5 * x + 1) = bitLen x + 3 := by
    have hsp5_1 := two_pow_bitLen_sub_one_le (show 0 < 5 * x + 1 by omega)
    have hsp5_2 := lt_two_pow_bitLen (show 0 < 5 * x + 1 by omega)
    have hge : bitLen x + 2 ≤ bitLen (5 * x + 1) := by
      by_contra hlt
      have hle : bitLen (5 * x + 1) ≤ bitLen x + 1 := by omega
      have hp : 2 ^ bitLen (5 * x + 1) ≤ 2 ^ (bitLen x + 1) := Nat.pow_le_pow_right (by decide) hle
      omega
    have hle : bitLen (5 * x + 1) ≤ bitLen x + 3 := by
      by_contra hgt
      have hge4 : bitLen x + 3 ≤ bitLen (5 * x + 1) - 1 := by omega
      have hp : 2 ^ (bitLen x + 3) ≤ 2 ^ (bitLen (5 * x + 1) - 1) := Nat.pow_le_pow_right (by decide) hge4
      omega
    omega
  unfold isMsbCarry5
  rcases hbl_range with h2 | h3
  · rw [h2]; simp
  · rw [h3]; simp

private lemma bitLen_mul_two_pow (a y : ℕ) (hy : 1 ≤ y) :
    bitLen (2 ^ a * y) = bitLen y + a := by
  have hsp1 := two_pow_bitLen_sub_one_le (show 0 < y by omega)
  have hsp2 := lt_two_pow_bitLen (show 0 < y by omega)
  have hbl_pos : 1 ≤ bitLen y := bitLen_pos (by omega)
  have hlo : 2 ^ (bitLen y + a - 1) ≤ 2 ^ a * y := by
    rw [show bitLen y + a - 1 = a + (bitLen y - 1) by omega, pow_add]
    exact Nat.mul_le_mul_left _ hsp1
  have hhi : 2 ^ a * y < 2 ^ (bitLen y + a) := by
    rw [show bitLen y + a = a + bitLen y by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hsp2 (Nat.pow_pos (by decide))
  have hpos2 : 0 < 2 ^ a * y := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hsp2_1 := two_pow_bitLen_sub_one_le hpos2
  have hsp2_2 := lt_two_pow_bitLen hpos2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : bitLen (2 ^ a * y) ≤ bitLen y + a - 1 := by omega
    have hp : 2 ^ bitLen (2 ^ a * y) ≤ 2 ^ (bitLen y + a - 1) := Nat.pow_le_pow_right (by decide) hle
    omega
  · have hge : bitLen y + a ≤ bitLen (2 ^ a * y) - 1 := by omega
    have hp : 2 ^ (bitLen y + a) ≤ 2 ^ (bitLen (2 ^ a * y) - 1) := Nat.pow_le_pow_right (by decide) hge
    omega

private lemma syr5_bitLen_conservation {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    bitLen (syr5Iter K x₀) + syr5ValSum x₀ K = bitLen x₀ + 2 * K + syr5MsbCount x₀ K := by
  induction K with
  | zero =>
    simp [syr5Iter, syrCIter, syr5ValSum, syrCValSum, syr5MsbCount]
  | succ K ih =>
    have hspec := syr5Iter_odd_and_spec hx₀ K
    have hsum_succ : syr5ValSum x₀ (K + 1) = syr5ValSum x₀ K + syr5Val (syr5Iter K x₀) :=
      syrCValSum_succ_eq 5 x₀ K
    have hmsb_succ : syr5MsbCount x₀ (K + 1) =
        syr5MsbCount x₀ K + (if isMsbCarry5 (syr5Iter K x₀) = true then 1 else 0) := by
      unfold syr5MsbCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    have hbl1 := bitLen_mul_two_pow (syr5Val (syr5Iter K x₀)) (syr5Iter (K + 1) x₀)
      (syr5Iter_odd_and_spec hx₀ (K + 1)).2.1
    rw [hspec.2.2] at hbl1
    have hbl2 := bitLen_five_mul_add_one hspec.2.1
    rw [hsum_succ, hmsb_succ]
    omega

private lemma isMsbCarry5_iff_fract {x : ℕ} (hx : 1 ≤ x) (hne : 5 * x + 1 ≠ 2 ^ (bitLen x + 2)) :
    isMsbCarry5 x = true ↔
      3 - Real.log 5 / Real.log 2 ≤ Int.fract (Real.log (x : ℝ) / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hsp1 := two_pow_bitLen_sub_one_le (show 0 < x by omega)
  have hsp2 := lt_two_pow_bitLen (show 0 < x by omega)
  have hbl_pos : 1 ≤ bitLen x := bitLen_pos (by omega)
  have hfract : Int.fract (Real.log (x : ℝ) / Real.log 2) =
      Real.log (x : ℝ) / Real.log 2 - ((bitLen x - 1 : ℕ) : ℝ) := by
    have hl1 : ((bitLen x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hsp1 : (2 : ℝ) ^ (bitLen x - 1) ≤ (x : ℝ))
      rw [Real.log_pow] at h1; exact h1
    have hl2 : Real.log (x : ℝ) / Real.log 2 < ((bitLen x - 1 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hlog2]
      have h2 := Real.log_lt_log hxR (by exact_mod_cast hsp2 : (x : ℝ) < (2 : ℝ) ^ (bitLen x))
      rw [Real.log_pow] at h2
      have hcast : (bitLen x : ℝ) = ((bitLen x - 1 : ℕ) : ℝ) + 1 := by
        have h1 : bitLen x = (bitLen x - 1) + 1 := by omega
        have h2 : (bitLen x : ℝ) = (((bitLen x - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        simpa using h2
      rw [hcast] at h2; exact h2
    have hfl : ⌊Real.log (x : ℝ) / Real.log 2⌋ = ((bitLen x - 1 : ℕ) : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hl1, by exact_mod_cast hl2⟩
    unfold Int.fract; rw [hfl]; push_cast; rfl
  rw [hfract]
  -- `isMsbCarry5 x = true ↔ 2^(bitLen x + 2) ≤ 5 * x + 1 ↔ 2^(bitLen x + 2) ≤ 5 * x` (since `5x+1 ≠ 2^(d+2)`!)
  have hnat_iff : isMsbCarry5 x = true ↔ 2 ^ (bitLen x + 2) ≤ 5 * x := by
    have hbl5 := bitLen_five_mul_add_one hx
    have hsp5_1 := two_pow_bitLen_sub_one_le (show 0 < 5 * x + 1 by omega)
    have hsp5_2 := lt_two_pow_bitLen (show 0 < 5 * x + 1 by omega)
    constructor
    · intro hm
      rw [hm] at hbl5
      simp only [↓reduceIte] at hbl5
      have hge : 2 ^ (bitLen x + 2) ≤ 5 * x + 1 := by
        rw [hbl5] at hsp5_1; simpa using hsp5_1
      omega
    · intro hle
      by_contra hfalse
      have hne_t : isMsbCarry5 x = false := by cases hc : isMsbCarry5 x <;> simp_all
      rw [hne_t] at hbl5
      have hbl5' : bitLen (5 * x + 1) = bitLen x + 2 := by simpa using hbl5
      have hlt : 5 * x + 1 < 2 ^ (bitLen x + 2) := by rw [← hbl5']; exact hsp5_2
      omega
  rw [hnat_iff]
  have hcast_exp : ((bitLen x - 1 : ℕ) : ℝ) + 3 = ((bitLen x + 2 : ℕ) : ℝ) := by
    have h1 : bitLen x - 1 + 3 = bitLen x + 2 := by omega
    have h2 : (((bitLen x - 1) + 3 : ℕ) : ℝ) = ((bitLen x + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  constructor
  · intro hle
    have hleR : (2 : ℝ) ^ (bitLen x + 2) ≤ 5 * (x : ℝ) := by exact_mod_cast hle
    have hl := Real.log_le_log (by positivity) hleR
    rw [Real.log_pow, Real.log_mul (by norm_num) hxR.ne'] at hl
    have hd := div_le_div_of_nonneg_right hl hlog2.le
    rw [mul_div_cancel_right₀ _ hlog2.ne', add_div] at hd
    linarith
  · intro hle
    have h1 : ((bitLen x + 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 5 + Real.log (x : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hle hlog2.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hlog2.ne', div_mul_cancel₀ _ hlog2.ne'] at hm
      nlinarith
    rw [← Real.log_pow, ← Real.log_mul (by norm_num) hxR.ne'] at h1
    have hR : (2 : ℝ) ^ (bitLen x + 2) ≤ 5 * (x : ℝ) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (bitLen x + 2)),
          ← Real.exp_log (by positivity : (0 : ℝ) < 5 * (x : ℝ))]
      exact Real.exp_le_exp.mpr h1
    exact_mod_cast hR

/-- **Test 17A (`five_n_plus_one_benford_and_sturmian_mirror_barrier`) — Exact `5n + 1` Mirror
of Waves 26B–29B (Benford, Low-Complexity Zero-Density, & Sturmian MSB-Carry Lock!):**
Proves that EVERY odd diverging `5n + 1` orbit (`Tendsto (fun K => syr5Iter K x₀) atTop atTop`)
with finite Euler product `Summable (syr5Term x₀)` (`c_∞^{(5)} < ∞`) satisfies the **EXACT SAME**:
1. **Euler-Product Log-Phase Identity:** `log₂(x_K^{(5)}) = K log₂ 5 - S_K^{(5)} + log₂ c_∞^{(5)} - ε_K^{(5)}`
   with `0 < ε_K^{(5)} → 0`;
2. **Exact `bitLen` Conservation & `S_K`-Cancelling MSB-Carry Density:**
   `bitLen(x_K^{(5)}) + S_K^{(5)} = bitLen(x₀) + 2 K + M_K^{(5)}` and `M_K^{(5)} / K → log₂ 5 - 2`;
3. **Exact Sturmian MSB-Carry Boundary Lock, `± 1` Balance & `P(L) ≤ L + 1`:**
   `isMsbCarry5(x_K^{(5)}) = sturmianMsb5(log₂ c_∞^{(5)}) K` outside the shrinking strip
   `[0, ε_K^{(5)}) ∪ [3 - log₂ 5, 3 - log₂ 5 + ε_K^{(5)})`, plus exact `± 1` balance & `P(L) ≤ L + 1`;
4. **EXACT Benford Leading-Bit Law & Syndeticity:** For EVERY `b ≥ 1`, `w ∈ [2^{b-1}, 2^b)`,
   bounded-gap syndeticity AND `benfordCount5 x₀ b w N / N → log₂(1 + 1 / w)`;
5. **EXACT Zero-Density Low `popcount`, `zeroCount`, & `bitTransitions`:** For EVERY `B : ℕ`,
   `lowPopcountCount5 / N → 0`, `lowZeroCount5 / N → 0`, AND `lowTransitionCount5 / N → 0`;
6. **Non-Vacuous `5n + 1` Cycles:** `syr5Iter 2 1 = 1`, `syr5Iter 3 13 = 13`, `syr5Iter 3 17 = 17`.

**Significance (Test 17):** Any proof strategy for "no divergent orbits of `3n + 1`" relying solely on
`c_∞ < ∞`, Benford leading-bit equidistribution, zero-density low `popcount`/`zeroCount`/`bitTransitions`,
or Sturmian MSB-carry balance CANNOT distinguish `3n + 1` from `5n + 1`! -/
theorem five_n_plus_one_benford_and_sturmian_mirror_barrier :
    (∀ x₀ : ℕ, x₀ % 2 = 1 →
      Tendsto (fun K : ℕ => syr5Iter K x₀) atTop atTop →
      Summable (syr5Term x₀) →
      let θ : ℝ := Real.log (syr5CInfty x₀) / Real.log 2
      (∀ K : ℕ,
        Real.log (syr5Iter K x₀ : ℝ) / Real.log 2 =
          (K : ℝ) * (Real.log 5 / Real.log 2) - (syr5ValSum x₀ K : ℝ) + θ - syr5PhaseErr x₀ K ∧
        0 < syr5PhaseErr x₀ K) ∧
      Tendsto (syr5PhaseErr x₀) atTop (nhds 0) ∧
      (∀ K : ℕ, bitLen (syr5Iter K x₀) + syr5ValSum x₀ K = bitLen x₀ + 2 * K + syr5MsbCount x₀ K) ∧
      Tendsto (fun K : ℕ => (syr5MsbCount x₀ K : ℝ) / (K : ℝ)) atTop
        (nhds (Real.log 5 / Real.log 2 - 2)) ∧
      (∀ K : ℕ,
        syr5PhaseErr x₀ K ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) →
        ¬ (3 - Real.log 5 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
          Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) <
            3 - Real.log 5 / Real.log 2 + syr5PhaseErr x₀ K) →
        isMsbCarry5 (syr5Iter K x₀) = sturmianMsb5 θ K) ∧
      (∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
        (∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
          hasLeadingPrefix (syr5Iter (K + j) x₀) b w = true) ∧
        Tendsto (fun N : ℕ => (benfordCount5 x₀ b w N : ℝ) / (N : ℝ)) atTop
          (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) ∧
      (∀ B : ℕ,
        Tendsto (fun N : ℕ => (lowPopcountCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun N : ℕ => (lowZeroCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun N : ℕ => (lowTransitionCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0))) ∧
    (∀ θ : ℝ,
      (∀ a b L : ℕ,
        let cnt := fun m : ℕ =>
          ((Finset.range L).filter (fun r => sturmianMsb5 θ (m + r) = true)).card
        |(cnt a : ℤ) - (cnt b : ℤ)| ≤ 1) ∧
      (∀ K W L : ℕ,
        ((Finset.range W).image
          (fun i => List.ofFn (fun r : Fin L => sturmianMsb5 θ (K + i + r.1)))).card ≤ L + 1)) ∧
    (syr5Iter 2 1 = 1 ∧ syr5Iter 3 13 = 13 ∧ syr5Iter 3 17 = 17) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_gt2 : (2 : ℝ) < Real.log 5 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]
    have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 2 < 5 by norm_num)
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hlog5_lt3 : Real.log 5 / Real.log 2 < 3 := by
    rw [div_lt_iff₀ hlog2]
    have h := Real.log_lt_log (by norm_num) (show (5 : ℝ) < (2 : ℝ) ^ 3 by norm_num)
    rw [Real.log_pow] at h; push_cast at h; linarith
  -- Part 1: Full mirror on every diverging finite-`c_∞^{(5)}` `5n + 1` orbit
  have hpart1 : ∀ x₀ : ℕ, x₀ % 2 = 1 →
      Tendsto (fun K : ℕ => syr5Iter K x₀) atTop atTop →
      Summable (syr5Term x₀) →
      let θ : ℝ := Real.log (syr5CInfty x₀) / Real.log 2
      (∀ K : ℕ,
        Real.log (syr5Iter K x₀ : ℝ) / Real.log 2 =
          (K : ℝ) * (Real.log 5 / Real.log 2) - (syr5ValSum x₀ K : ℝ) + θ - syr5PhaseErr x₀ K ∧
        0 < syr5PhaseErr x₀ K) ∧
      Tendsto (syr5PhaseErr x₀) atTop (nhds 0) ∧
      (∀ K : ℕ, bitLen (syr5Iter K x₀) + syr5ValSum x₀ K = bitLen x₀ + 2 * K + syr5MsbCount x₀ K) ∧
      Tendsto (fun K : ℕ => (syr5MsbCount x₀ K : ℝ) / (K : ℝ)) atTop
        (nhds (Real.log 5 / Real.log 2 - 2)) ∧
      (∀ K : ℕ,
        syr5PhaseErr x₀ K ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) →
        ¬ (3 - Real.log 5 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
          Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) <
            3 - Real.log 5 / Real.log 2 + syr5PhaseErr x₀ K) →
        isMsbCarry5 (syr5Iter K x₀) = sturmianMsb5 θ K) ∧
      (∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
        (∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
          hasLeadingPrefix (syr5Iter (K + j) x₀) b w = true) ∧
        Tendsto (fun N : ℕ => (benfordCount5 x₀ b w N : ℝ) / (N : ℝ)) atTop
          (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) ∧
      (∀ B : ℕ,
        Tendsto (fun N : ℕ => (lowPopcountCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun N : ℕ => (lowZeroCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun N : ℕ => (lowTransitionCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0)) := by
    intro x₀ hx₀ hescape hsum
    dsimp only
    set θ : ℝ := Real.log (syr5CInfty x₀) / Real.log 2
    have h5sc := divergent_two_adic_box_dim_and_5n1_separation.2.2.1 x₀ hx₀
    have htend_sc : Tendsto (syr5Scaled x₀) atTop (nhds (syr5CInfty x₀)) := by
      have h1 : Tendsto (fun K : ℕ => (x₀ : ℝ) + ∑ j ∈ Finset.range K, syr5Term x₀ j)
          atTop (nhds ((x₀ : ℝ) + ∑' j : ℕ, syr5Term x₀ j)) :=
        tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
      exact h1.congr fun K => (h5sc K).2.1.symm
    have hterm_pos : ∀ j : ℕ, 0 < syr5Term x₀ j := fun j => by unfold syr5Term; positivity
    have hsc_pos : ∀ K : ℕ, 0 < syr5Scaled x₀ K := fun K => by
      have hxK := (syr5Iter_odd_and_spec hx₀ K).2.1
      unfold syr5Scaled; positivity
    have hsc_lt : ∀ K : ℕ, syr5Scaled x₀ K < syr5CInfty x₀ := fun K => by
      have hinc : syr5Scaled x₀ K < syr5Scaled x₀ (K + 1) := (h5sc K).2.2
      have hmono : Monotone (syr5Scaled x₀) := monotone_nat_of_le_succ fun k => le_of_lt (h5sc k).2.2
      have hle_lim : syr5Scaled x₀ (K + 1) ≤ syr5CInfty x₀ :=
        ge_of_tendsto htend_sc (Filter.eventually_atTop.mpr ⟨K + 1, fun n hn => hmono hn⟩)
      linarith
    have hcinf_pos : 0 < syr5CInfty x₀ := lt_trans (hsc_pos 0) (hsc_lt 0)
    -- 1. Log-phase identity & `ε_K > 0`
    have hlog_id : ∀ K : ℕ,
        Real.log (syr5Iter K x₀ : ℝ) / Real.log 2 =
          (K : ℝ) * (Real.log 5 / Real.log 2) - (syr5ValSum x₀ K : ℝ) + θ - syr5PhaseErr x₀ K ∧
        0 < syr5PhaseErr x₀ K := by
      intro K
      have hxK_pos : (0 : ℝ) < (syr5Iter K x₀ : ℝ) := by exact_mod_cast (syr5Iter_odd_and_spec hx₀ K).2.1
      have hsc_eq : syr5Scaled x₀ K = (2 : ℝ) ^ (syr5ValSum x₀ K) / (5 : ℝ) ^ K * (syr5Iter K x₀ : ℝ) := rfl
      have hlog_sc : Real.log (syr5Scaled x₀ K) =
          (syr5ValSum x₀ K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 5 + Real.log (syr5Iter K x₀ : ℝ) := by
        rw [hsc_eq, Real.log_mul (by positivity) hxK_pos.ne', Real.log_div (by positivity) (by positivity),
            Real.log_pow, Real.log_pow]
      have herr_eq : syr5PhaseErr x₀ K = θ - Real.log (syr5Scaled x₀ K) / Real.log 2 := by
        unfold syr5PhaseErr θ
        rw [Real.log_div hcinf_pos.ne' (hsc_pos K).ne', sub_div]
      have heq : Real.log (syr5Iter K x₀ : ℝ) / Real.log 2 =
          (K : ℝ) * (Real.log 5 / Real.log 2) - (syr5ValSum x₀ K : ℝ) + θ - syr5PhaseErr x₀ K := by
        rw [herr_eq, hlog_sc]; field_simp [hlog2.ne']; ring
      have hpos : 0 < syr5PhaseErr x₀ K := by
        unfold syr5PhaseErr
        exact div_pos (Real.log_pos ((one_lt_div (hsc_pos K)).mpr (hsc_lt K))) hlog2
      exact ⟨heq, hpos⟩
    have herr_tend : Tendsto (syr5PhaseErr x₀) atTop (nhds 0) := by
      have hdiv : Tendsto (fun K => syr5CInfty x₀ / syr5Scaled x₀ K) atTop (nhds (syr5CInfty x₀ / syr5CInfty x₀)) :=
        tendsto_const_nhds.div htend_sc hcinf_pos.ne'
      rw [div_self hcinf_pos.ne'] at hdiv
      have hlog : Tendsto (fun K => Real.log (syr5CInfty x₀ / syr5Scaled x₀ K)) atTop (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      have h := hlog.div_const (Real.log 2)
      rw [zero_div] at h
      exact h
    -- 2. `bitLen` conservation & `M_K / K → log₂ 5 - 2`
    have hcons : ∀ K : ℕ, bitLen (syr5Iter K x₀) + syr5ValSum x₀ K = bitLen x₀ + 2 * K + syr5MsbCount x₀ K :=
      syr5_bitLen_conservation hx₀
    have hmsb_dens : Tendsto (fun K : ℕ => (syr5MsbCount x₀ K : ℝ) / (K : ℝ)) atTop
        (nhds (Real.log 5 / Real.log 2 - 2)) := by
      have hbound : ∀ K : ℕ, 1 ≤ K →
          |(syr5MsbCount x₀ K : ℝ) / (K : ℝ) - (Real.log 5 / Real.log 2 - 2)| ≤
            (|θ - (bitLen x₀ : ℝ)| + 1 + syr5PhaseErr x₀ K) / (K : ℝ) := by
        intro K hK1
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
        have hxK_pos := (syr5Iter_odd_and_spec hx₀ K).2.1
        have hsp1 := two_pow_bitLen_sub_one_le (show 0 < syr5Iter K x₀ by omega)
        have hsp2 := lt_two_pow_bitLen (show 0 < syr5Iter K x₀ by omega)
        have hbl_lo : ((bitLen (syr5Iter K x₀) - 1 : ℕ) : ℝ) ≤ Real.log (syr5Iter K x₀ : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hsp1 : (2 : ℝ) ^ (bitLen (syr5Iter K x₀) - 1) ≤ (syr5Iter K x₀ : ℝ))
          rw [Real.log_pow] at h1; exact h1
        have hbl_hi : Real.log (syr5Iter K x₀ : ℝ) / Real.log 2 < (bitLen (syr5Iter K x₀) : ℝ) := by
          rw [div_lt_iff₀ hlog2]
          have h2 := Real.log_lt_log (by exact_mod_cast hxK_pos) (by exact_mod_cast hsp2 : (syr5Iter K x₀ : ℝ) < (2 : ℝ) ^ (bitLen (syr5Iter K x₀)))
          rw [Real.log_pow] at h2; exact h2
        have hbl_pos : 1 ≤ bitLen (syr5Iter K x₀) := bitLen_pos (by omega)
        have hcast_bl : ((bitLen (syr5Iter K x₀) - 1 : ℕ) : ℝ) = (bitLen (syr5Iter K x₀) : ℝ) - 1 := by
          have : bitLen (syr5Iter K x₀) - 1 + 1 = bitLen (syr5Iter K x₀) := by omega
          have hR : ((bitLen (syr5Iter K x₀) - 1 : ℕ) : ℝ) + 1 = (bitLen (syr5Iter K x₀) : ℝ) := by exact_mod_cast this
          linarith
        have hconsR : (bitLen (syr5Iter K x₀) : ℝ) + (syr5ValSum x₀ K : ℝ) =
            (bitLen x₀ : ℝ) + 2 * (K : ℝ) + (syr5MsbCount x₀ K : ℝ) := by exact_mod_cast hcons K
        have hidK := (hlog_id K).1
        have herr_pos := (hlog_id K).2
        have hdiff : |(syr5MsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 5 / Real.log 2 - 2)| ≤
            |θ - (bitLen x₀ : ℝ)| + 1 + syr5PhaseErr x₀ K := by
          rw [abs_le]
          have h1 := le_abs_self (θ - (bitLen x₀ : ℝ))
          have h2 := neg_le_abs (θ - (bitLen x₀ : ℝ))
          exact ⟨by linarith, by linarith⟩
        have hrew : (syr5MsbCount x₀ K : ℝ) / (K : ℝ) - (Real.log 5 / Real.log 2 - 2) =
            ((syr5MsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 5 / Real.log 2 - 2)) / (K : ℝ) := by
          field_simp [hKpos.ne']
        rw [hrew, abs_div, abs_of_pos hKpos]
        exact div_le_div_of_nonneg_right hdiff hKpos.le
      have hzero : Tendsto (fun K : ℕ => (|θ - (bitLen x₀ : ℝ)| + 1 + syr5PhaseErr x₀ K) / (K : ℝ)) atTop (nhds 0) := by
        have hnum : Tendsto (fun K : ℕ => |θ - (bitLen x₀ : ℝ)| + 1 + syr5PhaseErr x₀ K)
            atTop (nhds (|θ - (bitLen x₀ : ℝ)| + 1 + 0)) :=
          tendsto_const_nhds.add herr_tend
        have hinv : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have hmul := hnum.mul hinv
        rw [mul_zero] at hmul
        exact hmul.congr fun K => by ring
      rw [Metric.tendsto_atTop] at hzero ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hzero ε hε
      refine ⟨max N₀ 1, fun K hK => ?_⟩
      have h1 := hbound K (le_trans (le_max_right _ _) hK)
      have h2 := hN₀ K (le_trans (le_max_left _ _) hK)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := (hlog_id K).2; positivity)] at h2
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h1 h2
    -- 3. Sturmian boundary lock on `5n + 1` (impossible for `5 x_K + 1 = 2^(d+2)` since that maps to `1 → 3 → 1`!)
    have hno_pow2 : ∀ K : ℕ, 5 * syr5Iter K x₀ + 1 ≠ 2 ^ (bitLen (syr5Iter K x₀) + 2) := by
      intro K hpow
      have hxK_next : syr5Iter (K + 1) x₀ = 1 := by
        have hspec := (syr5Iter_odd_and_spec hx₀ K).2.2
        have hodd := (syr5Iter_odd_and_spec hx₀ (K + 1)).1
        rw [hpow] at hspec
        -- `2^a * y = 2^(d+2)` with `y` odd forces `y = 1`
        have hdvd : syr5Iter (K + 1) x₀ ∣ 2 ^ (bitLen (syr5Iter K x₀) + 2) := ⟨2 ^ syr5Val (syr5Iter K x₀), by linarith⟩
        have hcop : Nat.Coprime (syr5Iter (K + 1) x₀) (2 ^ (bitLen (syr5Iter K x₀) + 2)) :=
          Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
        exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
      -- Then `syr5Iter (K + 1 + t) x₀ ∈ {1, 3}` forever, contradicting `hescape`!
      have hcyc13 : ∀ t : ℕ, syr5Iter (K + 1 + t) x₀ ≤ 3 := by
        have hiter_add : ∀ a b n : ℕ, syr5Iter (a + b) n = syr5Iter b (syr5Iter a n) := by
          intro a b n
          induction b with
          | zero => simp [syr5Iter, syrCIter]
          | succ b ih =>
            change syrCIter 5 (a + (b + 1)) n = syrCIter 5 (b + 1) (syrCIter 5 a n)
            rw [show a + (b + 1) = (a + b) + 1 by omega, syrCIter_succ_eq, syrCIter_succ_eq]
            exact congrArg (syrC 5) ih
        intro t
        rw [hiter_add, hxK_next]
        have h51 : syrC 5 1 = 3 := syr5_eq_of_mul (a := 1) (by decide) (by decide)
        have h53 : syrC 5 3 = 1 := syr5_eq_of_mul (a := 4) (by decide) (by decide)
        have h2 : ∀ q : ℕ, syr5Iter (2 * q) 1 = 1 ∧ syr5Iter (2 * q + 1) 1 = 3 := by
          intro q
          induction q with
          | zero =>
            refine ⟨by decide, ?_⟩
            change syrCIter 5 1 1 = 3
            rw [show (1 : ℕ) = 0 + 1 by rfl, syrCIter_succ_eq]
            simpa [syrCIter] using h51
          | succ q ih =>
            have h1 : syr5Iter (2 * (q + 1)) 1 = 1 := by
              change syrCIter 5 (2 * (q + 1)) 1 = 1
              rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, syrCIter_succ_eq]
              have hq := ih.2; unfold syr5Iter at hq; rw [hq]; exact h53
            have h2' : syr5Iter (2 * (q + 1) + 1) 1 = 3 := by
              change syrCIter 5 (2 * (q + 1) + 1) 1 = 3
              rw [syrCIter_succ_eq]
              unfold syr5Iter at h1; rw [h1]; exact h51
            exact ⟨h1, h2'⟩
        rcases Nat.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [show q + q = 2 * q by omega, (h2 q).1]; omega
        · rw [(h2 q).2]
      have hev := (tendsto_atTop.mp hescape) 4
      rw [Filter.eventually_atTop] at hev
      obtain ⟨M, hM⟩ := hev
      have h1 := hM (K + 1 + M) (by omega)
      have h2 := hcyc13 M
      omega
    have hsturm : ∀ K : ℕ,
        syr5PhaseErr x₀ K ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) →
        ¬ (3 - Real.log 5 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
          Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) <
            3 - Real.log 5 / Real.log 2 + syr5PhaseErr x₀ K) →
        isMsbCarry5 (syr5Iter K x₀) = sturmianMsb5 θ K := by
      intro K hge_err hnot_mid
      have hfr_eq : Int.fract (Real.log (syr5Iter K x₀ : ℝ) / Real.log 2) =
          Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ K := by
        have hidK := (hlog_id K).1
        have herr_pos := (hlog_id K).2
        have hlt1 : Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ K < 1 := by
          have := Int.fract_lt_one ((K : ℝ) * (Real.log 5 / Real.log 2) + θ); linarith
        have hrew : Real.log (syr5Iter K x₀ : ℝ) / Real.log 2 =
            (Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ K) +
            ((⌊(K : ℝ) * (Real.log 5 / Real.log 2) + θ⌋ - (syr5ValSum x₀ K : ℤ) : ℤ) : ℝ) := by
          rw [hidK]; unfold Int.fract; push_cast; ring
        rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩]
      have hiff := isMsbCarry5_iff_fract (syr5Iter_odd_and_spec hx₀ K).2.1 (hno_pow2 K)
      rw [hfr_eq] at hiff
      unfold sturmianMsb5
      have herr_pos := (hlog_id K).2
      by_cases hR : 3 - Real.log 5 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ)
      · have hL : 3 - Real.log 5 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ K := by
          by_contra hlt; exact hnot_mid ⟨hR, by linarith⟩
        rw [decide_eq_true hR, hiff.mpr hL]
      · have hL : ¬ (3 - Real.log 5 / Real.log 2 ≤ Int.fract ((K : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ K) := by
          linarith
        rw [decide_eq_false hR]
        cases hc : isMsbCarry5 (syr5Iter K x₀)
        · rfl
        · exact absurd (hiff.mp hc) hL
    -- 4. Exact Benford leading-bit law & syndeticity on `5n + 1`
    have hbenf : ∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
        (∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
          hasLeadingPrefix (syr5Iter (K + j) x₀) b w = true) ∧
        Tendsto (fun N : ℕ => (benfordCount5 x₀ b w N : ℝ) / (N : ℝ)) atTop
          (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2)) := by
      intro b w hb hw_lo hw_hi
      set u : ℝ := Real.log ((w : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2
      set v : ℝ := Real.log (((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2
      have hw_pos : (0 : ℝ) < (w : ℝ) := by
        have : 1 ≤ w := le_trans (Nat.one_le_pow _ _ (by decide)) hw_lo; exact_mod_cast this
      have hu0 : 0 ≤ u := div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hw_lo))) hlog2.le
      have h1 : ((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (b - 1) = (2 : ℝ) ^ b := by
          rw [← pow_succ', show b - 1 + 1 = b by omega]
        rw [h2]; exact_mod_cast hw_hi
      have hv1 : v ≤ 1 := by
        rw [div_le_one hlog2]
        exact Real.log_le_log (by positivity) h1
      have huv : u < v := by
        apply div_lt_div_of_pos_right _ hlog2
        apply Real.log_lt_log (by positivity)
        apply div_lt_div_of_pos_right _ (by positivity)
        push_cast; linarith
      have hvu_eq : v - u = Real.log (1 + 1 / (w : ℝ)) / Real.log 2 := by
        dsimp only [u, v]
        rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
        congr 2; push_cast; field_simp [hw_pos.ne']
      -- Escape index for `bitLen ≥ b`
      have hev_bl : ∃ K_b : ℕ, ∀ K : ℕ, K_b ≤ K → b ≤ bitLen (syr5Iter K x₀) := by
        obtain ⟨K_b, hKb⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hescape) (2 ^ (b - 1)))
        refine ⟨K_b, fun K hK => ?_⟩
        have hge := hKb K hK
        have hsp := lt_two_pow_bitLen (show 0 < syr5Iter K x₀ by exact (syr5Iter_odd_and_spec hx₀ K).2.1)
        by_contra hlt
        have hp : 2 ^ bitLen (syr5Iter K x₀) ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      obtain ⟨K_b, hKb⟩ := hev_bl
      -- Syndeticity: shrink `(u, v)` by `δ = (v - u) / 4`
      have hsyn : ∃ K₁ G : ℕ, 0 < G ∧ ∀ K : ℕ, K₁ ≤ K → ∃ j : ℕ, j < G ∧
          hasLeadingPrefix (syr5Iter (K + j) x₀) b w = true := by
        set δ : ℝ := (v - u) / 4
        have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
        obtain ⟨K_e, hKe⟩ := (Metric.tendsto_atTop.mp herr_tend) δ hδ_pos
        obtain ⟨G, hG, hrot⟩ := rotation_syndetic_gen multIndep_five_two θ (u + δ) (v - δ)
          (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
        refine ⟨max K_b K_e, G, hG, fun K hK => ?_⟩
        obtain ⟨j, hjG, hlo, hhi⟩ := hrot K
        refine ⟨j, hjG, ?_⟩
        have hKj_b : b ≤ bitLen (syr5Iter (K + j) x₀) := hKb (K + j) (by omega)
        have herr_lt : syr5PhaseErr x₀ (K + j) < δ := by
          have hd := hKe (K + j) (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_pos (hlog_id (K + j)).2] at hd; exact hd
        have herr_pos := (hlog_id (K + j)).2
        have hfr : Int.fract (Real.log (syr5Iter (K + j) x₀ : ℝ) / Real.log 2) =
            Int.fract (((K + j : ℕ) : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ (K + j) := by
          have hid := (hlog_id (K + j)).1
          have hrew : Real.log (syr5Iter (K + j) x₀ : ℝ) / Real.log 2 =
              (Int.fract (((K + j : ℕ) : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ (K + j)) +
              ((⌊((K + j : ℕ) : ℝ) * (Real.log 5 / Real.log 2) + θ⌋ - (syr5ValSum x₀ (K + j) : ℤ) : ℤ) : ℝ) := by
            rw [hid]; unfold Int.fract; push_cast; ring
          rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        exact (hasLeadingPrefix_iff_fract_log2 (syr5Iter_odd_and_spec hx₀ (K + j)).2.1 hb hKj_b hw_lo hw_hi).mpr
          (by rw [hfr]; exact ⟨by linarith, by linarith⟩)
      -- Exact density `v - u` via upper/lower inner/outer interval sandwich
      have hdens : Tendsto (fun N : ℕ => (benfordCount5 x₀ b w N : ℝ) / (N : ℝ)) atTop (nhds (v - u)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        set δ : ℝ := min ((v - u) / 4) (ε / 8)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_le_vu : δ ≤ (v - u) / 4 := min_le_left _ _
        have hδ_le : δ ≤ ε / 8 := min_le_right _ _
        obtain ⟨K_e, hKe⟩ := (Metric.tendsto_atTop.mp herr_tend) δ hδ_pos
        set K₁ := max K_b K_e
        -- Inner interval `[u + δ, v)` ⊆ hit set for `k ≥ K₁`
        obtain ⟨N_in, _, hNin⟩ := uniform_rotation_equidist_gen multIndep_five_two (u + δ) v
          (by linarith) (by linarith) hv1 (ε / 4) (by linarith)
        -- Outer cover for `k ≥ K₁`: `[u, min 1 (v + δ))` plus wrap-around `[0, δ)` when `v + δ > 1`
        obtain ⟨N_out1, _, hNout1⟩ := uniform_rotation_equidist_gen multIndep_five_two u (min 1 (v + δ))
          hu0 (lt_min (by linarith) (by linarith)) (min_le_left _ _) (ε / 4) (by linarith)
        obtain ⟨N_wrap, _, hNwrap⟩ := uniform_rotation_equidist_gen multIndep_five_two 0 δ
          le_rfl hδ_pos (by linarith) (ε / 8) (by linarith)
        obtain ⟨N_tail, hNtail⟩ := exists_nat_gt ((K₁ : ℝ) / (ε / 4))
        refine ⟨max (max (max N_in N_out1) (max N_wrap N_tail)) 1, fun N hN => ?_⟩
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hK1_div : (K₁ : ℝ) / (N : ℝ) < ε / 4 := by
          rw [div_lt_iff₀ hNpos]
          have hNgt : (K₁ : ℝ) / (ε / 4) < (N : ℝ) := lt_of_lt_of_le hNtail (by exact_mod_cast (show N_tail ≤ N by omega))
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp hNgt
          linarith
        -- Lower bound: `(range N \ range K₁) ∩ inner ⊆ benford`
        have hlo_sub : (Finset.range N).filter (fun k : ℕ =>
            u + δ ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
            Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < v) ⊆
            Finset.range K₁ ∪ (Finset.range N).filter (fun k : ℕ => hasLeadingPrefix (syr5Iter k x₀) b w = true) := by
          intro k hk
          rw [Finset.mem_filter] at hk
          by_cases hk1 : k < K₁
          · exact Finset.mem_union_left _ (Finset.mem_range.mpr hk1)
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk.1, ?_⟩)
            have herr_lt : syr5PhaseErr x₀ k < δ := by
              have hd := hKe k (by omega)
              rw [Real.dist_eq, sub_zero, abs_of_pos (hlog_id k).2] at hd; exact hd
            have herr_pos := (hlog_id k).2
            have hfr : Int.fract (Real.log (syr5Iter k x₀ : ℝ) / Real.log 2) =
                Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ k := by
              have hid := (hlog_id k).1
              have hrew : Real.log (syr5Iter k x₀ : ℝ) / Real.log 2 =
                  (Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) - syr5PhaseErr x₀ k) +
                  ((⌊(k : ℝ) * (Real.log 5 / Real.log 2) + θ⌋ - (syr5ValSum x₀ k : ℤ) : ℤ) : ℝ) := by
                rw [hid]; unfold Int.fract; push_cast; ring
              rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hk.2.1], by linarith [hk.2.2]⟩]
            exact (hasLeadingPrefix_iff_fract_log2 (syr5Iter_odd_and_spec hx₀ k).2.1 hb
              (hKb k (by omega)) hw_lo hw_hi).mpr (by rw [hfr]; exact ⟨by linarith [hk.2.1], by linarith [hk.2.2]⟩)
        -- Upper bound: `benford ⊆ range K₁ ∪ outer1 ∪ wrap`
        have hhi_sub : (Finset.range N).filter (fun k : ℕ => hasLeadingPrefix (syr5Iter k x₀) b w = true) ⊆
            Finset.range K₁ ∪
            (((Finset.range N).filter (fun k : ℕ =>
              u ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
              Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < min 1 (v + δ))) ∪
             ((Finset.range N).filter (fun k : ℕ =>
              0 ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
              Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < δ))) := by
          intro k hk
          rw [Finset.mem_filter] at hk
          by_cases hk1 : k < K₁
          · exact Finset.mem_union_left _ (Finset.mem_range.mpr hk1)
          · refine Finset.mem_union_right _ ?_
            have herr_lt : syr5PhaseErr x₀ k < δ := by
              have hd := hKe k (by omega)
              rw [Real.dist_eq, sub_zero, abs_of_pos (hlog_id k).2] at hd; exact hd
            have herr_pos := (hlog_id k).2
            have hmem := (hasLeadingPrefix_iff_fract_log2 (syr5Iter_odd_and_spec hx₀ k).2.1 hb
              (hKb k (by omega)) hw_lo hw_hi).mp hk.2
            set φ := Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ)
            have hφ0 : 0 ≤ φ := Int.fract_nonneg _
            have hφ1 : φ < 1 := Int.fract_lt_one _
            by_cases hwrap : φ < δ
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk.1, hφ0, hwrap⟩)
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk.1, ?_⟩)
              have hfr : Int.fract (Real.log (syr5Iter k x₀ : ℝ) / Real.log 2) = φ - syr5PhaseErr x₀ k := by
                have hid := (hlog_id k).1
                have hrew : Real.log (syr5Iter k x₀ : ℝ) / Real.log 2 =
                    (φ - syr5PhaseErr x₀ k) +
                    ((⌊(k : ℝ) * (Real.log 5 / Real.log 2) + θ⌋ - (syr5ValSum x₀ k : ℤ) : ℤ) : ℝ) := by
                  rw [hid]; dsimp only [φ]; unfold Int.fract; push_cast; ring
                rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
              rw [hfr] at hmem
              exact ⟨by linarith [hmem.1], lt_min hφ1 (by linarith [hmem.2])⟩
        have hlo_card : (((Finset.range N).filter (fun k : ℕ =>
            u + δ ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
            Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < v)).card : ℝ) / (N : ℝ) ≤
            (K₁ : ℝ) / (N : ℝ) + (benfordCount5 x₀ b w N : ℝ) / (N : ℝ) := by
          have hc : ((Finset.range N).filter (fun k : ℕ =>
              u + δ ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
              Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < v)).card ≤
              K₁ + benfordCount5 x₀ b w N := by
            unfold benfordCount5
            have h1 := Finset.card_le_card hlo_sub
            have h2 := Finset.card_union_le (Finset.range K₁)
              ((Finset.range N).filter (fun k : ℕ => hasLeadingPrefix (syr5Iter k x₀) b w = true))
            rw [Finset.card_range] at h2
            omega
          have hR : (((Finset.range N).filter (fun k : ℕ =>
              u + δ ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
              Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < v)).card : ℝ) ≤
              (K₁ : ℝ) + (benfordCount5 x₀ b w N : ℝ) := by exact_mod_cast hc
          have hd := div_le_div_of_nonneg_right hR hNpos.le
          rw [add_div] at hd; exact hd
        have hhi_card : (benfordCount5 x₀ b w N : ℝ) / (N : ℝ) ≤
            (K₁ : ℝ) / (N : ℝ) +
            (((Finset.range N).filter (fun k : ℕ =>
              u ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
              Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < min 1 (v + δ))).card : ℝ) / (N : ℝ) +
            (((Finset.range N).filter (fun k : ℕ =>
              0 ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
              Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < δ)).card : ℝ) / (N : ℝ) := by
          set S1 := (Finset.range N).filter (fun k : ℕ =>
            u ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
            Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < min 1 (v + δ))
          set S2 := (Finset.range N).filter (fun k : ℕ =>
            0 ≤ Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) ∧
            Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2) + θ) < δ)
          have hc : benfordCount5 x₀ b w N ≤ K₁ + S1.card + S2.card := by
            unfold benfordCount5
            have h1 := Finset.card_le_card hhi_sub
            have h2 := Finset.card_union_le (Finset.range K₁) (S1 ∪ S2)
            have h3 := Finset.card_union_le S1 S2
            rw [Finset.card_range] at h2
            omega
          have hR : (benfordCount5 x₀ b w N : ℝ) ≤ (K₁ : ℝ) + (S1.card : ℝ) + (S2.card : ℝ) := by
            exact_mod_cast hc
          have hd := div_le_div_of_nonneg_right hR hNpos.le
          rw [add_div, add_div] at hd; exact hd
        have he1 := hNin θ N (by omega)
        have he2 := hNout1 θ N (by omega)
        have he3 := hNwrap θ N (by omega)
        rw [abs_lt] at he1 he2 he3
        have hmin_le : min 1 (v + δ) ≤ v + δ := min_le_right _ _
        have hlo_v : (v - u) - ε < (benfordCount5 x₀ b w N : ℝ) / (N : ℝ) := by linarith
        have hhi_v : (benfordCount5 x₀ b w N : ℝ) / (N : ℝ) < (v - u) + ε := by linarith
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      rw [hvu_eq] at hdens
      exact ⟨hsyn, hdens⟩
    -- 5. Zero-density low `popcount`, `zeroCount`, `bitTransitions` via Wave 29B's prefix lemmas!
    have hlow : ∀ B : ℕ,
        Tendsto (fun N : ℕ => (lowPopcountCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun N : ℕ => (lowZeroCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun N : ℕ => (lowTransitionCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      intro B
      have hbenf_d : ∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
          Tendsto (fun N : ℕ =>
            (((Finset.range N).filter (fun k => hasLeadingPrefix (syr5Iter k x₀) b w = true)).card : ℝ) / (N : ℝ))
            atTop (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2)) :=
        fun b w hb h1 h2 => (hbenf b w hb h1 h2).2
      refine ⟨?_, ?_, ?_⟩
      · exact benford_implies_low_complexity_zero_density (fun k => syr5Iter k x₀) hescape hbenf_d
          popcount B (fun x b _ hbx => divergent_low_popcount_zero_density.1 x b hbx)
          (fun b hb => divergent_low_popcount_zero_density.2.1 b B hb)
      · exact benford_implies_low_complexity_zero_density (fun k => syr5Iter k x₀) hescape hbenf_d
          zeroCount B (fun x b hb hbx => (divergent_low_zeros_and_transitions_zero_density.1 x b hb hbx).1)
          (fun b hb => (divergent_low_zeros_and_transitions_zero_density.2.1 b B hb).1)
      · exact benford_implies_low_complexity_zero_density (fun k => syr5Iter k x₀) hescape hbenf_d
          bitTransitions B (fun x b hb hbx => (divergent_low_zeros_and_transitions_zero_density.1 x b hb hbx).2)
          (fun b hb => (divergent_low_zeros_and_transitions_zero_density.2.1 b B hb).2)
    exact ⟨hlog_id, herr_tend, hcons, hmsb_dens, hsturm, hbenf, hlow⟩
  -- Part 2: Exact `± 1` Sturmian balance & `P(L) ≤ L + 1` for `sturmianMsb5`
  have hpart2 : ∀ θ : ℝ,
      (∀ a b L : ℕ,
        let cnt := fun m : ℕ =>
          ((Finset.range L).filter (fun r => sturmianMsb5 θ (m + r) = true)).card
        |(cnt a : ℤ) - (cnt b : ℤ)| ≤ 1) ∧
      (∀ K W L : ℕ,
        ((Finset.range W).image
          (fun i => List.ofFn (fun r : Fin L => sturmianMsb5 θ (K + i + r.1)))).card ≤ L + 1) := by
    intro θ
    set β : ℝ := Real.log 5 / Real.log 2 - 2
    have hβ0 : 0 < β := by dsimp only [β]; linarith
    have hβ1 : β < 1 := by dsimp only [β]; linarith
    have hdiff : ∀ j : ℕ, (if sturmianMsb5 θ j = true then (1 : ℤ) else 0) =
        ⌊((j + 1 : ℕ) : ℝ) * β + θ⌋ - ⌊(j : ℝ) * β + θ⌋ := by
      intro j
      unfold sturmianMsb5
      have hfr_eq : Int.fract ((j : ℝ) * (Real.log 5 / Real.log 2) + θ) = Int.fract ((j : ℝ) * β + θ) := by
        have hrew : (j : ℝ) * (Real.log 5 / Real.log 2) + θ =
            ((j : ℝ) * β + θ) + (((2 * j : ℕ) : ℤ) : ℝ) := by dsimp only [β]; push_cast; ring
        rw [hrew, Int.fract_add_intCast]
      rw [hfr_eq]
      set f := Int.fract ((j : ℝ) * β + θ)
      have hf0 : 0 ≤ f := Int.fract_nonneg _
      have hf1 : f < 1 := Int.fract_lt_one _
      have hdecomp : ((j + 1 : ℕ) : ℝ) * β + θ = (f + β) + (⌊(j : ℝ) * β + θ⌋ : ℝ) := by
        dsimp only [f]; unfold Int.fract; push_cast; ring
      rw [hdecomp, Int.floor_add_intCast]
      have hthr : 3 - Real.log 5 / Real.log 2 = 1 - β := by dsimp only [β]; ring
      rw [hthr]
      by_cases h : 1 - β ≤ f
      · have hfl1 : ⌊f + β⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        simp [h, hfl1]
      · have hfl0 : ⌊f + β⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        simp [h, hfl0]
    have hcnt_eq : ∀ m L : ℕ,
        (((Finset.range L).filter (fun r => sturmianMsb5 θ (m + r) = true)).card : ℤ) =
          ⌊((m + L : ℕ) : ℝ) * β + θ⌋ - ⌊(m : ℝ) * β + θ⌋ := by
      intro m L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        have hstep := hdiff (m + L)
        rw [show m + L + 1 = m + (L + 1) by omega] at hstep
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one, ih]
          have hstep' : (1 : ℤ) = ⌊((m + (L + 1) : ℕ) : ℝ) * β + θ⌋ - ⌊((m + L : ℕ) : ℝ) * β + θ⌋ := by
            simpa [h] using hstep
          linarith
        · rw [ih]
          have hstep' : (0 : ℤ) = ⌊((m + (L + 1) : ℕ) : ℝ) * β + θ⌋ - ⌊((m + L : ℕ) : ℝ) * β + θ⌋ := by
            simpa [h] using hstep
          linarith
    have hbal : ∀ a b L : ℕ,
        let cnt := fun m : ℕ =>
          ((Finset.range L).filter (fun r => sturmianMsb5 θ (m + r) = true)).card
        |(cnt a : ℤ) - (cnt b : ℤ)| ≤ 1 := by
      intro a b L; dsimp only
      have ha := hcnt_eq a L
      have hb := hcnt_eq b L
      -- `⌊(m + L) β + θ⌋ - ⌊m β + θ⌋ ∈ {⌊L β⌋, ⌊L β⌋ + 1}`
      have hbox : ∀ m : ℕ, ⌊(L : ℝ) * β⌋ ≤ ⌊((m + L : ℕ) : ℝ) * β + θ⌋ - ⌊(m : ℝ) * β + θ⌋ ∧
          ⌊((m + L : ℕ) : ℝ) * β + θ⌋ - ⌊(m : ℝ) * β + θ⌋ ≤ ⌊(L : ℝ) * β⌋ + 1 := by
        intro m
        have h1 := Int.floor_le ((m : ℝ) * β + θ)
        have h2 := Int.lt_floor_add_one ((m : ℝ) * β + θ)
        have h3 := Int.floor_le (((m + L : ℕ) : ℝ) * β + θ)
        have h4 := Int.lt_floor_add_one (((m + L : ℕ) : ℝ) * β + θ)
        have h5 := Int.floor_le ((L : ℝ) * β)
        have h6 := Int.lt_floor_add_one ((L : ℝ) * β)
        have hcast : ((m + L : ℕ) : ℝ) * β + θ = (L : ℝ) * β + ((m : ℝ) * β + θ) := by push_cast; ring
        have h3' : (⌊((m + L : ℕ) : ℝ) * β + θ⌋ : ℝ) ≤ (L : ℝ) * β + ((m : ℝ) * β + θ) := by linarith
        have h4' : (L : ℝ) * β + ((m : ℝ) * β + θ) < (⌊((m + L : ℕ) : ℝ) * β + θ⌋ : ℝ) + 1 := by linarith
        have hloR : ((⌊(L : ℝ) * β⌋ - 1 : ℤ) : ℝ) < ((⌊((m + L : ℕ) : ℝ) * β + θ⌋ - ⌊(m : ℝ) * β + θ⌋ : ℤ) : ℝ) := by
          rw [Int.cast_sub, Int.cast_sub, Int.cast_one]; linarith
        have hhiR : ((⌊((m + L : ℕ) : ℝ) * β + θ⌋ - ⌊(m : ℝ) * β + θ⌋ : ℤ) : ℝ) < ((⌊(L : ℝ) * β⌋ + 2 : ℤ) : ℝ) := by
          rw [Int.cast_sub, Int.cast_add, Int.cast_ofNat]; linarith
        have hloZ : ⌊(L : ℝ) * β⌋ - 1 < ⌊((m + L : ℕ) : ℝ) * β + θ⌋ - ⌊(m : ℝ) * β + θ⌋ := by exact_mod_cast hloR
        have hhiZ : ⌊((m + L : ℕ) : ℝ) * β + θ⌋ - ⌊(m : ℝ) * β + θ⌋ < ⌊(L : ℝ) * β⌋ + 2 := by exact_mod_cast hhiR
        omega
      have hba := hbox a
      have hbb := hbox b
      rw [ha, hb, abs_le]
      omega
    -- Factor complexity `P(L) ≤ L + 1` via cut-point partitioning of `[0, 1)`
    have hcomp : ∀ K W L : ℕ,
        ((Finset.range W).image
          (fun i => List.ofFn (fun r : Fin L => sturmianMsb5 θ (K + i + r.1)))).card ≤ L + 1 := by
      intro K W L
      let cut' : Fin L → ℝ := fun r => Int.fract (-(((r.1 + 1 : ℕ) : ℝ) * β))
      let cell' : ℝ → ℕ := fun x => (Finset.univ.filter (fun r : Fin L => cut' r ≤ x)).card
      have hcell_lt : ∀ x : ℝ, cell' x < L + 1 := fun x => by
        have hle : cell' x ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      have hsame_side : ∀ (x y : ℝ), cell' x = cell' y → ∀ r : Fin L, (cut' r ≤ x ↔ cut' r ≤ y) := by
        intro x y hce r
        rcases le_total x y with hxy | hyx
        · have hsub : Finset.univ.filter (fun s : Fin L => cut' s ≤ x) ⊆
              Finset.univ.filter (fun s : Fin L => cut' s ≤ y) := fun s hs => by
            rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, le_trans hs.2 hxy⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by dsimp only [cell'] at hce; omega)
          have hmem : r ∈ Finset.univ.filter (fun s : Fin L => cut' s ≤ x) ↔
              r ∈ Finset.univ.filter (fun s : Fin L => cut' s ≤ y) := by rw [heq]
          simpa using hmem
        · have hsub : Finset.univ.filter (fun s : Fin L => cut' s ≤ y) ⊆
              Finset.univ.filter (fun s : Fin L => cut' s ≤ x) := fun s hs => by
            rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, le_trans hs.2 hyx⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by dsimp only [cell'] at hce; omega)
          have hmem : r ∈ Finset.univ.filter (fun s : Fin L => cut' s ≤ x) ↔
              r ∈ Finset.univ.filter (fun s : Fin L => cut' s ≤ y) := by rw [heq]
          simpa using hmem
      have hfloor_eq : ∀ (x y : ℝ), 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → cell' x = cell' y →
          ∀ s : ℕ, s ≤ L → ⌊x + (s : ℝ) * β⌋ = ⌊y + (s : ℝ) * β⌋ := by
        intro x y hx0 hx1 hy0 hy1 hce s hs
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · simp only [Nat.cast_zero, zero_mul, add_zero]
          have hfx : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          have hfy : ⌊y⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          rw [hfx, hfy]
        · set r : Fin L := ⟨s - 1, by omega⟩
          have hs_eq : r.1 + 1 = s := by dsimp only [r]; omega
          have hside := hsame_side x y hce r
          dsimp only [cut'] at hside
          rw [hs_eq] at hside
          have hkey : ∀ z : ℝ, 0 ≤ z → z < 1 →
              ⌊z + (s : ℝ) * β⌋ = -⌊-((s : ℝ) * β)⌋ - (if Int.fract (-((s : ℝ) * β)) ≤ z then 0 else 1) := by
            intro z hz0 hz1
            have hdecomp : z + (s : ℝ) * β = (z - Int.fract (-((s : ℝ) * β))) + ((-⌊-((s : ℝ) * β)⌋ : ℤ) : ℝ) := by
              unfold Int.fract; push_cast; ring
            rw [hdecomp, Int.floor_add_intCast]
            have hf0 : 0 ≤ Int.fract (-((s : ℝ) * β)) := Int.fract_nonneg _
            have hf1 : Int.fract (-((s : ℝ) * β)) < 1 := Int.fract_lt_one _
            by_cases h : Int.fract (-((s : ℝ) * β)) ≤ z
            · have hfl0 : ⌊z - Int.fract (-((s : ℝ) * β))⌋ = 0 :=
                Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
              simp only [h, ↓reduceIte, hfl0]; ring
            · have hflm1 : ⌊z - Int.fract (-((s : ℝ) * β))⌋ = -1 :=
                Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
              simp only [h, ↓reduceIte, hflm1]; ring
          rw [hkey x hx0 hx1, hkey y hy0 hy1]
          by_cases h : Int.fract (-((s : ℝ) * β)) ≤ x
          · have hy' : Int.fract (-((s : ℝ) * β)) ≤ y := hside.mp h
            simp only [h, hy', ↓reduceIte]
          · have hy' : ¬ (Int.fract (-((s : ℝ) * β)) ≤ y) := fun hy => h (hside.mpr hy)
            simp only [h, hy', ↓reduceIte]
      -- Word at `i` is completely determined by `cell' (Int.fract ((K + i) * β + θ))`!
      let wordAt : ℕ → List Bool := fun i => List.ofFn (fun r : Fin L => sturmianMsb5 θ (K + i + r.1))
      have hdet : ∀ i₁ i₂ : ℕ,
          cell' (Int.fract (((K + i₁ : ℕ) : ℝ) * β + θ)) =
          cell' (Int.fract (((K + i₂ : ℕ) : ℝ) * β + θ)) →
          wordAt i₁ = wordAt i₂ := by
        intro i₁ i₂ hce
        apply List.ext_getElem (by simp [wordAt])
        intro r hr₁ hr₂
        simp only [wordAt, List.getElem_ofFn]
        set x₁ := Int.fract (((K + i₁ : ℕ) : ℝ) * β + θ)
        set x₂ := Int.fract (((K + i₂ : ℕ) : ℝ) * β + θ)
        have hf_step : ∀ i : ℕ, (if sturmianMsb5 θ (K + i + r) = true then (1 : ℤ) else 0) =
            ⌊Int.fract (((K + i : ℕ) : ℝ) * β + θ) + ((r + 1 : ℕ) : ℝ) * β⌋ -
            ⌊Int.fract (((K + i : ℕ) : ℝ) * β + θ) + (r : ℝ) * β⌋ := by
          intro i
          rw [hdiff (K + i + r)]
          have h1 : (((K + i + r + 1 : ℕ) : ℝ) * β + θ) =
              (Int.fract (((K + i : ℕ) : ℝ) * β + θ) + ((r + 1 : ℕ) : ℝ) * β) +
              (⌊((K + i : ℕ) : ℝ) * β + θ⌋ : ℝ) := by unfold Int.fract; push_cast; ring
          have h2 : (((K + i + r : ℕ) : ℝ) * β + θ) =
              (Int.fract (((K + i : ℕ) : ℝ) * β + θ) + (r : ℝ) * β) +
              (⌊((K + i : ℕ) : ℝ) * β + θ⌋ : ℝ) := by unfold Int.fract; push_cast; ring
          rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]; ring
        have hlen : r < L := by simpa [wordAt] using hr₁
        have heq1 := hfloor_eq x₁ x₂ (Int.fract_nonneg _) (Int.fract_lt_one _)
          (Int.fract_nonneg _) (Int.fract_lt_one _) hce (r + 1) (by omega)
        have heq0 := hfloor_eq x₁ x₂ (Int.fract_nonneg _) (Int.fract_lt_one _)
          (Int.fract_nonneg _) (Int.fract_lt_one _) hce r (by omega)
        have hbit_eq : (if sturmianMsb5 θ (K + i₁ + r) = true then (1 : ℤ) else 0) =
            (if sturmianMsb5 θ (K + i₂ + r) = true then (1 : ℤ) else 0) := by
          rw [hf_step i₁, hf_step i₂]; dsimp only [x₁, x₂] at heq1 heq0; rw [heq1, heq0]
        cases h1 : sturmianMsb5 θ (K + i₁ + r) <;> cases h2 : sturmianMsb5 θ (K + i₂ + r) <;> simp_all
      -- Image cardinality ≤ image of `cell'` cardinality ≤ `L + 1`
      let cells := (Finset.range W).image (fun i => cell' (Int.fract (((K + i : ℕ) : ℝ) * β + θ)))
      have hcells_sub : cells ⊆ Finset.range (L + 1) := fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
        exact Finset.mem_range.mpr (hcell_lt _)
      have hcard_le : ((Finset.range W).image wordAt).card ≤ cells.card := by
        -- Construct surjection from `cells` onto `(Finset.range W).image wordAt`
        classical
        let pick : ℕ → List Bool := fun c =>
          if h : ∃ i ∈ Finset.range W, cell' (Int.fract (((K + i : ℕ) : ℝ) * β + θ)) = c then
            wordAt h.choose
          else []
        have hsub_img : (Finset.range W).image wordAt ⊆ cells.image pick := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
          set c := cell' (Int.fract (((K + i : ℕ) : ℝ) * β + θ))
          have hex : ∃ j ∈ Finset.range W, cell' (Int.fract (((K + j : ℕ) : ℝ) * β + θ)) = c := ⟨i, hi, rfl⟩
          refine Finset.mem_image.mpr ⟨c, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
          dsimp only [pick]
          simp only [hex, ↓reduceDIte]
          exact hdet hex.choose i hex.choose_spec.2
        exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
      exact le_trans hcard_le (le_trans (Finset.card_le_card hcells_sub) (by rw [Finset.card_range]))
    exact ⟨hbal, hcomp⟩
  have hcyc_witness : syr5Iter 2 1 = 1 ∧ syr5Iter 3 13 = 13 ∧ syr5Iter 3 17 = 17 := by
    have h1 : syrC 5 1 = 3 := syr5_eq_of_mul (a := 1) (by decide) (by decide)
    have h3 : syrC 5 3 = 1 := syr5_eq_of_mul (a := 4) (by decide) (by decide)
    have h13 : syrC 5 13 = 33 := syr5_eq_of_mul (a := 1) (by decide) (by decide)
    have h33 : syrC 5 33 = 83 := syr5_eq_of_mul (a := 1) (by decide) (by decide)
    have h83 : syrC 5 83 = 13 := syr5_eq_of_mul (a := 5) (by decide) (by decide)
    have h17 : syrC 5 17 = 43 := syr5_eq_of_mul (a := 1) (by decide) (by decide)
    have h43 : syrC 5 43 = 27 := syr5_eq_of_mul (a := 3) (by decide) (by decide)
    have h27 : syrC 5 27 = 17 := syr5_eq_of_mul (a := 3) (by decide) (by decide)
    refine ⟨?_, ?_, ?_⟩
    · change syrCIter 5 0 (syrC 5 (syrC 5 1)) = 1; rw [h1, h3]; rfl
    · change syrCIter 5 0 (syrC 5 (syrC 5 (syrC 5 13))) = 13; rw [h13, h33, h83]; rfl
    · change syrCIter 5 0 (syrC 5 (syrC 5 (syrC 5 17))) = 17; rw [h17, h43, h27]; rfl
  exact ⟨hpart1, hpart2, hcyc_witness⟩

/-! ### 3.3 Test 17B: Exact Drift-Sign & Opposite `2`-Adic Measure Separation (`3n + 1` vs `5n + 1`) -/

private lemma geom_sum_shift_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ j ∈ Finset.range M, r ^ (j + 1) ≤ r / (1 - r) := by
  have h1 : ∑ j ∈ Finset.range M, r ^ (j + 1) = r * ∑ j ∈ Finset.range M, r ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  rw [h1, geom_sum_eq hr1.ne]
  have hsub_pos : 0 < 1 - r := by linarith
  have hnum_le : r ^ M - 1 ≥ -1 := by have : 0 ≤ r ^ M := pow_nonneg hr0 M; linarith
  have hrew : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
    have : r - 1 = -(1 - r) := by ring
    rw [this, div_neg]; ring
  rw [hrew, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hsub_pos.le
  have : 0 ≤ r * r ^ M := mul_nonneg hr0 (pow_nonneg hr0 M)
  linarith

private lemma two_adic_3n1_factor_le :
    Real.sqrt 3 * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (2 : ℝ) ^ (-(3 / 2 : ℝ)))) ≤ 19 / 20 := by
  have h2r : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 * Real.sqrt 2) := by
    have h1 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      have hsplit : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [Real.rpow_neg (by norm_num), h1, inv_eq_one_div]
  rw [h2r]
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_lt : Real.sqrt 3 < (1733 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : (0 : ℝ) < 2 * Real.sqrt 2 - 1 := by linarith
  have hfrac : (1 / (2 * Real.sqrt 2)) / (1 - 1 / (2 * Real.sqrt 2)) = 1 / (2 * Real.sqrt 2 - 1) := by
    field_simp [hsq2_pos.ne', hden_pos.ne']
  rw [hfrac, mul_one_div, div_le_iff₀ hden_pos]
  linarith

private lemma two_adic_5n1_factor_le :
    (5 : ℝ) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))) ≤ 99 / 100 := by
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2_gt : (168 / 100 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by
    have h4 : ((168 / 100 : ℝ)) ^ 4 < ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
      have hp : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (2 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hp]; norm_num
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ h2pos.le hle 4
    linarith
  have h5_lt : (5 : ℝ) ^ (1 / 4 : ℝ) < (1496 / 1000 : ℝ) := by
    have h4 : ((5 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < ((1496 / 1000 : ℝ)) ^ 4 := by
      have hp : ((5 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hp]; norm_num
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have h40_gt : (2514 / 1000 : ℝ) < (5 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) := by
    have h4 : ((2514 / 1000 : ℝ)) ^ 4 < ((5 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
      have hp5 : ((5 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hp2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (2 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [mul_pow, hp5, hp2]; norm_num
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (mul_pos h5pos h2pos).le hle 4
    linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) - 1 := by linarith
  have hfrac : (2 : ℝ) ^ (-(3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))) =
      1 / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) := by
    rw [Real.rpow_neg (by norm_num), inv_eq_one_div]
    field_simp [h2pos.ne', hden_pos.ne']
  rw [hfrac, Real.rpow_neg (by norm_num), inv_eq_one_div, one_div_mul_one_div,
      div_le_iff₀ (mul_pos h5pos hden_pos)]
  nlinarith

/-- **Test 17B (`three_vs_five_drift_sign_and_two_adic_separation`) — What ACTUALLY Separates
`3n + 1` from `5n + 1` (Opposite-Sign `2`-Adic Exponential Decay Laws):**
While BOTH `3n + 1` and `5n + 1` obey the exact same Benford, low-`popcount`/`zeroCount`/`bitTransitions`,
and Sturmian MSB-carry mirror laws (Test 17A), they have **OPPOSITE drift signs** relative to the
shared `2`-adic mean valuation `E[v_2] = 2`:
1. **`Real.log 3 / Real.log 2 < 2 < Real.log 5 / Real.log 2`**;
2. **`3n + 1` Expanding-Set Exponential Collapse:** For EVERY `K, M : ℕ`, the exact `2`-adic cylinder
   weight of all expanding `K`-step valuation vectors `{a : Fin K → Fin M : 2^{∑ (a i + 1)} ≤ 3^K}`
   satisfies `≤ (19 / 20)^K → 0`;
3. **`5n + 1` Contracting-Set Exponential Collapse:** For EVERY `K, M : ℕ`, the exact `2`-adic cylinder
   weight of all contracting `K`-step valuation vectors `{a : Fin K → Fin M : 5^K ≤ 2^{∑ (a i + 1)}}`
   satisfies `≤ (99 / 100)^K → 0` (so generic `5n + 1` trajectories expand exponentially with `2`-adic
   measure `→ 1`)! -/
theorem three_vs_five_drift_sign_and_two_adic_separation :
    (Real.log 3 / Real.log 2 < 2 ∧ 2 < Real.log 5 / Real.log 2) ∧
    (∀ K M : ℕ,
      (∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
          (fun a => 2 ^ (∑ i : Fin K, ((a i).1 + 1)) ≤ 3 ^ K),
        (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ))) ≤ ((19 : ℝ) / 20) ^ K) ∧
    (∀ K M : ℕ,
      (∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
          (fun a => 5 ^ K ≤ 2 ^ (∑ i : Fin K, ((a i).1 + 1))),
        (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ))) ≤ ((99 : ℝ) / 100) ^ K) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdrift : Real.log 3 / Real.log 2 < 2 ∧ 2 < Real.log 5 / Real.log 2 := by
    constructor
    · rw [div_lt_iff₀ hlog2]
      have h := Real.log_lt_log (by norm_num) (show (3 : ℝ) < (2 : ℝ) ^ 2 by norm_num)
      rw [Real.log_pow] at h; push_cast at h; linarith
    · rw [lt_div_iff₀ hlog2]
      have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 2 < 5 by norm_num)
      rw [Real.log_pow] at h; push_cast at h; linarith
  -- Part 2: `3n + 1` expanding weight ≤ `(19/20)^K`
  have h3 : ∀ K M : ℕ,
      (∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
          (fun a => 2 ^ (∑ i : Fin K, ((a i).1 + 1)) ≤ 3 ^ K),
        (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ))) ≤ ((19 : ℝ) / 20) ^ K := by
    intro K M
    let f : Fin M → ℝ := fun j => Real.sqrt 3 * ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (j.1 + 1)
    have hf_nn : ∀ j : Fin M, 0 ≤ f j := fun j => by dsimp only [f]; positivity
    have hterm : ∀ a : Fin K → Fin M,
        2 ^ (∑ i : Fin K, ((a i).1 + 1)) ≤ 3 ^ K →
        (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ)) ≤ ∏ i : Fin K, f (a i) := by
      intro a ha
      set S := ∑ i : Fin K, ((a i).1 + 1)
      have haR : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ K := by exact_mod_cast ha
      have hsq : (2 : ℝ) ^ ((S : ℝ) / 2) ≤ (3 : ℝ) ^ ((K : ℝ) / 2) := by
        have h1 : ((2 : ℝ) ^ S) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ K) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) haR (by norm_num)
        have hL : ((2 : ℝ) ^ S) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((S : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        have hR : ((3 : ℝ) ^ K) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ ((K : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        rw [hL, hR] at h1; exact h1
      have hprod_eq : ∏ i : Fin K, f (a i) =
          (3 : ℝ) ^ ((K : ℝ) / 2) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * (S : ℝ)) := by
        dsimp only [f]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h3eq : (Real.sqrt 3) ^ K = (3 : ℝ) ^ ((K : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have h2eq : ∏ i : Fin K, ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ ((a i).1 + 1) =
            (2 : ℝ) ^ (-(3 / 2 : ℝ) * (S : ℝ)) := by
          rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [h3eq, h2eq]
      rw [hprod_eq]
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(3 / 2 : ℝ) * (S : ℝ)))
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
      have hexp : (S : ℝ) / 2 + -(3 / 2 : ℝ) * (S : ℝ) = -(S : ℝ) := by ring
      rw [hexp] at hmul
      exact hmul
    have hsum1 :
        ∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
            (fun a => 2 ^ (∑ i : Fin K, ((a i).1 + 1)) ≤ 3 ^ K),
          (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ)) ≤
        ∑ a : Fin K → Fin M, ∏ i : Fin K, f (a i) := by
      calc _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
                (fun a => 2 ^ (∑ i : Fin K, ((a i).1 + 1)) ≤ 3 ^ K), ∏ i : Fin K, f (a i) :=
              Finset.sum_le_sum fun a ha => hterm a (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : Fin K → Fin M, ∏ i : Fin K, f (a i) :=
              Finset.sum_le_univ_sum_of_nonneg fun a => Finset.prod_nonneg fun i _ => hf_nn (a i)
    have hfact : ∑ a : Fin K → Fin M, ∏ i : Fin K, f (a i) = (∑ j : Fin M, f j) ^ K := by
      rw [← Fintype.prod_sum (fun (_ : Fin K) (j : Fin M) => f j),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsingle : ∑ j : Fin M, f j ≤ 19 / 20 := by
      have hrew : ∑ j : Fin M, f j =
          Real.sqrt 3 * ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (j + 1) := by
        dsimp only [f]
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (j + 1)) M]
      rw [hrew]
      have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      have hr1 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left (geom_sum_shift_lt hr0 hr1 M) (by positivity))
        two_adic_3n1_factor_le
    calc _ ≤ (∑ j : Fin M, f j) ^ K := by rw [← hfact]; exact hsum1
      _ ≤ ((19 : ℝ) / 20) ^ K := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hf_nn j) hsingle K
  -- Part 3: `5n + 1` contracting weight ≤ `(99/100)^K`
  have h5 : ∀ K M : ℕ,
      (∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
          (fun a => 5 ^ K ≤ 2 ^ (∑ i : Fin K, ((a i).1 + 1))),
        (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ))) ≤ ((99 : ℝ) / 100) ^ K := by
    intro K M
    let f : Fin M → ℝ := fun j => (5 : ℝ) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j.1 + 1)
    have hf_nn : ∀ j : Fin M, 0 ≤ f j := fun j => by dsimp only [f]; positivity
    have hterm : ∀ a : Fin K → Fin M,
        5 ^ K ≤ 2 ^ (∑ i : Fin K, ((a i).1 + 1)) →
        (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ)) ≤ ∏ i : Fin K, f (a i) := by
      intro a ha
      set S := ∑ i : Fin K, ((a i).1 + 1)
      have haR : (5 : ℝ) ^ K ≤ (2 : ℝ) ^ S := by exact_mod_cast ha
      have hrt : (5 : ℝ) ^ ((K : ℝ) / 4) ≤ (2 : ℝ) ^ ((S : ℝ) / 4) := by
        have h1 : ((5 : ℝ) ^ K) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ S) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) haR (by norm_num)
        have hL : ((5 : ℝ) ^ K) ^ (1 / 4 : ℝ) = (5 : ℝ) ^ ((K : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        have hR : ((2 : ℝ) ^ S) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ ((S : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        rw [hL, hR] at h1; exact h1
      have h1le : (1 : ℝ) ≤ (5 : ℝ) ^ (-((K : ℝ) / 4)) * (2 : ℝ) ^ ((S : ℝ) / 4) := by
        have hm := mul_le_mul_of_nonneg_left hrt (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (-((K : ℝ) / 4)))
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5), neg_add_cancel, Real.rpow_zero] at hm
        exact hm
      have hprod_eq : ∏ i : Fin K, f (a i) =
          (5 : ℝ) ^ (-((K : ℝ) / 4)) * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (S : ℝ)) := by
        dsimp only [f]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h5eq : ((5 : ℝ) ^ (-(1 / 4 : ℝ))) ^ K = (5 : ℝ) ^ (-((K : ℝ) / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have h2eq : ∏ i : Fin K, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ ((a i).1 + 1) =
            (2 : ℝ) ^ (-(3 / 4 : ℝ) * (S : ℝ)) := by
          rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [h5eq, h2eq]
      rw [hprod_eq]
      have hm := mul_le_mul_of_nonneg_left h1le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(S : ℝ)))
      rw [mul_one] at hm
      calc (2 : ℝ) ^ (-(S : ℝ))
          ≤ (2 : ℝ) ^ (-(S : ℝ)) * ((5 : ℝ) ^ (-((K : ℝ) / 4)) * (2 : ℝ) ^ ((S : ℝ) / 4)) := hm
        _ = (5 : ℝ) ^ (-((K : ℝ) / 4)) * ((2 : ℝ) ^ (-(S : ℝ)) * (2 : ℝ) ^ ((S : ℝ) / 4)) := by ring
        _ = (5 : ℝ) ^ (-((K : ℝ) / 4)) * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (S : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
    have hsum1 :
        ∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
            (fun a => 5 ^ K ≤ 2 ^ (∑ i : Fin K, ((a i).1 + 1))),
          (2 : ℝ) ^ (-((∑ i : Fin K, ((a i).1 + 1) : ℕ) : ℝ)) ≤
        ∑ a : Fin K → Fin M, ∏ i : Fin K, f (a i) := by
      calc _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin K → Fin M)).filter
                (fun a => 5 ^ K ≤ 2 ^ (∑ i : Fin K, ((a i).1 + 1))), ∏ i : Fin K, f (a i) :=
              Finset.sum_le_sum fun a ha => hterm a (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : Fin K → Fin M, ∏ i : Fin K, f (a i) :=
              Finset.sum_le_univ_sum_of_nonneg fun a => Finset.prod_nonneg fun i _ => hf_nn (a i)
    have hfact : ∑ a : Fin K → Fin M, ∏ i : Fin K, f (a i) = (∑ j : Fin M, f j) ^ K := by
      rw [← Fintype.prod_sum (fun (_ : Fin K) (j : Fin M) => f j),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsingle : ∑ j : Fin M, f j ≤ 99 / 100 := by
      have hrew : ∑ j : Fin M, f j =
          (5 : ℝ) ^ (-(1 / 4 : ℝ)) * ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j + 1) := by
        dsimp only [f]
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j + 1)) M]
      rw [hrew]
      have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      have hr1 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left (geom_sum_shift_lt hr0 hr1 M) (by positivity))
        two_adic_5n1_factor_le
    calc _ ≤ (∑ j : Fin M, f j) ^ K := by rw [← hfact]; exact hsum1
      _ ≤ ((99 : ℝ) / 100) ^ K := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hf_nn j) hsingle K
  exact ⟨hdrift, h3, h5⟩

/-! ### 3.4 Constructive Red-Team Discovery: Unconditional Benford & Low-Complexity Without `c_∞ < ∞` vs Genuine `c_∞ = ∞` Global Sturmian Wall -/

/-- **Audit 3.4 (`unconditional_benford_and_slow_divergence_audit`) — Constructive Upgrade + Exact
`c_∞ = ∞` Gap Separation:**
1. **Constructive Red-Team Discovery (Removable `c_∞ < ∞` Hypothesis in Waves 28B–29B!):**
   Because the phase increment `θ_{K+1} - θ_K = log₂(syrScaled x₀ (K+1) / syrScaled x₀ K) = log₂(1 + 1/(3 x_K)) → 0`
   on EVERY divergent orbit `IsDivergentOrbit x₀` (even when `c_∞ = ∞`!) and Weyl equidistribution of
   `j ↦ {j log₂ 3 + θ}` is **uniform in `θ`**, BOTH:
   - Wave 28B's exact Benford leading-bit law (`benfordCount x₀ b w N / N → log₂(1 + 1 / w)`), AND
   - Wave 29B's zero-density low `popcount`, low `zeroCount`, and low `bitTransitions` theorems
   hold **100% UNCONDITIONALLY on EVERY `IsDivergentOrbit x₀` with ZERO `Summable (syrTerm x₀)` assumption**!
2. **Genuine `c_∞ = ∞` Wall on Global Sturmian & Window Rigidity:**
   Conversely, whenever `¬ Summable (syrTerm x₀)` (`c_∞ = ∞`), Wave 26B forces
   `syrMsbCount x₀ K - K * (log₂ 3 - 1) → +∞`, `lim inf (log x_K) / K = 0`, and `lim sup S_K / K = log₂ 3` —
   so NO single fixed phase `θ` can match `isMsbCarryStep` with `O(1)` global discrepancy (Wave 27B's
   `W₀` window rigidity and Wave 28B–29B's T13 exponential-window Sturmian locks genuinely fail/do not apply
   to `c_∞ = ∞` slow divergence). -/
theorem unconditional_benford_and_slow_divergence_audit {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    (∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
      Tendsto (fun N : ℕ => (benfordCount x₀ b w N : ℝ) / (N : ℝ)) atTop
        (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) ∧
    (∀ B : ℕ,
      Tendsto (fun N : ℕ => (lowPopcountCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (lowZeroCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (lowTransitionCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0)) ∧
    (¬ Summable (syrTerm x₀) →
      Tendsto (fun K : ℕ => (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1))
        atTop atTop ∧
      (∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K) ∧
      (∀ θ : ℝ, ¬ ∃ C : ℝ, ∀ K : ℕ,
        |(syrMsbCount x₀ K : ℝ) -
          (((Finset.range K).filter (fun j => sturmianMsb θ j = true)).card : ℝ)| ≤ C)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hescape : Tendsto (fun K : ℕ => syrOdd x₀ K) atTop atTop :=
    (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).2
  have hxK_pos : ∀ K : ℕ, 1 ≤ syrOdd x₀ K := fun K => by
    have hodd : syrOdd x₀ K % 2 = 1 := by
      induction K with
      | zero => simpa [syrOdd, syrIter, syrCIter] using hx₀
      | succ K _ =>
        change syrCIter 3 (K + 1) x₀ % 2 = 1
        rw [syrCIter_succ_eq]
        unfold syrC syrCVal
        exact (twoVal_spec_29r (show 0 < 3 * syrCIter 3 K x₀ + 1 by omega)).2
    omega
  -- Slowly-varying phase `θ(K) := log₂(syrScaled x₀ K)`: monotone increasing with `θ(K+1) - θ(K) ≤ 1 / (3 x_K log 2) → 0`
  let θSeq : ℕ → ℝ := fun K => Real.log (syrScaled x₀ K) / Real.log 2
  have hsc_pos : ∀ K : ℕ, 0 < syrScaled x₀ K := fun K => by
    have h1 := hxK_pos K
    unfold syrScaled; positivity
  have hlog_eq : ∀ K : ℕ,
      Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
        (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) + θSeq K := by
    intro K
    have hxkR : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast hxK_pos K
    have hsc : syrScaled x₀ K = (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * (syrOdd x₀ K : ℝ) := rfl
    have hl : Real.log (syrScaled x₀ K) =
        (syrValSum x₀ K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 + Real.log (syrOdd x₀ K : ℝ) := by
      rw [hsc, Real.log_mul (by positivity) hxkR.ne', Real.log_div (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
    dsimp only [θSeq]
    rw [hl]; field_simp [hlog2.ne']; ring
  have hθ_step : ∀ k : ℕ,
      0 ≤ θSeq (k + 1) - θSeq k ∧ θSeq (k + 1) - θSeq k ≤ 1 / (3 * (syrOdd x₀ k : ℝ) * Real.log 2) := by
    intro k
    have hxkR : (0 : ℝ) < (syrOdd x₀ k : ℝ) := by exact_mod_cast hxK_pos k
    have hmul : syrScaled x₀ (k + 1) = syrScaled x₀ k * (1 + 1 / (3 * (syrOdd x₀ k : ℝ))) := by
      have h1 := (syr_scaled_product_eq_sum hx₀ k).2.1
      have h2 := (syr_scaled_product_eq_sum hx₀ (k + 1)).2.1
      rw [h2, Finset.prod_range_succ, ← mul_assoc, ← h1]
    have hdiff : θSeq (k + 1) - θSeq k = Real.log (1 + 1 / (3 * (syrOdd x₀ k : ℝ))) / Real.log 2 := by
      dsimp only [θSeq]
      rw [hmul, Real.log_mul (hsc_pos k).ne' (by positivity), add_div]; ring
    rw [hdiff]
    constructor
    · have hge1 : (1 : ℝ) ≤ 1 + 1 / (3 * (syrOdd x₀ k : ℝ)) := by
        have : (0 : ℝ) ≤ 1 / (3 * (syrOdd x₀ k : ℝ)) := by positivity
        linarith
      exact div_nonneg (Real.log_nonneg hge1) hlog2.le
    · have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (syrOdd x₀ k : ℝ)) by positivity)
      have h1 : Real.log (1 + 1 / (3 * (syrOdd x₀ k : ℝ))) / Real.log 2 ≤
          (1 / (3 * (syrOdd x₀ k : ℝ))) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) hlog2.le
      rw [div_div] at h1; exact h1
  -- Block-averaged unconditional Benford law!
  have hbenf : ∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
      Tendsto (fun N : ℕ => (benfordCount x₀ b w N : ℝ) / (N : ℝ)) atTop
        (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2)) := by
    intro b w hb hw_lo hw_hi
    set u : ℝ := Real.log ((w : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2
    set v : ℝ := Real.log (((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1)) / Real.log 2
    have hw_pos : (0 : ℝ) < (w : ℝ) := by
      have : 1 ≤ w := le_trans (Nat.one_le_pow _ _ (by decide)) hw_lo; exact_mod_cast this
    have hu0 : 0 ≤ u := div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hw_lo))) hlog2.le
    have hv1 : v ≤ 1 := by
      rw [div_le_one hlog2]
      have h1 : ((w + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b - 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (b - 1) = (2 : ℝ) ^ b := by
          rw [← pow_succ', show b - 1 + 1 = b by omega]
        rw [h2]; exact_mod_cast hw_hi
      exact Real.log_le_log (by positivity) h1
    have huv : u < v := by
      apply div_lt_div_of_pos_right _ hlog2
      apply Real.log_lt_log (by positivity)
      apply div_lt_div_of_pos_right _ (by positivity)
      push_cast; linarith
    have hvu_eq : v - u = Real.log (1 + 1 / (w : ℝ)) / Real.log 2 := by
      dsimp only [u, v]
      rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2; push_cast; field_simp [hw_pos.ne']
    rw [← hvu_eq, Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := min ((v - u) / 4) (ε / 16)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le_vu : δ ≤ (v - u) / 4 := min_le_left _ _
    have hδ_le : δ ≤ ε / 16 := min_le_right _ _
    -- Pick a SINGLE fixed block length `W` valid UNIFORMLY for all `θ`!
    obtain ⟨W₁, hW₁_pos, hW₁⟩ := uniform_rotation_equidist_gen multIndep_three_two u (v - δ)
      hu0 (by linarith) (by linarith) (ε / 8) (by linarith)
    obtain ⟨W₂, hW₂_pos, hW₂⟩ := uniform_rotation_equidist_gen multIndep_three_two (max 0 (u - δ)) v
      (le_max_left _ _) (max_lt (by linarith) (by linarith)) hv1 (ε / 8) (by linarith)
    obtain ⟨W₃, hW₃_pos, hW₃⟩ := uniform_rotation_equidist_gen multIndep_three_two (1 - δ) 1
      (by linarith) (by linarith) le_rfl (ε / 16) (by linarith)
    set W : ℕ := max (max W₁ W₂) W₃
    have hW_pos : 1 ≤ W := le_trans hW₃_pos (le_max_right _ _)
    have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
    -- Choose `K₁` so that for all `k ≥ K₁`, `b ≤ bitLen (syrOdd x₀ k)` AND `W / (3 x_k log 2) < δ`!
    obtain ⟨B_big, hB_big⟩ := exists_nat_gt ((W : ℝ) / (3 * δ * Real.log 2))
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hescape) (max (2 ^ (b - 1)) (B_big + 1)))
    -- On EVERY block `[a, a + W)` with `a ≥ K₁`, phase drift across the block is `0 ≤ θSeq (a + j) - θSeq a < δ`!
    have hblock_bounds : ∀ a : ℕ, K₁ ≤ a →
        let cnt := ((Finset.range W).filter (fun j => hasLeadingPrefix (syrOdd x₀ (a + j)) b w = true)).card
        ((v - u) - ε / 2) * (W : ℝ) ≤ (cnt : ℝ) ∧ (cnt : ℝ) ≤ ((v - u) + ε / 2) * (W : ℝ) := by
      intro a ha
      dsimp only
      set θ_a : ℝ := (a : ℝ) * (Real.log 3 / Real.log 2) + θSeq a
      have hdrift : ∀ j : ℕ, j < W → 0 ≤ θSeq (a + j) - θSeq a ∧ θSeq (a + j) - θSeq a < δ := by
        intro j hj
        have hsum_eq : θSeq (a + j) - θSeq a = ∑ r ∈ Finset.range j, (θSeq (a + r + 1) - θSeq (a + r)) := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [Finset.sum_range_succ, ← ih (by omega), show a + (j + 1) = a + j + 1 by omega]; ring
        rw [hsum_eq]
        constructor
        · exact Finset.sum_nonneg fun r _ => (hθ_step (a + r)).1
        · have hterm_lt : ∀ r ∈ Finset.range j, θSeq (a + r + 1) - θSeq (a + r) < δ / (W : ℝ) := by
            intro r _
            have hge := hK₁ (a + r) (by omega)
            have hgt : (W : ℝ) / (3 * δ * Real.log 2) < (syrOdd x₀ (a + r) : ℝ) := by
              have h1 : (B_big + 1 : ℕ) ≤ syrOdd x₀ (a + r) := le_trans (le_max_right _ _) hge
              have h1R : (B_big : ℝ) + 1 ≤ (syrOdd x₀ (a + r) : ℝ) := by exact_mod_cast h1
              linarith
            have hst := (hθ_step (a + r)).2
            have hlt2 : 1 / (3 * (syrOdd x₀ (a + r) : ℝ) * Real.log 2) < δ / (W : ℝ) := by
              rw [div_lt_div_iff₀ (by have := hxK_pos (a + r); positivity) hWR]
              have hm := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * δ * Real.log 2)).mp hgt
              nlinarith
            exact lt_of_le_of_lt hst hlt2
          have hsum_le : ∑ r ∈ Finset.range j, (θSeq (a + r + 1) - θSeq (a + r)) ≤
              (j : ℝ) * (δ / (W : ℝ)) := by
            calc _ ≤ ∑ _r ∈ Finset.range j, (δ / (W : ℝ)) :=
                  Finset.sum_le_sum fun r hr => le_of_lt (hterm_lt r hr)
              _ = (j : ℝ) * (δ / (W : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hjlt : (j : ℝ) < (W : ℝ) := by exact_mod_cast hj
          calc _ ≤ (j : ℝ) * (δ / (W : ℝ)) := hsum_le
            _ < (W : ℝ) * (δ / (W : ℝ)) := mul_lt_mul_of_pos_right hjlt (by positivity)
            _ = δ := mul_div_cancel₀ δ hWR.ne'
      have hbl_a : ∀ j : ℕ, b ≤ bitLen (syrOdd x₀ (a + j)) := by
        intro j
        have hge : 2 ^ (b - 1) ≤ syrOdd x₀ (a + j) := le_trans (le_max_left _ _) (hK₁ (a + j) (by omega))
        have hsp := lt_two_pow_bitLen (hxK_pos (a + j))
        by_contra hlt
        have hp : 2 ^ bitLen (syrOdd x₀ (a + j)) ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      -- Inner inclusion: `[u, v - δ)` at fixed `θ_a` ⊆ `hasLeadingPrefix`
      have hin : (Finset.range W).filter (fun j : ℕ =>
          u ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
          Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v - δ) ⊆
          (Finset.range W).filter (fun j : ℕ => hasLeadingPrefix (syrOdd x₀ (a + j)) b w = true) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, ?_⟩
        have hdr := hdrift j (Finset.mem_range.mp hj.1)
        set φ := Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a)
        have hfr : Int.fract (Real.log (syrOdd x₀ (a + j) : ℝ) / Real.log 2) =
            φ + (θSeq (a + j) - θSeq a) := by
          have hrew : Real.log (syrOdd x₀ (a + j) : ℝ) / Real.log 2 =
              (φ + (θSeq (a + j) - θSeq a)) +
              ((⌊(j : ℝ) * (Real.log 3 / Real.log 2) + θ_a⌋ - (syrValSum x₀ (a + j) : ℤ) : ℤ) : ℝ) := by
            rw [hlog_eq (a + j)]; dsimp only [φ, θ_a]; unfold Int.fract; push_cast; ring
          rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hj.2.1], by linarith [hj.2.2]⟩]
        exact (hasLeadingPrefix_iff_fract_log2 (hxK_pos (a + j)) hb (hbl_a j) hw_lo hw_hi).mpr
          (by rw [hfr]; exact ⟨by linarith [hj.2.1], by linarith [hj.2.2]⟩)
      -- Outer cover: `hasLeadingPrefix` ⊆ `[max 0 (u - δ), v)` ∪ `[1 - δ, 1)`
      have hout : (Finset.range W).filter (fun j : ℕ => hasLeadingPrefix (syrOdd x₀ (a + j)) b w = true) ⊆
          ((Finset.range W).filter (fun j : ℕ =>
            max 0 (u - δ) ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
            Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v)) ∪
          ((Finset.range W).filter (fun j : ℕ =>
            1 - δ ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
            Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < 1)) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hdr := hdrift j (Finset.mem_range.mp hj.1)
        have hmem := (hasLeadingPrefix_iff_fract_log2 (hxK_pos (a + j)) hb (hbl_a j) hw_lo hw_hi).mp hj.2
        set φ := Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a)
        have hφ0 : 0 ≤ φ := Int.fract_nonneg _
        have hφ1 : φ < 1 := Int.fract_lt_one _
        by_cases hwrap : 1 - δ ≤ φ
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj.1, hwrap, hφ1⟩)
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj.1, ?_⟩)
          have hfr : Int.fract (Real.log (syrOdd x₀ (a + j) : ℝ) / Real.log 2) =
              φ + (θSeq (a + j) - θSeq a) := by
            have hrew : Real.log (syrOdd x₀ (a + j) : ℝ) / Real.log 2 =
                (φ + (θSeq (a + j) - θSeq a)) +
                ((⌊(j : ℝ) * (Real.log 3 / Real.log 2) + θ_a⌋ - (syrValSum x₀ (a + j) : ℤ) : ℤ) : ℝ) := by
              rw [hlog_eq (a + j)]; dsimp only [φ, θ_a]; unfold Int.fract; push_cast; ring
            rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
          rw [hfr] at hmem
          exact ⟨max_le hφ0 (by linarith [hmem.1]), by linarith [hmem.2]⟩
      have he1 := hW₁ θ_a W (le_trans (le_max_left _ _) (le_max_left _ _))
      have he2 := hW₂ θ_a W (le_trans (le_max_right _ _) (le_max_left _ _))
      have he3 := hW₃ θ_a W (le_max_right _ _)
      rw [abs_lt] at he1 he2 he3
      norm_cast at he1 he2 he3
      have hmax_ge : u - δ ≤ max 0 (u - δ) := le_max_right _ _
      constructor
      · have hc : (((Finset.range W).filter (fun j : ℕ =>
            u ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
            Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v - δ)).card : ℝ) ≤
            (((Finset.range W).filter (fun j : ℕ => hasLeadingPrefix (syrOdd x₀ (a + j)) b w = true)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hin
        have hlo1 : ((v - δ - u) - ε / 8) * (W : ℝ) ≤
            (((Finset.range W).filter (fun j : ℕ =>
              u ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v - δ)).card : ℝ) := by
          have hlt := (lt_div_iff₀ hWR).mp (show (v - δ - u) - ε / 8 <
            (((Finset.range W).filter (fun j : ℕ =>
              u ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v - δ)).card : ℝ) / (W : ℝ) by linarith [he1.1])
          linarith
        nlinarith
      · have hcN : ((Finset.range W).filter (fun j : ℕ => hasLeadingPrefix (syrOdd x₀ (a + j)) b w = true)).card ≤
            ((Finset.range W).filter (fun j : ℕ =>
              max 0 (u - δ) ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v)).card +
            ((Finset.range W).filter (fun j : ℕ =>
              1 - δ ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < 1)).card :=
          le_trans (Finset.card_le_card hout) (Finset.card_union_le _ _)
        have hc : (((Finset.range W).filter (fun j : ℕ => hasLeadingPrefix (syrOdd x₀ (a + j)) b w = true)).card : ℝ) ≤
            (((Finset.range W).filter (fun j : ℕ =>
              max 0 (u - δ) ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v)).card : ℝ) +
            (((Finset.range W).filter (fun j : ℕ =>
              1 - δ ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < 1)).card : ℝ) := by
          exact_mod_cast hcN
        have hhi2 : (((Finset.range W).filter (fun j : ℕ =>
              max 0 (u - δ) ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v)).card : ℝ) ≤
            ((v - max 0 (u - δ)) + ε / 8) * (W : ℝ) := by
          have hlt := (div_lt_iff₀ hWR).mp (show (((Finset.range W).filter (fun j : ℕ =>
              max 0 (u - δ) ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < v)).card : ℝ) / (W : ℝ) <
            (v - max 0 (u - δ)) + ε / 8 by linarith [he2.2])
          linarith
        have hhi3 : (((Finset.range W).filter (fun j : ℕ =>
              1 - δ ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < 1)).card : ℝ) ≤
            (δ + ε / 16) * (W : ℝ) := by
          have hlt := (div_lt_iff₀ hWR).mp (show (((Finset.range W).filter (fun j : ℕ =>
              1 - δ ≤ Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) ∧
              Int.fract ((j : ℝ) * (Real.log 3 / Real.log 2) + θ_a) < 1)).card : ℝ) / (W : ℝ) <
            δ + ε / 16 by linarith [he3.2])
          linarith
        nlinarith
    -- Average block counts over `[K₁, K₁ + q * W) ⊆ [0, N)`
    obtain ⟨N_big, hN_big⟩ := exists_nat_gt ((2 * ((K₁ + W : ℕ) : ℝ)) / (ε / 2))
    refine ⟨max (max N_big (K₁ + W)) 1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    set q : ℕ := (N - K₁) / W
    have hqW_le : K₁ + q * W ≤ N := by
      have h1 : q * W ≤ N - K₁ := Nat.div_mul_le_self (N - K₁) W
      have hK1N : K₁ ≤ N := by omega
      omega
    have hrem_lt : N - (K₁ + q * W) < W := by
      have hdm : W * q + (N - K₁) % W = N - K₁ := Nat.div_add_mod (N - K₁) W
      have hml : (N - K₁) % W < W := Nat.mod_lt (N - K₁) hW_pos
      have hmul : q * W = W * q := mul_comm _ _
      have hK1N : K₁ ≤ N := by omega
      omega
    -- Exact sum of block counts over `m = 0..q-1` equals count in `[K₁, K₁ + q * W)`
    let P_hit : ℕ → Prop := fun k => hasLeadingPrefix (syrOdd x₀ k) b w = true
    have hsum_blocks : ∀ t : ℕ,
        ∑ m ∈ Finset.range t, ((Finset.range W).filter (fun j => P_hit (K₁ + m * W + j))).card =
          ((Finset.Ico K₁ (K₁ + t * W)).filter P_hit).card := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisj : Disjoint (Finset.Ico K₁ (K₁ + t * W)) (Finset.Ico (K₁ + t * W) (K₁ + (t + 1) * W)) :=
          Finset.Ico_disjoint_Ico_consecutive K₁ (K₁ + t * W) (K₁ + (t + 1) * W)
        have hunion : Finset.Ico K₁ (K₁ + (t + 1) * W) =
            Finset.Ico K₁ (K₁ + t * W) ∪ Finset.Ico (K₁ + t * W) (K₁ + (t + 1) * W) := by
          symm
          exact Finset.Ico_union_Ico_eq_Ico (by omega) (by rw [Nat.add_mul, one_mul]; omega)
        rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        congr 1
        refine Finset.card_bij (fun j _ => K₁ + t * W + j) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by rw [Nat.add_mul, one_mul]; omega⟩, hj.2⟩
        · intro j₁ _ j₂ _ heq; omega
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Ico] at hk
          refine ⟨k - (K₁ + t * W), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Nat.add_mul, one_mul] at hk; omega), ?_⟩, by omega⟩
          have heq : K₁ + t * W + (k - (K₁ + t * W)) = k := by omega
          rw [heq]; exact hk.2
    have hblocks_lo : ((v - u) - ε / 2) * ((q * W : ℕ) : ℝ) ≤
        (((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card : ℝ) := by
      rw [← hsum_blocks q]
      push_cast
      have h1 : ∑ _m ∈ Finset.range q, (((v - u) - ε / 2) * (W : ℝ)) ≤
          ∑ m ∈ Finset.range q, (((Finset.range W).filter (fun j => P_hit (K₁ + m * W + j))).card : ℝ) :=
        Finset.sum_le_sum fun m _ => (hblock_bounds (K₁ + m * W) (by omega)).1
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      linarith
    have hblocks_hi : (((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card : ℝ) ≤
        ((v - u) + ε / 2) * ((q * W : ℕ) : ℝ) := by
      rw [← hsum_blocks q]
      push_cast
      have h1 : ∑ m ∈ Finset.range q, (((Finset.range W).filter (fun j => P_hit (K₁ + m * W + j))).card : ℝ) ≤
          ∑ _m ∈ Finset.range q, (((v - u) + ε / 2) * (W : ℝ)) :=
        Finset.sum_le_sum fun m _ => (hblock_bounds (K₁ + m * W) (by omega)).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      linarith
    -- Relate `benfordCount x₀ b w N` to `((Ico K₁ (K₁ + q * W)).filter P_hit).card` up to `K₁ + W`!
    have hbenf_ge : ((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card ≤ benfordCount x₀ b w N := by
      apply Finset.card_le_card
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.2⟩
    have hbenf_le : benfordCount x₀ b w N ≤
        ((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card + (K₁ + W) := by
      have hsub : (Finset.range N).filter P_hit ⊆
          (Finset.Ico K₁ (K₁ + q * W)).filter P_hit ∪ (Finset.range K₁ ∪ Finset.Ico (K₁ + q * W) N) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        by_cases h1 : k < K₁
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr h1))
        · by_cases h2 : k < K₁ + q * W
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, hk.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hk.1⟩))
      calc benfordCount x₀ b w N
          ≤ _ := Finset.card_le_card hsub
        _ ≤ ((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card +
            (Finset.range K₁ ∪ Finset.Ico (K₁ + q * W) N).card := Finset.card_union_le _ _
        _ ≤ ((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card +
            ((Finset.range K₁).card + (Finset.Ico (K₁ + q * W) N).card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ ((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card + (K₁ + W) := by
            rw [Finset.card_range, Nat.card_Ico]; omega
    have hqW_geR : (N : ℝ) - ((K₁ + W : ℕ) : ℝ) ≤ ((q * W : ℕ) : ℝ) := by
      have : N ≤ q * W + (K₁ + W) := by omega
      have hR : (N : ℝ) ≤ ((q * W : ℕ) : ℝ) + ((K₁ + W : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hqW_leR : ((q * W : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q * W ≤ N by omega)
    have hsmall : (2 * ((K₁ + W : ℕ) : ℝ)) / (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hNpos]
      have hNgt : (2 * ((K₁ + W : ℕ) : ℝ)) / (ε / 2) < (N : ℝ) :=
        lt_of_lt_of_le hN_big (by exact_mod_cast (show N_big ≤ N by omega))
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hNgt
      linarith
    have hbenf_geR : ((v - u) - ε / 2) * ((q * W : ℕ) : ℝ) ≤ (benfordCount x₀ b w N : ℝ) :=
      le_trans hblocks_lo (by exact_mod_cast hbenf_ge)
    have hbenf_leR : (benfordCount x₀ b w N : ℝ) ≤ ((v - u) + ε / 2) * ((q * W : ℕ) : ℝ) + ((K₁ + W : ℕ) : ℝ) := by
      have h1 : (benfordCount x₀ b w N : ℝ) ≤ (((Finset.Ico K₁ (K₁ + q * W)).filter P_hit).card : ℝ) + ((K₁ + W : ℕ) : ℝ) := by
        exact_mod_cast hbenf_le
      linarith
    have hvu_le1 : v - u ≤ 1 := by linarith
    have hvu_nn : 0 ≤ v - u := by linarith
    have hlo_final : (v - u) - ε < (benfordCount x₀ b w N : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]
      have h2 : ((K₁ + W : ℕ) : ℝ) < (ε / 4) * (N : ℝ) := by
        have := (div_lt_iff₀ hNpos).mp hsmall; linarith
      by_cases hpos : 0 ≤ (v - u) - ε / 2
      · have h1 : ((v - u) - ε / 2) * ((N : ℝ) - ((K₁ + W : ℕ) : ℝ)) ≤
            ((v - u) - ε / 2) * ((q * W : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hqW_geR hpos
        nlinarith
      · have : ((v - u) - ε) * (N : ℝ) < 0 := by nlinarith
        have hnn : (0 : ℝ) ≤ (benfordCount x₀ b w N : ℝ) := Nat.cast_nonneg _
        linarith
    have hhi_final : (benfordCount x₀ b w N : ℝ) / (N : ℝ) < (v - u) + ε := by
      rw [div_lt_iff₀ hNpos]
      have h2 : ((K₁ + W : ℕ) : ℝ) < (ε / 4) * (N : ℝ) := by
        have := (div_lt_iff₀ hNpos).mp hsmall; linarith
      have h1 : ((v - u) + ε / 2) * ((q * W : ℕ) : ℝ) ≤ ((v - u) + ε / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hqW_leR (by linarith)
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Part 2: Zero-density low `popcount`, `zeroCount`, `bitTransitions` WITHOUT `c_∞ < ∞`!
  have hlow : ∀ B : ℕ,
      Tendsto (fun N : ℕ => (lowPopcountCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (lowZeroCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (lowTransitionCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    intro B
    refine ⟨?_, ?_, ?_⟩
    · exact benford_implies_low_complexity_zero_density (fun k => syrOdd x₀ k) hescape hbenf
        popcount B (fun x b _ hbx => divergent_low_popcount_zero_density.1 x b hbx)
        (fun b hb => divergent_low_popcount_zero_density.2.1 b B hb)
    · exact benford_implies_low_complexity_zero_density (fun k => syrOdd x₀ k) hescape hbenf
        zeroCount B (fun x b hb hbx => (divergent_low_zeros_and_transitions_zero_density.1 x b hb hbx).1)
        (fun b hb => (divergent_low_zeros_and_transitions_zero_density.2.1 b B hb).1)
    · exact benford_implies_low_complexity_zero_density (fun k => syrOdd x₀ k) hescape hbenf
        bitTransitions B (fun x b hb hbx => (divergent_low_zeros_and_transitions_zero_density.1 x b hb hbx).2)
        (fun b hb => (divergent_low_zeros_and_transitions_zero_density.2.1 b B hb).2)
  -- Part 3: Genuine `c_∞ = ∞` global Sturmian wall
  have hwall : ¬ Summable (syrTerm x₀) →
      Tendsto (fun K : ℕ => (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1))
        atTop atTop ∧
      (∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K) ∧
      (∀ θ : ℝ, ¬ ∃ C : ℝ, ∀ K : ℕ,
        |(syrMsbCount x₀ K : ℝ) -
          (((Finset.range K).filter (fun j => sturmianMsb θ j = true)).card : ℝ)| ≤ C) := by
    intro hnsum
    have hmsb_top := (divergent_bitLen_msb_carry_and_mahler_coupling hx₀).2.2.2.2 hnsum
    have hsubexp := (divergent_slow_vs_exponential_dichotomy hx₀ hdiv).1 hnsum |>.1
    refine ⟨hmsb_top, hsubexp, fun θ hbdd => ?_⟩
    rcases hbdd with ⟨C, hC⟩
    -- For every `K`, `|sturmianMsbCount θ 0 K - K * (log₂ 3 - 1)| < 1` (Wave 29B!)
    have hsturm1 : ∀ K : ℕ,
        |(((Finset.range K).filter (fun j => sturmianMsb θ j = true)).card : ℝ) -
          (K : ℝ) * (Real.log 3 / Real.log 2 - 1)| < 1 := by
      intro K
      have h := divergent_t13_sturmian_bitlen_walk_coupling.2.1 θ 0 K
      simpa [sturmianMsbCount] using h
    -- Therefore `(syrMsbCount x₀ K : ℝ) - K * (log₂ 3 - 1) ≤ C + 1` for all `K`, contradicting `hmsb_top`!
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hmsb_top) (C + 2))
    have h1 := hK₀ K₀ le_rfl
    have h2 := hC K₀
    have h3 := hsturm1 K₀
    rw [abs_le] at h2
    rw [abs_lt] at h3
    linarith
  exact ⟨hbenf, hlow, hwall⟩

end Pillar3Test17FiveNPlusOneAndSlowDiv

/-! ## Section 4: Pillar 4 — Formal Sealing of Tests 16 & 17 Frontier Acceptance Gates -/

section Pillar4FrontierGates

/-- **Wave 29R Frontier Acceptance Gates (`wave29r_tests_16_and_17_frontier_gate`) —
Tests 16 & 17 Sealed for Waves 30–35:**
1. **Test 16 (Dual-Vise Intersection & Arithmetic Gate):**
   - Any sublinear Raney-excursion threshold `T_0 = o(K)` leaves `≥ (1/K) · 4^{-4 T_0} · choose(S - 1, K - 1)`
     surviving words in `ValidCompBin S K` (FULL asymptotic Shannon entropy rate `H(K/S)`!);
   - Simultaneously, `2^{K / 4}` distinct words in `ValidCompBin S K` survive BOTH the excursion tail
     (`excursionPot ≥ m`) AND macroscopic valley depth (`≥ K / 4`), with `> 2^{K / 4 - 1}` also avoiding
     any `O(log K)` forbidden subword family `F` (`(K/4) * F.card < 2^(L_f - 1)`);
   - The Raney-excursion method hits an exact shutoff (`ExcludedCompBin = ExcludedValidCompBin = ∅`)
     at unconditional `q_21` and `RawFloor 71` `q_43`.
2. **Test 17 (`5n + 1` Drift-Sign Separation & `c_∞ = ∞` Gate):**
   - Every diverging finite-`c_∞^{(5)}` orbit of `5n + 1` satisfies the EXACT SAME Benford leading-bit
     law, zero-density low `popcount`/`zeroCount`/`bitTransitions`, and Sturmian MSB-carry boundary
     lock / `± 1` balance / `P(L) ≤ L + 1` as `3n + 1`;
   - Separating `3n + 1` from `5n + 1` requires drift-sign-sensitive mechanisms (`log₂ 3 < 2 < log₂ 5`,
     opposite `2`-adic exponential decay `(19/20)^K` vs `(99/100)^K`);
   - On `3n + 1`, Benford & low-`popcount`/`zeroCount`/`bitTransitions` zero-density hold unconditionally
     even when `c_∞ = ∞`, while global single-phase Sturmian `O(1)` discrepancy genuinely fails when
     `¬ Summable (syrTerm x₀)`. -/
theorem wave29r_tests_16_and_17_frontier_gate :
    -- Test 16: Full-entropy survival + macroscopic-valley subword avoidance + exact q_21 / q_43 shutoffs
    ((∀ {S K m : ℕ}, Corridor28 S K → 1 ≤ m → 16 * m ≤ K →
        Nat.choose (S - 1) (K - 1) ≤
          K * 4 ^ (4 * m) * ((ValidCompBin S K).filter (fun b => (m : ℝ) ≤ excursionPot S K b)).card) ∧
      (∀ {S K m : ℕ}, Corridor28 S K → 16 ≤ K → 1 ≤ m → 32 * m ≤ K →
        ∀ (L_f : ℕ) (hLf : 1 ≤ L_f) (hLK : L_f ≤ K / 4) (F : Finset (Fin L_f → Bool)),
          (K / 4) * F.card < 2 ^ (L_f - 1) →
          2 ^ (K / 4 - 1) <
            ((avoidsSubwordFamily (K / 4) L_f (by omega) F).image (dualViseSurvivor S K m)).card) ∧
      (ExcludedCompBin 10439860591 6586818670
          (3 * (6174023681 : ℝ) * ((2 ^ 10439860591 - 3 ^ 6586818670 : ℕ) : ℝ) / (2 : ℝ) ^ 10439860591) = ∅ ∧
        ExcludedCompBin 325919355854421968365 205632218873398596256
          (3 * ((2 ^ 71 + 1 : ℕ) : ℝ) *
            ((2 ^ 325919355854421968365 - 3 ^ 205632218873398596256 : ℕ) : ℝ) /
            (2 : ℝ) ^ 325919355854421968365) = ∅)) ∧
    -- Test 17: 5n+1 mirror + opposite-sign 2-adic separation + unconditional Benford & c_∞ = ∞ Sturmian wall
    ((∀ x₀ : ℕ, x₀ % 2 = 1 → Tendsto (fun K : ℕ => syr5Iter K x₀) atTop atTop → Summable (syr5Term x₀) →
        (∀ b w : ℕ, 1 ≤ b → 2 ^ (b - 1) ≤ w → w < 2 ^ b →
          Tendsto (fun N : ℕ => (benfordCount5 x₀ b w N : ℝ) / (N : ℝ)) atTop
            (nhds (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) ∧
        (∀ B : ℕ,
          Tendsto (fun N : ℕ => (lowPopcountCount5 x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0))) ∧
      (Real.log 3 / Real.log 2 < 2 ∧ 2 < Real.log 5 / Real.log 2) ∧
      (∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
        (∀ B : ℕ, Tendsto (fun N : ℕ => (lowPopcountCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0)) ∧
        (¬ Summable (syrTerm x₀) →
          Tendsto (fun K : ℕ => (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1))
            atTop atTop))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro S K m hC hm h16m
    exact (dual_vise_full_entropy_survival_wall hC hm h16m).2.2.2.2.1
  · intro S K m hC hK16 hm h32m L_f hLf hLK F hF
    exact ((dual_vise_macroscopic_valley_and_subword_avoidance hC hK16 hm h32m).2.2 L_f hLf hLK F hF).1
  · exact ⟨excursion_method_exact_qn_shutoff.2.1.2.1, excursion_method_exact_qn_shutoff.2.2.2.1⟩
  · intro x₀ hx₀ hesc hsum
    have h := five_n_plus_one_benford_and_sturmian_mirror_barrier.1 x₀ hx₀ hesc hsum
    exact ⟨fun b w hb h1 h2 => (h.2.2.2.2.2.1 b w hb h1 h2).2,
      fun B => (h.2.2.2.2.2.2 B).1⟩
  · exact three_vs_five_drift_sign_and_two_adic_separation.1
  · intro x₀ hx₀ hdiv
    have h := unconditional_benford_and_slow_divergence_audit hx₀ hdiv
    exact ⟨fun B => (h.2.1 B).1, fun hns => (h.2.2 hns).1⟩

end Pillar4FrontierGates

end Collatz.Wave29R

/-! ## Axiom Audit (All 9 Public Theorems Strictly Within `[propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave29R.wave26_to_29b_frozen_iter_anchor_audit
#print axioms Collatz.Wave29R.wave28a_q17_plus_q15_wave27a_sharper_audit
#print axioms Collatz.Wave29R.dual_vise_full_entropy_survival_wall
#print axioms Collatz.Wave29R.dual_vise_macroscopic_valley_and_subword_avoidance
#print axioms Collatz.Wave29R.excursion_method_exact_qn_shutoff
#print axioms Collatz.Wave29R.five_n_plus_one_benford_and_sturmian_mirror_barrier
#print axioms Collatz.Wave29R.three_vs_five_drift_sign_and_two_adic_separation
#print axioms Collatz.Wave29R.unconditional_benford_and_slow_divergence_audit
#print axioms Collatz.Wave29R.wave29r_tests_16_and_17_frontier_gate
