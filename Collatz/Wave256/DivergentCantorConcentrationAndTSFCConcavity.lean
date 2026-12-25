import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave254.TransferMatrixPolarAndGirth10Algebra
import Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary

/-!
# Wave 256 — Deterministic Divergent-Orbit `3`-Adic Cantor Concentration, Pair-Correlation Recursion & `(4/9) E_∞` Residue Floor, `T-SFC` Global Joint Concavity, Free Subsemigroup `{g₁, g₂} ⊂ G_∞`, & Baker–Rhin `(0, 1)` Height Collapse

This standalone module (`Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity`) proves
four 100% unconditional, pure-algebraic / pure-analytic theorem pillars (zero Tao, zero floating-point
grid bins, zero numerical hacks, zero custom axioms — standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound` only):

## Pillar 1 — Deterministic 4-Line Divergent-Orbit `3`-Adic Cantor-Core Concentration on Frozen `Collatz.Statement` / `Collatz.Theory.syrIter` (Wave 255D Thm 2A)
1. `theorem_syrIter_past_factor_congruence`: along any odd Syracuse orbit (`syrIter`, wired to
   frozen `Collatz.iter` via `syrIter_eq_iter`), `(syrIter n x₀ : ZMod (3^m))` equals
   `wordResidue 3 (3^m) (syrPastWord x₀ hx₀ m n hmn)` for all `m ≤ n`.
2. `theorem_syrDensity_local_window_lower_bound`: deterministic single-word lower bound on
   `syrDensity 3 ρ m (syrIter n x₀)` in terms of the local valuation window sum `W_m(n)`.
3. `theorem_one_sub_binaryEntropy_log3_two_gt`: pure-analytic proof of `1 - H_2(log 2 / log 3) > 1 / 20`.
4. `theorem_deterministic_divergent_cantor_concentration` &
   `corollary_cantor_core_thinning_and_positive_dwell`: exact deterministic finite-window lower
   bound on every climbing odd `3x + 1` orbit segment `x₀ ≤ syrIter N x₀`, exponential Cantor-core
   thinning `|C_m(η)| / 3^m ≤ 3^{-η m}`, and uniformly positive reverse-Markov dwell fraction.

## Pillar 2 — Pair-Correlation Cauchy–Schwarz Dominance, Exact Pair Recursion, `Δ_waste(s) = 0 ↔ s = 2`, & `(4/9) E_∞` Residue Lower Bound Bridge (Wave 255D Thm 1A(1),(4) & 1B(1))
1. `syrPairCorr`, `theorem_pair_corr_cauchy_schwarz`, & `theorem_pair_corr_recursion`:
   `0 ≤ syrPairCorr q ρ m a b ≤ syrL2Sq q ρ m` for every unit `a : (ZMod (q^m))ˣ` and every `b`,
   matching `syrL2Sq` at `(1, 0)`, and exact recursion `K_{m+1} = α(q, s) * K_m + E_{m+1}`.
2. `theorem_delta_waste_zero_iff_two`: for all real `s > 1`,
   `Δ_waste(s) = s * log 2 - (s * log s - (s - 1) * log (s - 1)) ≥ 0` with `Δ_waste(s) = 0 ↔ s = 2`.
3. `theorem_critical_linear_growth_implies_residue_lower_bound`: from any eventual critical
   excess lower bound `E_j(3, 2) ≥ E_∞ > 0` (or `E_j → E_∞ > 0`), paired with Wave 255A's
   `theorem_pointwise_domination`, derives unconditionally the `(4/9 - ε) * E_∞` residue lower
   bound both at finite levels and in `iSup` / `liminf` as `s ↓ 2⁺`.

## Pillar 3 — Global Joint-Concavity Shared-Prefix Elimination & Exact Closed-Form `s_min*(q, s)` for `T-SFC(q, s)` (Wave 255D Thm 3A)
1. `theorem_tsfc_perspective_strict_concave`: strict concavity of `syrEnt` on `(1, ∞)`, perspective
   concavity of `(u, v) ↦ u * syrEnt (v / u)`, and global joint concavity of `G_{q,s}(θ, x₁)` on `Ω_s`
   (with strict concavity off rays `x₁ / θ = const`).
2. `theorem_tsfc_slope_unique_root` & `theorem_tsfc_superthreshold_uniform_linear_drift`:
   exact closed-form equation `g_{q,s}(s_min*) = 0` and uniform linear negative drift
   `tsfcExp q s θ s₁ ≤ tsfcSlope q s s_min * θ < 0` for all `θ ∈ (0, 1)` and all `s₁ ≥ s_min`.

## Pillar 4 — Free Subsemigroup `{g₁, g₂} ⊂ G_∞` & Baker–Rhin `(0, 1)` Ratio-Gap Polynomial-Height Collapse (Wave 255C Thm 2A & 3A(1))
1. `theorem_GInf_positive_subsemigroup_free`: exact parity / denominator-separation proof that
   `List Bool → GInf` sending `false ↦ gen1`, `true ↦ gen2` is 100% injective.
2. `theorem_odd_cycle_ratio_gap_height_collapse` & `corollary_oddCollatzCycle_height_collapse`:
   for every positive `3x + d` odd cycle (`d ≠ 0`, `x_min ≥ 1`), proves exact product and
   `2 * x_min * |S log 2 - K log 3| ≤ K * |d|` bounds, and exact height-ratio collapse
   `x_min ≤ (C * K^(μ + 1))^(1 / (1 - θ₀))` and `|d| ≤ (C * K^(μ + 1))^(θ₀ / (1 - θ₀))`
   whenever `|S log 2 - K log 3| ≥ c * K^(-μ)` and `|d| ≤ x_min^θ₀` (`0 ≤ θ₀ < 1`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity

open scoped BigOperators
open Classical
open Filter
open Collatz.Theory
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave254.TransferMatrixPolarAndGirth10Algebra
open Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary

/-! ============================================================================================
## PILLAR 1: Deterministic 4-Line Divergent-Orbit `3`-Adic Cantor-Core Concentration on
## Frozen `Collatz.Statement` / `Collatz.Theory.syrIter` (Wave 255D Theorem 2A)
============================================================================================ -/

section Pillar1CantorConcentration

/-- `syrIter (k + 1) x₀ = syrStep (syrIter k x₀)`. -/
lemma syrIter_succ_right (k x₀ : ℕ) : syrIter (k + 1) x₀ = syrStep (syrIter k x₀) := by
  induction k generalizing x₀ with
  | zero => rfl
  | succ k ih => exact ih (syrStep x₀)

/-- The `m`-step past valuation word `(a_{n-1}, a_{n-2}, …, a_{n-m})` along the odd Syracuse
orbit starting at `x₀`. -/
def syrPastWord (x₀ : ℕ) (hx₀ : x₀ % 2 = 1) (m n : ℕ) (_hmn : m ≤ n) : Fin m → ℕ+ :=
  fun j => ⟨syrExp (syrIter (n - 1 - j.1) x₀), syrExp_pos (syrIter_odd _ _ hx₀)⟩

/-- Local `m`-step valuation window sum `W_m(n) = ∑_{j=0}^{m-1} a_{n-1-j}`. -/
def syrWindowSum (x₀ : ℕ) (m n : ℕ) : ℕ :=
  ∑ j : Fin m, syrExp (syrIter (n - 1 - j.1) x₀)

lemma wordTotalSum_syrPastWord (x₀ : ℕ) (hx₀ : x₀ % 2 = 1) (m n : ℕ) (hmn : m ≤ n) :
    wordTotalSum (syrPastWord x₀ hx₀ m n hmn) = syrWindowSum x₀ m n := rfl

/-- Exact rational orbit evaluation: `syrWordMap 3 (syrPastWord x₀ hx₀ m n hmn) (syrIter (n - m) x₀) = syrIter n x₀`. -/
lemma syrWordMap_syrPastWord (x₀ : ℕ) (hx₀ : x₀ % 2 = 1) :
    ∀ (m n : ℕ) (hmn : m ≤ n),
      syrWordMap 3 (syrPastWord x₀ hx₀ m n hmn) ((syrIter (n - m) x₀ : ℕ) : ℚ) =
        ((syrIter n x₀ : ℕ) : ℚ)
  | 0, n, _ => by
      simp [syrWordMap]
  | m + 1, n, hmn => by
      have hn1 : 1 ≤ n := by omega
      have hmn1 : m ≤ n - 1 := by omega
      have htail : Fin.tail (syrPastWord x₀ hx₀ (m + 1) n hmn) =
          syrPastWord x₀ hx₀ m (n - 1) hmn1 := by
        funext j
        apply Subtype.ext
        simp only [Fin.tail, syrPastWord, Fin.val_succ]
        congr 2
        omega
      have hsub_eq : n - 1 - m = n - (m + 1) := by omega
      simp only [syrWordMap]
      rw [htail, ← hsub_eq, syrWordMap_syrPastWord x₀ hx₀ m (n - 1) hmn1]
      unfold syrGen syrPastWord
      simp only [Fin.val_zero, Nat.sub_zero, PNat.mk_coe]
      set z : ℕ := syrIter (n - 1) x₀
      have hstep : syrIter n x₀ = syrStep z := by
        have hn_eq : n = (n - 1) + 1 := by omega
        rw [hn_eq, syrIter_succ_right]
      have hfac : (2 : ℚ) ^ syrExp z * (syrStep z : ℚ) = 3 * (z : ℚ) + 1 := by
        exact_mod_cast syrStep_factor z
      have h2ne : (2 : ℚ) ^ syrExp z ≠ 0 := by positivity
      rw [hstep]
      field_simp [h2ne]
      push_cast
      linarith

/-- **Pillar 1, Theorem 1 (`theorem_syrIter_past_factor_congruence`):**
Along ANY odd Syracuse orbit (`syrIter`, wired directly to frozen `Collatz.iter`), for every
`m ≤ n`:
1. `2 ^ W_m(n) * syrIter n x₀ = 3 ^ m * syrIter (n - m) x₀ + wordNum 3 (syrPastWord x₀ hx₀ m n hmn)`;
2. `((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) = wordResidue 3 (3 ^ m) (syrPastWord x₀ hx₀ m n hmn)`;
3. `syrIter n x₀ = Collatz.iter (n + (syrPath n x₀).sum) x₀` (direct wiring to frozen `Collatz.Statement`). -/
theorem theorem_syrIter_past_factor_congruence (x₀ : ℕ) (hx₀ : x₀ % 2 = 1)
    (m n : ℕ) (hmn : m ≤ n) :
    2 ^ syrWindowSum x₀ m n * syrIter n x₀ =
      3 ^ m * syrIter (n - m) x₀ + wordNum 3 (syrPastWord x₀ hx₀ m n hmn) ∧
    ((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) =
      wordResidue 3 (3 ^ m) (syrPastWord x₀ hx₀ m n hmn) ∧
    syrIter n x₀ = Collatz.iter (n + (syrPath n x₀).sum) x₀ := by
  set u := syrPastWord x₀ hx₀ m n hmn
  have hrat := syrWordMap_syrPastWord x₀ hx₀ m n hmn
  rw [syrWordMap_eq_affine] at hrat
  unfold wordEndpoint at hrat
  have h2ne : (2 : ℚ) ^ wordTotalSum u ≠ 0 := by positivity
  have hcleared_q :
      (2 : ℚ) ^ wordTotalSum u * (syrIter n x₀ : ℚ) =
        (3 : ℚ) ^ m * (syrIter (n - m) x₀ : ℚ) + (wordNum 3 u : ℚ) := by
    have hmul := congrArg (fun t : ℚ => (2 : ℚ) ^ wordTotalSum u * t) hrat.symm
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2ne, mul_div_cancel₀ _ h2ne] at hmul
    exact hmul
  have hcleared :
      2 ^ syrWindowSum x₀ m n * syrIter n x₀ =
        3 ^ m * syrIter (n - m) x₀ + wordNum 3 u := by
    rw [← wordTotalSum_syrPastWord x₀ hx₀ m n hmn]
    exact_mod_cast hcleared_q
  have hzmod : ((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) = wordResidue 3 (3 ^ m) u := by
    symm
    rw [wordResidue_eq_iff (Odd.pow (by decide : Odd 3))]
    have hcast :
        (((2 ^ wordTotalSum u * syrIter n x₀ : ℕ) : ZMod (3 ^ m))) =
          (((3 ^ m * syrIter (n - m) x₀ + wordNum 3 u : ℕ) : ZMod (3 ^ m))) := by
      rw [← wordTotalSum_syrPastWord x₀ hx₀ m n hmn] at hcleared
      exact congrArg (fun k : ℕ => (k : ZMod (3 ^ m))) hcleared
    push_cast at hcast
    have h3m0 : ((3 : ZMod (3 ^ m)) ^ m) = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ m)
    rw [h3m0, zero_mul, zero_add] at hcast
    exact hcast.symm
  exact ⟨hcleared, hzmod, syrIter_eq_iter n x₀ hx₀⟩

/-- **Pillar 1, Theorem 2 (`theorem_syrDensity_local_window_lower_bound`):**
Exact deterministic single-word lower bound on `syrDensity 3 ρ m (syrIter n x₀)` for every
`ρ ∈ (0, 1)`, odd `x₀`, and `m ≤ n`:
1. `3 ^ m * ρ ^ m * (1 - ρ) ^ (W_m(n) - m) ≤ syrDensity 3 ρ m (syrIter n x₀)`;
2. `0 < syrDensity 3 ρ m (syrIter n x₀)`;
3. for `1 ≤ m`,
   `1 + log ρ / log 3 + ((W_m(n) : ℝ) / m - 1) * (log (1 - ρ) / log 3) ≤ (1 / m) * (log (syrDensity 3 ρ m (syrIter n x₀)) / log 3)`. -/
theorem theorem_syrDensity_local_window_lower_bound (x₀ : ℕ) (hx₀ : x₀ % 2 = 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m n : ℕ) (hmn : m ≤ n) :
    (3 : ℝ) ^ m * ρ ^ m * (1 - ρ) ^ (syrWindowSum x₀ m n - m) ≤
      syrDensity 3 ρ m ((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) ∧
    0 < syrDensity 3 ρ m ((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) ∧
    (1 ≤ m →
      1 + Real.log ρ / Real.log 3 +
          ((syrWindowSum x₀ m n : ℝ) / (m : ℝ) - 1) * (Real.log (1 - ρ) / Real.log 3) ≤
        (1 / (m : ℝ)) *
          (Real.log (syrDensity 3 ρ m ((syrIter n x₀ : ℕ) : ZMod (3 ^ m))) / Real.log 3)) := by
  set u := syrPastWord x₀ hx₀ m n hmn
  set y : ZMod (3 ^ m) := ((syrIter n x₀ : ℕ) : ZMod (3 ^ m))
  have hres : wordResidue 3 (3 ^ m) u = y :=
    (theorem_syrIter_past_factor_congruence x₀ hx₀ m n hmn).2.1.symm
  have hdist_ge : wBiased ρ u ≤ syrDistBiased 3 ρ m y := by
    unfold syrDistBiased
    have hle := Summable.le_tsum
      (summable_wBiased_ite hρ0 hρ1 m (fun v => wordResidue 3 (3 ^ m) v = y)) u (fun v _ => by
      split_ifs
      · exact wBiased_nonneg hρ0 hρ1 v
      · exact le_rfl)
    simpa [hres] using hle
  have hdens_ge :
      (3 : ℝ) ^ m * ρ ^ m * (1 - ρ) ^ (syrWindowSum x₀ m n - m) ≤ syrDensity 3 ρ m y := by
    unfold syrDensity
    have hmul := mul_le_mul_of_nonneg_left hdist_ge (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m)
    unfold wBiased at hmul
    rw [wordTotalSum_syrPastWord, ← mul_assoc] at hmul
    exact hmul
  have hlhs_pos : 0 < (3 : ℝ) ^ m * ρ ^ m * (1 - ρ) ^ (syrWindowSum x₀ m n - m) := by
    have h1ρ : 0 < 1 - ρ := by linarith
    positivity
  have hdens_pos : 0 < syrDensity 3 ρ m y := lt_of_lt_of_le hlhs_pos hdens_ge
  refine ⟨hdens_ge, hdens_pos, fun hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hW_ge : m ≤ syrWindowSum x₀ m n := by
    rw [← wordTotalSum_syrPastWord x₀ hx₀ m n hmn]
    exact wordTotalSum_ge_len u
  have hlog_le :
      Real.log ((3 : ℝ) ^ m * ρ ^ m * (1 - ρ) ^ (syrWindowSum x₀ m n - m)) ≤
        Real.log (syrDensity 3 ρ m y) :=
    Real.log_le_log hlhs_pos hdens_ge
  have hlog_lhs :
      Real.log ((3 : ℝ) ^ m * ρ ^ m * (1 - ρ) ^ (syrWindowSum x₀ m n - m)) =
        (m : ℝ) * Real.log 3 + (m : ℝ) * Real.log ρ +
          ((syrWindowSum x₀ m n : ℝ) - (m : ℝ)) * Real.log (1 - ρ) := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hW_ge]
  rw [hlog_lhs] at hlog_le
  have hdiv1 :
      ((m : ℝ) * Real.log 3 + (m : ℝ) * Real.log ρ +
          ((syrWindowSum x₀ m n : ℝ) - (m : ℝ)) * Real.log (1 - ρ)) / Real.log 3 ≤
        Real.log (syrDensity 3 ρ m y) / Real.log 3 :=
    div_le_div_of_nonneg_right hlog_le hlog3_pos.le
  have hdiv2 := mul_le_mul_of_nonneg_left hdiv1 (one_div_nonneg.mpr hm_pos.le)
  have hrew :
      (1 / (m : ℝ)) *
        (((m : ℝ) * Real.log 3 + (m : ℝ) * Real.log ρ +
            ((syrWindowSum x₀ m n : ℝ) - (m : ℝ)) * Real.log (1 - ρ)) / Real.log 3) =
        1 + Real.log ρ / Real.log 3 +
          ((syrWindowSum x₀ m n : ℝ) / (m : ℝ) - 1) * (Real.log (1 - ρ) / Real.log 3) := by
    field_simp [hm_pos.ne', hlog3_pos.ne']
  linarith

/-- Binary Shannon entropy `H_2(p) = -(p log p + (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

/-- Elementary pure-analytic `atanh` Taylor bounds for `0 < t < 1`:
- degree-5 lower bound: `2 (t + t^3/3 + t^5/5) ≤ log((1+t)/(1-t))`;
- degree-5 upper bound: `log((1+t)/(1-t)) ≤ 2 (t + t^3/3 + t^5/5 + t^7 / (7 (1 - t^2)))`;
- degree-3 upper bound: `log((1+t)/(1-t)) ≤ 2 (t + t^3/3 + t^5 / (5 (1 - t^2)))`. -/
private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  have hderiv_log : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
        ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u := hd1.div hd2 h1m.ne'
    have hlog := hq.log (div_pos h1p h1m).ne'
    convert hlog using 1
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
    field_simp [h1p.ne', h1m.ne', hne]
    ring
  -- Helper 1: degree-5 lower bound via monotonicity of `f1(u) = log((1+u)/(1-u)) - 2(u + u^3/3 + u^5/5)`
  have hlb : 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
    let f1 : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
    have hf1 : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt f1 (2 * u ^ 6 / (1 - u ^ 2)) u := by
      intro u hu
      have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
      have hne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
      have hp : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5))
          (2 * (1 + u ^ 2 + u ^ 4)) u := by
        have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
          convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1; ring
        have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (u ^ 4) u := by
          convert (hasDerivAt_pow 5 u).div_const (5 : ℝ) using 1; ring
        exact ((h1.add h3).add h5).const_mul 2
      convert (hderiv_log u hu).sub hp using 1
      field_simp [hne]; ring
    have hmono : MonotoneOn f1 (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hf1 u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hf1 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hf1 u hu').deriv]
          have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
          positivity)
    have h0 : f1 0 ≤ f1 t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    have hf10 : f1 0 = 0 := by simp [f1]
    dsimp only [f1] at h0 hf10
    linarith
  -- Helper 2: degree-5 upper bound
  have hub5 : Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
    let c : ℝ := 1 - t ^ 2
    have hc : 0 < c := by dsimp only [c]; nlinarith
    let f2 : ℝ → ℝ := fun x =>
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * c)) - Real.log ((1 + x) / (1 - x))
    have hf2 : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt f2 (2 * u ^ 6 * (1 / c - 1 / (1 - u ^ 2))) u := by
      intro u hu
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hp : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * c)))
          (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 / c)) u := by
        have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
          convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1; ring
        have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (u ^ 4) u := by
          convert (hasDerivAt_pow 5 u).div_const (5 : ℝ) using 1; ring
        have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / (7 * c)) (u ^ 6 / c) u := by
          convert (hasDerivAt_pow 7 u).div_const (7 * c) using 1; field_simp [hc.ne']; ring
        exact (((h1.add h3).add h5).add h7).const_mul 2
      convert hp.sub (hderiv_log u hu) using 1
      field_simp [hc.ne', hden.ne']; ring
    have hmono : MonotoneOn f2 (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hf2 u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hf2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hf2 u hu').deriv]
          have hle : c ≤ 1 - u ^ 2 := by dsimp only [c]; nlinarith [hu'.1, hu'.2]
          have hinv : 1 / (1 - u ^ 2) ≤ 1 / c := one_div_le_one_div_of_le hc hle
          exact mul_nonneg (by positivity) (by linarith))
    have h0 : f2 0 ≤ f2 t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    have hf20 : f2 0 = 0 := by simp [f2]
    dsimp only [f2, c] at h0 hf20
    linarith
  -- Helper 3: degree-3 upper bound
  have hub3 : Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
    let c : ℝ := 1 - t ^ 2
    have hc : 0 < c := by dsimp only [c]; nlinarith
    let f3 : ℝ → ℝ := fun x =>
      2 * (x + x ^ 3 / 3 + x ^ 5 / (5 * c)) - Real.log ((1 + x) / (1 - x))
    have hf3 : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt f3 (2 * u ^ 4 * (1 / c - 1 / (1 - u ^ 2))) u := by
      intro u hu
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hp : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / (5 * c)))
          (2 * (1 + u ^ 2 + u ^ 4 / c)) u := by
        have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
          convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1; ring
        have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / (5 * c)) (u ^ 4 / c) u := by
          convert (hasDerivAt_pow 5 u).div_const (5 * c) using 1; field_simp [hc.ne']; ring
        exact ((h1.add h3).add h5).const_mul 2
      convert hp.sub (hderiv_log u hu) using 1
      field_simp [hc.ne', hden.ne']; ring
    have hmono : MonotoneOn f3 (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hf3 u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hf3 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hf3 u hu').deriv]
          have hle : c ≤ 1 - u ^ 2 := by dsimp only [c]; nlinarith [hu'.1, hu'.2]
          have hinv : 1 / (1 - u ^ 2) ≤ 1 / c := one_div_le_one_div_of_le hc hle
          exact mul_nonneg (by positivity) (by linarith))
    have h0 : f3 0 ≤ f3 t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    have hf30 : f3 0 = 0 := by simp [f3]
    dsimp only [f3, c] at h0 hf30
    linarith
  exact ⟨hlb, hub5, hub3⟩

/-- **Pure-analytic strict positivity of the Cantor-concentration constant:**
`1 / 20 < 1 - H_2(log 2 / log 3)` (`0.05 < 0.05004447…`), proved purely from Gibbs'
inequality at `p₀ = 12/19` and elementary `atanh` Taylor bounds on `log(4/3)`, `log(9/8)`,
`log(19/18)`, `log(57/56)`. -/
theorem theorem_one_sub_binaryEntropy_log3_two_gt :
    (1 : ℝ) / 20 < 1 - binaryEntropy (Real.log 2 / Real.log 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set ρ₀ : ℝ := Real.log 2 / Real.log 3
  have hρ₀_pos : 0 < ρ₀ := div_pos hlog2_pos hlog3_pos
  have hρ₀_lt1 : ρ₀ < 1 := (div_lt_one hlog3_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  -- Exact multiplicative identities for `2, 3, 19/12, 19/7`
  have h43 : Real.log ((4 : ℝ) / 3) = Real.log ((1 + 1 / 7) / (1 - 1 / 7)) := by norm_num
  have h98 : Real.log ((9 : ℝ) / 8) = Real.log ((1 + 1 / 17) / (1 - 1 / 17)) := by norm_num
  have h1918 : Real.log ((19 : ℝ) / 18) = Real.log ((1 + 1 / 37) / (1 - 1 / 37)) := by norm_num
  have h5756 : Real.log ((57 : ℝ) / 56) = Real.log ((1 + 1 / 113) / (1 - 1 / 113)) := by norm_num
  have hlog2_eq : Real.log 2 = 2 * Real.log ((4 : ℝ) / 3) + Real.log ((9 : ℝ) / 8) := by
    have h2 : (2 : ℝ) = ((4 : ℝ) / 3) ^ 2 * ((9 : ℝ) / 8) := by norm_num
    conv_lhs => rw [h2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlog3_eq : Real.log 3 = 3 * Real.log ((4 : ℝ) / 3) + 2 * Real.log ((9 : ℝ) / 8) := by
    have h3 : (3 : ℝ) = ((4 : ℝ) / 3) ^ 3 * ((9 : ℝ) / 8) ^ 2 := by norm_num
    conv_lhs => rw [h3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog_p0 : Real.log ((12 : ℝ) / 19) =
      -(Real.log ((4 : ℝ) / 3) + Real.log ((9 : ℝ) / 8) + Real.log ((19 : ℝ) / 18)) := by
    have h : ((12 : ℝ) / 19) = (((4 : ℝ) / 3) * ((9 : ℝ) / 8) * ((19 : ℝ) / 18))⁻¹ := by norm_num
    rw [h, Real.log_inv, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
  have hlog_q0 : Real.log ((7 : ℝ) / 19) =
      -(Real.log 2 + Real.log ((4 : ℝ) / 3) + Real.log ((57 : ℝ) / 56)) := by
    have h : ((7 : ℝ) / 19) = ((2 : ℝ) * ((4 : ℝ) / 3) * ((57 : ℝ) / 56))⁻¹ := by norm_num
    rw [h, Real.log_inv, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
  -- Invoke the elementary atanh bounds on `1/7, 1/17, 1/37, 1/113`
  have hb7 := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 7) (by norm_num) (by norm_num)
  have hb17 := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 17) (by norm_num) (by norm_num)
  have hb37 := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 37) (by norm_num) (by norm_num)
  have hb113 := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 113) (by norm_num) (by norm_num)
  rw [← h43] at hb7
  rw [← h98] at hb17
  rw [← h1918] at hb37
  rw [← h5756] at hb113
  -- Tight rational enclosures for `log 2`, `log 3`, `log(12/19)`, `log(7/19)`
  have hl43_lb : (2876817 : ℝ) / 10000000 ≤ Real.log ((4 : ℝ) / 3) :=
    le_trans (by norm_num) hb7.1
  have hl43_ub : Real.log ((4 : ℝ) / 3) ≤ (2876821 : ℝ) / 10000000 :=
    le_trans hb7.2.1 (by norm_num)
  have hl98_lb : (1177830 : ℝ) / 10000000 ≤ Real.log ((9 : ℝ) / 8) :=
    le_trans (by norm_num) hb17.1
  have hl98_ub : Real.log ((9 : ℝ) / 8) ≤ (1177831 : ℝ) / 10000000 :=
    le_trans hb17.2.1 (by norm_num)
  have hl1918_ub : Real.log ((19 : ℝ) / 18) ≤ (540673 : ℝ) / 10000000 :=
    le_trans hb37.2.2 (by norm_num)
  have hl5756_ub : Real.log ((57 : ℝ) / 56) ≤ (177000 : ℝ) / 10000000 :=
    le_trans hb113.2.2 (by norm_num)
  have hl2_lb : (6931464 : ℝ) / 10000000 ≤ Real.log 2 := by linarith
  have hl2_ub : Real.log 2 ≤ (6931473 : ℝ) / 10000000 := by linarith
  have hl3_ub : Real.log 3 ≤ (10986125 : ℝ) / 10000000 := by linarith
  have hρ₀_lb : (630928 : ℝ) / 1000000 ≤ ρ₀ := by
    dsimp only [ρ₀]
    rw [le_div_iff₀ hlog3_pos]
    nlinarith
  have hlp0_lb : -(4595325 : ℝ) / 10000000 ≤ Real.log ((12 : ℝ) / 19) := by linarith
  have hlq0_lb : -(9985294 : ℝ) / 10000000 ≤ Real.log ((7 : ℝ) / 19) := by linarith
  -- Gibbs inequality at `p₀ = 12/19`: `ρ₀ log ρ₀ + (1 - ρ₀) log (1 - ρ₀) ≥ ρ₀ log(12/19) + (1 - ρ₀) log(7/19)`
  have hgibbs :
      ρ₀ * Real.log ((12 : ℝ) / 19) + (1 - ρ₀) * Real.log ((7 : ℝ) / 19) ≤
        ρ₀ * Real.log ρ₀ + (1 - ρ₀) * Real.log (1 - ρ₀) := by
    have h1 : Real.log (((12 : ℝ) / 19) / ρ₀) ≤ ((12 : ℝ) / 19) / ρ₀ - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (((7 : ℝ) / 19) / (1 - ρ₀)) ≤ ((7 : ℝ) / 19) / (1 - ρ₀) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith))
    rw [Real.log_div (by norm_num) hρ₀_pos.ne'] at h1
    rw [Real.log_div (by norm_num) (by linarith : 1 - ρ₀ ≠ 0)] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 hρ₀_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - ρ₀)
    have hc1 : ρ₀ * (((12 : ℝ) / 19) / ρ₀ - 1) = (12 : ℝ) / 19 - ρ₀ := by
      field_simp [hρ₀_pos.ne']
    have hc2 : (1 - ρ₀) * (((7 : ℝ) / 19) / (1 - ρ₀) - 1) = (7 : ℝ) / 19 - (1 - ρ₀) := by
      field_simp [(by linarith : 1 - ρ₀ ≠ 0)]
    linarith
  have hlin_mono :
      ((630928 : ℝ) / 1000000) * (-(4595325 : ℝ) / 10000000) +
          (1 - (630928 : ℝ) / 1000000) * (-(9985294 : ℝ) / 10000000) ≤
        ρ₀ * Real.log ((12 : ℝ) / 19) + (1 - ρ₀) * Real.log ((7 : ℝ) / 19) := by
    have h1 : ρ₀ * (-(4595325 : ℝ) / 10000000) + (1 - ρ₀) * (-(9985294 : ℝ) / 10000000) ≤
        ρ₀ * Real.log ((12 : ℝ) / 19) + (1 - ρ₀) * Real.log ((7 : ℝ) / 19) := by
      nlinarith
    have h2 : ((630928 : ℝ) / 1000000) * (-(4595325 : ℝ) / 10000000) +
          (1 - (630928 : ℝ) / 1000000) * (-(9985294 : ℝ) / 10000000) ≤
        ρ₀ * (-(4595325 : ℝ) / 10000000) + (1 - ρ₀) * (-(9985294 : ℝ) / 10000000) := by
      nlinarith
    linarith
  -- Finish `1/20 < 1 - binaryEntropy ρ₀`
  unfold binaryEntropy
  have hnum : -(19 : ℝ) / 20 * Real.log 2 < ρ₀ * Real.log ρ₀ + (1 - ρ₀) * Real.log (1 - ρ₀) := by
    have hnum_rat :
        -(19 : ℝ) / 20 * ((6931464 : ℝ) / 10000000) <
          ((630928 : ℝ) / 1000000) * (-(4595325 : ℝ) / 10000000) +
            (1 - (630928 : ℝ) / 1000000) * (-(9985294 : ℝ) / 10000000) := by norm_num
    nlinarith
  have hdiv : -(19 : ℝ) / 20 < (ρ₀ * Real.log ρ₀ + (1 - ρ₀) * Real.log (1 - ρ₀)) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  have hrew : 1 - -(ρ₀ * Real.log ρ₀ + (1 - ρ₀) * Real.log (1 - ρ₀)) / Real.log 2 =
      1 + (ρ₀ * Real.log ρ₀ + (1 - ρ₀) * Real.log (1 - ρ₀)) / Real.log 2 := by ring
  linarith

/-- Explicit closed-form finite-window error term for deterministic Cantor concentration. -/
noncomputable def cantorErr (xMin m N : ℕ) : ℝ :=
  (-Real.log (1 - Real.log 2 / Real.log 3) / Real.log 3) *
    (((m : ℝ) / ((N - m : ℕ) : ℝ)) * (Real.log 3 / Real.log 2) +
      ((N : ℝ) / ((N - m : ℕ) : ℝ)) * (1 / (3 * (xMin : ℝ) * Real.log 2)))

/-- Window-sum double-counting bound: `∑_{n ∈ [m, N)} W_m(n) ≤ m * ∑_{k < N} a_k`. -/
lemma sum_syrWindowSum_le (x₀ m N : ℕ) (_hNm : m ≤ N) :
    ∑ n ∈ Finset.Ico m N, syrWindowSum x₀ m n ≤
      m * ∑ k ∈ Finset.range N, syrExp (syrIter k x₀) := by
  unfold syrWindowSum
  rw [Finset.sum_comm]
  calc ∑ j : Fin m, ∑ n ∈ Finset.Ico m N, syrExp (syrIter (n - 1 - j.1) x₀)
      ≤ ∑ _j : Fin m, ∑ k ∈ Finset.range N, syrExp (syrIter k x₀) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hinj : Set.InjOn (fun n : ℕ => n - 1 - j.1) (Finset.Ico m N : Set ℕ) := by
          intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
          dsimp only at heq
          have hj := j.2
          omega
        have hsub : (Finset.Ico m N).image (fun n : ℕ => n - 1 - j.1) ⊆ Finset.range N := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
          rw [Finset.mem_Ico] at hn
          rw [Finset.mem_range]
          omega
        calc ∑ n ∈ Finset.Ico m N, syrExp (syrIter (n - 1 - j.1) x₀)
            = ∑ k ∈ (Finset.Ico m N).image (fun n : ℕ => n - 1 - j.1), syrExp (syrIter k x₀) :=
              (Finset.sum_image (f := fun k => syrExp (syrIter k x₀))
                (fun a ha b hb h => hinj ha hb h)).symm
          _ ≤ ∑ k ∈ Finset.range N, syrExp (syrIter k x₀) :=
              Finset.sum_le_sum_of_subset hsub
    _ = m * ∑ k ∈ Finset.range N, syrExp (syrIter k x₀) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Climbing-segment valuation average bound: if `x₀ ≤ syrIter N x₀` and `xMin ≤ syrIter k x₀`
for all `k < N` (`1 ≤ xMin`), then
`(∑_{k < N} a_k) / N ≤ log 3 / log 2 + 1 / (3 * xMin * log 2)`. -/
lemma climbing_segment_avg_val_le (x₀ xMin N : ℕ) (hx₀ : x₀ % 2 = 1) (hxMin : 1 ≤ xMin)
    (hN : 1 ≤ N) (hclimb : x₀ ≤ syrIter N x₀)
    (hfloor : ∀ k < N, xMin ≤ syrIter k x₀) :
    ((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ) / (N : ℝ) ≤
      Real.log 3 / Real.log 2 + 1 / (3 * (xMin : ℝ) * Real.log 2) := by
  have hxMin_pos : (0 : ℝ) < (xMin : ℝ) := by exact_mod_cast hxMin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  -- Telescoping product inequality: `2^(∑_{k<N} a_k) * syrIter N x₀ ≤ (3 + 1 / xMin)^N * x₀`
  have hprod : ∀ K : ℕ, K ≤ N →
      (2 : ℝ) ^ (∑ k ∈ Finset.range K, syrExp (syrIter k x₀)) * (syrIter K x₀ : ℝ) ≤
        (3 + 1 / (xMin : ℝ)) ^ K * (x₀ : ℝ) := by
    intro K hKN
    induction K with
    | zero => simp [syrIter]
    | succ K ih =>
      have hK_lt : K < N := by omega
      have hIH := ih (by omega)
      have hstep_nat := syrStep_factor (syrIter K x₀)
      rw [← syrIter_succ_right K x₀] at hstep_nat
      have hstep_r : (2 : ℝ) ^ syrExp (syrIter K x₀) * (syrIter (K + 1) x₀ : ℝ) =
          3 * (syrIter K x₀ : ℝ) + 1 := by exact_mod_cast hstep_nat
      have hflK : (xMin : ℝ) ≤ (syrIter K x₀ : ℝ) := by exact_mod_cast hfloor K hK_lt
      have hstep_le : (2 : ℝ) ^ syrExp (syrIter K x₀) * (syrIter (K + 1) x₀ : ℝ) ≤
          (3 + 1 / (xMin : ℝ)) * (syrIter K x₀ : ℝ) := by
        rw [hstep_r]
        have h1 : (1 : ℝ) ≤ (syrIter K x₀ : ℝ) / (xMin : ℝ) := (one_le_div hxMin_pos).mpr hflK
        have h2 : (3 + 1 / (xMin : ℝ)) * (syrIter K x₀ : ℝ) =
            3 * (syrIter K x₀ : ℝ) + (syrIter K x₀ : ℝ) / (xMin : ℝ) := by ring
        linarith
      rw [Finset.sum_range_succ, pow_add, pow_succ']
      calc (2 : ℝ) ^ (∑ k ∈ Finset.range K, syrExp (syrIter k x₀)) *
              (2 : ℝ) ^ syrExp (syrIter K x₀) * (syrIter (K + 1) x₀ : ℝ)
          = (2 : ℝ) ^ (∑ k ∈ Finset.range K, syrExp (syrIter k x₀)) *
              ((2 : ℝ) ^ syrExp (syrIter K x₀) * (syrIter (K + 1) x₀ : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (∑ k ∈ Finset.range K, syrExp (syrIter k x₀)) *
              ((3 + 1 / (xMin : ℝ)) * (syrIter K x₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep_le (by positivity)
        _ = (3 + 1 / (xMin : ℝ)) *
              ((2 : ℝ) ^ (∑ k ∈ Finset.range K, syrExp (syrIter k x₀)) * (syrIter K x₀ : ℝ)) := by ring
        _ ≤ (3 + 1 / (xMin : ℝ)) * ((3 + 1 / (xMin : ℝ)) ^ K * (x₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hIH (by positivity)
        _ = (3 + 1 / (xMin : ℝ)) * (3 + 1 / (xMin : ℝ)) ^ K * (x₀ : ℝ) := by ring
  have hN_ineq := hprod N le_rfl
  have hclimb_r : (x₀ : ℝ) ≤ (syrIter N x₀ : ℝ) := by exact_mod_cast hclimb
  have hpow_le : (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp (syrIter k x₀)) ≤
      (3 + 1 / (xMin : ℝ)) ^ N := by
    have hmul : (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp (syrIter k x₀)) * (x₀ : ℝ) ≤
        (3 + 1 / (xMin : ℝ)) ^ N * (x₀ : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hclimb_r (by positivity)) hN_ineq
    exact le_of_mul_le_mul_right hmul hx₀_pos
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog_3add : Real.log (3 + 1 / (xMin : ℝ)) ≤ Real.log 3 + 1 / (3 * (xMin : ℝ)) := by
    have hrew : 3 + 1 / (xMin : ℝ) = 3 * (1 + 1 / (3 * (xMin : ℝ))) := by
      field_simp [hxMin_pos.ne']
    rw [hrew, Real.log_mul (by norm_num) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (xMin : ℝ)))
    linarith
  have hS_le : ((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ) * Real.log 2 ≤
      (N : ℝ) * (Real.log 3 + 1 / (3 * (xMin : ℝ))) :=
    le_trans hlog (mul_le_mul_of_nonneg_left hlog_3add (Nat.cast_nonneg N))
  rw [div_le_iff₀ hN_pos]
  have hdiv2 : ((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ) ≤
      (N : ℝ) * (Real.log 3 + 1 / (3 * (xMin : ℝ))) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hS_le
  have hrew2 : (N : ℝ) * (Real.log 3 + 1 / (3 * (xMin : ℝ))) / Real.log 2 =
      (Real.log 3 / Real.log 2 + 1 / (3 * (xMin : ℝ) * Real.log 2)) * (N : ℝ) := by
    field_simp [hlog2_pos.ne', hxMin_pos.ne']
  linarith

/-- **Pillar 1, Headline Theorem 3 (`theorem_deterministic_divergent_cantor_concentration`):**
Zero-ergodicity 4-line deterministic Cantor-core concentration on EVERY climbing odd `3x + 1`
orbit segment `x₀ ≤ syrIter N x₀` (`1 ≤ m < N`, `1 ≤ xMin ≤ syrIter k x₀` for all `k < N`):
1. `(1 / (N - m)) ∑_{n=m}^{N-1} (1 / m) * (log (syrDensity 3 (log 2 / log 3) m (syrIter n x₀)) / log 3) ≥ 1 - binaryEntropy (log 2 / log 3) - cantorErr xMin m N`;
2. `1 / 20 < 1 - binaryEntropy (log 2 / log 3)` (strict positive drift constant `> 0.05`). -/
theorem theorem_deterministic_divergent_cantor_concentration
    (x₀ xMin m N : ℕ) (hx₀ : x₀ % 2 = 1) (hxMin : 1 ≤ xMin) (hm : 1 ≤ m) (hmN : m < N)
    (hclimb : x₀ ≤ syrIter N x₀) (hfloor : ∀ k < N, xMin ≤ syrIter k x₀) :
    1 - binaryEntropy (Real.log 2 / Real.log 3) - cantorErr xMin m N ≤
      (1 / ((N - m : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Ico m N,
          (1 / (m : ℝ)) *
            (Real.log (syrDensity 3 (Real.log 2 / Real.log 3) m
              ((syrIter n x₀ : ℕ) : ZMod (3 ^ m))) / Real.log 3) ∧
    (1 : ℝ) / 20 < 1 - binaryEntropy (Real.log 2 / Real.log 3) := by
  set ρ₀ : ℝ := Real.log 2 / Real.log 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hρ₀_pos : 0 < ρ₀ := div_pos hlog2_pos hlog3_pos
  have hρ₀_lt1 : ρ₀ < 1 := (div_lt_one hlog3_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - m)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog1m_neg : Real.log (1 - ρ₀) / Real.log 3 < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hlog3_pos
  -- Step 1: Sum the single-word lower bound over `n ∈ [m, N)`
  have hsum_lb :
      ∑ n ∈ Finset.Ico m N,
        (1 + Real.log ρ₀ / Real.log 3 +
          ((syrWindowSum x₀ m n : ℝ) / (m : ℝ) - 1) * (Real.log (1 - ρ₀) / Real.log 3)) ≤
      ∑ n ∈ Finset.Ico m N,
        (1 / (m : ℝ)) *
          (Real.log (syrDensity 3 ρ₀ m ((syrIter n x₀ : ℕ) : ZMod (3 ^ m))) / Real.log 3) := by
    refine Finset.sum_le_sum fun n hn => ?_
    exact (theorem_syrDensity_local_window_lower_bound x₀ hx₀ hρ₀_pos hρ₀_lt1 m n
      (Finset.mem_Ico.mp hn).1).2.2 hm
  -- Step 2: Average over `N - m` terms
  have hcard : (Finset.Ico m N).card = N - m := Nat.card_Ico m N
  have havg_lhs :
      (1 / ((N - m : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Ico m N,
          (1 + Real.log ρ₀ / Real.log 3 +
            ((syrWindowSum x₀ m n : ℝ) / (m : ℝ) - 1) * (Real.log (1 - ρ₀) / Real.log 3)) =
      1 + Real.log ρ₀ / Real.log 3 +
        (((∑ n ∈ Finset.Ico m N, syrWindowSum x₀ m n : ℕ) : ℝ) / (((N - m : ℕ) : ℝ) * (m : ℝ)) - 1) *
          (Real.log (1 - ρ₀) / Real.log 3) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, ← Nat.cast_sum]
    field_simp [hNm_pos.ne', hm_pos.ne']
  -- Step 3: Upper bound the averaged window sum via double counting + climbing bound
  have hW_nat := sum_syrWindowSum_le x₀ m N hmN.le
  have hW_r : ((∑ n ∈ Finset.Ico m N, syrWindowSum x₀ m n : ℕ) : ℝ) ≤
      (m : ℝ) * ((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ) := by exact_mod_cast hW_nat
  have hclimb_avg := climbing_segment_avg_val_le x₀ xMin N hx₀ hxMin (by omega) hclimb hfloor
  have havgW_le :
      ((∑ n ∈ Finset.Ico m N, syrWindowSum x₀ m n : ℕ) : ℝ) / (((N - m : ℕ) : ℝ) * (m : ℝ)) ≤
        Real.log 3 / Real.log 2 +
          (((m : ℝ) / ((N - m : ℕ) : ℝ)) * (Real.log 3 / Real.log 2) +
            ((N : ℝ) / ((N - m : ℕ) : ℝ)) * (1 / (3 * (xMin : ℝ) * Real.log 2))) := by
    have hstep1 :
        ((∑ n ∈ Finset.Ico m N, syrWindowSum x₀ m n : ℕ) : ℝ) / (((N - m : ℕ) : ℝ) * (m : ℝ)) ≤
          ((N : ℝ) / ((N - m : ℕ) : ℝ)) *
            (((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ) / (N : ℝ)) := by
      have hr : ((N : ℝ) / ((N - m : ℕ) : ℝ)) *
            (((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ) / (N : ℝ)) =
          ((m : ℝ) * ((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ)) /
            (((N - m : ℕ) : ℝ) * (m : ℝ)) := by
        field_simp [hNm_pos.ne', hm_pos.ne', hN_pos.ne']
      rw [hr]
      exact div_le_div_of_nonneg_right hW_r (by positivity)
    have hstep2 :
        ((N : ℝ) / ((N - m : ℕ) : ℝ)) *
            (((∑ k ∈ Finset.range N, syrExp (syrIter k x₀) : ℕ) : ℝ) / (N : ℝ)) ≤
          ((N : ℝ) / ((N - m : ℕ) : ℝ)) *
            (Real.log 3 / Real.log 2 + 1 / (3 * (xMin : ℝ) * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hclimb_avg (by positivity)
    have hN_split : (N : ℝ) = ((N - m : ℕ) : ℝ) + (m : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hmN.le).symm
    have hstep3 :
        ((N : ℝ) / ((N - m : ℕ) : ℝ)) *
            (Real.log 3 / Real.log 2 + 1 / (3 * (xMin : ℝ) * Real.log 2)) =
          Real.log 3 / Real.log 2 +
            (((m : ℝ) / ((N - m : ℕ) : ℝ)) * (Real.log 3 / Real.log 2) +
              ((N : ℝ) / ((N - m : ℕ) : ℝ)) * (1 / (3 * (xMin : ℝ) * Real.log 2))) := by
      have hdivN : (N : ℝ) / ((N - m : ℕ) : ℝ) = 1 + (m : ℝ) / ((N - m : ℕ) : ℝ) := by
        rw [hN_split, add_div, div_self hNm_pos.ne']
      rw [mul_add, hdivN]
      ring
    linarith
  -- Step 4: Algebraic identity `1 + log ρ₀ / log 3 + (log 3 / log 2 - 1) * (log(1 - ρ₀) / log 3) = 1 - H_2(ρ₀)`
  have hident :
      1 + Real.log ρ₀ / Real.log 3 +
          (Real.log 3 / Real.log 2 - 1) * (Real.log (1 - ρ₀) / Real.log 3) =
        1 - binaryEntropy ρ₀ := by
    unfold binaryEntropy
    dsimp only [ρ₀]
    field_simp [hlog2_pos.ne', hlog3_pos.ne']
    ring
  have hmul_neg := mul_le_mul_of_nonpos_right (sub_le_sub_right havgW_le 1) hlog1m_neg.le
  have havg_le := mul_le_mul_of_nonneg_left hsum_lb (one_div_nonneg.mpr hNm_pos.le)
  rw [havg_lhs] at havg_le
  refine ⟨?_, theorem_one_sub_binaryEntropy_log3_two_gt⟩
  unfold cantorErr
  have hfinal :
      1 - binaryEntropy ρ₀ -
        (-Real.log (1 - ρ₀) / Real.log 3) *
          (((m : ℝ) / ((N - m : ℕ) : ℝ)) * (Real.log 3 / Real.log 2) +
            ((N : ℝ) / ((N - m : ℕ) : ℝ)) * (1 / (3 * (xMin : ℝ) * Real.log 2))) =
      1 + Real.log ρ₀ / Real.log 3 +
        (Real.log 3 / Real.log 2 +
          (((m : ℝ) / ((N - m : ℕ) : ℝ)) * (Real.log 3 / Real.log 2) +
            ((N : ℝ) / ((N - m : ℕ) : ℝ)) * (1 / (3 * (xMin : ℝ) * Real.log 2))) - 1) *
          (Real.log (1 - ρ₀) / Real.log 3) := by
    rw [← hident]; ring
  linarith

/-- High-density `3`-adic Cantor core `C_m(η) = {y ∈ ZMod (3^m) : 3^{η m} ≤ h_m^{(3, log_3 2)}(y)}`. -/
noncomputable def cantorCore (m : ℕ) (η : ℝ) : Finset (ZMod (3 ^ m)) :=
  Finset.univ.filter fun y =>
    (3 : ℝ) ^ (η * (m : ℝ)) ≤ syrDensity 3 (Real.log 2 / Real.log 3) m y

/-- **Pillar 1, Corollary (`corollary_cantor_core_thinning_and_positive_dwell`):**
Exact exponential Cantor-core thinning + reverse-Markov positive-dwell corollary:
1. *(Exponential Thinning):* `|C_m(η)| / 3^m ≤ 3^{-(η m)}` for EVERY `m : ℕ` and `η : ℝ`;
2. *(Reverse-Markov Positive Dwell):* along EVERY climbing odd `3x + 1` orbit segment
   `x₀ ≤ syrIter N x₀` (`1 ≤ m < N`, `1 ≤ xMin ≤ syrIter k x₀` for `k < N`) and EVERY `η < 1`,
   the dwell fraction in `C_m(η)` satisfies
   `(1 - H_2(log_3 2) - cantorErr xMin m N - η) / (1 - η) ≤ |{n ∈ [m, N) : syrIter n x₀ mod 3^m ∈ C_m(η)}| / (N - m)`. -/
theorem corollary_cantor_core_thinning_and_positive_dwell
    (x₀ xMin m N : ℕ) (hx₀ : x₀ % 2 = 1) (hxMin : 1 ≤ xMin) (hm : 1 ≤ m) (hmN : m < N)
    (hclimb : x₀ ≤ syrIter N x₀) (hfloor : ∀ k < N, xMin ≤ syrIter k x₀)
    {η : ℝ} (hη : η < 1) :
    ((cantorCore m η).card : ℝ) / (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (-(η * (m : ℝ))) ∧
    (1 - binaryEntropy (Real.log 2 / Real.log 3) - cantorErr xMin m N - η) / (1 - η) ≤
      (((Finset.Ico m N).filter
          (fun n => ((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) ∈ cantorCore m η)).card : ℝ) /
        ((N - m : ℕ) : ℝ) := by
  set ρ₀ : ℝ := Real.log 2 / Real.log 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hρ₀_pos : 0 < ρ₀ := div_pos hlog2_pos hlog3_pos
  have hρ₀_lt1 : ρ₀ < 1 := (div_lt_one hlog3_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - m)
  -- Part 1: Markov exponential thinning of `cantorCore m η`
  have hthin : ((cantorCore m η).card : ℝ) / (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (-(η * (m : ℝ))) := by
    have hsum_dens : ∑ y : ZMod (3 ^ m), syrDensity 3 ρ₀ m y = (3 : ℝ) ^ m := by
      unfold syrDensity
      rw [← Finset.mul_sum, sum_syrDistBiased_eq_one 3 hρ₀_pos hρ₀_lt1 m, mul_one]
      norm_num
    have hmarkov :
        ((cantorCore m η).card : ℝ) * (3 : ℝ) ^ (η * (m : ℝ)) ≤ (3 : ℝ) ^ m := by
      calc ((cantorCore m η).card : ℝ) * (3 : ℝ) ^ (η * (m : ℝ))
          = ∑ _y ∈ cantorCore m η, (3 : ℝ) ^ (η * (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ cantorCore m η, syrDensity 3 ρ₀ m y :=
            Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
        _ ≤ ∑ y : ZMod (3 ^ m), syrDensity 3 ρ₀ m y :=
            Finset.sum_le_univ_sum_of_nonneg fun y =>
              mul_nonneg (by positivity) (syrDistBiased_nonneg 3 hρ₀_pos hρ₀_lt1 m y)
        _ = (3 : ℝ) ^ m := hsum_dens
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have h3η_pos : (0 : ℝ) < (3 : ℝ) ^ (η * (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ h3m_pos, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        mul_comm, ← div_eq_mul_inv, le_div_iff₀ h3η_pos]
    exact hmarkov
  -- Part 2: Reverse-Markov positive dwell
  have hdwell :
      (1 - binaryEntropy ρ₀ - cantorErr xMin m N - η) / (1 - η) ≤
        (((Finset.Ico m N).filter
            (fun n => ((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) ∈ cantorCore m η)).card : ℝ) /
          ((N - m : ℕ) : ℝ) := by
    have hconc := (theorem_deterministic_divergent_cantor_concentration
      x₀ xMin m N hx₀ hxMin hm hmN hclimb hfloor).1
    set score : ℕ → ℝ := fun n =>
      (1 / (m : ℝ)) *
        (Real.log (syrDensity 3 ρ₀ m ((syrIter n x₀ : ℕ) : ZMod (3 ^ m))) / Real.log 3)
    set hit := (Finset.Ico m N).filter
      (fun n => ((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) ∈ cantorCore m η)
    set miss := (Finset.Ico m N).filter
      (fun n => ¬ (((syrIter n x₀ : ℕ) : ZMod (3 ^ m)) ∈ cantorCore m η))
    -- Every score is ≤ 1 because `syrDistBiased ≤ 1` implies `syrDensity ≤ 3^m`
    have hscore_le1 : ∀ n ∈ Finset.Ico m N, score n ≤ 1 := by
      intro n hn
      have hpos := (theorem_syrDensity_local_window_lower_bound x₀ hx₀ hρ₀_pos hρ₀_lt1 m n
        (Finset.mem_Ico.mp hn).1).2.1
      set y : ZMod (3 ^ m) := ((syrIter n x₀ : ℕ) : ZMod (3 ^ m))
      have hp_le1 : syrDistBiased 3 ρ₀ m y ≤ 1 := by
        rw [← sum_syrDistBiased_eq_one 3 hρ₀_pos hρ₀_lt1 m]
        exact Finset.single_le_sum (fun z _ => syrDistBiased_nonneg 3 hρ₀_pos hρ₀_lt1 m z)
          (Finset.mem_univ y)
      have hdens_le : syrDensity 3 ρ₀ m y ≤ (3 : ℝ) ^ m := by
        unfold syrDensity; push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m]
      have hlog_le : Real.log (syrDensity 3 ρ₀ m y) ≤ (m : ℝ) * Real.log 3 := by
        simpa [Real.log_pow] using Real.log_le_log hpos hdens_le
      dsimp only [score]
      have hdiv : Real.log (syrDensity 3 ρ₀ m y) / Real.log 3 ≤ (m : ℝ) :=
        (div_le_iff₀ hlog3_pos).mpr hlog_le
      have hmul := mul_le_mul_of_nonneg_left hdiv (one_div_nonneg.mpr hm_pos.le)
      rwa [one_div_mul_cancel hm_pos.ne'] at hmul
    -- Outside `cantorCore m η`, `score n ≤ η`
    have hscore_miss : ∀ n ∈ miss, score n ≤ η := by
      intro n hn
      have hmem := (Finset.mem_filter.mp hn).1
      have hnot := (Finset.mem_filter.mp hn).2
      have hpos := (theorem_syrDensity_local_window_lower_bound x₀ hx₀ hρ₀_pos hρ₀_lt1 m n
        (Finset.mem_Ico.mp hmem).1).2.1
      set y : ZMod (3 ^ m) := ((syrIter n x₀ : ℕ) : ZMod (3 ^ m))
      have hlt : syrDensity 3 ρ₀ m y < (3 : ℝ) ^ (η * (m : ℝ)) := by
        by_contra hge
        push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
      have hlog_le : Real.log (syrDensity 3 ρ₀ m y) ≤ η * (m : ℝ) * Real.log 3 := by
        have := Real.log_le_log hpos hlt.le
        rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at this
      dsimp only [score]
      have hdiv : Real.log (syrDensity 3 ρ₀ m y) / Real.log 3 ≤ η * (m : ℝ) :=
        (div_le_iff₀ hlog3_pos).mpr hlog_le
      have hmul := mul_le_mul_of_nonneg_left hdiv (one_div_nonneg.mpr hm_pos.le)
      have hr : (1 / (m : ℝ)) * (η * (m : ℝ)) = η := by field_simp [hm_pos.ne']
      linarith
    have hsplit : ∑ n ∈ Finset.Ico m N, score n =
        (∑ n ∈ hit, score n) + ∑ n ∈ miss, score n :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Ico m N) _ score).symm
    have hcard_split : hit.card + miss.card = N - m := by
      rw [Finset.card_filter_add_card_filter_not, Nat.card_Ico]
    have hsum_ub : ∑ n ∈ Finset.Ico m N, score n ≤ (hit.card : ℝ) * 1 + (miss.card : ℝ) * η := by
      rw [hsplit]
      refine add_le_add ?_ ?_
      · calc ∑ n ∈ hit, score n ≤ ∑ _n ∈ hit, (1 : ℝ) :=
              Finset.sum_le_sum fun n hn => hscore_le1 n (Finset.mem_filter.mp hn).1
          _ = (hit.card : ℝ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
      · calc ∑ n ∈ miss, score n ≤ ∑ _n ∈ miss, η :=
              Finset.sum_le_sum fun n hn => hscore_miss n hn
          _ = (miss.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (hit.card : ℝ) + (miss.card : ℝ) = ((N - m : ℕ) : ℝ) := by
      exact_mod_cast hcard_split
    have havg_ub :
        (1 / ((N - m : ℕ) : ℝ)) * ∑ n ∈ Finset.Ico m N, score n ≤
          η + (1 - η) * ((hit.card : ℝ) / ((N - m : ℕ) : ℝ)) := by
      have hm1 := mul_le_mul_of_nonneg_left hsum_ub (one_div_nonneg.mpr hNm_pos.le)
      have hmiss_eq : (miss.card : ℝ) = ((N - m : ℕ) : ℝ) - (hit.card : ℝ) := by linarith
      rw [hmiss_eq] at hm1
      have hrew : (1 / ((N - m : ℕ) : ℝ)) *
          ((hit.card : ℝ) * 1 + (((N - m : ℕ) : ℝ) - (hit.card : ℝ)) * η) =
          η + (1 - η) * ((hit.card : ℝ) / ((N - m : ℕ) : ℝ)) := by
        field_simp [hNm_pos.ne']; ring
      linarith
    have h1η_pos : 0 < 1 - η := by linarith
    rw [div_le_iff₀ h1η_pos]
    linarith
  exact ⟨hthin, hdwell⟩

end Pillar1CantorConcentration

/-! ============================================================================================
## PILLAR 2: Pair-Correlation Cauchy–Schwarz Dominance, Exact Pair Recursion,
## `Δ_waste(s) = 0 ↔ s = 2` Miracle, & Unconditional `(4/9) E_∞` Residue Lower Bound Bridge
============================================================================================ -/

section Pillar2PairCorrAndResidue

/-- Level-`m` affine pair correlation `F_m^{(q, ρ)}(a, b) = q^m ∑_y p_m(y) p_m(a y + b)`. -/
noncomputable def syrPairCorr (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ)
    (a b : ZMod (q ^ m)) : ℝ :=
  (q : ℝ) ^ m * ∑ y : ZMod (q ^ m),
    syrDistBiased q ρ m y * syrDistBiased q ρ m (a * y + b)

lemma syrPairCorr_one_zero (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) :
    syrPairCorr q ρ m 1 0 = syrL2Sq q ρ m := by
  unfold syrPairCorr syrL2Sq
  simp [sq]

lemma syrPairCorr_eq_syrAffineCorr (q : ℕ) [NeZero q] (ρ : ℝ) (m r : ℕ) :
    syrPairCorr q ρ m ((2 : ZMod (q ^ m)) ^ (r * ordTwo q)) (tShift q r : ZMod (q ^ m)) =
      syrAffineCorr q ρ m r := rfl

/-- **Pillar 2, Theorem 1 (`theorem_pair_corr_cauchy_schwarz`):**
Universal 1-line Cauchy–Schwarz dominance for EVERY `q ≥ 1`, `ρ ∈ (0, 1)`, `m : ℕ`, every unit
`a : (ZMod (q^m))ˣ`, and every `b : ZMod (q^m)`:
`0 ≤ syrPairCorr q ρ m a b ≤ syrL2Sq q ρ m`. -/
theorem theorem_pair_corr_cauchy_schwarz (q : ℕ) [NeZero q] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) (a : (ZMod (q ^ m))ˣ) (b : ZMod (q ^ m)) :
    0 ≤ syrPairCorr q ρ m (a : ZMod (q ^ m)) b ∧
    syrPairCorr q ρ m (a : ZMod (q ^ m)) b ≤ syrL2Sq q ρ m := by
  refine ⟨?_, ?_⟩
  · unfold syrPairCorr
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ =>
        mul_nonneg (syrDistBiased_nonneg q hρ0 hρ1 m y) (syrDistBiased_nonneg q hρ0 hρ1 m _))
  · unfold syrPairCorr syrL2Sq
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let T : ZMod (q ^ m) → ZMod (q ^ m) := fun y => (a : ZMod (q ^ m)) * y + b
    have hT_bij : Function.Bijective T := by
      refine (Finite.injective_iff_bijective).mp fun y₁ y₂ h => ?_
      have h1 : (a : ZMod (q ^ m)) * y₁ = (a : ZMod (q ^ m)) * y₂ := add_right_cancel h
      have h2 := congrArg (fun z : ZMod (q ^ m) => ((a⁻¹ : (ZMod (q ^ m))ˣ) : ZMod (q ^ m)) * z) h1
      simpa [← mul_assoc] using h2
    have hsumT : ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m (T y)) ^ 2 =
        ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m y) ^ 2 :=
      Fintype.sum_bijective T hT_bij _ _ (fun _ => rfl)
    have h2ab : ∀ y : ZMod (q ^ m),
        2 * (syrDistBiased q ρ m y * syrDistBiased q ρ m (T y)) ≤
          (syrDistBiased q ρ m y) ^ 2 + (syrDistBiased q ρ m (T y)) ^ 2 := fun y => by
      nlinarith [sq_nonneg (syrDistBiased q ρ m y - syrDistBiased q ρ m (T y))]
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h2ab y
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsumT] at hsum
    linarith

/-- Diagonal `L^2` multiplier `α(q, s) = q / (2 s - 1)` for `ρ = 1 / s`. -/
noncomputable def pairAlpha (q : ℕ) (s : ℝ) : ℝ :=
  (q : ℝ) / (2 * s - 1)

/-- Off-diagonal pair-correlation excess `E_{m+1}(q, s) = 2 α(q, s) ∑_{k ≥ 1} (1 - 1/s)^{k d} F_m(2^{k d}, t_k)`. -/
noncomputable def pairExcess (q : ℕ) [NeZero q] (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
      2 * pairAlpha q s *
        ∑' k : ℕ,
          (1 - 1 / s) ^ ((k + 1) * ordTwo q) *
            syrPairCorr q (1 / s) m
              ((2 : ZMod (q ^ m)) ^ ((k + 1) * ordTwo q))
              (tShift q (k + 1) : ZMod (q ^ m))

lemma pairExcess_nonneg (q : ℕ) [NeZero q] {s : ℝ} (hs : 1 < s) (m : ℕ) :
    0 ≤ pairExcess q s m := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    unfold pairExcess pairAlpha
    have hs_pos : 0 < s := by linarith
    have hρ0 : 0 < 1 / s := by positivity
    have hρ1 : 1 / s < 1 := (div_lt_one hs_pos).mpr hs
    refine mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg q) (by linarith))) ?_
    exact tsum_nonneg fun k =>
      mul_nonneg (pow_nonneg (by linarith) _)
        (syrAffineCorr_nonneg q hρ0 hρ1 m (k + 1))

/-- **Pillar 2, Theorem 2 (`theorem_pair_corr_recursion`):**
Exact Pair-Correlation Recursion `K_{m+1} = α(q, s) * K_m + E_{m+1}` for every odd `q ≥ 3`,
`s > 1`, and `m : ℕ`. -/
theorem theorem_pair_corr_recursion {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {s : ℝ} (hs : 1 < s) (m : ℕ) :
    syrL2Sq q (1 / s) (m + 1) =
      pairAlpha q s * syrL2Sq q (1 / s) m + pairExcess q s (m + 1) := by
  have hs_pos : 0 < s := by linarith
  have hρ0 : 0 < 1 / s := by positivity
  have hρ1 : 1 / s < 1 := (div_lt_one hs_pos).mpr hs
  have hrec := (lemma_syrL2Sq_cyclic_recurrence hq hq3 hρ0 hρ1 m).2
  have hα_eq : (q : ℝ) * (1 / s) / (2 - 1 / s) = pairAlpha q s := by
    unfold pairAlpha
    have h2s : 2 * s - 1 ≠ 0 := by linarith
    field_simp [hs_pos.ne', h2s]
  rw [hrec, hα_eq]
  congr 1
  unfold pairExcess
  simp_rw [← syrPairCorr_eq_syrAffineCorr, mul_assoc, tsum_mul_left]
  ring

/-- `c_q`-injectivity sparsity waste `Δ_waste(s) = s log 2 - (s log s - (s - 1) log (s - 1))`. -/
noncomputable def deltaWaste (s : ℝ) : ℝ :=
  s * Real.log 2 - syrEnt s

/-- **Pillar 2, Theorem 3 (`theorem_delta_waste_zero_iff_two`):**
The unique `s = 2` `c_q`-density miracle (Wave 255D Thm 1B(1)):
for ALL real `s > 1`, `0 ≤ deltaWaste s` AND `deltaWaste s = 0 ↔ s = 2`
(strictly positive for every `s ≠ 2`). -/
theorem theorem_delta_waste_zero_iff_two {s : ℝ} (hs : 1 < s) :
    0 ≤ deltaWaste s ∧ (deltaWaste s = 0 ↔ s = 2) := by
  have hval2 : deltaWaste 2 = 0 := by
    unfold deltaWaste syrEnt; norm_num
  have hderiv : ∀ x : ℝ, 1 < x →
      HasDerivAt deltaWaste (Real.log 2 - Real.log (x / (x - 1))) x := fun x hx => by
    have hd1 : HasDerivAt (fun y : ℝ => y * Real.log 2) (Real.log 2) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log 2)
    exact hd1.sub (hasDerivAt_syrEnt hx)
  have hanti : StrictAntiOn deltaWaste (Set.Ioc 1 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 1 2)
      (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => ?_)
    rw [interior_Ioc] at hx
    rw [(hderiv x hx.1).deriv]
    have hgt : (2 : ℝ) < x / (x - 1) := (lt_div_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.2])
    have hlog : Real.log 2 < Real.log (x / (x - 1)) := Real.log_lt_log (by norm_num) hgt
    linarith
  have hmono : StrictMonoOn deltaWaste (Set.Ici 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 2)
      (fun x hx => (hderiv x (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt)
      (fun x hx => ?_)
    rw [interior_Ici] at hx
    have hx2 : (2 : ℝ) < x := hx
    rw [(hderiv x (by linarith)).deriv]
    have hlt : x / (x - 1) < (2 : ℝ) := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hlog : Real.log (x / (x - 1)) < Real.log 2 :=
      Real.log_lt_log (div_pos (by linarith) (by linarith)) hlt
    linarith
  rcases lt_trichotomy s 2 with hlt | rfl | hgt
  · have hpos : 0 < deltaWaste s := by
      rw [← hval2]
      exact hanti ⟨hs, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    exact ⟨hpos.le, ⟨fun h => absurd h hpos.ne', fun h => absurd h hlt.ne⟩⟩
  · exact ⟨hval2.ge, ⟨fun _ => rfl, fun _ => hval2⟩⟩
  · have hpos : 0 < deltaWaste s := by
      rw [← hval2]
      exact hmono (Set.mem_Ici.mpr le_rfl) hgt.le hgt
    exact ⟨hpos.le, ⟨fun h => absurd h hpos.ne', fun h => absurd h hgt.ne'⟩⟩

/-- Pointwise-domination lower bound on `pairExcess 3 s (m + 1)` from `pairExcess 3 2 (m + 1)`
for every `s > 2` and `m : ℕ`. -/
lemma pairExcess_three_ge_critical {s : ℝ} (hs : 2 < s) (m : ℕ) :
    pairAlpha 3 s * (2 / s) ^ (2 * m) * pairExcess 3 2 (m + 1) ≤ pairExcess 3 s (m + 1) := by
  have hs_pos : 0 < s := by linarith
  have hρ_pos : 0 < 1 / s := by positivity
  have hρ_lt1 : 1 / s < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have hα_pos : 0 < pairAlpha 3 s := div_pos (by norm_num) (by linarith)
  have hα2 : pairAlpha 3 2 = 1 := by unfold pairAlpha; norm_num
  have hcorr_le : ∀ k : ℕ,
      (2 / s) ^ (2 * m) *
          syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
            (tShift 3 (k + 1) : ZMod (3 ^ m)) ≤
        syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
          (tShift 3 (k + 1) : ZMod (3 ^ m)) := by
    intro k
    have hdom_pair :
        syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
            (tShift 3 (k + 1) : ZMod (3 ^ m)) ≤
          (s / 2) ^ (2 * m) *
            syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
              (tShift 3 (k + 1) : ZMod (3 ^ m)) := by
      unfold syrPairCorr
      have hsum :
          ∑ y : ZMod (3 ^ m),
              syrDistBiased 3 (1 / 2) m y *
                syrDistBiased 3 (1 / 2) m
                  ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3) * y + (tShift 3 (k + 1) : ZMod (3 ^ m))) ≤
            (s / 2) ^ (2 * m) *
              ∑ y : ZMod (3 ^ m),
                syrDistBiased 3 (1 / s) m y *
                  syrDistBiased 3 (1 / s) m
                    ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3) * y + (tShift 3 (k + 1) : ZMod (3 ^ m))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have h1 := (theorem_pointwise_domination 3 (by norm_num : (1 : ℝ) < 2) hs m y).1
        have h2 := (theorem_pointwise_domination 3 (by norm_num : (1 : ℝ) < 2) hs m
          ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3) * y + (tShift 3 (k + 1) : ZMod (3 ^ m)))).1
        have hmul := mul_le_mul h1 h2 (syrDistBiased_nonneg 3 (by norm_num) (by norm_num) m _)
          (mul_nonneg (by positivity) (syrDistBiased_nonneg 3 hρ_pos hρ_lt1 m _))
        have hpow : (s / 2) ^ m * (s / 2) ^ m = (s / 2) ^ (2 * m) := by
          rw [← pow_add, two_mul]
        linarith [show ((s / 2) ^ m * syrDistBiased 3 (1 / s) m y) *
            ((s / 2) ^ m * syrDistBiased 3 (1 / s) m
              ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3) * y + (tShift 3 (k + 1) : ZMod (3 ^ m)))) =
            (s / 2) ^ (2 * m) * (syrDistBiased 3 (1 / s) m y *
              syrDistBiased 3 (1 / s) m
                ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3) * y + (tShift 3 (k + 1) : ZMod (3 ^ m)))) by
          rw [← hpow]; ring]
      have hq := mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdom_pair (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / s) (2 * m))
    have hcancel : (2 / s) ^ (2 * m) * (s / 2) ^ (2 * m) = 1 := by
      rw [← mul_pow]
      have : (2 / s) * (s / 2) = 1 := by field_simp [hs_pos.ne']
      rw [this, one_pow]
    linarith [show (2 / s) ^ (2 * m) * ((s / 2) ^ (2 * m) *
        syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
          (tShift 3 (k + 1) : ZMod (3 ^ m))) =
        syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
          (tShift 3 (k + 1) : ZMod (3 ^ m)) by rw [← mul_assoc, hcancel, one_mul]]
  have hr_le : (1 : ℝ) - 1 / 2 ≤ 1 - 1 / s := by
    have : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs.le
    linarith
  have hs_sum2 : Summable (fun k : ℕ =>
      (1 - 1 / 2 : ℝ) ^ ((k + 1) * ordTwo 3) *
        syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
          (tShift 3 (k + 1) : ZMod (3 ^ m))) := by
    have h := (lemma_syrL2Sq_cyclic_recurrence (by decide : Odd 3) (by decide)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1) m).1
    have heq : (fun k : ℕ => (1 - 1 / 2 : ℝ) ^ ((k + 1) * ordTwo 3) *
        syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
          (tShift 3 (k + 1) : ZMod (3 ^ m))) =
        fun k => (1 / 2 : ℝ) * (2 * (1 - 1 / 2 : ℝ) ^ ((k + 1) * ordTwo 3) *
          syrAffineCorr 3 (1 / 2) m (k + 1)) := by
      ext k; unfold syrPairCorr syrAffineCorr; ring
    rw [heq]; exact h.mul_left _
  have hs_sums : Summable (fun k : ℕ =>
      (1 - 1 / s) ^ ((k + 1) * ordTwo 3) *
        syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
          (tShift 3 (k + 1) : ZMod (3 ^ m))) := by
    have h := (lemma_syrL2Sq_cyclic_recurrence (by decide : Odd 3) (by decide) hρ_pos hρ_lt1 m).1
    have heq : (fun k : ℕ => (1 - 1 / s) ^ ((k + 1) * ordTwo 3) *
        syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
          (tShift 3 (k + 1) : ZMod (3 ^ m))) =
        fun k => (1 / 2 : ℝ) * (2 * (1 - 1 / s) ^ ((k + 1) * ordTwo 3) *
          syrAffineCorr 3 (1 / s) m (k + 1)) := by
      ext k; unfold syrPairCorr syrAffineCorr; ring
    rw [heq]; exact h.mul_left _
  unfold pairExcess
  rw [hα2, mul_one]
  have htsum :
      (2 / s) ^ (2 * m) *
          ∑' k : ℕ, (1 - 1 / 2 : ℝ) ^ ((k + 1) * ordTwo 3) *
            syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
              (tShift 3 (k + 1) : ZMod (3 ^ m)) ≤
        ∑' k : ℕ, (1 - 1 / s) ^ ((k + 1) * ordTwo 3) *
          syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
            (tShift 3 (k + 1) : ZMod (3 ^ m)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) (hs_sum2.mul_left _) hs_sums
    have hpow_le : (1 - 1 / 2 : ℝ) ^ ((k + 1) * ordTwo 3) ≤
        (1 - 1 / s) ^ ((k + 1) * ordTwo 3) :=
      pow_le_pow_left₀ (by norm_num) hr_le _
    calc (2 / s) ^ (2 * m) *
          ((1 - 1 / 2 : ℝ) ^ ((k + 1) * ordTwo 3) *
            syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
              (tShift 3 (k + 1) : ZMod (3 ^ m)))
        = (1 - 1 / 2 : ℝ) ^ ((k + 1) * ordTwo 3) *
          ((2 / s) ^ (2 * m) *
            syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
              (tShift 3 (k + 1) : ZMod (3 ^ m))) := by ring
      _ ≤ (1 - 1 / s) ^ ((k + 1) * ordTwo 3) *
          syrPairCorr 3 (1 / s) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * ordTwo 3))
            (tShift 3 (k + 1) : ZMod (3 ^ m)) :=
          mul_le_mul hpow_le (hcorr_le k)
            (mul_nonneg (by positivity) (syrAffineCorr_nonneg 3 (by norm_num) (by norm_num) m (k + 1)))
            (pow_nonneg (by linarith) _)
  have hmul := mul_le_mul_of_nonneg_left htsum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα_pos.le)
  linarith

/-- Unrolled geometric-series lower bound on `syrL2Sq 3 (1 / s) m` from eventual critical excess
`E₀ ≤ pairExcess 3 2 (j + 1)` (`j ≥ M₀`), exact for EVERY `s > 2` and `m ≥ M₀`. -/
lemma syrL2Sq_three_geom_lower_bound {s E₀ : ℝ} (hs : 2 < s) (_hE₀ : 0 ≤ E₀) {M₀ : ℕ}
    (hE : ∀ j : ℕ, M₀ ≤ j → E₀ ≤ pairExcess 3 2 (j + 1)) (m : ℕ) (hm : M₀ ≤ m) :
    E₀ * pairAlpha 3 s * (s ^ 2 * (2 * s - 1) / (3 * s - 2)) *
        ((pairAlpha 3 s) ^ (m - M₀) * ((2 / s) ^ 2) ^ M₀ - ((2 / s) ^ 2) ^ m) ≤
      (s - 2) * syrL2Sq 3 (1 / s) m := by
  set α : ℝ := pairAlpha 3 s
  set β : ℝ := (2 / s) ^ 2
  have hs_pos : 0 < s := by linarith
  have hα_pos : 0 < α := div_pos (by norm_num) (by linarith)
  have hβ_pos : 0 < β := by positivity
  -- Step 1: Unroll `K_m ≥ ∑_{j=M₀}^{m-1} α^{m - 1 - j} * pairExcess 3 s (j + 1)`
  have hunroll : ∀ n : ℕ, M₀ ≤ n →
      ∑ j ∈ Finset.Ico M₀ n, α ^ (n - 1 - j) * pairExcess 3 s (j + 1) ≤
        syrL2Sq 3 (1 / s) n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp [syrL2Sq_nonneg]
    | succ n hn ih =>
      rw [theorem_pair_corr_recursion (by decide : Odd 3) (by decide) (by linarith : 1 < s) n]
      rw [Finset.sum_Ico_succ_top hn, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      refine add_le_add ?_ le_rfl
      have hrew : ∑ j ∈ Finset.Ico M₀ n, α ^ (n - j) * pairExcess 3 s (j + 1) =
          α * ∑ j ∈ Finset.Ico M₀ n, α ^ (n - 1 - j) * pairExcess 3 s (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n := (Finset.mem_Ico.mp hj).2
        have hexp : n - j = (n - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left ih hα_pos.le
  -- Step 2: Plug in `pairExcess_three_ge_critical` and `E₀ ≤ pairExcess 3 2 (j + 1)`
  have hsum_ge :
      E₀ * α * ∑ j ∈ Finset.Ico M₀ m, α ^ (m - 1 - j) * β ^ j ≤ syrL2Sq 3 (1 / s) m := by
    refine le_trans ?_ (hunroll m hm)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjM : M₀ ≤ j := (Finset.mem_Ico.mp hj).1
    have hE_j := hE j hjM
    have hex_j := pairExcess_three_ge_critical hs j
    have hβj : β ^ j = (2 / s) ^ (2 * j) := by dsimp only [β]; rw [← pow_mul]
    rw [hβj]
    have h1 : E₀ * α * (2 / s) ^ (2 * j) ≤ pairExcess 3 s (j + 1) := by
      have := mul_le_mul_of_nonneg_left hE_j (mul_nonneg hα_pos.le (by positivity : (0 : ℝ) ≤ (2 / s) ^ (2 * j)))
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hα_pos.le (m - 1 - j))
    linarith
  -- Step 3: Exact telescoping sum `(α - β) * ∑_{j=M₀}^{n-1} α^{n-1-j} β^j = α^{n-M₀} β^{M₀} - β^n`
  have htele_all : ∀ n : ℕ, M₀ ≤ n →
      (α - β) * ∑ j ∈ Finset.Ico M₀ n, α ^ (n - 1 - j) * β ^ j =
        α ^ (n - M₀) * β ^ M₀ - β ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
      have hrew : ∑ j ∈ Finset.Ico M₀ n, α ^ (n - j) * β ^ j =
          α * ∑ j ∈ Finset.Ico M₀ n, α ^ (n - 1 - j) * β ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n := (Finset.mem_Ico.mp hj).2
        have hexp : n - j = (n - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hrew, ← mul_assoc, mul_comm (α - β) α, mul_assoc, ih]
      have hexp : n + 1 - M₀ = (n - M₀) + 1 := by omega
      rw [hexp, pow_succ', pow_succ]
      ring
  have htele := htele_all m hm
  -- Step 4: Exact identity `α - β = (s - 2) * (3 s - 2) / (s^2 * (2 s - 1))`
  have hdiff_eq : α - β = (s - 2) * (3 * s - 2) / (s ^ 2 * (2 * s - 1)) := by
    dsimp only [α, β, pairAlpha]
    have h2s : 2 * s - 1 ≠ 0 := by linarith
    field_simp [hs_pos.ne', h2s]
    ring
  have hdiff_pos : 0 < α - β := by
    rw [hdiff_eq]
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by positivity) (by linarith))
  have hsum_eq : ∑ j ∈ Finset.Ico M₀ m, α ^ (m - 1 - j) * β ^ j =
      (α ^ (m - M₀) * β ^ M₀ - β ^ m) / (α - β) :=
    eq_div_of_mul_eq hdiff_pos.ne' (by rw [mul_comm]; exact htele)
  rw [hsum_eq] at hsum_ge
  have hmul_s := mul_le_mul_of_nonneg_left hsum_ge (by linarith : 0 ≤ s - 2)
  have hcancel :
      (s - 2) * (E₀ * α * ((α ^ (m - M₀) * β ^ M₀ - β ^ m) / (α - β))) =
        E₀ * α * (s ^ 2 * (2 * s - 1) / (3 * s - 2)) * (α ^ (m - M₀) * β ^ M₀ - β ^ m) := by
    rw [hdiff_eq]
    have hs2 : s - 2 ≠ 0 := by linarith
    have h3s : 3 * s - 2 ≠ 0 := by linarith
    have h2s : 2 * s - 1 ≠ 0 := by linarith
    field_simp [hs2, h3s, h2s, hs_pos.ne']
  linarith

/-- Helper limit: for `c > 0`, `M₀ : ℕ`, as `s ↓ 2⁺`,
`(3/(2s-1))^(⌊c/(s-2)⌋ - M₀) → exp(-(2/3) c)` and `(4/s^2)^⌊c/(s-2)⌋ → exp(-c)`. -/
private lemma tendsto_residue_powers (c : ℝ) (hc : 0 < c) (M₀ : ℕ) :
    Tendsto (fun s : ℝ => (pairAlpha 3 s) ^ (Nat.floor (c / (s - 2)) - M₀))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-(2 / 3) * c))) ∧
    Tendsto (fun s : ℝ => ((2 / s) ^ 2) ^ (Nat.floor (c / (s - 2))))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-c))) := by
  have htend_s : Tendsto (fun s : ℝ => s) (nhdsWithin 2 (Set.Ioi 2)) (nhds 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htend_sub : Tendsto (fun s : ℝ => s - 2) (nhdsWithin 2 (Set.Ioi 2)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using htend_s.sub (tendsto_const_nhds (x := (2 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs))
  have htend_div_top : Tendsto (fun s : ℝ => c / (s - 2)) (nhdsWithin 2 (Set.Ioi 2)) atTop := by
    have hinv : Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
    have h1 := hinv.comp htend_sub
    have h2 : (fun s : ℝ => c / (s - 2)) = fun s => c * (s - 2)⁻¹ := by ext s; rw [div_eq_mul_inv]
    rw [h2]
    exact Tendsto.const_mul_atTop hc h1
  -- `(s - 2) * ⌊c / (s - 2)⌋ → c`
  have htend_floor_mul : Tendsto (fun s : ℝ => (s - 2) * (Nat.floor (c / (s - 2)) : ℝ))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun s : ℝ => c - (s - 2)) (nhdsWithin 2 (Set.Ioi 2)) (nhds c) by
        simpa using (tendsto_const_nhds (x := c)).sub
          (htend_s.sub (tendsto_const_nhds (x := (2 : ℝ)))))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
      have hpos : 0 < s - 2 := sub_pos.mpr hs
      have hlt : c / (s - 2) - 1 < (Nat.floor (c / (s - 2)) : ℝ) := Nat.sub_one_lt_floor _
      have hmul := mul_le_mul_of_nonneg_left hlt.le hpos.le
      have hrew : (s - 2) * (c / (s - 2) - 1) = c - (s - 2) := by field_simp [hpos.ne']
      linarith
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
      have hpos : 0 < s - 2 := sub_pos.mpr hs
      have hle : (Nat.floor (c / (s - 2)) : ℝ) ≤ c / (s - 2) :=
        Nat.floor_le (div_nonneg hc.le hpos.le)
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rwa [mul_div_cancel₀ c hpos.ne'] at hmul
  -- Slope of `log (pairAlpha 3 s)` at `s = 2` is `-2/3`
  have hslope_α : Tendsto (fun s : ℝ => Real.log (pairAlpha 3 s) / (s - 2))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (-(2 / 3))) := by
    have hd : HasDerivAt (fun s : ℝ => Real.log (pairAlpha 3 s)) (-(2 / 3)) 2 := by
      unfold pairAlpha
      have h1 : HasDerivAt (fun s : ℝ => (2 : ℝ) * s - 1) 2 2 := by
        simpa using ((hasDerivAt_id (2 : ℝ)).const_mul 2).sub_const 1
      have h2 : HasDerivAt (fun s : ℝ => (3 : ℝ) / (2 * s - 1)) (-2 / 3) 2 := by
        have hq := (hasDerivAt_const (2 : ℝ) (3 : ℝ)).div h1 (by norm_num)
        convert hq using 1; norm_num
      have h3 := h2.log (by norm_num : (3 : ℝ) / (2 * 2 - 1) ≠ 0)
      convert h3 using 1; norm_num
    have hlim := hd.tendsto_slope_zero_right
    have hlog2 : Real.log (pairAlpha 3 2) = 0 := by unfold pairAlpha; norm_num
    have hslope_eq : Tendsto (fun s : ℝ => (Real.log (pairAlpha 3 s) - Real.log (pairAlpha 3 2)) / (s - 2))
        (nhdsWithin 2 (Set.Ioi 2)) (nhds (-(2 / 3))) := by
      have hcomp := hlim.comp htend_sub
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
      simp [div_eq_inv_mul, add_sub_cancel]
    simpa [hlog2] using hslope_eq
  -- Slope of `log ((2 / s)^2)` at `s = 2` is `-1`
  have hslope_β : Tendsto (fun s : ℝ => Real.log ((2 / s) ^ 2) / (s - 2))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (-1)) := by
    have hd : HasDerivAt (fun s : ℝ => Real.log ((2 / s) ^ 2)) (-1) 2 := by
      have h1 : HasDerivAt (fun s : ℝ => (2 : ℝ) / s) (-1 / 2) 2 := by
        have hq := ((hasDerivAt_id (2 : ℝ)).inv (by norm_num)).const_mul (2 : ℝ)
        have hfun : (fun y : ℝ => (2 : ℝ) * (id⁻¹ : ℝ → ℝ) y) = (fun s : ℝ => (2 : ℝ) / s) := by
          ext s; simp [div_eq_mul_inv]
        rw [hfun] at hq
        convert hq using 1; norm_num
      have h2 : HasDerivAt (fun s : ℝ => ((2 : ℝ) / s) ^ 2) (-1) 2 := by
        convert h1.pow 2 using 1; norm_num
      have h3 := h2.log (by norm_num)
      convert h3 using 1; norm_num
    have hlim := hd.tendsto_slope_zero_right
    have hlog2 : Real.log ((2 / (2 : ℝ)) ^ 2) = 0 := by norm_num
    have hslope_eq : Tendsto (fun s : ℝ => (Real.log ((2 / s) ^ 2) - Real.log ((2 / (2 : ℝ)) ^ 2)) / (s - 2))
        (nhdsWithin 2 (Set.Ioi 2)) (nhds (-1)) := by
      have hcomp := hlim.comp htend_sub
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
      simp [div_eq_inv_mul, add_sub_cancel]
    simpa [hlog2] using hslope_eq
  -- Combine via `exp`
  have hα_lim : Tendsto (fun s : ℝ => (pairAlpha 3 s) ^ (Nat.floor (c / (s - 2)) - M₀))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-(2 / 3) * c))) := by
    have hsub_mul : Tendsto (fun s : ℝ => (s - 2) * ((Nat.floor (c / (s - 2)) - M₀ : ℕ) : ℝ))
        (nhdsWithin 2 (Set.Ioi 2)) (nhds c) := by
      have h0 : Tendsto (fun s : ℝ => (s - 2) * (Nat.floor (c / (s - 2)) : ℝ) - (s - 2) * (M₀ : ℝ))
          (nhdsWithin 2 (Set.Ioi 2)) (nhds (c - (2 - 2) * (M₀ : ℝ))) :=
        htend_floor_mul.sub
          ((htend_s.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul (tendsto_const_nhds (x := (M₀ : ℝ))))
      rw [sub_self, zero_mul, sub_zero] at h0
      refine h0.congr' ?_
      have hge : ∀ᶠ s in nhdsWithin 2 (Set.Ioi 2), (M₀ : ℝ) ≤ c / (s - 2) :=
        htend_div_top.eventually (Filter.eventually_ge_atTop (M₀ : ℝ))
      filter_upwards [hge] with s hsM
      have hleM : M₀ ≤ Nat.floor (c / (s - 2)) := Nat.le_floor hsM
      rw [Nat.cast_sub hleM, mul_sub]
    have hexp_lim : Tendsto (fun s : ℝ => Real.exp ((Real.log (pairAlpha 3 s) / (s - 2)) *
        ((s - 2) * ((Nat.floor (c / (s - 2)) - M₀ : ℕ) : ℝ))))
        (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-(2 / 3) * c))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hslope_α.mul hsub_mul)
    refine hexp_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
    have hα_pos : 0 < pairAlpha 3 s := div_pos (by norm_num) (by linarith)
    have hs2 : s - 2 ≠ 0 := by linarith
    have harg : (Real.log (pairAlpha 3 s) / (s - 2)) *
        ((s - 2) * ((Nat.floor (c / (s - 2)) - M₀ : ℕ) : ℝ)) =
        ((Nat.floor (c / (s - 2)) - M₀ : ℕ) : ℝ) * Real.log (pairAlpha 3 s) := by
      field_simp [hs2]
    rw [harg, ← Real.log_pow, Real.exp_log (pow_pos hα_pos _)]
  have hβ_lim : Tendsto (fun s : ℝ => ((2 / s) ^ 2) ^ (Nat.floor (c / (s - 2))))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-c))) := by
    have hexp_lim : Tendsto (fun s : ℝ => Real.exp ((Real.log ((2 / s) ^ 2) / (s - 2)) *
        ((s - 2) * (Nat.floor (c / (s - 2)) : ℝ))))
        (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-1 * c))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hslope_β.mul htend_floor_mul)
    rw [neg_one_mul] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
    have hβ_pos : 0 < (2 / s) ^ 2 := by positivity
    have hs2 : s - 2 ≠ 0 := by linarith
    have harg : (Real.log ((2 / s) ^ 2) / (s - 2)) *
        ((s - 2) * (Nat.floor (c / (s - 2)) : ℝ)) =
        (Nat.floor (c / (s - 2)) : ℝ) * Real.log ((2 / s) ^ 2) := by
      field_simp [hs2]
    rw [harg, ← Real.log_pow, Real.exp_log (pow_pos hβ_pos _)]
  exact ⟨hα_lim, hβ_lim⟩

/-- **Pillar 2, Headline Theorem 4 (`theorem_critical_linear_growth_implies_residue_lower_bound`):**
Unconditional `(4/9) E_∞` Residue Lower Bound Bridge (Wave 255D Thm 1A(4)):
from ANY eventual critical excess lower bound `E_∞ ≤ pairExcess 3 2 (j + 1)` (`j ≥ M₀`, `E_∞ > 0`)
— in particular from `Tendsto (pairExcess 3 2) atTop (nhds E_∞)` — paired with Wave 255A's
`theorem_pointwise_domination`:
1. *(Unconditional finite-level residue floor, requiring NO `L^2` boundedness hypothesis):*
   for every `ε > 0`, there exists `δ₀ > 0` such that for ALL `s ∈ (2, 2 + δ₀)`, there exists `m : ℕ`
   with `(4 / 9 - ε) * E_∞ ≤ (s - 2) * syrL2Sq 3 (1 / s) m`;
2. *(Supremum & `liminf` form under supercritical `L^2` boundedness):*
   for every `ε > 0`, for all `s` sufficiently close to `2⁺` where `BddAbove (Set.range (syrL2Sq 3 (1 / s)))`,
   `(4 / 9 - ε) * E_∞ ≤ (s - 2) * (⨆ m : ℕ, syrL2Sq 3 (1 / s) m)`. -/
theorem theorem_critical_linear_growth_implies_residue_lower_bound {E_inf : ℝ} (hE_pos : 0 < E_inf)
    {M₀ : ℕ} (hE : ∀ j : ℕ, M₀ ≤ j → E_inf ≤ pairExcess 3 2 (j + 1)) :
    (∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℝ, 2 < s → s < 2 + δ₀ →
      ∃ m : ℕ, (4 / 9 - ε) * E_inf ≤ (s - 2) * syrL2Sq 3 (1 / s) m) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℝ, 2 < s → s < 2 + δ₀ →
      BddAbove (Set.range (syrL2Sq 3 (1 / s))) →
      (4 / 9 - ε) * E_inf ≤ (s - 2) * (⨆ m : ℕ, syrL2Sq 3 (1 / s) m)) := by
  set c : ℝ := 3 * Real.log (3 / 2)
  have hc_pos : 0 < c := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  -- Exact closed-form limit of the lower-bound expression at `c = 3 log(3/2)` is `(4/9) * E_inf`
  have hlim_pow := tendsto_residue_powers c hc_pos M₀
  have hval_α : Real.exp (-(2 / 3) * c) = 4 / 9 := by
    dsimp only [c]
    have h1 : -(2 / 3) * (3 * Real.log (3 / 2)) = Real.log ((2 / 3 : ℝ) ^ 2) := by
      rw [Real.log_pow, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    rw [h1, Real.exp_log (by norm_num)]; norm_num
  have hval_β : Real.exp (-c) = 8 / 27 := by
    dsimp only [c]
    have h1 : -(3 * Real.log (3 / 2)) = Real.log ((2 / 3 : ℝ) ^ 3) := by
      rw [Real.log_pow, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    rw [h1, Real.exp_log (by norm_num)]; norm_num
  have htend_s : Tendsto (fun s : ℝ => s) (nhdsWithin 2 (Set.Ioi 2)) (nhds 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htend_α : Tendsto (fun s : ℝ => pairAlpha 3 s) (nhdsWithin 2 (Set.Ioi 2)) (nhds 1) := by
    unfold pairAlpha
    have h := (tendsto_const_nhds (x := (3 : ℝ))).mul
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul htend_s).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num))
    simp_rw [div_eq_mul_inv]
    convert h using 2
    norm_num
  have htend_fac : Tendsto (fun s : ℝ => s ^ 2 * (2 * s - 1) / (3 * s - 2))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds 3) := by
    have h := ((htend_s.pow 2).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).mul htend_s).sub
        (tendsto_const_nhds (x := (1 : ℝ))))).mul
      ((((tendsto_const_nhds (x := (3 : ℝ))).mul htend_s).sub
        (tendsto_const_nhds (x := (2 : ℝ)))).inv₀ (by norm_num))
    simp_rw [div_eq_mul_inv]
    convert h using 2
    norm_num
  have htend_βM : Tendsto (fun s : ℝ => ((2 / s) ^ 2) ^ M₀) (nhdsWithin 2 (Set.Ioi 2)) (nhds 1) := by
    have h1 : Tendsto (fun s : ℝ => (2 : ℝ) / s) (nhdsWithin 2 (Set.Ioi 2)) (nhds 1) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (htend_s.inv₀ (by norm_num))
      simpa [div_eq_mul_inv] using h
    simpa using (h1.pow 2).pow M₀
  let L : ℝ → ℝ := fun s =>
    E_inf * pairAlpha 3 s * (s ^ 2 * (2 * s - 1) / (3 * s - 2)) *
      ((pairAlpha 3 s) ^ (Nat.floor (c / (s - 2)) - M₀) * ((2 / s) ^ 2) ^ M₀ -
        ((2 / s) ^ 2) ^ (Nat.floor (c / (s - 2))))
  have htend_L : Tendsto L (nhdsWithin 2 (Set.Ioi 2)) (nhds ((4 / 9) * E_inf)) := by
    have h1 := ((tendsto_const_nhds (x := E_inf)).mul htend_α).mul htend_fac
    have h2 := (hlim_pow.1.mul htend_βM).sub hlim_pow.2
    have hprod := h1.mul h2
    rw [hval_α, hval_β] at hprod
    convert hprod using 2
    ring
  have hmain : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℝ, 2 < s → s < 2 + δ₀ →
      ∃ m : ℕ, (4 / 9 - ε) * E_inf ≤ (s - 2) * syrL2Sq 3 (1 / s) m := by
    intro ε hε
    have hlt_lim : (4 / 9 - ε) * E_inf < (4 / 9) * E_inf := by nlinarith
    have hev1 : ∀ᶠ s in nhdsWithin 2 (Set.Ioi 2), (4 / 9 - ε) * E_inf < L s :=
      htend_L.eventually (Ioi_mem_nhds hlt_lim)
    have hdiv_top : Tendsto (fun s : ℝ => c / (s - 2)) (nhdsWithin 2 (Set.Ioi 2)) atTop := by
      have htend_sub : Tendsto (fun s : ℝ => s - 2) (nhdsWithin 2 (Set.Ioi 2)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using htend_s.sub (tendsto_const_nhds (x := (2 : ℝ))), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs))
      have h2 : (fun s : ℝ => c / (s - 2)) = fun s => c * (s - 2)⁻¹ := by ext s; rw [div_eq_mul_inv]
      rw [h2]
      exact Tendsto.const_mul_atTop hc_pos (tendsto_inv_nhdsGT_zero.comp htend_sub)
    have hev2 : ∀ᶠ s in nhdsWithin 2 (Set.Ioi 2), (M₀ : ℝ) ≤ c / (s - 2) :=
      hdiv_top.eventually (Filter.eventually_ge_atTop (M₀ : ℝ))
    have hev := hev1.and hev2
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₀, hδ₀, hball⟩ := hev
    refine ⟨δ₀, hδ₀, fun s hs2 hsδ => ?_⟩
    have hdist : dist s 2 < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    obtain ⟨hL_gt, hM_le⟩ := hball hdist (Set.mem_Ioi.mpr hs2)
    set m : ℕ := Nat.floor (c / (s - 2))
    have hmM : M₀ ≤ m := Nat.le_floor hM_le
    have hgeom := syrL2Sq_three_geom_lower_bound hs2 hE_pos.le hE m hmM
    exact ⟨m, le_trans hL_gt.le hgeom⟩
  refine ⟨hmain, fun ε hε => ?_⟩
  obtain ⟨δ₀, hδ₀, hδ⟩ := hmain ε hε
  refine ⟨δ₀, hδ₀, fun s hs2 hsδ hbdd => ?_⟩
  obtain ⟨m, hm⟩ := hδ s hs2 hsδ
  have hle : syrL2Sq 3 (1 / s) m ≤ ⨆ n : ℕ, syrL2Sq 3 (1 / s) n := le_ciSup hbdd m
  exact le_trans hm (mul_le_mul_of_nonneg_left hle (by linarith))

/-- Immediate corollary when `pairExcess 3 2` converges to `E_∞ > 0` (`Tendsto (pairExcess 3 2) atTop (nhds E_∞)`):
for every `ε > 0`, `(4 / 9 - ε) * E_∞` is attained at finite level `m` (and on `⨆ m`) for all `s`
sufficiently close to `2⁺`. -/
theorem corollary_convergent_excess_residue_lower_bound {E_inf : ℝ} (hE_pos : 0 < E_inf)
    (hlim : Tendsto (pairExcess 3 2) atTop (nhds E_inf)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℝ, 2 < s → s < 2 + δ₀ →
      ∃ m : ℕ, (4 / 9 - ε) * E_inf ≤ (s - 2) * syrL2Sq 3 (1 / s) m := by
  intro ε hε
  set η : ℝ := min (ε / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_lt : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set E₀ : ℝ := (1 - η) * E_inf
  have hE₀_pos : 0 < E₀ := mul_pos (by linarith) hE_pos
  have hE₀_lt : E₀ < E_inf := by dsimp only [E₀]; nlinarith
  have hev : ∀ᶠ j in atTop, E₀ < pairExcess 3 2 j := hlim.eventually (Ioi_mem_nhds hE₀_lt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  have hE : ∀ j : ℕ, M₀ ≤ j → E₀ ≤ pairExcess 3 2 (j + 1) := fun j hj =>
    (hM₀ (j + 1) (by omega)).le
  obtain ⟨δ₀, hδ₀, hδ⟩ := (theorem_critical_linear_growth_implies_residue_lower_bound hE₀_pos hE).1
    (ε / 2) (by linarith)
  refine ⟨δ₀, hδ₀, fun s hs2 hsδ => ?_⟩
  obtain ⟨m, hm⟩ := hδ s hs2 hsδ
  refine ⟨m, le_trans ?_ hm⟩
  dsimp only [E₀]
  nlinarith

/-- **Unconditional `liminf` Residue Floor (`corollary_residue_liminf_lower_bound`):**
From any eventual critical excess lower bound `E_∞ ≤ pairExcess 3 2 (j + 1)` (`j ≥ M₀`, `E_∞ > 0`),
paired with Wave 255A's `theorem_pointwise_domination`:
1. *(100% Unconditional `ENNReal` `liminf`, requiring NO `L^2` boundedness assumption):*
   `ENNReal.ofReal ((4 / 9) * E_∞) ≤ Filter.liminf (fun s => ENNReal.ofReal (s - 2) * ⨆ m, ENNReal.ofReal (syrL2Sq 3 (1 / s) m)) (nhdsWithin 2 (Set.Ioi 2))`;
2. *(Real `Filter.liminf` form under eventual `L^2` boundedness & upper residue bound):*
   `(4 / 9) * E_∞ ≤ Filter.liminf (fun s => (s - 2) * ⨆ m, syrL2Sq 3 (1 / s) m) (nhdsWithin 2 (Set.Ioi 2))`. -/
theorem corollary_residue_liminf_lower_bound {E_inf : ℝ} (hE_pos : 0 < E_inf)
    {M₀ : ℕ} (hE : ∀ j : ℕ, M₀ ≤ j → E_inf ≤ pairExcess 3 2 (j + 1)) :
    ENNReal.ofReal ((4 / 9) * E_inf) ≤
      Filter.liminf
        (fun s : ℝ => ENNReal.ofReal (s - 2) * ⨆ m : ℕ, ENNReal.ofReal (syrL2Sq 3 (1 / s) m))
        (nhdsWithin 2 (Set.Ioi 2)) ∧
    ((∀ᶠ s in nhdsWithin 2 (Set.Ioi 2), BddAbove (Set.range (syrL2Sq 3 (1 / s)))) →
      Filter.IsCoboundedUnder (· ≥ ·) (nhdsWithin 2 (Set.Ioi 2))
        (fun s : ℝ => (s - 2) * ⨆ m : ℕ, syrL2Sq 3 (1 / s) m) →
      (4 / 9) * E_inf ≤
        Filter.liminf (fun s : ℝ => (s - 2) * ⨆ m : ℕ, syrL2Sq 3 (1 / s) m)
          (nhdsWithin 2 (Set.Ioi 2))) := by
  have hmain := theorem_critical_linear_growth_implies_residue_lower_bound hE_pos hE
  constructor
  · -- Show `ENNReal.ofReal ((4 / 9 - ε) * E_inf) ≤ liminf` for every `ε > 0`, then pass to `ε → 0`
    have hstep : ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal ((4 / 9 - ε) * E_inf) ≤
          Filter.liminf
            (fun s : ℝ => ENNReal.ofReal (s - 2) * ⨆ m : ℕ, ENNReal.ofReal (syrL2Sq 3 (1 / s) m))
            (nhdsWithin 2 (Set.Ioi 2)) := by
      intro ε hε
      obtain ⟨δ₀, hδ₀, hδ⟩ := hmain.1 ε hε
      refine Filter.le_liminf_of_le (h := ?_)
      have hmem : Set.Ioo (2 : ℝ) (2 + δ₀) ∈ nhdsWithin (2 : ℝ) (Set.Ioi 2) :=
        Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hmem] with s hs
      obtain ⟨m, hm⟩ := hδ s hs.1 hs.2
      calc ENNReal.ofReal ((4 / 9 - ε) * E_inf)
          ≤ ENNReal.ofReal ((s - 2) * syrL2Sq 3 (1 / s) m) := ENNReal.ofReal_le_ofReal hm
        _ = ENNReal.ofReal (s - 2) * ENNReal.ofReal (syrL2Sq 3 (1 / s) m) :=
            ENNReal.ofReal_mul (by linarith [hs.1])
        _ ≤ ENNReal.ofReal (s - 2) * ⨆ n : ℕ, ENNReal.ofReal (syrL2Sq 3 (1 / s) n) := by
            gcongr
            exact le_iSup (fun n : ℕ => ENNReal.ofReal (syrL2Sq 3 (1 / s) n)) m
    refine le_of_forall_lt fun b hb => ?_
    -- Since `b < ENNReal.ofReal ((4/9) * E_inf) < ⊤`, write `b = ENNReal.ofReal b.toReal`
    have hb_top : b ≠ ⊤ := ne_top_of_lt hb
    have hb_lt_r : b.toReal < (4 / 9) * E_inf := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    set ε : ℝ := ((4 / 9) * E_inf - b.toReal) / (2 * E_inf)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hlt_eps : b.toReal < (4 / 9 - ε) * E_inf := by
      dsimp only [ε]; field_simp [hE_pos.ne']; linarith
    have hb_lt_of : b < ENNReal.ofReal ((4 / 9 - ε) * E_inf) := by
      rw [← ENNReal.ofReal_toReal hb_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])).mpr hlt_eps
    exact lt_of_lt_of_le hb_lt_of (hstep ε hε)
  · intro hbdd hcob
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / E_inf := div_pos hη hE_pos
    obtain ⟨δ₀, hδ₀, hδ⟩ := hmain.2 (η / E_inf) hε
    have hmem : Set.Ioo (2 : ℝ) (2 + δ₀) ∈ nhdsWithin (2 : ℝ) (Set.Ioi 2) :=
      Ioo_mem_nhdsGT (by linarith)
    have hle : (4 / 9 - η / E_inf) * E_inf ≤
        Filter.liminf (fun s : ℝ => (s - 2) * ⨆ m : ℕ, syrL2Sq 3 (1 / s) m)
          (nhdsWithin 2 (Set.Ioi 2)) := by
      refine Filter.le_liminf_of_le hcob ?_
      filter_upwards [hmem, hbdd] with s hs hsb
      exact hδ s hs.1 hs.2 hsb
    have hrew : (4 / 9 - η / E_inf) * E_inf = (4 / 9) * E_inf - η := by
      field_simp [hE_pos.ne']
    linarith

end Pillar2PairCorrAndResidue

/-! ============================================================================================
## PILLAR 3: Global Joint-Concavity Shared-Prefix Elimination & Exact Closed-Form
## `s_min*(q, s)` for `T-SFC(q, s)` (Wave 255D Theorem 3A)
============================================================================================ -/

section Pillar3TSFCConcavity

/-- Open convex domain `Ω_s = {(θ, x₁) : 0 < θ < 1, θ < x₁ < s - (1 - θ)}` for reparametrized
`T-SFC(q, s)` collision exponent. -/
def tsfcDomain (s : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ p.1 < p.2 ∧ p.2 < s - (1 - p.1)}

/-- Reparametrized `T-SFC(q, s)` collision exponent `G_{q,s}(θ, x₁) = F_{q,s}(θ, x₁/θ)`. -/
noncomputable def tsfcPersp (q : ℕ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.log (q : ℝ) + p.1 * syrEnt (p.2 / p.1) +
    2 * (1 - p.1) * syrEnt ((s - p.2) / (1 - p.1)) - 2 * syrEnt s

/-- Exact directional derivative `g_{q,s}(a) = log q + H(a) - 2 log (s - 1) - 2 a log (s / (s - 1))`
of `F_{q,s}(θ, a)` at `θ = 0⁺`. -/
noncomputable def tsfcSlope (q : ℕ) (s a : ℝ) : ℝ :=
  Real.log (q : ℝ) + syrEnt a - 2 * Real.log (s - 1) - 2 * a * Real.log (s / (s - 1))

lemma tsfcPersp_eq_tsfcExp (q : ℕ) (s : ℝ) {θ s₁ : ℝ} (hθ : θ ≠ 0) :
    tsfcPersp q s (θ, θ * s₁) = tsfcExp q s θ s₁ := by
  unfold tsfcPersp tsfcExp
  rw [mul_div_cancel_left₀ s₁ hθ]

lemma convex_tsfcDomain (s : ℝ) : Convex ℝ (tsfcDomain s) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  change 0 < (a * p.1 + b * q.1) ∧ (a * p.1 + b * q.1) < 1 ∧
    (a * p.1 + b * q.1) < (a * p.2 + b * q.2) ∧
    (a * p.2 + b * q.2) < s - (1 - (a * p.1 + b * q.1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add]; nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add]; nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add, zero_mul, zero_add]; nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add, zero_mul, zero_add]; nlinarith
    · nlinarith

/-- Strict tangent-line upper bound for `syrEnt`: for all `a, s > 1` with `a ≠ s`,
`syrEnt a < syrEnt s + log(s / (s - 1)) * (a - s)`. -/
lemma syrEnt_lt_tangent {a s : ℝ} (ha : 1 < a) (hs : 1 < s) (hne : a ≠ s) :
    syrEnt a < syrEnt s + Real.log (s / (s - 1)) * (a - s) := by
  let φ : ℝ → ℝ := fun t => syrEnt s + Real.log (s / (s - 1)) * (t - s) - syrEnt t
  have hφ_deriv : ∀ t : ℝ, 1 < t →
      HasDerivAt φ (Real.log (s / (s - 1)) - Real.log (t / (t - 1))) t := fun t ht => by
    have hsub : HasDerivAt (fun x : ℝ => x - s) 1 t := (hasDerivAt_id t).sub_const s
    have hd1 : HasDerivAt (fun x : ℝ => syrEnt s + Real.log (s / (s - 1)) * (x - s))
        (Real.log (s / (s - 1))) t := by
      simpa using (hsub.const_mul (Real.log (s / (s - 1)))).const_add (syrEnt s)
    exact hd1.sub (hasDerivAt_syrEnt ht)
  have hφ_s : φ s = 0 := by simp [φ]
  rcases lt_or_gt_of_ne hne with has | hsa
  · have hanti : StrictAntiOn φ (Set.Icc a s) :=
      strictAntiOn_of_deriv_neg (convex_Icc a s)
        (fun t ht => (hφ_deriv t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht1 : 1 < t := lt_trans ha ht.1
          rw [(hφ_deriv t ht1).deriv]
          have hlt : s / (s - 1) < t / (t - 1) := by
            rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [ht.2]
          have hlog := Real.log_lt_log (div_pos (by linarith) (by linarith)) hlt
          linarith)
    have h0 : φ s < φ a := hanti ⟨le_rfl, has.le⟩ ⟨has.le, le_rfl⟩ has
    dsimp only [φ] at h0 hφ_s
    linarith
  · have hmono : StrictMonoOn φ (Set.Icc s a) :=
      strictMonoOn_of_deriv_pos (convex_Icc s a)
        (fun t ht => (hφ_deriv t (lt_of_lt_of_le hs ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht1 : 1 < t := lt_trans hs ht.1
          rw [(hφ_deriv t ht1).deriv]
          have hlt : t / (t - 1) < s / (s - 1) := by
            rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [ht.1]
          have hlog := Real.log_lt_log (div_pos (by linarith) (by linarith)) hlt
          linarith)
    have h0 : φ s < φ a := hmono ⟨le_rfl, hsa.le⟩ ⟨hsa.le, le_rfl⟩ hsa
    dsimp only [φ] at h0 hφ_s
    linarith

/-- Tangent-line upper bound for `syrEnt`: for all `a, s > 1`,
`syrEnt a ≤ syrEnt s + log(s / (s - 1)) * (a - s)`. -/
lemma syrEnt_le_tangent {a s : ℝ} (ha : 1 < a) (hs : 1 < s) :
    syrEnt a ≤ syrEnt s + Real.log (s / (s - 1)) * (a - s) := by
  by_cases h : a = s
  · subst h; simp
  · exact (syrEnt_lt_tangent ha hs h).le

/-- Strict concavity of `syrEnt` on `(1, ∞)`. -/
lemma strictConcaveOn_syrEnt : StrictConcaveOn ℝ (Set.Ioi 1) syrEnt := by
  refine ⟨convex_Ioi 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx1 : 1 < x := hx
  have hy1 : 1 < y := hy
  set m : ℝ := a * x + b * y
  have hm1 : 1 < m := by dsimp only [m]; nlinarith
  have hxm : x ≠ m := by
    intro h
    have : b * (x - y) = 0 := by dsimp only [m] at h; nlinarith
    rcases mul_eq_zero.mp this with hb0 | hxy0
    · linarith
    · exact hxy (by linarith)
  have hym : y ≠ m := by
    intro h
    have : a * (y - x) = 0 := by dsimp only [m] at h; nlinarith
    rcases mul_eq_zero.mp this with ha0 | hxy0
    · linarith
    · exact hxy (by linarith)
  have htx := syrEnt_lt_tangent hx1 hm1 hxm
  have hty := syrEnt_lt_tangent hy1 hm1 hym
  simp only [smul_eq_mul]
  have hm_comb : a * (x - m) + b * (y - m) = 0 := by
    dsimp only [m]
    calc a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))
        = (1 - (a + b)) * (a * x + b * y) := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]
  have h1 := mul_lt_mul_of_pos_left htx ha
  have h2 := mul_lt_mul_of_pos_left hty hb
  have hsum : a * syrEnt x + b * syrEnt y <
      (a + b) * syrEnt m + Real.log (m / (m - 1)) * (a * (x - m) + b * (y - m)) := by
    linarith
  rw [hab, one_mul, hm_comb, mul_zero, add_zero] at hsum
  exact hsum

/-- Perspective concavity of `(u, v) ↦ u * syrEnt (v / u)` on `{0 < u ∧ u < v}`, with strict
inequality whenever `a > 0, b > 0` and `p.2 / p.1 ≠ q.2 / q.1`. -/
lemma perspective_syrEnt_concave :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} (fun p => p.1 * syrEnt (p.2 / p.1)) ∧
    ∀ p q : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → 0 < q.1 → q.1 < q.2 →
      p.2 / p.1 ≠ q.2 / q.1 →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        a * (p.1 * syrEnt (p.2 / p.1)) + b * (q.1 * syrEnt (q.2 / q.1)) <
          (a * p.1 + b * q.1) * syrEnt ((a * p.2 + b * q.2) / (a * p.1 + b * q.1)) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
    intro p hp q hq a b ha hb hab
    change 0 < (a * p.1 + b * q.1) ∧ (a * p.1 + b * q.1) < (a * p.2 + b * q.2)
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add, zero_mul, zero_add]; exact ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
    · exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
  have hmain : ∀ p q : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → 0 < q.1 → q.1 < q.2 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * (p.1 * syrEnt (p.2 / p.1)) + b * (q.1 * syrEnt (q.2 / q.1)) ≤
          (a * p.1 + b * q.1) * syrEnt ((a * p.2 + b * q.2) / (a * p.1 + b * q.1)) := by
    intro p q hp1 hp2 hq1 hq2 a b ha hb hab
    set u : ℝ := a * p.1 + b * q.1
    have hu : 0 < u := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · dsimp only [u]; nlinarith
      · dsimp only [u]; nlinarith
    set α : ℝ := a * p.1 / u
    set β : ℝ := b * q.1 / u
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := by dsimp only [α, β, u]; rw [← add_div, div_self hu.ne']
    have hcomb : α * (p.2 / p.1) + β * (q.2 / q.1) = (a * p.2 + b * q.2) / u := by
      dsimp only [α, β]; field_simp [hu.ne', hp1.ne', hq1.ne']
    have hp_mem : p.2 / p.1 ∈ Set.Ioi (1 : ℝ) := (one_lt_div hp1).mpr hp2
    have hq_mem : q.2 / q.1 ∈ Set.Ioi (1 : ℝ) := (one_lt_div hq1).mpr hq2
    have hconc := strictConcaveOn_syrEnt.concaveOn.2 hp_mem hq_mem hα hβ hαβ
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hu.le
    have hlhs : u * (α * syrEnt (p.2 / p.1) + β * syrEnt (q.2 / q.1)) =
        a * (p.1 * syrEnt (p.2 / p.1)) + b * (q.1 * syrEnt (q.2 / q.1)) := by
      dsimp only [α, β]; field_simp [hu.ne']
    linarith
  refine ⟨⟨hconv, fun p hp q hq a b ha hb hab => ?_⟩, fun p q hp1 hp2 hq1 hq2 hne a b ha hb hab => ?_⟩
  · change a * (p.1 * syrEnt (p.2 / p.1)) + b * (q.1 * syrEnt (q.2 / q.1)) ≤
        (a * p.1 + b * q.1) * syrEnt ((a * p.2 + b * q.2) / (a * p.1 + b * q.1))
    exact hmain p q hp.1 hp.2 hq.1 hq.2 a b ha hb hab
  · set u : ℝ := a * p.1 + b * q.1
    have hu : 0 < u := by dsimp only [u]; positivity
    set α : ℝ := a * p.1 / u
    set β : ℝ := b * q.1 / u
    have hα : 0 < α := by positivity
    have hβ : 0 < β := by positivity
    have hαβ : α + β = 1 := by dsimp only [α, β, u]; rw [← add_div, div_self hu.ne']
    have hcomb : α * (p.2 / p.1) + β * (q.2 / q.1) = (a * p.2 + b * q.2) / u := by
      dsimp only [α, β]; field_simp [hu.ne', hp1.ne', hq1.ne']
    have hp_mem : p.2 / p.1 ∈ Set.Ioi (1 : ℝ) := (one_lt_div hp1).mpr hp2
    have hq_mem : q.2 / q.1 ∈ Set.Ioi (1 : ℝ) := (one_lt_div hq1).mpr hq2
    have hstrict := strictConcaveOn_syrEnt.2 hp_mem hq_mem hne hα hβ hαβ
    simp only [smul_eq_mul] at hstrict
    rw [hcomb] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict hu
    have hlhs : u * (α * syrEnt (p.2 / p.1) + β * syrEnt (q.2 / q.1)) =
        a * (p.1 * syrEnt (p.2 / p.1)) + b * (q.1 * syrEnt (q.2 / q.1)) := by
      dsimp only [α, β]; field_simp [hu.ne']
    linarith

/-- **Pillar 3, Theorem 1 (`theorem_tsfc_perspective_strict_concave`):**
Global joint concavity of `G_{q,s}(θ, x₁) = tsfcPersp q s (θ, x₁)` on the open convex domain
`Ω_s = tsfcDomain s`, AND strict concavity across any two points on distinct rays `x₁ / θ ≠ x₁' / θ'`. -/
theorem theorem_tsfc_perspective_strict_concave (q : ℕ) (s : ℝ) :
    ConcaveOn ℝ (tsfcDomain s) (tsfcPersp q s) ∧
    ∀ p₁ p₂ : ℝ × ℝ, p₁ ∈ tsfcDomain s → p₂ ∈ tsfcDomain s →
      p₁.2 / p₁.1 ≠ p₂.2 / p₂.1 →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        a * tsfcPersp q s p₁ + b * tsfcPersp q s p₂ <
          tsfcPersp q s (a • p₁ + b • p₂) := by
  have hpersp := perspective_syrEnt_concave
  -- Helper: concavity of the second perspective term `(θ, x₁) ↦ 2(1 - θ) H((s - x₁)/(1 - θ))`
  have hterm2 : ∀ p₁ p₂ : ℝ × ℝ, p₁ ∈ tsfcDomain s → p₂ ∈ tsfcDomain s →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * (2 * (1 - p₁.1) * syrEnt ((s - p₁.2) / (1 - p₁.1))) +
          b * (2 * (1 - p₂.1) * syrEnt ((s - p₂.2) / (1 - p₂.1))) ≤
          2 * (1 - (a * p₁.1 + b * p₂.1)) *
            syrEnt ((s - (a * p₁.2 + b * p₂.2)) / (1 - (a * p₁.1 + b * p₂.1))) := by
    intro p₁ p₂ hp₁ hp₂ a b ha hb hab
    set q₁ : ℝ × ℝ := (1 - p₁.1, s - p₁.2)
    set q₂ : ℝ × ℝ := (1 - p₂.1, s - p₂.2)
    have hq₁ : q₁ ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := ⟨by linarith [hp₁.2.1], by linarith [hp₁.2.2.2]⟩
    have hq₂ : q₂ ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := ⟨by linarith [hp₂.2.1], by linarith [hp₂.2.2.2]⟩
    have hle : a * ((1 - p₁.1) * syrEnt ((s - p₁.2) / (1 - p₁.1))) +
          b * ((1 - p₂.1) * syrEnt ((s - p₂.2) / (1 - p₂.1))) ≤
        (a * (1 - p₁.1) + b * (1 - p₂.1)) *
          syrEnt ((a * (s - p₁.2) + b * (s - p₂.2)) / (a * (1 - p₁.1) + b * (1 - p₂.1))) :=
      hpersp.1.2 hq₁ hq₂ ha hb hab
    have h1 : a * (1 - p₁.1) + b * (1 - p₂.1) = 1 - (a * p₁.1 + b * p₂.1) := by linarith
    have h2 : a * (s - p₁.2) + b * (s - p₂.2) = s - (a * p₁.2 + b * p₂.2) := by
      calc a * (s - p₁.2) + b * (s - p₂.2) = (a + b) * s - (a * p₁.2 + b * p₂.2) := by ring
        _ = s - (a * p₁.2 + b * p₂.2) := by rw [hab, one_mul]
    rw [h1, h2] at hle
    linarith
  refine ⟨⟨convex_tsfcDomain s, fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_⟩,
    fun p₁ p₂ hp₁ hp₂ hne a b ha hb hab => ?_⟩
  · have h1 : a * (p₁.1 * syrEnt (p₁.2 / p₁.1)) + b * (p₂.1 * syrEnt (p₂.2 / p₂.1)) ≤
        (a * p₁.1 + b * p₂.1) * syrEnt ((a * p₁.2 + b * p₂.2) / (a * p₁.1 + b * p₂.1)) :=
      hpersp.1.2 ⟨hp₁.1, hp₁.2.2.1⟩ ⟨hp₂.1, hp₂.2.2.1⟩ ha hb hab
    have h2 := hterm2 p₁ p₂ hp₁ hp₂ a b ha hb hab
    change a * tsfcPersp q s p₁ + b * tsfcPersp q s p₂ ≤
      (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) +
        (a * p₁.1 + b * p₂.1) * syrEnt ((a * p₁.2 + b * p₂.2) / (a * p₁.1 + b * p₂.1)) +
        2 * (1 - (a * p₁.1 + b * p₂.1)) *
          syrEnt ((s - (a * p₁.2 + b * p₂.2)) / (1 - (a * p₁.1 + b * p₂.1))) -
        2 * syrEnt s
    unfold tsfcPersp
    have hlin : a * (p₁.1 * Real.log (q : ℝ) - 2 * syrEnt s) +
        b * (p₂.1 * Real.log (q : ℝ) - 2 * syrEnt s) =
        (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) - 2 * syrEnt s := by
      calc _ = (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) - (a + b) * (2 * syrEnt s) := by ring
        _ = (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) - 2 * syrEnt s := by rw [hab, one_mul]
    linarith
  · have h1 := hpersp.2 p₁ p₂ hp₁.1 hp₁.2.2.1 hp₂.1 hp₂.2.2.1 hne a b ha hb hab
    have h2 := hterm2 p₁ p₂ hp₁ hp₂ a b ha.le hb.le hab
    change a * tsfcPersp q s p₁ + b * tsfcPersp q s p₂ <
      (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) +
        (a * p₁.1 + b * p₂.1) * syrEnt ((a * p₁.2 + b * p₂.2) / (a * p₁.1 + b * p₂.1)) +
        2 * (1 - (a * p₁.1 + b * p₂.1)) *
          syrEnt ((s - (a * p₁.2 + b * p₂.2)) / (1 - (a * p₁.1 + b * p₂.1))) -
        2 * syrEnt s
    unfold tsfcPersp
    have hlin : a * (p₁.1 * Real.log (q : ℝ) - 2 * syrEnt s) +
        b * (p₂.1 * Real.log (q : ℝ) - 2 * syrEnt s) =
        (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) - 2 * syrEnt s := by
      calc _ = (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) - (a + b) * (2 * syrEnt s) := by ring
        _ = (a * p₁.1 + b * p₂.1) * Real.log (q : ℝ) - 2 * syrEnt s := by rw [hab, one_mul]
    linarith

/-- Exact algebraic evaluations of `tsfcSlope q s` at its unique maximizer `s₁* = s^2 / (2 s - 1)`
and at `a = s`. -/
lemma tsfcSlope_eval_peak_and_s {q : ℕ} (hq1 : 1 ≤ q) {s : ℝ} (hs : 1 < s) :
    tsfcSlope q s (s ^ 2 / (2 * s - 1)) = Real.log ((q : ℝ) / (2 * s - 1)) ∧
    tsfcSlope q s s = Real.log (q : ℝ) - syrEnt s := by
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 1 := by linarith
  have h2s : 0 < 2 * s - 1 := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  constructor
  · unfold tsfcSlope syrEnt
    have hsub : s ^ 2 / (2 * s - 1) - 1 = (s - 1) ^ 2 / (2 * s - 1) := by
      rw [div_sub_one h2s.ne']; congr 1; ring
    rw [hsub, Real.log_div (by positivity) h2s.ne',
        Real.log_div (by positivity) h2s.ne',
        Real.log_div hs0.ne' hsm.ne',
        Real.log_div hq0.ne' h2s.ne',
        Real.log_pow, Real.log_pow]
    push_cast
    apply mul_left_cancel₀ h2s.ne'
    have h1 : (2 * s - 1) * (s ^ 2 / (2 * s - 1)) = s ^ 2 := mul_div_cancel₀ _ h2s.ne'
    have h2 : (2 * s - 1) * ((s - 1) ^ 2 / (2 * s - 1)) = (s - 1) ^ 2 := mul_div_cancel₀ _ h2s.ne'
    calc (2 * s - 1) *
          (Real.log (q : ℝ) +
            (s ^ 2 / (2 * s - 1) * (2 * Real.log s - Real.log (2 * s - 1)) -
              (s - 1) ^ 2 / (2 * s - 1) * (2 * Real.log (s - 1) - Real.log (2 * s - 1))) -
            2 * Real.log (s - 1) - 2 * (s ^ 2 / (2 * s - 1)) * (Real.log s - Real.log (s - 1)))
        = (2 * s - 1) * Real.log (q : ℝ) +
            ((2 * s - 1) * (s ^ 2 / (2 * s - 1))) * (2 * Real.log s - Real.log (2 * s - 1)) -
            ((2 * s - 1) * ((s - 1) ^ 2 / (2 * s - 1))) * (2 * Real.log (s - 1) - Real.log (2 * s - 1)) -
            2 * (2 * s - 1) * Real.log (s - 1) -
            2 * ((2 * s - 1) * (s ^ 2 / (2 * s - 1))) * (Real.log s - Real.log (s - 1)) := by ring
      _ = (2 * s - 1) * Real.log (q : ℝ) +
            s ^ 2 * (2 * Real.log s - Real.log (2 * s - 1)) -
            (s - 1) ^ 2 * (2 * Real.log (s - 1) - Real.log (2 * s - 1)) -
            2 * (2 * s - 1) * Real.log (s - 1) -
            2 * s ^ 2 * (Real.log s - Real.log (s - 1)) := by rw [h1, h2]
      _ = (2 * s - 1) * (Real.log (q : ℝ) - Real.log (2 * s - 1)) := by ring
  · unfold tsfcSlope syrEnt
    rw [Real.log_div hs0.ne' hsm.ne']
    ring

/-- Derivative of `tsfcSlope q s` at any `a > 1`. -/
lemma hasDerivAt_tsfcSlope (q : ℕ) {s a : ℝ} (ha : 1 < a) :
    HasDerivAt (tsfcSlope q s) (Real.log (a / (a - 1)) - 2 * Real.log (s / (s - 1))) a := by
  have h1 : HasDerivAt (fun x : ℝ => Real.log (q : ℝ) + syrEnt x - 2 * Real.log (s - 1))
      (Real.log (a / (a - 1))) a :=
    ((hasDerivAt_syrEnt ha).const_add (Real.log (q : ℝ))).sub_const (2 * Real.log (s - 1))
  have h2 : HasDerivAt (fun x : ℝ => 2 * x * Real.log (s / (s - 1))) (2 * Real.log (s / (s - 1))) a := by
    have := ((hasDerivAt_id a).const_mul (2 : ℝ)).mul_const (Real.log (s / (s - 1)))
    simpa using this
  exact h1.sub h2

/-- **Pillar 3, Theorem 2 (`theorem_tsfc_slope_unique_root`):**
Exact closed-form `s_min*(q, s)` theorem for `T-SFC(q, s)` (Wave 255D Thm 3A(1)):
for EVERY `q ≥ 1`, `s > 1` in the sub-$L^2$ supercritical-entropy `T-SFC` regime
(`2 * s - 1 < q` and `log q < syrEnt s`):
1. `tsfcSlope q s` is strictly decreasing on `[s^2 / (2 s - 1), ∞)`;
2. `tsfcSlope q s (s^2 / (2 s - 1)) = log (q / (2 s - 1)) > 0` and
   `tsfcSlope q s s = log q - syrEnt s < 0`;
3. there exists a UNIQUE root `s_min* ∈ (s^2 / (2 s - 1), s)` satisfying `tsfcSlope q s s_min* = 0`,
   and for every `a ∈ [s^2 / (2 s - 1), ∞)`, `tsfcSlope q s a < 0 ↔ s_min* < a`. -/
theorem theorem_tsfc_slope_unique_root {q : ℕ} (hq1 : 1 ≤ q) {s : ℝ} (hs : 1 < s)
    (hsubL2 : 2 * s - 1 < (q : ℝ)) (hent : Real.log (q : ℝ) < syrEnt s) :
    StrictAntiOn (tsfcSlope q s) (Set.Ici (s ^ 2 / (2 * s - 1))) ∧
    0 < tsfcSlope q s (s ^ 2 / (2 * s - 1)) ∧
    tsfcSlope q s s < 0 ∧
    ∃! sStar : ℝ, s ^ 2 / (2 * s - 1) < sStar ∧ sStar < s ∧ tsfcSlope q s sStar = 0 := by
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 1 := by linarith
  have h2s : 0 < 2 * s - 1 := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set sPeak : ℝ := s ^ 2 / (2 * s - 1)
  have hsPeak_gt1 : 1 < sPeak := (one_lt_div h2s).mpr (by nlinarith)
  have hsPeak_lt_s : sPeak < s := (div_lt_iff₀ h2s).mpr (by nlinarith)
  have hderiv : ∀ a : ℝ, 1 < a →
      HasDerivAt (tsfcSlope q s) (Real.log (a / (a - 1)) - 2 * Real.log (s / (s - 1))) a :=
    fun a ha => hasDerivAt_tsfcSlope q ha
  have hanti : StrictAntiOn (tsfcSlope q s) (Set.Ici sPeak) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici sPeak)
      (fun a ha => (hderiv a (lt_of_lt_of_le hsPeak_gt1 ha)).continuousAt.continuousWithinAt)
      (fun a ha => ?_)
    rw [interior_Ici] at ha
    have ha_gt : sPeak < a := ha
    have ha1 : 1 < a := lt_trans hsPeak_gt1 ha_gt
    rw [(hderiv a ha1).deriv]
    have h2log : 2 * Real.log (s / (s - 1)) = Real.log ((s / (s - 1)) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [h2log]
    have hlt : a / (a - 1) < (s / (s - 1)) ^ 2 := by
      rw [div_pow, div_lt_div_iff₀ (by linarith) (by positivity)]
      have hmul : s ^ 2 < a * (2 * s - 1) := (div_lt_iff₀ h2s).mp ha_gt
      nlinarith
    have hlog := Real.log_lt_log (div_pos (by linarith) (by linarith)) hlt
    linarith
  have hval_peak : tsfcSlope q s sPeak = Real.log ((q : ℝ) / (2 * s - 1)) :=
    (tsfcSlope_eval_peak_and_s hq1 hs).1
  have hval_s : tsfcSlope q s s = Real.log (q : ℝ) - syrEnt s :=
    (tsfcSlope_eval_peak_and_s hq1 hs).2
  have hpeak_pos : 0 < tsfcSlope q s sPeak := by
    rw [hval_peak]
    exact Real.log_pos ((one_lt_div h2s).mpr hsubL2)
  have hs_neg : tsfcSlope q s s < 0 := by rw [hval_s]; linarith
  -- Existence by IVT on `[sPeak, s]`
  have hcont : ContinuousOn (tsfcSlope q s) (Set.Icc sPeak s) :=
    fun a ha => (hderiv a (lt_of_lt_of_le hsPeak_gt1 ha.1)).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (tsfcSlope q s s) (tsfcSlope q s sPeak) := ⟨hs_neg.le, hpeak_pos.le⟩
  obtain ⟨sStar, hsStar_mem, hsStar_zero⟩ := intermediate_value_Icc' hsPeak_lt_s.le hcont h0_mem
  have hsStar_gt : sPeak < sStar := lt_of_le_of_ne hsStar_mem.1 fun heq => by
    rw [← heq] at hsStar_zero; linarith
  have hsStar_lt : sStar < s := lt_of_le_of_ne hsStar_mem.2 fun heq => by
    rw [heq] at hsStar_zero; linarith
  refine ⟨hanti, hpeak_pos, hs_neg, sStar, ⟨hsStar_gt, hsStar_lt, hsStar_zero⟩, ?_⟩
  rintro y ⟨hy1, _, hy0⟩
  rcases lt_trichotomy y sStar with hlt | rfl | hgt
  · have := hanti hy1.le hsStar_gt.le hlt; linarith
  · rfl
  · have := hanti hsStar_gt.le hy1.le hgt; linarith

/-- **Pillar 3, Headline Theorem 3 (`theorem_tsfc_superthreshold_uniform_linear_drift`):**
Complete analytic elimination of ALL shared-prefix exponential blowup modes for `T-SFC(q, s)`
(Wave 255D Thm 3A(2)):
1. *(Universal Tangent Linear Bound):* For EVERY `q : ℕ`, `s > 1`, `θ ∈ (0, 1)`, and `s₁ > 1`
   with `θ * s₁ < s - (1 - θ)` (i.e. `(θ, θ * s₁) ∈ tsfcDomain s`),
   `tsfcExp q s θ s₁ ≤ tsfcSlope q s s₁ * θ`;
2. *(Super-Threshold Uniform Linear Negative Drift):* Whenever `sMin ≥ s^2 / (2 s - 1)` satisfies
   `tsfcSlope q s sMin < 0` (i.e., `sMin > s_min*(q, s)`), we have UNIFORMLY for ALL `θ ∈ (0, 1)`
   and ALL `s₁ ≥ sMin` with `(θ, θ * s₁) ∈ tsfcDomain s`:
   `tsfcExp q s θ s₁ ≤ tsfcSlope q s sMin * θ < 0`;
3. *(Supercritical `L^2` Bonus — Zero Truncation Needed):* Whenever `1 ≤ q` and `q < 2 * s - 1`
   (`s > (q + 1) / 2`), we have UNIFORMLY for ALL `θ ∈ (0, 1)` and ALL valid `s₁ > 1`:
   `tsfcExp q s θ s₁ ≤ Real.log ((q : ℝ) / (2 * s - 1)) * θ < 0`. -/
theorem theorem_tsfc_superthreshold_uniform_linear_drift (q : ℕ) {s : ℝ} (hs : 1 < s) :
    (∀ θ s₁ : ℝ, 0 < θ → θ < 1 → 1 < s₁ → θ * s₁ < s - (1 - θ) →
      tsfcExp q s θ s₁ ≤ tsfcSlope q s s₁ * θ) ∧
    (∀ sMin : ℝ, s ^ 2 / (2 * s - 1) ≤ sMin → tsfcSlope q s sMin < 0 →
      ∀ θ s₁ : ℝ, 0 < θ → θ < 1 → sMin ≤ s₁ → θ * s₁ < s - (1 - θ) →
        tsfcExp q s θ s₁ ≤ tsfcSlope q s sMin * θ ∧ tsfcSlope q s sMin * θ < 0) ∧
    (1 ≤ q → (q : ℝ) < 2 * s - 1 →
      ∀ θ s₁ : ℝ, 0 < θ → θ < 1 → 1 < s₁ → θ * s₁ < s - (1 - θ) →
        tsfcExp q s θ s₁ ≤ Real.log ((q : ℝ) / (2 * s - 1)) * θ ∧
          Real.log ((q : ℝ) / (2 * s - 1)) * θ < 0) := by
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 1 := by linarith
  have h2s : 0 < 2 * s - 1 := by linarith
  -- Part 1: 4-line tangent-line proof of `tsfcExp q s θ s₁ ≤ tsfcSlope q s s₁ * θ`
  have htan : ∀ θ s₁ : ℝ, 0 < θ → θ < 1 → 1 < s₁ → θ * s₁ < s - (1 - θ) →
      tsfcExp q s θ s₁ ≤ tsfcSlope q s s₁ * θ := by
    intro θ s₁ hθ0 hθ1 hs₁ hdom
    have h1θ : 0 < 1 - θ := by linarith
    set s₂ : ℝ := (s - θ * s₁) / (1 - θ)
    have hs₂ : 1 < s₂ := (one_lt_div h1θ).mpr (by linarith)
    have hle := syrEnt_le_tangent hs₂ hs
    have hs₂_sub : (1 - θ) * (s₂ - s) = θ * (s - s₁) := by
      dsimp only [s₂]; field_simp [h1θ.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 2 * (1 - θ))
    have hrew_rhs :
        2 * (1 - θ) * (syrEnt s + Real.log (s / (s - 1)) * (s₂ - s)) - 2 * syrEnt s =
          θ * (-2 * Real.log (s - 1) - 2 * s₁ * Real.log (s / (s - 1))) := by
      have h1 : 2 * (1 - θ) * (Real.log (s / (s - 1)) * (s₂ - s)) =
          2 * θ * (s - s₁) * Real.log (s / (s - 1)) := by
        calc 2 * (1 - θ) * (Real.log (s / (s - 1)) * (s₂ - s))
            = 2 * Real.log (s / (s - 1)) * ((1 - θ) * (s₂ - s)) := by ring
          _ = 2 * Real.log (s / (s - 1)) * (θ * (s - s₁)) := by rw [hs₂_sub]
          _ = 2 * θ * (s - s₁) * Real.log (s / (s - 1)) := by ring
      rw [mul_add, h1]
      unfold syrEnt
      rw [Real.log_div hs0.ne' hsm.ne']
      ring
    unfold tsfcExp tsfcSlope
    linarith
  -- Monotonicity of `tsfcSlope q s`: increasing on `(1, sPeak]` and decreasing on `[sPeak, ∞)`
  set sPeak : ℝ := s ^ 2 / (2 * s - 1)
  have hsPeak_gt1 : 1 < sPeak := (one_lt_div h2s).mpr (by nlinarith)
  have hderiv : ∀ a : ℝ, 1 < a →
      HasDerivAt (tsfcSlope q s) (Real.log (a / (a - 1)) - 2 * Real.log (s / (s - 1))) a :=
    fun a ha => hasDerivAt_tsfcSlope q ha
  have hanti : AntitoneOn (tsfcSlope q s) (Set.Ici sPeak) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici sPeak)
      (fun a ha => (hderiv a (lt_of_lt_of_le hsPeak_gt1 ha)).continuousAt.continuousWithinAt)
      (fun a ha => (hderiv a (lt_of_lt_of_le hsPeak_gt1 (interior_subset ha))).differentiableAt.differentiableWithinAt)
      (fun a ha => by
        rw [interior_Ici] at ha
        have ha1 : 1 < a := lt_trans hsPeak_gt1 ha
        rw [(hderiv a ha1).deriv]
        have h2log : 2 * Real.log (s / (s - 1)) = Real.log ((s / (s - 1)) ^ 2) := by
          rw [Real.log_pow]; norm_num
        rw [h2log]
        have hle : a / (a - 1) ≤ (s / (s - 1)) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
          have hmul : s ^ 2 ≤ a * (2 * s - 1) := (div_le_iff₀ h2s).mp (le_of_lt ha)
          nlinarith
        have hlog := Real.log_le_log (div_pos (by linarith) (by linarith)) hle
        linarith)
  have hmono : MonotoneOn (tsfcSlope q s) (Set.Ioc 1 sPeak) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 1 sPeak)
      (fun a ha => (hderiv a ha.1).continuousAt.continuousWithinAt)
      (fun a ha => (hderiv a (interior_subset ha).1).differentiableAt.differentiableWithinAt)
      (fun a ha => by
        rw [interior_Ioc] at ha
        rw [(hderiv a ha.1).deriv]
        have h2log : 2 * Real.log (s / (s - 1)) = Real.log ((s / (s - 1)) ^ 2) := by
          rw [Real.log_pow]; norm_num
        rw [h2log]
        have hle : (s / (s - 1)) ^ 2 ≤ a / (a - 1) := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith [ha.1])]
          have hmul : a * (2 * s - 1) ≤ s ^ 2 := (le_div_iff₀ h2s).mp ha.2.le
          nlinarith
        have hlog := Real.log_le_log (by positivity) hle
        linarith)
  refine ⟨htan, ?_, ?_⟩
  · intro sMin hsMin_ge hslope_neg θ s₁ hθ0 hθ1 hs₁_ge hdom
    have hs₁_gt1 : 1 < s₁ := lt_of_lt_of_le (lt_of_lt_of_le hsPeak_gt1 hsMin_ge) hs₁_ge
    have h1 := htan θ s₁ hθ0 hθ1 hs₁_gt1 hdom
    have h2 : tsfcSlope q s s₁ ≤ tsfcSlope q s sMin :=
      hanti hsMin_ge (le_trans hsMin_ge hs₁_ge) hs₁_ge
    have h3 : tsfcSlope q s s₁ * θ ≤ tsfcSlope q s sMin * θ :=
      mul_le_mul_of_nonneg_right h2 hθ0.le
    exact ⟨le_trans h1 h3, mul_neg_of_neg_of_pos hslope_neg hθ0⟩
  · intro hq1 hsup θ s₁ hθ0 hθ1 hs₁ hdom
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hval_peak : tsfcSlope q s sPeak = Real.log ((q : ℝ) / (2 * s - 1)) :=
      (tsfcSlope_eval_peak_and_s hq1 hs).1
    have hle_peak : tsfcSlope q s s₁ ≤ tsfcSlope q s sPeak := by
      rcases le_total s₁ sPeak with hle | hge
      · exact hmono ⟨hs₁, hle⟩ ⟨hsPeak_gt1, le_rfl⟩ hle
      · exact hanti (Set.mem_Ici.mpr le_rfl) hge hge
    rw [hval_peak] at hle_peak
    have hlog_neg : Real.log ((q : ℝ) / (2 * s - 1)) < 0 :=
      Real.log_neg (div_pos hq0 h2s) ((div_lt_one h2s).mpr hsup)
    have h1 := htan θ s₁ hθ0 hθ1 hs₁ hdom
    exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right hle_peak hθ0.le),
      mul_neg_of_neg_of_pos hlog_neg hθ0⟩

end Pillar3TSFCConcavity

/-! ============================================================================================
## PILLAR 4: Free Subsemigroup `{g₁, g₂} ⊂ G_∞` & Baker–Rhin `(0, 1)` Ratio-Gap
## Polynomial-Height Collapse (Wave 255C Theorems 2A & 3A(1))
============================================================================================ -/

section Pillar4FreeSubsemigroupAndRatioGap

/-- Semigroup evaluation `List Bool → GInf` sending `false ↦ gen1` and `true ↦ gen2`. -/
def evalPosWord (w : List Bool) : GInf :=
  (w.map (fun b => if b then gen2 else gen1)).prod

lemma evalPosWord_nil : evalPosWord [] = 1 := rfl

lemma evalPosWord_cons (b : Bool) (t : List Bool) :
    evalPosWord (b :: t) = (if b then gen2 else gen1) * evalPosWord t := rfl

lemma evalPosWord_append (u v : List Bool) :
    evalPosWord (u ++ v) = evalPosWord u * evalPosWord v := by
  unfold evalPosWord
  rw [List.map_append, List.prod_append]

/-- Count of `true` letters (`gen2` occurrences) in `w : List Bool`. -/
def posWordCount2 : List Bool → ℕ
  | [] => 0
  | false :: t => posWordCount2 t
  | true :: t => posWordCount2 t + 1

/-- Cleared integer numerator `3^{posWordCount2 w} * (evalPosWord w).α ∈ ℕ`. -/
def posWordNum : List Bool → ℕ
  | [] => 0
  | false :: t => 2 * posWordNum t
  | true :: t => 3 ^ (posWordCount2 t + 1) + 2 * posWordNum t

/-- Exact invariants of `evalPosWord w`:
1. `.a = w.length`;
2. `.b = -(posWordCount2 w : ℤ)`;
3. `(3 : ℚ) ^ (posWordCount2 w) * (evalPosWord w).α = (posWordNum w : ℚ)`. -/
lemma evalPosWord_invariants (w : List Bool) :
    (evalPosWord w).a = (w.length : ℤ) ∧
    (evalPosWord w).b = -(posWordCount2 w : ℤ) ∧
    (3 : ℚ) ^ posWordCount2 w * (evalPosWord w).α = (posWordNum w : ℚ) := by
  induction w with
  | nil =>
    simp [evalPosWord, posWordCount2, posWordNum]
  | cons b t ih =>
    rcases ih with ⟨ha, hb, hnum⟩
    cases b with
    | false =>
      simp only [evalPosWord_cons, Bool.false_eq_true, ↓reduceIte, posWordCount2, posWordNum,
        List.length_cons, GInf.mul_a, GInf.mul_b, GInf.mul_α, gen1, zpow_one, zpow_zero,
        mul_one, zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      refine ⟨by omega, by omega, ?_⟩
      calc (3 : ℚ) ^ posWordCount2 t * (2 * (evalPosWord t).α)
          = 2 * ((3 : ℚ) ^ posWordCount2 t * (evalPosWord t).α) := by ring
        _ = 2 * (posWordNum t : ℚ) := by rw [hnum]
    | true =>
      simp only [evalPosWord_cons, ↓reduceIte, posWordCount2, posWordNum,
        List.length_cons, GInf.mul_a, GInf.mul_b, GInf.mul_α, gen2, zpow_one, zpow_neg_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      refine ⟨by omega, by omega, ?_⟩
      rw [pow_succ']
      calc (3 : ℚ) * (3 : ℚ) ^ posWordCount2 t * (1 + 2 * (3 : ℚ)⁻¹ * (evalPosWord t).α)
          = 3 * (3 : ℚ) ^ posWordCount2 t + 2 * ((3 : ℚ) ^ posWordCount2 t * (evalPosWord t).α) := by
            field_simp
        _ = 3 * (3 : ℚ) ^ posWordCount2 t + 2 * (posWordNum t : ℚ) := by rw [hnum]

/-- **Pillar 4, Theorem 1 (`theorem_GInf_positive_subsemigroup_free`):**
Exact `2`-adic parity / denominator-separation proof that `{gen1, gen2}` generates a FREE
subsemigroup in `GInf` (Wave 255C Thm 3A(1)):
the semigroup homomorphism `evalPosWord : List Bool → GInf` (`false ↦ gen1`, `true ↦ gen2`)
is 100% injective! -/
theorem theorem_GInf_positive_subsemigroup_free :
    Function.Injective evalPosWord := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b t =>
      have ha1 := (evalPosWord_invariants []).1
      have ha2 := (evalPosWord_invariants (b :: t)).1
      rw [h] at ha1
      simp only [List.length_nil, List.length_cons, Nat.cast_zero] at ha1 ha2
      omega
  | cons b₁ t₁ ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      have ha1 := (evalPosWord_invariants (b₁ :: t₁)).1
      have ha2 := (evalPosWord_invariants []).1
      rw [h] at ha1
      simp only [List.length_nil, List.length_cons, Nat.cast_zero] at ha1 ha2
      omega
    | cons b₂ t₂ =>
      have inv1 := evalPosWord_invariants (b₁ :: t₁)
      have inv2 := evalPosWord_invariants (b₂ :: t₂)
      -- Equal `.b` implies equal `posWordCount2`
      have hcnt : posWordCount2 (b₁ :: t₁) = posWordCount2 (b₂ :: t₂) := by
        have hb : (evalPosWord (b₁ :: t₁)).b = (evalPosWord (b₂ :: t₂)).b := congrArg GInf.b h
        omega
      -- Equal `.α` and equal `posWordCount2` imply equal `posWordNum` in `ℕ`
      have hnum : posWordNum (b₁ :: t₁) = posWordNum (b₂ :: t₂) := by
        have hq : (posWordNum (b₁ :: t₁) : ℚ) = (posWordNum (b₂ :: t₂) : ℚ) := by
          rw [← inv1.2.2, ← inv2.2.2, hcnt, h]
        exact_mod_cast hq
      -- Exact parity separation: `posWordNum (false :: t)` is even, `posWordNum (true :: t)` is odd!
      have hb_eq : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          simp only [posWordNum] at hnum
          have h3odd : 3 ^ (posWordCount2 t₂ + 1) % 2 = 1 := by
            rw [Nat.pow_mod]; norm_num
          omega
        · exfalso
          simp only [posWordNum] at hnum
          have h3odd : 3 ^ (posWordCount2 t₁ + 1) % 2 = 1 := by
            rw [Nat.pow_mod]; norm_num
          omega
        · rfl
      subst hb_eq
      -- Left-cancel in the group `GInf` and apply induction hypothesis
      simp only [evalPosWord_cons] at h
      have ht : evalPosWord t₁ = evalPosWord t₂ := mul_left_cancel h
      rw [ih ht]

/-- A general positive primitive-step `3x + d` odd cycle (`d ≠ 0`, `K ≥ 1`, `x_i > 0`, `a_i ≥ 1`)
satisfying `3 * x_i + d = 2^{a_i} * x_{i + 1 mod K}` in `ℤ`. -/
structure GenOddCycle (K : ℕ) (d : ℤ) where
  hK : 0 < K
  hd : d ≠ 0
  x : Fin K → ℕ
  a : Fin K → ℕ
  x_pos : ∀ i : Fin K, 0 < x i
  val_pos : ∀ i : Fin K, 1 ≤ a i
  step_eq : ∀ i : Fin K, 3 * (x i : ℤ) + d = (2 : ℤ) ^ (a i) * (x (finSuccMod hK i) : ℤ)

/-- Total 2-adic valuation sum `S = ∑ i, a i` of a general positive `3x + d` cycle. -/
def GenOddCycle.S {K : ℕ} {d : ℤ} (C : GenOddCycle K d) : ℕ :=
  ∑ i : Fin K, C.a i

/-- Minimum element `x_min = min_i x_i` of a general positive `3x + d` cycle. -/
def GenOddCycle.xMin {K : ℕ} {d : ℤ} (C : GenOddCycle K d) : ℕ :=
  Finset.univ.inf' ⟨⟨0, C.hK⟩, Finset.mem_univ _⟩ C.x

lemma GenOddCycle.xMin_le {K : ℕ} {d : ℤ} (C : GenOddCycle K d) (i : Fin K) :
    C.xMin ≤ C.x i :=
  Finset.inf'_le C.x (Finset.mem_univ i)

lemma GenOddCycle.exists_eq_xMin {K : ℕ} {d : ℤ} (C : GenOddCycle K d) :
    ∃ i : Fin K, C.x i = C.xMin := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, C.hK⟩, Finset.mem_univ _⟩ C.x
  exact ⟨i, hi.symm⟩

lemma GenOddCycle.xMin_pos {K : ℕ} {d : ℤ} (C : GenOddCycle K d) : 0 < C.xMin := by
  obtain ⟨i, hi⟩ := C.exists_eq_xMin
  rw [← hi]
  exact C.x_pos i

lemma GenOddCycle.K_le_S {K : ℕ} {d : ℤ} (C : GenOddCycle K d) : K ≤ C.S := by
  unfold GenOddCycle.S
  calc K = ∑ _i : Fin K, 1 := by simp
    _ ≤ ∑ i : Fin K, C.a i := Finset.sum_le_sum fun i _ => C.val_pos i

/-- Embedding of any `OddCollatzCycle K` (`d = 1`) into `GenOddCycle K 1`. -/
def oddCollatzToGenOddCycle {K : ℕ} (C : OddCollatzCycle K) : GenOddCycle K 1 where
  hK := C.hK
  hd := one_ne_zero
  x := C.x
  a := C.a
  x_pos := fun i => by have := C.odd i; omega
  val_pos := C.val_pos
  step_eq := fun i => by exact_mod_cast C.step_eq i

/-- Elementary product monotonicity on nonnegative reals. -/
private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hfs hfgs) (Finset.prod_nonneg hfs) (le_trans hfa hga)

/-- Elementary strict product monotonicity on positive reals over a nonempty `Finset`. -/
private lemma prod_lt_prod_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hga : f a < g a := hfg a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hga
    · have hfs : ∀ i ∈ s, 0 < f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfgs : ∀ i ∈ s, f i < g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      exact mul_lt_mul'' hga (ih hne hfs hfgs) hfa.le (Finset.prod_nonneg fun i hi => (hfs i hi).le)

/-- Bijectivity of the cyclic successor `finSuccMod hK` on `Fin K`. -/
private lemma finSuccMod_bijective {K : ℕ} (hK : 0 < K) :
    Function.Bijective (finSuccMod hK) := by
  refine (Finite.injective_iff_bijective).mp fun i j h => ?_
  have hv : (i.1 + 1) % K = (j.1 + 1) % K := congrArg Fin.val h
  have hi := i.2
  have hj := j.2
  have hmod : ∀ n : ℕ, n < K → (n + 1) % K = if n + 1 = K then 0 else n + 1 := fun n hn => by
    split_ifs with h1
    · rw [h1, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod i.1 hi, hmod j.1 hj] at hv
  ext
  split_ifs at hv <;> omega

/-- Exact Archimedean product identity `2^S = ∏_{i : Fin K} (3 + d / x_i)` for every positive
`3x + d` cycle. -/
lemma GenOddCycle.prod_identity {K : ℕ} {d : ℤ} (C : GenOddCycle K d) :
    (2 : ℝ) ^ C.S = ∏ i : Fin K, (3 + (d : ℝ) / (C.x i : ℝ)) := by
  have hprod_x : ∏ i : Fin K, (C.x (finSuccMod C.hK i) : ℝ) = ∏ i : Fin K, (C.x i : ℝ) :=
    Fintype.prod_bijective (finSuccMod C.hK) (finSuccMod_bijective C.hK) _ _ (fun _ => rfl)
  have hprod_x_pos : 0 < ∏ i : Fin K, (C.x i : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast C.x_pos i
  have hstep_r : ∀ i : Fin K,
      (2 : ℝ) ^ C.a i * (C.x (finSuccMod C.hK i) : ℝ) =
        (3 + (d : ℝ) / (C.x i : ℝ)) * (C.x i : ℝ) := fun i => by
    have hxi : (C.x i : ℝ) ≠ 0 := by exact_mod_cast (C.x_pos i).ne'
    have hs : 3 * (C.x i : ℝ) + (d : ℝ) = (2 : ℝ) ^ C.a i * (C.x (finSuccMod C.hK i) : ℝ) := by
      exact_mod_cast C.step_eq i
    rw [← hs]; field_simp [hxi]
  have hmul :
      (2 : ℝ) ^ C.S * ∏ i : Fin K, (C.x i : ℝ) =
        (∏ i : Fin K, (3 + (d : ℝ) / (C.x i : ℝ))) * ∏ i : Fin K, (C.x i : ℝ) := by
    calc (2 : ℝ) ^ C.S * ∏ i : Fin K, (C.x i : ℝ)
        = (∏ i : Fin K, (2 : ℝ) ^ C.a i) * ∏ i : Fin K, (C.x (finSuccMod C.hK i) : ℝ) := by
          unfold GenOddCycle.S; rw [Finset.prod_pow_eq_pow_sum, hprod_x]
      _ = ∏ i : Fin K, ((2 : ℝ) ^ C.a i * (C.x (finSuccMod C.hK i) : ℝ)) :=
          Finset.prod_mul_distrib.symm
      _ = ∏ i : Fin K, ((3 + (d : ℝ) / (C.x i : ℝ)) * (C.x i : ℝ)) :=
          Finset.prod_congr rfl fun i _ => hstep_r i
      _ = (∏ i : Fin K, (3 + (d : ℝ) / (C.x i : ℝ))) * ∏ i : Fin K, (C.x i : ℝ) :=
          Finset.prod_mul_distrib
  exact mul_right_cancel₀ hprod_x_pos.ne' hmul

/-- **Pillar 4, Headline Theorem 2 (`theorem_odd_cycle_ratio_gap_height_collapse`):**
Unconditional Baker–Rhin `(0, 1)` Ratio-Gap Polynomial-Height Collapse (Wave 255C Thm 2A):
for EVERY positive `3x + d` odd cycle `C : GenOddCycle K d` (`d ≠ 0`, `x_min ≥ 1`,
`Λ := |S log 2 - K log 3|`):
1. *(Exact two-sided `x_min` vs `|2^{S/K} - 3|` and `|2^S - 3^K|` bounds):*
   - `(C.xMin : ℝ) * |(2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 3| ≤ |(d : ℝ)|`,
   - `2 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)|`
     (and `3 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)|`
     when `0 < d`),
   - `(C.xMin : ℝ) * |(2 : ℝ) ^ C.S - (3 : ℝ) ^ K| ≤ (C.xMin : ℝ) * ((3 + |(d : ℝ)| / (C.xMin : ℝ)) ^ K - (3 : ℝ) ^ K)`;
2. *(Polynomial-Height Collapse Across ALL `θ₀ ∈ [0, 1)`):*
   If `c * (K : ℝ) ^ (-μ) ≤ |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|` (`c > 0`) AND
   `|(d : ℝ)| ≤ (C.xMin : ℝ) ^ θ₀` with `0 ≤ θ₀ < 1`, then BOTH:
   - `(C.xMin : ℝ) ≤ ((1 / (2 * c)) * (K : ℝ) ^ (μ + 1)) ^ (1 / (1 - θ₀))`, AND
   - `|(d : ℝ)| ≤ ((1 / (2 * c)) * (K : ℝ) ^ (μ + 1)) ^ (θ₀ / (1 - θ₀))`!
   (Emptying `(0, 1)` unconditionally for all super-polynomial `|d|`!) -/
theorem theorem_odd_cycle_ratio_gap_height_collapse {K : ℕ} {d : ℤ} (C : GenOddCycle K d) :
    ((C.xMin : ℝ) * |(2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 3| ≤ |(d : ℝ)|) ∧
    (2 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)|) ∧
    (0 < d →
      3 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)|) ∧
    ((C.xMin : ℝ) * |(2 : ℝ) ^ C.S - (3 : ℝ) ^ K| ≤
      (C.xMin : ℝ) * ((3 + |(d : ℝ)| / (C.xMin : ℝ)) ^ K - (3 : ℝ) ^ K)) ∧
    (∀ {c μ θ₀ : ℝ}, 0 < c → 0 ≤ θ₀ → θ₀ < 1 →
      c * (K : ℝ) ^ (-μ) ≤ |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| →
      |(d : ℝ)| ≤ (C.xMin : ℝ) ^ θ₀ →
      (C.xMin : ℝ) ≤ ((1 / (2 * c)) * (K : ℝ) ^ (μ + 1)) ^ (1 / (1 - θ₀)) ∧
      |(d : ℝ)| ≤ ((1 / (2 * c)) * (K : ℝ) ^ (μ + 1)) ^ (θ₀ / (1 - θ₀))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast C.hK
  have hxMin_pos : (0 : ℝ) < (C.xMin : ℝ) := by exact_mod_cast C.xMin_pos
  have hprod := C.prod_identity
  have hfac_pos : ∀ i : Fin K, 0 < 3 + (d : ℝ) / (C.x i : ℝ) := fun i => by
    have hxi_pos : (0 : ℝ) < (C.x i : ℝ) := by exact_mod_cast C.x_pos i
    have hnext_pos : (0 : ℝ) < (C.x (finSuccMod C.hK i) : ℝ) := by exact_mod_cast C.x_pos _
    have hs : 3 * (C.x i : ℝ) + (d : ℝ) = (2 : ℝ) ^ C.a i * (C.x (finSuccMod C.hK i) : ℝ) := by
      exact_mod_cast C.step_eq i
    have hnum_pos : 0 < 3 * (C.x i : ℝ) + (d : ℝ) := by rw [hs]; positivity
    have hrew : 3 + (d : ℝ) / (C.x i : ℝ) = (3 * (C.x i : ℝ) + (d : ℝ)) / (C.x i : ℝ) := by
      field_simp [hxi_pos.ne']
    rw [hrew]
    exact div_pos hnum_pos hxi_pos
  have hmin_fac_pos : 0 < 3 + (d : ℝ) / (C.xMin : ℝ) := by
    obtain ⟨i₀, hi₀⟩ := C.exists_eq_xMin
    rw [← hi₀]; exact hfac_pos i₀
  have h2pow_eq : ((2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ))) ^ K = (2 : ℝ) ^ C.S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        div_mul_cancel₀ _ hK_pos.ne', Real.rpow_natCast]
  -- Case split on sign of `d ≠ 0`
  have hd_cases : (0 : ℝ) < (d : ℝ) ∨ (d : ℝ) < 0 := by
    rcases lt_or_gt_of_ne C.hd with h | h
    · exact Or.inr (by exact_mod_cast h)
    · exact Or.inl (by exact_mod_cast h)
  -- Establish core inequalities in both cases
  have hcore :
      ((C.xMin : ℝ) * |(2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 3| ≤ |(d : ℝ)|) ∧
      (2 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)|) ∧
      (0 < d →
        3 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)|) ∧
      (|(2 : ℝ) ^ C.S - (3 : ℝ) ^ K| ≤ (3 + |(d : ℝ)| / (C.xMin : ℝ)) ^ K - (3 : ℝ) ^ K) := by
    rcases hd_cases with hd_pos | hd_neg
    · -- Case `d > 0`: `3^K < 2^S ≤ (3 + d / xMin)^K`
      have h3K_lt : (3 : ℝ) ^ K < (2 : ℝ) ^ C.S := by
        rw [hprod]
        calc (3 : ℝ) ^ K = ∏ _i : Fin K, (3 : ℝ) := by simp
          _ < ∏ i : Fin K, (3 + (d : ℝ) / (C.x i : ℝ)) := by
              refine prod_lt_prod_pos ⟨⟨0, C.hK⟩, Finset.mem_univ _⟩ (fun _ _ => by norm_num)
                (fun i _ => ?_)
              have hxi : (0 : ℝ) < (C.x i : ℝ) := by exact_mod_cast C.x_pos i
              linarith [div_pos hd_pos hxi]
      have h2S_le : (2 : ℝ) ^ C.S ≤ (3 + (d : ℝ) / (C.xMin : ℝ)) ^ K := by
        rw [hprod]
        calc ∏ i : Fin K, (3 + (d : ℝ) / (C.x i : ℝ))
            ≤ ∏ _i : Fin K, (3 + (d : ℝ) / (C.xMin : ℝ)) := by
              refine prod_le_prod_nonneg (fun i _ => (hfac_pos i).le) (fun i _ => ?_)
              have hle : (C.xMin : ℝ) ≤ (C.x i : ℝ) := by exact_mod_cast C.xMin_le i
              have := div_le_div_of_nonneg_left hd_pos.le hxMin_pos hle
              linarith
          _ = (3 + (d : ℝ) / (C.xMin : ℝ)) ^ K := by simp
      have hroot_gt : (3 : ℝ) < (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) := by
        by_contra hle; push Not at hle
        have := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle K
        rw [h2pow_eq] at this; linarith
      have hroot_le : (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) ≤ 3 + (d : ℝ) / (C.xMin : ℝ) := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt hmin_fac_pos.le C.hK.ne'
        rw [h2pow_eq] at this; linarith
      have hdiff_le : (C.xMin : ℝ) * |(2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 3| ≤ |(d : ℝ)| := by
        rw [abs_of_pos (by linarith), abs_of_pos hd_pos]
        have h1 : (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 3 ≤ (d : ℝ) / (C.xMin : ℝ) := by linarith
        exact (le_div_iff₀' hxMin_pos).mp h1
      have hΛ_pos : 0 < (C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
        have hlog := Real.log_lt_log (by positivity) h3K_lt
        rw [Real.log_pow, Real.log_pow] at hlog; linarith
      -- `2^{S/K} / 3 = exp(Λ / K) ≥ 1 + Λ / K`, so `2^{S/K} - 3 ≥ 3 Λ / K`
      have h3Λ : 3 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)| := by
        rw [abs_of_pos hΛ_pos]
        have hexp_eq : Real.exp (((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / (K : ℝ)) =
            (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) / 3 := by
          have harg : ((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / (K : ℝ) =
              Real.log 2 * ((C.S : ℝ) / (K : ℝ)) - Real.log 3 := by
            field_simp [hK_pos.ne']
          rw [harg, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3),
              ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hexp_ge := Real.add_one_le_exp (((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / (K : ℝ))
        rw [hexp_eq] at hexp_ge
        have h3ge : 3 * (((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / (K : ℝ)) ≤
            (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 3 := by linarith
        have h1 : (C.xMin : ℝ) * (3 * (((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / (K : ℝ))) ≤
            |(d : ℝ)| := by
          rw [abs_of_pos (by linarith)] at hdiff_le
          exact le_trans (mul_le_mul_of_nonneg_left h3ge hxMin_pos.le) hdiff_le
        have hmul := mul_le_mul_of_nonneg_left h1 hK_pos.le
        have hrew : (K : ℝ) * ((C.xMin : ℝ) *
            (3 * (((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / (K : ℝ)))) =
            3 * (C.xMin : ℝ) * ((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
          field_simp [hK_pos.ne']
        linarith
      have h2Λ : 2 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)| := by
        nlinarith [abs_nonneg ((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)]
      have hpow_abs : |(2 : ℝ) ^ C.S - (3 : ℝ) ^ K| ≤ (3 + |(d : ℝ)| / (C.xMin : ℝ)) ^ K - (3 : ℝ) ^ K := by
        rw [abs_of_pos (by linarith), abs_of_pos hd_pos]; linarith
      exact ⟨hdiff_le, h2Λ, fun _ => h3Λ, hpow_abs⟩
    · -- Case `d < 0`: `(3 + d / xMin)^K ≤ 2^S < 3^K`
      have h2S_lt : (2 : ℝ) ^ C.S < (3 : ℝ) ^ K := by
        rw [hprod]
        calc ∏ i : Fin K, (3 + (d : ℝ) / (C.x i : ℝ))
            < ∏ _i : Fin K, (3 : ℝ) := by
              refine prod_lt_prod_pos ⟨⟨0, C.hK⟩, Finset.mem_univ _⟩ (fun i _ => hfac_pos i)
                (fun i _ => ?_)
              have hxi : (0 : ℝ) < (C.x i : ℝ) := by exact_mod_cast C.x_pos i
              linarith [div_neg_of_neg_of_pos hd_neg hxi]
          _ = (3 : ℝ) ^ K := by simp
      have hmin_le : (3 + (d : ℝ) / (C.xMin : ℝ)) ^ K ≤ (2 : ℝ) ^ C.S := by
        rw [hprod]
        calc (3 + (d : ℝ) / (C.xMin : ℝ)) ^ K
            = ∏ _i : Fin K, (3 + (d : ℝ) / (C.xMin : ℝ)) := by simp
          _ ≤ ∏ i : Fin K, (3 + (d : ℝ) / (C.x i : ℝ)) := by
              refine prod_le_prod_nonneg (fun _ _ => hmin_fac_pos.le) (fun i _ => ?_)
              have hle : (C.xMin : ℝ) ≤ (C.x i : ℝ) := by exact_mod_cast C.xMin_le i
              have hpos : 0 ≤ -(d : ℝ) := by linarith
              have := div_le_div_of_nonneg_left hpos hxMin_pos hle
              have hr1 : (d : ℝ) / (C.xMin : ℝ) = -(-(d : ℝ) / (C.xMin : ℝ)) := by ring
              have hr2 : (d : ℝ) / (C.x i : ℝ) = -(-(d : ℝ) / (C.x i : ℝ)) := by ring
              linarith
      have hroot_lt : (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) < 3 := by
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by norm_num) hge K
        rw [h2pow_eq] at this; linarith
      have hroot_ge : 3 + (d : ℝ) / (C.xMin : ℝ) ≤ (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) C.hK.ne'
        rw [h2pow_eq] at this; linarith
      have hdiff_le : (C.xMin : ℝ) * |(2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 3| ≤ |(d : ℝ)| := by
        rw [abs_of_neg (by linarith), abs_of_neg hd_neg]
        have h1 : 3 - (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) ≤ -(d : ℝ) / (C.xMin : ℝ) := by
          have : (d : ℝ) / (C.xMin : ℝ) = -(-(d : ℝ) / (C.xMin : ℝ)) := by ring
          linarith
        have h2 := (le_div_iff₀' hxMin_pos).mp h1
        linarith
      have hΛ_neg : (C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < 0 := by
        have hlog := Real.log_lt_log (by positivity) h2S_lt
        rw [Real.log_pow, Real.log_pow] at hlog; linarith
      -- Since `S ≥ K`, `2^{S/K} ≥ 2`, so `Λ / K = log(3 / 2^{S/K}) ≤ (3 - 2^{S/K}) / 2^{S/K} ≤ (3 - 2^{S/K}) / 2`!
      have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (C.S : ℝ) / (K : ℝ) :=
          (one_le_div hK_pos).mpr (by exact_mod_cast C.K_le_S)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
      have h2Λ : 2 * (C.xMin : ℝ) * |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) * |(d : ℝ)| := by
        rw [abs_of_neg hΛ_neg]
        have h2pow_pos : 0 < (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) := by positivity
        have hlog_eq : ((K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) / (K : ℝ) =
            Real.log (3 / (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ))) := by
          rw [Real.log_div (by norm_num) h2pow_pos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
          field_simp [hK_pos.ne']
        have hlog_le : Real.log (3 / (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ))) ≤
            3 / (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by norm_num) h2pow_pos)
        have hfrac_le : 3 / (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 1 ≤
            (3 - (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ))) / 2 := by
          have hrew : 3 / (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) - 1 =
              (3 - (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ))) / (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) := by
            field_simp [h2pow_pos.ne']
          rw [hrew]
          exact div_le_div_of_nonneg_left (by linarith) (by norm_num) h2ge2
        have h2ge : 2 * (((K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) / (K : ℝ)) ≤
            3 - (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ)) := by linarith
        have hdiff' : (C.xMin : ℝ) * (3 - (2 : ℝ) ^ ((C.S : ℝ) / (K : ℝ))) ≤ |(d : ℝ)| := by
          rw [abs_of_neg (by linarith)] at hdiff_le; linarith
        have h1 := le_trans (mul_le_mul_of_nonneg_left h2ge hxMin_pos.le) hdiff'
        have hmul := mul_le_mul_of_nonneg_left h1 hK_pos.le
        have hrew : (K : ℝ) * ((C.xMin : ℝ) *
            (2 * (((K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) / (K : ℝ)))) =
            2 * (C.xMin : ℝ) * -((C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
          field_simp [hK_pos.ne']; ring
        linarith
      -- Also `3^K - (3 - t)^K ≤ (3 + t)^K - 3^K` for `0 ≤ t < 3` by convexity of `x ↦ x^(K : ℝ)`!
      have hpow_abs : |(2 : ℝ) ^ C.S - (3 : ℝ) ^ K| ≤ (3 + |(d : ℝ)| / (C.xMin : ℝ)) ^ K - (3 : ℝ) ^ K := by
        rw [abs_of_neg (by linarith), abs_of_neg hd_neg]
        set t : ℝ := -(d : ℝ) / (C.xMin : ℝ)
        have ht0 : 0 ≤ t := by dsimp only [t]; linarith [div_pos (by linarith : 0 < -(d : ℝ)) hxMin_pos]
        have ht3 : 0 ≤ 3 - t := by
          dsimp only [t]
          have : 3 - -(d : ℝ) / (C.xMin : ℝ) = 3 + (d : ℝ) / (C.xMin : ℝ) := by ring
          linarith
        have hconv : (3 : ℝ) ^ K ≤ ((3 - t) ^ K + (3 + t) ^ K) / 2 := by
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast C.hK
          have hc := (convexOn_rpow hK1).2 ht3 (by linarith : 0 ≤ 3 + t)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simp only [smul_eq_mul, Real.rpow_natCast] at hc
          have hmid : (1 / 2 : ℝ) * (3 - t) + (1 / 2 : ℝ) * (3 + t) = 3 := by ring
          rw [hmid] at hc
          linarith
        have hmin_le' : (3 - t) ^ K ≤ (2 : ℝ) ^ C.S := by
          have : 3 - t = 3 + (d : ℝ) / (C.xMin : ℝ) := by dsimp only [t]; ring
          rwa [this]
        linarith
      exact ⟨hdiff_le, h2Λ, fun hd_pos => by
        exfalso
        have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        linarith, hpow_abs⟩
  -- Deduce Part 2 (polynomial-height collapse for `0 ≤ θ₀ < 1`) from `2 * xMin * Λ ≤ K * |d|`
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1,
    mul_le_mul_of_nonneg_left hcore.2.2.2 hxMin_pos.le, ?_⟩
  intro c μ θ₀ hc hθ₀_nn hθ₀_lt hΛ hd_le
  set B : ℝ := (1 / (2 * c)) * (K : ℝ) ^ (μ + 1)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  -- `xMin ≤ B * |d| ≤ B * xMin^θ₀`
  have hxMin_le_Bd : (C.xMin : ℝ) ≤ B * |(d : ℝ)| := by
    have h1 : 2 * (C.xMin : ℝ) * (c * (K : ℝ) ^ (-μ)) ≤ (K : ℝ) * |(d : ℝ)| :=
      le_trans (mul_le_mul_of_nonneg_left hΛ (by positivity)) hcore.2.1
    have hKpow : (K : ℝ) / (K : ℝ) ^ (-μ) = (K : ℝ) ^ (μ + 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hK_pos.le, neg_neg,
          Real.rpow_add hK_pos, Real.rpow_one, mul_comm]
    have h2 : (C.xMin : ℝ) ≤ ((K : ℝ) * |(d : ℝ)|) / (2 * c * (K : ℝ) ^ (-μ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hrew : ((K : ℝ) * |(d : ℝ)|) / (2 * c * (K : ℝ) ^ (-μ)) = B * |(d : ℝ)| := by
      dsimp only [B]
      rw [← hKpow]
      have hne : (K : ℝ) ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
      field_simp [hc.ne', hne]
    linarith
  have hxMin_le_pow : (C.xMin : ℝ) ≤ B * (C.xMin : ℝ) ^ θ₀ :=
    le_trans hxMin_le_Bd (mul_le_mul_of_nonneg_left hd_le hB_pos.le)
  have hpow_sub : (C.xMin : ℝ) ^ (1 - θ₀) ≤ B := by
    have hxθ_pos : 0 < (C.xMin : ℝ) ^ θ₀ := Real.rpow_pos_of_pos hxMin_pos θ₀
    have hdiv := (div_le_iff₀ hxθ_pos).mpr hxMin_le_pow
    have hrew : (C.xMin : ℝ) / (C.xMin : ℝ) ^ θ₀ = (C.xMin : ℝ) ^ (1 - θ₀) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hxMin_pos.le,
          sub_eq_add_neg, Real.rpow_add hxMin_pos, Real.rpow_one]
    rwa [hrew] at hdiv
  have h1θ_pos : 0 < 1 - θ₀ := by linarith
  have hxMin_collapse : (C.xMin : ℝ) ≤ B ^ (1 / (1 - θ₀)) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hxMin_pos.le _) hpow_sub (by positivity : 0 ≤ 1 / (1 - θ₀))
    rw [← Real.rpow_mul hxMin_pos.le, mul_one_div_cancel h1θ_pos.ne', Real.rpow_one] at hr
    exact hr
  have hd_collapse : |(d : ℝ)| ≤ B ^ (θ₀ / (1 - θ₀)) := by
    calc |(d : ℝ)| ≤ (C.xMin : ℝ) ^ θ₀ := hd_le
      _ ≤ (B ^ (1 / (1 - θ₀))) ^ θ₀ := Real.rpow_le_rpow hxMin_pos.le hxMin_collapse hθ₀_nn
      _ = B ^ (θ₀ / (1 - θ₀)) := by
          rw [← Real.rpow_mul hB_pos.le]; congr 1; ring
  exact ⟨hxMin_collapse, hd_collapse⟩

/-- Immediate specialization to classical `3x + 1` cycles (`OddCollatzCycle K` from Wave 254,
`d = 1`, `θ₀ = 0`): if `c * K^(-μ) ≤ |S log 2 - K log 3|`, then `x_min ≤ (1 / (3 * c)) * K^(μ + 1)`. -/
theorem corollary_oddCollatzCycle_height_collapse {K : ℕ} (C : OddCollatzCycle K)
    {c μ : ℝ} (hc : 0 < c)
    (hΛ : c * (K : ℝ) ^ (-μ) ≤ |(C.S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) :
    ((oddCollatzToGenOddCycle C).xMin : ℝ) ≤ (1 / (3 * c)) * (K : ℝ) ^ (μ + 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast C.hK
  have h3 := (theorem_odd_cycle_ratio_gap_height_collapse (oddCollatzToGenOddCycle C)).2.2.1 (by decide : (0 : ℤ) < 1)
  have hS_eq : (oddCollatzToGenOddCycle C).S = C.S := rfl
  rw [hS_eq] at h3
  simp only [Int.cast_one, abs_one, mul_one] at h3
  have h1 : 3 * ((oddCollatzToGenOddCycle C).xMin : ℝ) * (c * (K : ℝ) ^ (-μ)) ≤ (K : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hΛ (by positivity)) h3
  have hKpow : (K : ℝ) / (K : ℝ) ^ (-μ) = (K : ℝ) ^ (μ + 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hK_pos.le, neg_neg,
        Real.rpow_add hK_pos, Real.rpow_one, mul_comm]
  have h2 : ((oddCollatzToGenOddCycle C).xMin : ℝ) ≤ (K : ℝ) / (3 * c * (K : ℝ) ^ (-μ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hrew : (K : ℝ) / (3 * c * (K : ℝ) ^ (-μ)) = (1 / (3 * c)) * (K : ℝ) ^ (μ + 1) := by
    rw [← hKpow]
    have hne : (K : ℝ) ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
    field_simp [hc.ne', hne]
  linarith

end Pillar4FreeSubsemigroupAndRatioGap

end Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
