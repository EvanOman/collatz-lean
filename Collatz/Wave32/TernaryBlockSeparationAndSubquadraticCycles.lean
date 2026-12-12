import Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass
import Collatz.Wave18.SeventyFourPinningAndEscapeDecay

/-!
# Wave 32A — Ternary Block Separation (`x_max / x_min > 2.8` & `> 2.23`) & Sub-Quadratic Distinguished-Residue Cycle Bounds (`N_0^{odd} < 145 K^{39/20}`)

This module formalizes two unconditional, kernel-verified pillars anchored directly to frozen
`Collatz.iter` (`Collatz/Statement.lean`) with **zero `RawFloor`**, **zero measure theory**,
**zero Stirling**, **zero `sorry`**, and **zero custom axioms**:

1. **Pillar 1 (`Theorem B` — Ternary Block Separation & All-Height Bounded-Ratio Cycle Exclusion):**
   - `equal_factor_two_three_separation` & `factor_card_eq_period_of_small_span`: exact two-sided
     binary–ternary separation showing that any two distinct positions sharing a length-`t`
     valuation factor have odd cycle states separated by a nonzero multiple of `2 * 3^t`, forcing
     `p_a(t) = K` whenever `y_max - y_min < 2 * 3^t`.
   - `factor_card_le_discrepancy_lifts`: discrepancy-lift upper bound
     `p_a(t) ≤ ∑_{i=0}^t 2^{E_B(t, i)}` whenever `R * exp(t / (3 X)) ≤ B` (`2 < B < 4`).
   - `bounded_ratio_denom_lower_bound_windows` (`190537 ≤ K ≤ 10^{3500}`, `R ≤ 14/5` ⇒ `62500 d^2 > K`)
     and `bounded_ratio_denom_lower_bound_all_height` (`K > 10^{3500}`, `R ≤ 223/100` ⇒ `d^{20} > K`).
   - Frozen-`Collatz.iter` corollaries:
     - `nontrivial_cycle_height_ratio_gt_28_below_10_3500`: `14 * x_min < 5 * x_max` (`R > 2.8`) for
       every nontrivial primitive positive cycle with `K ≤ 10^{3500}`.
     - `nontrivial_cycle_height_ratio_gt_223_all_height`: `223 * x_min < 100 * x_max` (`R > 2.23`)
       for EVERY nontrivial primitive positive cycle at ALL heights.

2. **Pillar 2 (`Theorem A` — Sub-Quadratic Distinguished-Residue Bound):**
   - `periodic_odd_count_recurrence`: exact Syracuse odd-count recurrence
     `A_m ≤ A_{m - h} + 2 * ∑_{j = ⌊200(m-h)/317⌋}^{m - 1} C(m - 1, j)` (`h ∈ {1, 2, 3, 4}`).
   - `tilted_binom_tail_bound`: elementary tilted binomial tail bound
     `B(m, 2) / 2^m ≤ (1/5) * 2^{-m/20}` for all `m ≥ 160`.
   - `periodic_gap_sum_pow_one_twentieth`: compact 129-entry Pascal certificate giving
     `∑_{c ∈ C} Λ_c < (11/5) * u^{1/20}` whenever `∀ c ∈ C, Λ_c ≤ u`.
   - `subquadratic_zero_fiber_cycle_count`: for every signature `(S, K)` with
     `190537 ≤ K ≤ 10^{105}` and `S = ⌈K log₂ 3⌉`,
     `N_0^{odd}(S, K) < (11/5) * K * Λ^{-19/20} < 145 * K^{39/20}` and
     `N_0^{bin}(S, K) < 230 * K^{39/20}`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles

open Collatz
open Collatz.Theory
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave1.AdversarialBarriers
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave26.RaneyExcursionTypicalWordCycles
open Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression
open Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass
open scoped Classical

/-! ## Section 1: Pillar 1 — Ternary Block Separation & Bounded-Ratio Cycle Exclusion (`Theorem B`) -/

section Pillar1BlockSeparation

/-- Cyclic indexing into a valuation word `a : List ℕ`. -/
def valAt (a : List ℕ) (i : ℕ) : ℕ :=
  a.getD (i % a.length) 0

/-- Cyclic length-`t` valuation factor starting at position `i` of `a`. -/
def cyclicFactor (a : List ℕ) (i t : ℕ) : List ℕ :=
  List.ofFn (fun ℓ : Fin t => valAt a (i + ℓ.1))

/-- Set of all cyclic length-`t` valuation factors of `a`. -/
def cyclicFactors (a : List ℕ) (t : ℕ) : Finset (List ℕ) :=
  (Finset.range a.length).image (fun i => cyclicFactor a i t)

/-- Prefix sum of the first `k` entries of a valuation word `w`. -/
def valPrefixSum (w : List ℕ) (k : ℕ) : ℕ :=
  (w.take k).sum

/-- Syracuse numerator `C(w) = ∑_{j < w.length} 3^{w.length - 1 - j} * 2^{∑_{ℓ < j} w_ℓ}`. -/
def valOffset (w : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range w.length, 3 ^ (w.length - 1 - j) * 2 ^ (valPrefixSum w j)

/-- Cycle denominator `D(a) = 2^{a.sum} - 3^{a.length}`. -/
def valDenom (a : List ℕ) : ℕ :=
  2 ^ a.sum - 3 ^ a.length

/-- Reduced rational-cycle denominator `d(a) = D(a) / gcd(D(a), C(a))`. -/
def valReducedDenom (a : List ℕ) : ℕ :=
  valDenom a / Nat.gcd (valDenom a) (valOffset a)

/-- Reduced positive odd cycle state `y_i = C(rot_i a) / gcd(D(a), C(a))`. -/
def valOrbitState (a : List ℕ) (i : ℕ) : ℕ :=
  valOffset (cyclicFactor a i a.length) / Nat.gcd (valDenom a) (valOffset a)

/-- A primitive cyclic positive valuation word with `3^K < 2^S`. -/
def IsPrimitivePosValWord (a : List ℕ) : Prop :=
  1 ≤ a.length ∧ (∀ v ∈ a, 1 ≤ v) ∧ 3 ^ a.length < 2 ^ a.sum ∧
  (∀ r : ℕ, 0 < r → r < a.length → cyclicFactor a r a.length ≠ a)

/-- Minimum reduced odd state `y_min = min_{i < K} y_i`. -/
noncomputable def valOrbitMin (a : List ℕ) : ℕ :=
  if h : ((Finset.range a.length).image (valOrbitState a)).Nonempty then
    ((Finset.range a.length).image (valOrbitState a)).min' h
  else 0

/-- Maximum reduced odd state `y_max = max_{i < K} y_i`. -/
noncomputable def valOrbitMax (a : List ℕ) : ℕ :=
  if h : ((Finset.range a.length).image (valOrbitState a)).Nonempty then
    ((Finset.range a.length).image (valOrbitState a)).max' h
  else 0

/-- Irrational slope `α = log₂ 3 = Real.log 3 / Real.log 2`. -/
noncomputable def alpha : ℝ :=
  Real.log 3 / Real.log 2

/-- Ambiguity index set `E_B(t, i)` of indices `j ∈ {0, ..., t} \ {i}` allowing two integer lifts. -/
noncomputable def ambigSet (B : ℝ) (t i : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).filter (fun j =>
    j ≠ i ∧ Int.fract ((((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * alpha) ≤ Real.log (B / 2) / Real.log 2)

/-- Discrepancy-lift complexity upper bound `P_B(t) = ∑_{i=0}^t 2^{|E_B(t, i)|}`. -/
noncomputable def discrepancyLiftBound (B : ℝ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (t + 1), 2 ^ (ambigSet B t i).card

private lemma valAt_mod (a : List ℕ) (i : ℕ) : valAt a (i % a.length) = valAt a i := by
  simp [valAt]

private lemma valAt_add_length (a : List ℕ) (i : ℕ) : valAt a (i + a.length) = valAt a i := by
  simp [valAt]

private lemma valAt_mem {a : List ℕ} (ha : 0 < a.length) (i : ℕ) : valAt a i ∈ a := by
  unfold valAt
  have hlt : i % a.length < a.length := Nat.mod_lt i ha
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

private lemma valAt_pos {a : List ℕ} (ha : 1 ≤ a.length) (hpos : ∀ v ∈ a, 1 ≤ v) (i : ℕ) :
    1 ≤ valAt a i :=
  hpos _ (valAt_mem (by omega) i)

private lemma cyclicFactor_length (a : List ℕ) (i t : ℕ) : (cyclicFactor a i t).length = t := by
  simp [cyclicFactor]

private lemma cyclicFactor_zero (a : List ℕ) (i : ℕ) : cyclicFactor a i 0 = [] := by
  simp [cyclicFactor]

private lemma cyclicFactor_cons (a : List ℕ) (i t : ℕ) :
    cyclicFactor a i (t + 1) = valAt a i :: cyclicFactor a (i + 1) t := by
  apply List.ext_getElem
  · simp [cyclicFactor]
  · intro n h1 h2
    cases n with
    | zero => simp [cyclicFactor]
    | succ k =>
      simp only [cyclicFactor, List.getElem_cons_succ, List.getElem_ofFn]
      congr 1; omega

private lemma cyclicFactor_concat (a : List ℕ) (i t : ℕ) :
    cyclicFactor a i (t + 1) = cyclicFactor a i t ++ [valAt a (i + t)] := by
  apply List.ext_getElem
  · simp [cyclicFactor]
  · intro n h1 h2
    simp only [cyclicFactor, List.getElem_ofFn]
    by_cases hnt : n < t
    · rw [List.getElem_append_left (by simp [hnt])]
      simp
    · have hneq : n = t := by simp only [cyclicFactor, List.length_ofFn] at h1; omega
      subst hneq
      rw [List.getElem_append_right (by simp)]
      simp

private lemma cyclicFactor_mod (a : List ℕ) (i t : ℕ) :
    cyclicFactor a (i % a.length) t = cyclicFactor a i t := by
  apply List.ext_getElem
  · simp [cyclicFactor]
  · intro n h1 _
    simp only [cyclicFactor, List.getElem_ofFn, valAt]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma cyclicFactor_zero_self (a : List ℕ) :
    cyclicFactor a 0 a.length = a := by
  apply List.ext_getElem
  · simp [cyclicFactor]
  · intro n h1 h2
    simp only [cyclicFactor, List.getElem_ofFn, Nat.zero_add, valAt, Nat.mod_eq_of_lt h2]
    exact List.getD_eq_getElem a 0 h2

private lemma cyclicFactor_full_sum (a : List ℕ) (i : ℕ) :
    (cyclicFactor a i a.length).sum = a.sum := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ha : a = [] := List.eq_nil_of_length_eq_zero h0
    subst ha; simp [cyclicFactor]
  · have hsum : ∀ w : List ℕ, w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
      intro w
      induction w with
      | nil => simp
      | cons x xs ih =>
        rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
        simp [Nat.add_comm]
    rw [hsum (cyclicFactor a i a.length), hsum a, cyclicFactor_length]
    refine Finset.sum_bij (fun j _ => (i + j) % a.length) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hpos)
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      have h1 : (i % a.length + j₁) % a.length = (i % a.length + j₂) % a.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (i % a.length), Nat.mod_mod, ← Nat.add_mod]
        exact heq
      have him := Nat.mod_lt i hpos
      by_cases c1 : i % a.length + j₁ < a.length <;> by_cases c2 : i % a.length + j₂ < a.length
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
      · rw [Nat.mod_eq_of_lt c1,
          show (i % a.length + j₂) % a.length = i % a.length + j₂ - a.length by
            have := Nat.mod_eq_sub_mod (by omega : a.length ≤ i % a.length + j₂)
            rw [this, Nat.mod_eq_of_lt (by omega)]] at h1
        omega
      · rw [Nat.mod_eq_of_lt c2,
          show (i % a.length + j₁) % a.length = i % a.length + j₁ - a.length by
            have := Nat.mod_eq_sub_mod (by omega : a.length ≤ i % a.length + j₁)
            rw [this, Nat.mod_eq_of_lt (by omega)]] at h1
        omega
      · have m1 : (i % a.length + j₁) % a.length = i % a.length + j₁ - a.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have m2 : (i % a.length + j₂) % a.length = i % a.length + j₂ - a.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨(b + a.length - i % a.length) % a.length, Finset.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩
      have him := Nat.mod_lt i hpos
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdiv := Nat.div_add_mod i a.length
      have hadd : i + (b + a.length - i % a.length) = a.length * (i / a.length + 1) + b := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    · intro j hj
      rw [Finset.mem_range] at hj
      have hlen : j < (cyclicFactor a i a.length).length := by rw [cyclicFactor_length]; exact hj
      rw [List.getD_eq_getElem _ _ hlen]
      simp [cyclicFactor, valAt]

private lemma valPrefixSum_zero (w : List ℕ) : valPrefixSum w 0 = 0 := by
  simp [valPrefixSum]

private lemma valPrefixSum_cons_succ (v : ℕ) (ws : List ℕ) (j : ℕ) :
    valPrefixSum (v :: ws) (j + 1) = v + valPrefixSum ws j := by
  simp [valPrefixSum]

private lemma valPrefixSum_append_left (w u : List ℕ) {j : ℕ} (hj : j ≤ w.length) :
    valPrefixSum (w ++ u) j = valPrefixSum w j := by
  simp [valPrefixSum, List.take_append_of_le_length hj]

private lemma valPrefixSum_length (w : List ℕ) : valPrefixSum w w.length = w.sum := by
  simp [valPrefixSum]

private lemma valOffset_nil : valOffset [] = 0 := by
  simp [valOffset]

private lemma valOffset_cons (v : ℕ) (ws : List ℕ) :
    valOffset (v :: ws) = 3 ^ ws.length + 2 ^ v * valOffset ws := by
  unfold valOffset
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, valPrefixSum_zero, pow_zero, mul_one, valPrefixSum_cons_succ]
  rw [Finset.mul_sum, Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  have hexp : ws.length - (j + 1) = ws.length - 1 - j := by omega
  rw [hexp]; ring

private lemma valOffset_concat (w : List ℕ) (v : ℕ) :
    valOffset (w ++ [v]) = 3 * valOffset w + 2 ^ w.sum := by
  unfold valOffset
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
    valPrefixSum_append_left w [v] le_rfl, valPrefixSum_length]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [valPrefixSum_append_left w [v] (le_of_lt hj)]
  have hexp : w.length - j = (w.length - 1 - j) + 1 := by omega
  rw [hexp, pow_succ']; ring

private lemma valOffset_pos {w : List ℕ} (hw : 1 ≤ w.length) : 0 < valOffset w := by
  cases w with
  | nil => simp at hw
  | cons v ws =>
    rw [valOffset_cons]
    have : 0 < 3 ^ ws.length := by positivity
    omega

private lemma valOffset_odd {w : List ℕ} (hw : 1 ≤ w.length) (hpos : ∀ v ∈ w, 1 ≤ v) :
    valOffset w % 2 = 1 := by
  cases w with
  | nil => simp at hw
  | cons v ws =>
    rw [valOffset_cons]
    have hv : 1 ≤ v := hpos v (List.mem_cons_self ..)
    have h2 : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
    have h2m : (2 ^ v * valOffset ws) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 _)
    have h3 : 3 ^ ws.length % 2 = 1 := by
      induction ws.length with
      | zero => rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    omega

private lemma valOffset_rotate_step {a : List ℕ} (hK : 1 ≤ a.length) (h32 : 3 ^ a.length < 2 ^ a.sum)
    (i : ℕ) :
    2 ^ valAt a i * valOffset (cyclicFactor a (i + 1) a.length) =
      3 * valOffset (cyclicFactor a i a.length) + valDenom a := by
  set K := a.length
  have hK1 : K = (K - 1) + 1 := by omega
  set ws := cyclicFactor a (i + 1) (K - 1)
  have hlen_ws : ws.length = K - 1 := cyclicFactor_length a (i + 1) (K - 1)
  have hfac_i : cyclicFactor a i K = valAt a i :: ws := by
    conv_lhs => rw [hK1]
    exact cyclicFactor_cons a i (K - 1)
  have hfac_next : cyclicFactor a (i + 1) K = ws ++ [valAt a i] := by
    have h1 : cyclicFactor a (i + 1) K = ws ++ [valAt a (i + 1 + (K - 1))] := by
      conv_lhs => rw [hK1]
      exact cyclicFactor_concat a (i + 1) (K - 1)
    rw [h1]
    have hidx : valAt a (i + 1 + (K - 1)) = valAt a i := by
      rw [show i + 1 + (K - 1) = i + K by omega]
      exact valAt_add_length a i
    rw [hidx]
  have hsum_eq : valAt a i + ws.sum = a.sum := by
    have h := cyclicFactor_full_sum a i
    rw [hfac_i, List.sum_cons] at h
    exact h
  rw [hfac_i, hfac_next, valOffset_cons, valOffset_concat, hlen_ws]
  unfold valDenom
  have h3K : 3 * 3 ^ (K - 1) = 3 ^ K := by
    conv_rhs => rw [hK1, pow_succ']
  have h2S : 2 ^ valAt a i * 2 ^ ws.sum = 2 ^ a.sum := by
    rw [← pow_add, hsum_eq]
  have hle : 3 ^ K ≤ 2 ^ a.sum := le_of_lt h32
  have hlhs : 2 ^ valAt a i * (3 * valOffset ws + 2 ^ ws.sum) =
      3 * (2 ^ valAt a i * valOffset ws) + 2 ^ a.sum := by
    calc 2 ^ valAt a i * (3 * valOffset ws + 2 ^ ws.sum)
        = 3 * (2 ^ valAt a i * valOffset ws) + 2 ^ valAt a i * 2 ^ ws.sum := by ring
      _ = 3 * (2 ^ valAt a i * valOffset ws) + 2 ^ a.sum := by rw [h2S]
  rw [hlhs]
  have h1 : 3 * (3 ^ (K - 1) + 2 ^ valAt a i * valOffset ws) + (2 ^ a.sum - 3 ^ K) =
      3 * (2 ^ valAt a i * valOffset ws) + (3 * 3 ^ (K - 1) + (2 ^ a.sum - 3 ^ K)) := by ring
  rw [h1, h3K, Nat.add_sub_cancel' hle]

private lemma valDenom_coprime_two_three {a : List ℕ} (hK : 1 ≤ a.length) (h32 : 3 ^ a.length < 2 ^ a.sum) :
    Nat.Coprime (valDenom a) 2 ∧ Nat.Coprime (valDenom a) 3 := by
  have hS : 1 ≤ a.sum := by
    by_contra h0
    have hs0 : a.sum = 0 := by omega
    rw [hs0, pow_zero] at h32
    have : 3 ≤ 3 ^ a.length := by
      calc 3 = 3 ^ 1 := by ring
        _ ≤ 3 ^ a.length := Nat.pow_le_pow_right (by decide) hK
    omega
  have h2e : 2 ^ a.sum % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have h3o : 3 ^ a.length % 2 = 1 := by
    induction a.length with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hDodd : valDenom a % 2 = 1 := by unfold valDenom; omega
  have h3div : 3 ∣ 3 ^ a.length := dvd_pow_self 3 (by omega)
  have h2not3 : ¬ (3 ∣ 2 ^ a.sum) := by
    intro h
    have hcop : Nat.Coprime 3 (2 ^ a.sum) := Nat.Coprime.pow_right _ (by decide)
    exact (by decide : ¬ (3 ∣ 1)) (hcop.dvd_of_dvd_mul_left (by simpa using h))
  have hDnot3 : ¬ (3 ∣ valDenom a) := by
    intro h
    have hadd : valDenom a + 3 ^ a.length = 2 ^ a.sum := Nat.sub_add_cancel (le_of_lt h32)
    have : 3 ∣ 2 ^ a.sum := by rw [← hadd]; exact dvd_add h h3div
    exact h2not3 this
  refine ⟨?_, ?_⟩
  · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm
  · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hDnot3 |>.symm

private lemma gcd_valDenom_valOffset_cyclic {a : List ℕ} (hK : 1 ≤ a.length)
    (h32 : 3 ^ a.length < 2 ^ a.sum) (i : ℕ) :
    Nat.gcd (valDenom a) (valOffset (cyclicFactor a i a.length)) =
      Nat.gcd (valDenom a) (valOffset a) := by
  obtain ⟨hcop2, hcop3⟩ := valDenom_coprime_two_three hK h32
  induction i with
  | zero => rw [cyclicFactor_zero_self]
  | succ i ih =>
    have hstep := valOffset_rotate_step hK h32 i
    have hcop2p : Nat.Coprime (valDenom a) (2 ^ valAt a i) := hcop2.pow_right _
    calc Nat.gcd (valDenom a) (valOffset (cyclicFactor a (i + 1) a.length))
        = Nat.gcd (valDenom a) (2 ^ valAt a i * valOffset (cyclicFactor a (i + 1) a.length)) :=
          (hcop2p.symm.gcd_mul_left_cancel_right _).symm
      _ = Nat.gcd (valDenom a) (3 * valOffset (cyclicFactor a i a.length) + valDenom a) := by
          rw [hstep]
      _ = Nat.gcd (valDenom a) (3 * valOffset (cyclicFactor a i a.length)) := by
          rw [Nat.gcd_add_self_right]
      _ = Nat.gcd (valDenom a) (valOffset (cyclicFactor a i a.length)) :=
          hcop3.symm.gcd_mul_left_cancel_right _
      _ = Nat.gcd (valDenom a) (valOffset a) := ih

private lemma gcd_dvd_valOffset_cyclic {a : List ℕ} (hK : 1 ≤ a.length)
    (h32 : 3 ^ a.length < 2 ^ a.sum) (i : ℕ) :
    Nat.gcd (valDenom a) (valOffset a) ∣ valOffset (cyclicFactor a i a.length) := by
  rw [← gcd_valDenom_valOffset_cyclic hK h32 i]
  exact Nat.gcd_dvd_right _ _

private lemma valReducedDenom_pos {a : List ℕ} (h32 : 3 ^ a.length < 2 ^ a.sum) :
    0 < valReducedDenom a := by
  unfold valReducedDenom
  have hD : 0 < valDenom a := by unfold valDenom; omega
  have hg_dvd : Nat.gcd (valDenom a) (valOffset a) ∣ valDenom a := Nat.gcd_dvd_left _ _
  have hmul := Nat.mul_div_cancel' hg_dvd
  by_contra h0
  have hz : valDenom a / Nat.gcd (valDenom a) (valOffset a) = 0 := Nat.eq_zero_of_not_pos h0
  rw [hz, mul_zero] at hmul; omega

private lemma valOrbitState_step {a : List ℕ} (hK : 1 ≤ a.length) (h32 : 3 ^ a.length < 2 ^ a.sum)
    (i : ℕ) :
    2 ^ valAt a i * valOrbitState a (i + 1) = 3 * valOrbitState a i + valReducedDenom a := by
  set g := Nat.gcd (valDenom a) (valOffset a)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold valDenom; omega)
  have hdvd_D : g ∣ valDenom a := Nat.gcd_dvd_left _ _
  have hdvd_i : g ∣ valOffset (cyclicFactor a i a.length) := gcd_dvd_valOffset_cyclic hK h32 i
  have hdvd_next : g ∣ valOffset (cyclicFactor a (i + 1) a.length) :=
    gcd_dvd_valOffset_cyclic hK h32 (i + 1)
  apply Nat.eq_of_mul_eq_mul_left hg_pos
  have hstep := valOffset_rotate_step hK h32 i
  calc g * (2 ^ valAt a i * valOrbitState a (i + 1))
      = 2 ^ valAt a i * (g * valOrbitState a (i + 1)) := by ring
    _ = 2 ^ valAt a i * valOffset (cyclicFactor a (i + 1) a.length) := by
        rw [valOrbitState, Nat.mul_div_cancel' hdvd_next]
    _ = 3 * valOffset (cyclicFactor a i a.length) + valDenom a := hstep
    _ = 3 * (g * valOrbitState a i) + g * valReducedDenom a := by
        rw [valOrbitState, valReducedDenom, Nat.mul_div_cancel' hdvd_i, Nat.mul_div_cancel' hdvd_D]
    _ = g * (3 * valOrbitState a i + valReducedDenom a) := by ring

private lemma valOrbitState_mod (a : List ℕ) (i : ℕ) :
    valOrbitState a (i % a.length) = valOrbitState a i := by
  simp [valOrbitState, cyclicFactor_mod]

private lemma valOrbitState_pos {a : List ℕ} (hK : 1 ≤ a.length) (h32 : 3 ^ a.length < 2 ^ a.sum)
    (i : ℕ) : 0 < valOrbitState a i := by
  set g := Nat.gcd (valDenom a) (valOffset a)
  have hdvd := gcd_dvd_valOffset_cyclic hK h32 i
  have hmul : g * valOrbitState a i = valOffset (cyclicFactor a i a.length) :=
    Nat.mul_div_cancel' hdvd
  have hpos : 0 < valOffset (cyclicFactor a i a.length) :=
    valOffset_pos (by rw [cyclicFactor_length]; exact hK)
  by_contra h0
  have hz : valOrbitState a i = 0 := by omega
  rw [hz, mul_zero] at hmul; omega

private lemma valOrbitState_odd {a : List ℕ} (hK : 1 ≤ a.length) (hpos : ∀ v ∈ a, 1 ≤ v)
    (h32 : 3 ^ a.length < 2 ^ a.sum) (i : ℕ) : valOrbitState a i % 2 = 1 := by
  set g := Nat.gcd (valDenom a) (valOffset a)
  have hdvd := gcd_dvd_valOffset_cyclic hK h32 i
  have hmul : g * valOrbitState a i = valOffset (cyclicFactor a i a.length) :=
    Nat.mul_div_cancel' hdvd
  have hfac_pos : ∀ v ∈ cyclicFactor a i a.length, 1 ≤ v := by
    intro v hv
    simp only [cyclicFactor, List.mem_ofFn] at hv
    rcases hv with ⟨ℓ, rfl⟩
    exact valAt_pos hK hpos _
  have hodd : valOffset (cyclicFactor a i a.length) % 2 = 1 :=
    valOffset_odd (by rw [cyclicFactor_length]; exact hK) hfac_pos
  rw [← hmul, Nat.mul_mod] at hodd
  by_contra hne
  have hev : valOrbitState a i % 2 = 0 := by omega
  rw [hev, mul_zero, Nat.zero_mod] at hodd; omega

private lemma valOffset_injective_on_pos_words :
    ∀ {n : ℕ} {w₁ w₂ : List ℕ},
      w₁.length = n → w₂.length = n → w₁.sum = w₂.sum →
      (∀ v ∈ w₁, 1 ≤ v) → (∀ v ∈ w₂, 1 ≤ v) →
      valOffset w₁ = valOffset w₂ → w₁ = w₂ := by
  intro n
  induction n with
  | zero =>
    intro w₁ w₂ h1 h2 _ _ _ _
    rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | succ k ih =>
    intro w₁ w₂ h1 h2 hsum hp1 hp2 hoff
    cases w₁ with
    | nil => simp at h1
    | cons v₁ ws₁ =>
      cases w₂ with
      | nil => simp at h2
      | cons v₂ ws₂ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        rw [valOffset_cons, valOffset_cons, h1, h2] at hoff
        have heq_mul : 2 ^ v₁ * valOffset ws₁ = 2 ^ v₂ * valOffset ws₂ := by omega
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hws1 : ws₁ = [] := List.eq_nil_of_length_eq_zero h1
          have hws2 : ws₂ = [] := List.eq_nil_of_length_eq_zero h2
          subst hws1; subst hws2
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
          rw [hsum]
        · have hodd1 : valOffset ws₁ % 2 = 1 :=
            valOffset_odd (by omega) (fun v hv => hp1 v (List.mem_cons_of_mem _ hv))
          have hodd2 : valOffset ws₂ % 2 = 1 :=
            valOffset_odd (by omega) (fun v hv => hp2 v (List.mem_cons_of_mem _ hv))
          have hv_not_lt : ∀ a b x y : ℕ, x % 2 = 1 → a < b → 2 ^ a * x ≠ 2 ^ b * y := by
            intro a b x y hx hab hmul
            have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hab)]
            rw [hpow, mul_assoc] at hmul
            have hcancel : x = 2 ^ (b - a) * y :=
              Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) hmul
            have h2dvd : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
            have : x % 2 = 0 := by
              rw [hcancel]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2dvd _)
            omega
          have hv_eq : v₁ = v₂ := by
            rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
            · exact absurd heq_mul (hv_not_lt v₁ v₂ _ _ hodd1 hlt)
            · exact heq
            · exact absurd heq_mul.symm (hv_not_lt v₂ v₁ _ _ hodd2 hgt)
          subst hv_eq
          have hws_off : valOffset ws₁ = valOffset ws₂ :=
            Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ v₁) heq_mul
          have hws_sum : ws₁.sum = ws₂.sum := by
            simp only [List.sum_cons] at hsum; omega
          have hws_eq := ih h1 h2 hws_sum
            (fun v hv => hp1 v (List.mem_cons_of_mem _ hv))
            (fun v hv => hp2 v (List.mem_cons_of_mem _ hv)) hws_off
          rw [hws_eq]

private lemma valOrbitState_injOn {a : List ℕ} (ha : IsPrimitivePosValWord a) :
    Set.InjOn (valOrbitState a) ↑(Finset.range a.length) := by
  obtain ⟨hK, hpos, h32, hprim⟩ := ha
  have hlt_ne : ∀ i j : ℕ, i < j → j < a.length → valOrbitState a i ≠ valOrbitState a j := by
    intro i j hlt hj heq
    set g := Nat.gcd (valDenom a) (valOffset a)
    have hoff : valOffset (cyclicFactor a i a.length) = valOffset (cyclicFactor a j a.length) := by
      rw [← Nat.mul_div_cancel' (gcd_dvd_valOffset_cyclic hK h32 i),
          ← Nat.mul_div_cancel' (gcd_dvd_valOffset_cyclic hK h32 j)]
      exact congrArg (g * ·) heq
    have hfac_eq : cyclicFactor a i a.length = cyclicFactor a j a.length := by
      refine valOffset_injective_on_pos_words (cyclicFactor_length _ _ _) (cyclicFactor_length _ _ _)
        (by rw [cyclicFactor_full_sum, cyclicFactor_full_sum]) ?_ ?_ hoff
      · intro v hv; simp only [cyclicFactor, List.mem_ofFn] at hv
        rcases hv with ⟨ℓ, rfl⟩; exact valAt_pos hK hpos _
      · intro v hv; simp only [cyclicFactor, List.mem_ofFn] at hv
        rcases hv with ⟨ℓ, rfl⟩; exact valAt_pos hK hpos _
    have hshift : cyclicFactor a (j - i) a.length = a := by
      conv_rhs => rw [← cyclicFactor_zero_self a]
      apply List.ext_getElem
      · simp [cyclicFactor]
      · intro n h1 h2
        simp only [cyclicFactor, List.getElem_ofFn, Nat.zero_add]
        have hposK : 0 < a.length := by omega
        set m := (n + a.length - i) % a.length
        have hm_lt : m < a.length := Nat.mod_lt _ hposK
        have hget := congrArg (fun l => l.getD m 0) hfac_eq
        rw [List.getD_eq_getElem _ _ (by rw [cyclicFactor_length]; exact hm_lt),
            List.getD_eq_getElem _ _ (by rw [cyclicFactor_length]; exact hm_lt)] at hget
        simp only [cyclicFactor, List.getElem_ofFn] at hget
        have him : (i + m) % a.length = n % a.length := by
          dsimp only [m]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i + (n + a.length - i) = a.length + n := by omega
          rw [this, Nat.add_mod_left]
        have hjm : (j + m) % a.length = (j - i + n) % a.length := by
          dsimp only [m]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j + (n + a.length - i) = a.length + (j - i + n) := by omega
          rw [this, Nat.add_mod_left]
        have h1' : valAt a (i + m) = valAt a n := by simp [valAt, him]
        have h2' : valAt a (j + m) = valAt a (j - i + n) := by simp [valAt, hjm]
        rw [h1', h2'] at hget
        exact hget.symm
    exact hprim (j - i) (by omega) (by omega) hshift
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hlt_ne i j hlt hj)
  · rfl
  · exact absurd heq.symm (hlt_ne j i hgt hi)

private lemma valOrbitState_block_identity {a : List ℕ} (hK : 1 ≤ a.length)
    (h32 : 3 ^ a.length < 2 ^ a.sum) (i t : ℕ) :
    2 ^ (cyclicFactor a i t).sum * valOrbitState a (i + t) =
      3 ^ t * valOrbitState a i + valReducedDenom a * valOffset (cyclicFactor a i t) := by
  induction t with
  | zero =>
    simp [cyclicFactor_zero, valOffset_nil]
  | succ t ih =>
    rw [cyclicFactor_concat, List.sum_append, List.sum_singleton, valOffset_concat, pow_add]
    have hstep := valOrbitState_step hK h32 (i + t)
    calc 2 ^ (cyclicFactor a i t).sum * 2 ^ valAt a (i + t) * valOrbitState a (i + (t + 1))
        = 2 ^ (cyclicFactor a i t).sum * (2 ^ valAt a (i + t) * valOrbitState a ((i + t) + 1)) := by
          rw [show i + (t + 1) = (i + t) + 1 by omega]; ring
      _ = 2 ^ (cyclicFactor a i t).sum * (3 * valOrbitState a (i + t) + valReducedDenom a) := by
          rw [hstep]
      _ = 3 * (2 ^ (cyclicFactor a i t).sum * valOrbitState a (i + t)) +
            valReducedDenom a * 2 ^ (cyclicFactor a i t).sum := by ring
      _ = 3 * (3 ^ t * valOrbitState a i + valReducedDenom a * valOffset (cyclicFactor a i t)) +
            valReducedDenom a * 2 ^ (cyclicFactor a i t).sum := by rw [ih]
      _ = 3 ^ (t + 1) * valOrbitState a i +
            valReducedDenom a * (3 * valOffset (cyclicFactor a i t) + 2 ^ (cyclicFactor a i t).sum) := by
          rw [pow_succ']; ring

/-- **Pillar 1A (`equal_factor_two_three_separation` — Exact Two-Sided Binary–Ternary Block Separation):**
If two distinct positions `i ≠ j` in a primitive cyclic positive valuation word `a` share the exact
same length-`t` valuation factor `cyclicFactor a i t = cyclicFactor a j t` (with sum `s`), then
there exists a NONZERO integer `ℓ` such that:
- `y_i - y_j = 2^{s + 1} * ℓ`, and
- `y_{i + t} - y_{j + t} = 2 * 3^t * ℓ`. -/
theorem equal_factor_two_three_separation {a : List ℕ} (ha : IsPrimitivePosValWord a)
    {i j t : ℕ} (hi : i < a.length) (hj : j < a.length) (hne : i ≠ j)
    (heq : cyclicFactor a i t = cyclicFactor a j t) :
    ∃ ℓ : ℤ, ℓ ≠ 0 ∧
      (valOrbitState a i : ℤ) - (valOrbitState a j : ℤ) =
        ((2 ^ ((cyclicFactor a i t).sum + 1) : ℕ) : ℤ) * ℓ ∧
      (valOrbitState a (i + t) : ℤ) - (valOrbitState a (j + t) : ℤ) =
        ((2 * 3 ^ t : ℕ) : ℤ) * ℓ := by
  have ⟨hK, hpos, h32, _⟩ := ha
  have hi_id := valOrbitState_block_identity hK h32 i t
  have hj_id := valOrbitState_block_identity hK h32 j t
  rw [← heq] at hj_id
  set s := (cyclicFactor a i t).sum
  have hsub : ((2 ^ s : ℕ) : ℤ) * ((valOrbitState a (i + t) : ℤ) - (valOrbitState a (j + t) : ℤ)) =
      ((3 ^ t : ℕ) : ℤ) * ((valOrbitState a i : ℤ) - (valOrbitState a j : ℤ)) := by
    have hiZ : ((2 ^ s : ℕ) : ℤ) * (valOrbitState a (i + t) : ℤ) =
        ((3 ^ t : ℕ) : ℤ) * (valOrbitState a i : ℤ) +
        (valReducedDenom a : ℤ) * (valOffset (cyclicFactor a i t) : ℤ) := by exact_mod_cast hi_id
    have hjZ : ((2 ^ s : ℕ) : ℤ) * (valOrbitState a (j + t) : ℤ) =
        ((3 ^ t : ℕ) : ℤ) * (valOrbitState a j : ℤ) +
        (valReducedDenom a : ℤ) * (valOffset (cyclicFactor a i t) : ℤ) := by exact_mod_cast hj_id
    linarith
  have ho_i := valOrbitState_odd hK hpos h32 i
  have ho_j := valOrbitState_odd hK hpos h32 j
  have ho_it := valOrbitState_odd hK hpos h32 (i + t)
  have ho_jt := valOrbitState_odd hK hpos h32 (j + t)
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (valOrbitState a i : ℤ) - (valOrbitState a j : ℤ) = 2 * u :=
    ⟨((valOrbitState a i : ℤ) - (valOrbitState a j : ℤ)) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, (valOrbitState a (i + t) : ℤ) - (valOrbitState a (j + t) : ℤ) = 2 * v :=
    ⟨((valOrbitState a (i + t) : ℤ) - (valOrbitState a (j + t) : ℤ)) / 2, by omega⟩
  rw [hu, hv] at hsub
  have huv : ((2 ^ s : ℕ) : ℤ) * v = ((3 ^ t : ℕ) : ℤ) * u := by linarith
  have hcop : IsCoprime ((2 ^ s : ℕ) : ℤ) ((3 ^ t : ℕ) : ℤ) := by
    have hnat : Nat.Coprime (2 ^ s) (3 ^ t) := (by decide : Nat.Coprime 2 3).pow s t
    exact Nat.isCoprime_iff_coprime.mpr hnat
  have hdvd_u : ((2 ^ s : ℕ) : ℤ) ∣ u := hcop.dvd_of_dvd_mul_left ⟨v, huv.symm⟩
  obtain ⟨ℓ, hℓ⟩ := hdvd_u
  have hv_eq : v = ((3 ^ t : ℕ) : ℤ) * ℓ := by
    have h2pos : ((2 ^ s : ℕ) : ℤ) ≠ 0 := by positivity
    rw [hℓ] at huv
    have : ((2 ^ s : ℕ) : ℤ) * v = ((2 ^ s : ℕ) : ℤ) * (((3 ^ t : ℕ) : ℤ) * ℓ) := by linarith
    exact mul_left_cancel₀ h2pos this
  have hℓ_ne : ℓ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hℓ
    rw [hℓ, mul_zero] at hu
    have hy_eq : valOrbitState a i = valOrbitState a j := by omega
    exact hne (valOrbitState_injOn ha (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hy_eq)
  refine ⟨ℓ, hℓ_ne, ?_, ?_⟩
  · rw [hu, hℓ, pow_succ']; push_cast; ring
  · rw [hv, hv_eq]; push_cast; ring

private lemma valOrbitMin_le {a : List ℕ} (hK : 1 ≤ a.length) (i : ℕ) :
    valOrbitMin a ≤ valOrbitState a i := by
  have hne : ((Finset.range a.length).image (valOrbitState a)).Nonempty :=
    ⟨valOrbitState a 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  unfold valOrbitMin
  simp only [hne, ↓reduceDIte]
  rw [← valOrbitState_mod a i]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i % a.length, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)

private lemma le_valOrbitMax {a : List ℕ} (hK : 1 ≤ a.length) (i : ℕ) :
    valOrbitState a i ≤ valOrbitMax a := by
  have hne : ((Finset.range a.length).image (valOrbitState a)).Nonempty :=
    ⟨valOrbitState a 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  unfold valOrbitMax
  simp only [hne, ↓reduceDIte]
  rw [← valOrbitState_mod a i]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i % a.length, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)

private lemma valOrbitMin_pos {a : List ℕ} (hK : 1 ≤ a.length) (h32 : 3 ^ a.length < 2 ^ a.sum) :
    0 < valOrbitMin a := by
  have hne : ((Finset.range a.length).image (valOrbitState a)).Nonempty :=
    ⟨valOrbitState a 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  unfold valOrbitMin
  simp only [hne, ↓reduceDIte]
  rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨i, _, hi⟩
  rw [← hi]; exact valOrbitState_pos hK h32 i

/-- **Pillar 1B (`factor_card_eq_period_of_small_span`):**
Whenever `valOrbitMax a - valOrbitMin a < 2 * 3^t`, ALL `K = a.length` cyclic length-`t`
valuation factors of `a` are strictly distinct: `(cyclicFactors a t).card = a.length`. -/
theorem factor_card_eq_period_of_small_span {a : List ℕ} (ha : IsPrimitivePosValWord a) {t : ℕ}
    (hspan : valOrbitMax a - valOrbitMin a < 2 * 3 ^ t) :
    (cyclicFactors a t).card = a.length := by
  unfold cyclicFactors
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  obtain ⟨ℓ, hℓ_ne, _, hsep⟩ := equal_factor_two_three_separation ha hi hj hne heq
  have hmin1 := valOrbitMin_le ha.1 (i + t)
  have hmax1 := le_valOrbitMax ha.1 (i + t)
  have hmin2 := valOrbitMin_le ha.1 (j + t)
  have hmax2 := le_valOrbitMax ha.1 (j + t)
  have h1 : 1 ≤ |ℓ| := Int.one_le_abs hℓ_ne
  have habs : ((2 * 3 ^ t : ℕ) : ℤ) ≤
      |(valOrbitState a (i + t) : ℤ) - (valOrbitState a (j + t) : ℤ)| := by
    rw [hsep, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * 3 ^ t : ℕ) : ℤ))]
    nlinarith
  have hle_span : |(valOrbitState a (i + t) : ℤ) - (valOrbitState a (j + t) : ℤ)| ≤
      ((valOrbitMax a - valOrbitMin a : ℕ) : ℤ) := by
    have hle : valOrbitMin a ≤ valOrbitMax a := le_trans hmin1 hmax1
    rw [Nat.cast_sub hle, abs_le]
    constructor <;> omega
  have : 2 * 3 ^ t ≤ valOrbitMax a - valOrbitMin a := by exact_mod_cast (habs.trans hle_span)
  omega

/-- **Pillar 1C (`factor_card_le_discrepancy_lifts` — Discrepancy-Lift Upper Bound):**
If `IsPrimitivePosValWord a`, `2 < B < 4`, and letting `X = (valOrbitMin a : ℝ) / valReducedDenom a`
and `R = (valOrbitMax a : ℝ) / (valOrbitMin a : ℝ)`, we have
`R * Real.exp ((t : ℝ) / (3 * X)) ≤ B`, then
`(cyclicFactors a t).card ≤ discrepancyLiftBound B t`. -/
theorem factor_card_le_discrepancy_lifts {a : List ℕ} (ha : IsPrimitivePosValWord a)
    {t : ℕ} {B : ℝ} (hB2 : 2 < B) (hB4 : B < 4)
    (hRB : ((valOrbitMax a : ℝ) / (valOrbitMin a : ℝ)) *
      Real.exp ((t : ℝ) / (3 * ((valOrbitMin a : ℝ) / (valReducedDenom a : ℝ)))) ≤ B) :
    (cyclicFactors a t).card ≤ discrepancyLiftBound B t := by
  have ⟨hK, hpos, h32, _⟩ := ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (valReducedDenom a : ℝ) := by exact_mod_cast valReducedDenom_pos h32
  have hymin_pos : (0 : ℝ) < (valOrbitMin a : ℝ) := by exact_mod_cast valOrbitMin_pos hK h32
  set d : ℝ := (valReducedDenom a : ℝ)
  set X : ℝ := (valOrbitMin a : ℝ) / d
  set R : ℝ := (valOrbitMax a : ℝ) / (valOrbitMin a : ℝ)
  have hX_pos : 0 < X := div_pos hymin_pos hd_pos
  have hR_pos : 0 < R := div_pos (lt_of_lt_of_le hymin_pos (by exact_mod_cast le_trans (valOrbitMin_le hK 0) (le_valOrbitMax hK 0))) hymin_pos
  -- Along any factor `w = cyclicFactor a i t`, define `z(w, j) = j * alpha - valPrefixSum w j`.
  let zOf : List ℕ → ℕ → ℝ := fun w j => (j : ℝ) * alpha - (valPrefixSum w j : ℝ)
  -- Key telescoping identity along `w = cyclicFactor a i t`:
  -- `Real.log (y_{i+j} / y_i) = (z(w, j)) * Real.log 2 + ∑_{ℓ < j} Real.log (1 + d / (3 * y_{i+ℓ}))`
  have htele : ∀ i j : ℕ, j ≤ t →
      Real.log ((valOrbitState a (i + j) : ℝ) / (valOrbitState a i : ℝ)) =
        zOf (cyclicFactor a i t) j * Real.log 2 +
        ∑ ℓ ∈ Finset.range j, Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ))) := by
    intro i j hj
    induction j with
    | zero =>
      simp only [add_zero, zOf, Nat.cast_zero, zero_mul, valPrefixSum_zero, sub_zero,
        Finset.range_zero, Finset.sum_empty]
      have hyi : (valOrbitState a i : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast valOrbitState_pos hK h32 i)
      rw [div_self hyi, Real.log_one]
    | succ j ih =>
      have hj' : j ≤ t := by omega
      have hih := ih hj'
      have hstep := valOrbitState_step hK h32 (i + j)
      have hy0 : (0 : ℝ) < (valOrbitState a i : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 i
      have hyj : (0 : ℝ) < (valOrbitState a (i + j) : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 (i + j)
      have hyj1 : (0 : ℝ) < (valOrbitState a (i + (j + 1)) : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 (i + (j + 1))
      have hstepR : (2 : ℝ) ^ valAt a (i + j) * (valOrbitState a (i + (j + 1)) : ℝ) =
          3 * (valOrbitState a (i + j) : ℝ) + d := by
        have : i + (j + 1) = (i + j) + 1 := by omega
        rw [this]; dsimp only [d]; exact_mod_cast hstep
      have hratio : (valOrbitState a (i + (j + 1)) : ℝ) / (valOrbitState a (i + j) : ℝ) =
          (3 / (2 : ℝ) ^ valAt a (i + j)) * (1 + d / (3 * (valOrbitState a (i + j) : ℝ))) := by
        have h2p : (2 : ℝ) ^ valAt a (i + j) ≠ 0 := by positivity
        field_simp [hyj.ne', h2p]
        linarith
      have hlog_step : Real.log ((valOrbitState a (i + (j + 1)) : ℝ) / (valOrbitState a (i + j) : ℝ)) =
          Real.log 3 - (valAt a (i + j) : ℝ) * Real.log 2 +
            Real.log (1 + d / (3 * (valOrbitState a (i + j) : ℝ))) := by
        rw [hratio, Real.log_mul (by positivity) (by positivity),
            Real.log_div (by norm_num) (by positivity), Real.log_pow]
      have hdiv_split : (valOrbitState a (i + (j + 1)) : ℝ) / (valOrbitState a i : ℝ) =
          ((valOrbitState a (i + j) : ℝ) / (valOrbitState a i : ℝ)) *
          ((valOrbitState a (i + (j + 1)) : ℝ) / (valOrbitState a (i + j) : ℝ)) := by
        field_simp [hy0.ne', hyj.ne']
      have hps_succ : valPrefixSum (cyclicFactor a i t) (j + 1) =
          valPrefixSum (cyclicFactor a i t) j + valAt a (i + j) := by
        unfold valPrefixSum
        have hlen : j < (cyclicFactor a i t).length := by rw [cyclicFactor_length]; omega
        rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton]
        simp [cyclicFactor]
      rw [hdiv_split, Real.log_mul (by positivity) (by positivity), hih, hlog_step, Finset.sum_range_succ]
      simp only [zOf, hps_succ, Nat.cast_add, Nat.cast_one, alpha]
      have hmul : (Real.log 3 / Real.log 2) * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ hlog2.ne'
      linarith [show ((j : ℝ) + 1) * (Real.log 3 / Real.log 2) * Real.log 2 =
          (j : ℝ) * (Real.log 3 / Real.log 2) * Real.log 2 + Real.log 3 by
            rw [add_mul, one_mul, add_mul, hmul]]
  -- Oscillation bound: for any `w ∈ cyclicFactors a t` and any `j, m ≤ t`, `z(w, j) - z(w, m) ≤ log₂ B`!
  have hosc : ∀ w ∈ cyclicFactors a t, ∀ j ≤ t, ∀ m ≤ t,
      zOf w j - zOf w m ≤ Real.log B / Real.log 2 := by
    intro w hw j hj m hm
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    have hj_id := htele i j hj
    have hm_id := htele i m hm
    have hy0 : (0 : ℝ) < (valOrbitState a i : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 i
    have hyj : (0 : ℝ) < (valOrbitState a (i + j) : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 (i + j)
    have hym : (0 : ℝ) < (valOrbitState a (i + m) : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 (i + m)
    have hlog_ratio : Real.log ((valOrbitState a (i + j) : ℝ) / (valOrbitState a i : ℝ)) -
        Real.log ((valOrbitState a (i + m) : ℝ) / (valOrbitState a i : ℝ)) =
        Real.log ((valOrbitState a (i + j) : ℝ) / (valOrbitState a (i + m) : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hy0.ne', hym.ne']
    have hq_le_R : (valOrbitState a (i + j) : ℝ) / (valOrbitState a (i + m) : ℝ) ≤ R := by
      have h1 : (valOrbitState a (i + j) : ℝ) ≤ (valOrbitMax a : ℝ) := by exact_mod_cast le_valOrbitMax hK (i + j)
      have h2 : (valOrbitMin a : ℝ) ≤ (valOrbitState a (i + m) : ℝ) := by exact_mod_cast valOrbitMin_le hK (i + m)
      dsimp only [R]
      rw [div_le_div_iff₀ hym hymin_pos]
      exact mul_le_mul h1 h2 hymin_pos.le (by positivity)
    have hlog_R : Real.log ((valOrbitState a (i + j) : ℝ) / (valOrbitState a (i + m) : ℝ)) ≤ Real.log R :=
      Real.log_le_log (by positivity) hq_le_R
    have hsum_diff :
        (∑ ℓ ∈ Finset.range m, Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ)))) -
        (∑ ℓ ∈ Finset.range j, Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ)))) ≤
        (t : ℝ) / (3 * X) := by
      have hterm_nn : ∀ ℓ, 0 ≤ Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ))) := fun ℓ => by
        have hy : (0 : ℝ) < (valOrbitState a (i + ℓ) : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 (i + ℓ)
        have hdiv : 0 ≤ d / (3 * (valOrbitState a (i + ℓ) : ℝ)) := by positivity
        exact Real.log_nonneg (by linarith)
      have hterm_le : ∀ ℓ, Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ))) ≤ 1 / (3 * X) := fun ℓ => by
        have hy : (0 : ℝ) < (valOrbitState a (i + ℓ) : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 (i + ℓ)
        have h1 : Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ))) ≤
            d / (3 * (valOrbitState a (i + ℓ) : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ)))
          linarith
        have h2 : d / (3 * (valOrbitState a (i + ℓ) : ℝ)) ≤ 1 / (3 * X) := by
          have hymin : (valOrbitMin a : ℝ) ≤ (valOrbitState a (i + ℓ) : ℝ) := by exact_mod_cast valOrbitMin_le hK (i + ℓ)
          dsimp only [X]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : d * (3 * ((valOrbitMin a : ℝ) / d)) = 3 * (valOrbitMin a : ℝ) := by field_simp [hd_pos.ne']
          linarith
        exact h1.trans h2
      have hsum_m : ∑ ℓ ∈ Finset.range m, Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ))) ≤
          (m : ℝ) * (1 / (3 * X)) := by
        calc _ ≤ ∑ _ℓ ∈ Finset.range m, (1 / (3 * X)) := Finset.sum_le_sum fun ℓ _ => hterm_le ℓ
          _ = (m : ℝ) * (1 / (3 * X)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_j_nn : 0 ≤ ∑ ℓ ∈ Finset.range j, Real.log (1 + d / (3 * (valOrbitState a (i + ℓ) : ℝ))) :=
        Finset.sum_nonneg fun ℓ _ => hterm_nn ℓ
      have hm_le_t : (m : ℝ) * (1 / (3 * X)) ≤ (t : ℝ) / (3 * X) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      linarith
    have hlog_B : Real.log R + (t : ℝ) / (3 * X) ≤ Real.log B := by
      have h1 := Real.log_le_log (by positivity) hRB
      rw [Real.log_mul hR_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1
    rw [le_div_iff₀ hlog2]
    linarith
  -- Partition `cyclicFactors a t` by the argmin index `m ∈ Finset.range (t + 1)` of `zOf w`!
  have hne_rg : (Finset.range (t + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
  let minIdx : List ℕ → ℕ := fun w =>
    Classical.choose (Finset.exists_min_image (Finset.range (t + 1)) (zOf w) hne_rg)
  have hminIdx_spec : ∀ w, minIdx w ∈ Finset.range (t + 1) ∧
      ∀ j ∈ Finset.range (t + 1), zOf w (minIdx w) ≤ zOf w j := fun w =>
    Classical.choose_spec (Finset.exists_min_image (Finset.range (t + 1)) (zOf w) hne_rg)
  rw [Finset.card_eq_sum_card_fiberwise (f := minIdx) (t := Finset.range (t + 1))
      (fun w _ => (hminIdx_spec w).1)]
  unfold discrepancyLiftBound
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_le : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  -- For each `w` in fiber `m`, map `w` to the subset of `ambigSet B t m` where `δ_j = 1`!
  set Fm := (cyclicFactors a t).filter (fun w => minIdx w = m)
  let delta : List ℕ → ℕ → ℤ := fun w j =>
    ⌊(((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * alpha⌋ -
      ((valPrefixSum w j : ℤ) - (valPrefixSum w m : ℤ))
  have hdelta_prop : ∀ w ∈ Fm, ∀ j ≤ t,
      (delta w j = 0 ∨ delta w j = 1) ∧
      (delta w j = 1 → j ∈ ambigSet B t m) := by
    intro w hw j hj
    have hw_fac : w ∈ cyclicFactors a t := (Finset.mem_filter.mp hw).1
    have hw_m : minIdx w = m := (Finset.mem_filter.mp hw).2
    have hlow : 0 ≤ zOf w j - zOf w m := by
      have := (hminIdx_spec w).2 j (Finset.mem_range.mpr (by omega))
      rw [hw_m] at this; linarith
    have hhi : zOf w j - zOf w m ≤ Real.log B / Real.log 2 := hosc w hw_fac j hj m hm_le
    set u : ℝ := (((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * alpha
    have hdiff_eq : zOf w j - zOf w m = (delta w j : ℝ) + Int.fract u := by
      simp only [zOf, delta, u, Int.fract]
      push_cast; ring
    have hfr_nn : 0 ≤ Int.fract u := Int.fract_nonneg u
    have hfr_lt : Int.fract u < 1 := Int.fract_lt_one u
    have hlogB_lt2 : Real.log B / Real.log 2 < 2 := by
      rw [div_lt_iff₀ hlog2]
      have h4 : Real.log B < Real.log (2 ^ (2 : ℕ)) :=
        Real.log_lt_log (by linarith) (by norm_num; exact hB4)
      rw [Real.log_pow] at h4; norm_num at h4; linarith
    have hd_ge0 : (0 : ℤ) ≤ delta w j := by
      have : (-1 : ℝ) < (delta w j : ℝ) := by linarith
      have : (-1 : ℤ) < delta w j := by exact_mod_cast this
      omega
    have hd_lt2 : delta w j < (2 : ℤ) := by
      have : (delta w j : ℝ) < 2 := by linarith
      exact_mod_cast this
    refine ⟨by omega, fun hd1 => ?_⟩
    have hj_ne_m : j ≠ m := by
      rintro rfl
      simp only [delta, sub_self, Int.cast_zero, zero_mul, Int.floor_zero] at hd1
      omega
    have hfr_le : Int.fract u ≤ Real.log (B / 2) / Real.log 2 := by
      have hlog_half : Real.log (B / 2) / Real.log 2 = Real.log B / Real.log 2 - 1 := by
        rw [Real.log_div (by linarith) (by norm_num), sub_div, div_self hlog2.ne']
      rw [hlog_half]
      rw [hd1, Int.cast_one] at hdiff_eq
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_ne_m, hfr_le⟩
  let encode : List ℕ → Finset ℕ := fun w => (ambigSet B t m).filter (fun j => delta w j = 1)
  have hcard_le : Fm.card ≤ (ambigSet B t m).powerset.card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro w _
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    · intro w₁ hw₁ w₂ hw₂ henc
      have hw₁_fac : w₁ ∈ cyclicFactors a t := (Finset.mem_filter.mp hw₁).1
      have hw₂_fac : w₂ ∈ cyclicFactors a t := (Finset.mem_filter.mp hw₂).1
      have hlen1 : w₁.length = t := by
        rcases Finset.mem_image.mp hw₁_fac with ⟨i, _, rfl⟩; exact cyclicFactor_length a i t
      have hlen2 : w₂.length = t := by
        rcases Finset.mem_image.mp hw₂_fac with ⟨i, _, rfl⟩; exact cyclicFactor_length a i t
      have hdelta_eq : ∀ j ≤ t, delta w₁ j = delta w₂ j := by
        intro j hj
        obtain ⟨hd1, himp1⟩ := hdelta_prop w₁ hw₁ j hj
        obtain ⟨hd2, himp2⟩ := hdelta_prop w₂ hw₂ j hj
        rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
        · omega
        · have hj_mem : j ∈ encode w₂ := Finset.mem_filter.mpr ⟨himp2 h2, h2⟩
          rw [← henc] at hj_mem
          have := (Finset.mem_filter.mp hj_mem).2; omega
        · have hj_mem : j ∈ encode w₁ := Finset.mem_filter.mpr ⟨himp1 h1, h1⟩
          rw [henc] at hj_mem
          have := (Finset.mem_filter.mp hj_mem).2; omega
        · omega
      have hps_diff : ∀ j ≤ t,
          (valPrefixSum w₁ j : ℤ) - (valPrefixSum w₁ m : ℤ) =
          (valPrefixSum w₂ j : ℤ) - (valPrefixSum w₂ m : ℤ) := by
        intro j hj
        have hd := hdelta_eq j hj
        dsimp only [delta] at hd; omega
      have hps_m : (valPrefixSum w₁ m : ℤ) = (valPrefixSum w₂ m : ℤ) := by
        have h0 := hps_diff 0 (Nat.zero_le t)
        simp only [valPrefixSum_zero, Nat.cast_zero] at h0; omega
      have hps_eq : ∀ j ≤ t, valPrefixSum w₁ j = valPrefixSum w₂ j := by
        intro j hj
        have := hps_diff j hj
        omega
      apply List.ext_getElem (hlen1.trans hlen2.symm)
      intro n hn1 hn2
      have hnt : n < t := by omega
      have h1 : valPrefixSum w₁ (n + 1) = valPrefixSum w₁ n + w₁[n] := by
        unfold valPrefixSum
        rw [List.take_succ_eq_append_getElem hn1, List.sum_append, List.sum_singleton]
      have h2 : valPrefixSum w₂ (n + 1) = valPrefixSum w₂ n + w₂[n] := by
        unfold valPrefixSum
        rw [List.take_succ_eq_append_getElem hn2, List.sum_append, List.sum_singleton]
      have ha1 := hps_eq n (le_of_lt hnt)
      have ha2 := hps_eq (n + 1) hnt
      omega
  simpa only [Finset.card_powerset] using hcard_le

end Pillar1BlockSeparation

/-! ### 1.2 Exact Finite & Asymptotic Complexity Certificates (`B = 2.801` & `B = 2.2305`) -/

section Pillar1ComplexityCertificates

private lemma valWord_log_gap_bounds {a : List ℕ} (ha : IsPrimitivePosValWord a) :
    0 < (a.sum : ℝ) * Real.log 2 - (a.length : ℝ) * Real.log 3 ∧
    (a.sum : ℝ) * Real.log 2 - (a.length : ℝ) * Real.log 3 <
      (a.length : ℝ) * (valReducedDenom a : ℝ) / (3 * (valOrbitMin a : ℝ)) := by
  obtain ⟨hK, _, h32, _⟩ := ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (a.sum : ℝ) * Real.log 2 - (a.length : ℝ) * Real.log 3 := by
    have h32R : (3 : ℝ) ^ a.length < (2 : ℝ) ^ a.sum := by exact_mod_cast h32
    have h := Real.log_lt_log (by positivity) h32R
    rw [Real.log_pow, Real.log_pow] at h
    linarith
  refine ⟨hpos, ?_⟩
  set K := a.length
  set d : ℝ := (valReducedDenom a : ℝ)
  have hd_pos : 0 < d := by dsimp only [d]; exact_mod_cast valReducedDenom_pos h32
  have hymin_pos : (0 : ℝ) < (valOrbitMin a : ℝ) := by exact_mod_cast valOrbitMin_pos hK h32
  -- Telescope `log(y_j / y_0)` for `j = 0..K`:
  have htele : ∀ j : ℕ,
      Real.log ((valOrbitState a j : ℝ) / (valOrbitState a 0 : ℝ)) =
        (j : ℝ) * Real.log 3 - ((cyclicFactor a 0 j).sum : ℝ) * Real.log 2 +
        ∑ ℓ ∈ Finset.range j, Real.log (1 + d / (3 * (valOrbitState a ℓ : ℝ))) := by
    intro j
    induction j with
    | zero =>
      simp only [cyclicFactor_zero, List.sum_nil, Nat.cast_zero, zero_mul, sub_zero,
        Finset.range_zero, Finset.sum_empty, add_zero]
      have hy0 : (valOrbitState a 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast valOrbitState_pos hK h32 0)
      rw [div_self hy0, Real.log_one]
    | succ j ih =>
      have hy0 : (0 : ℝ) < (valOrbitState a 0 : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 0
      have hyj : (0 : ℝ) < (valOrbitState a j : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 j
      have hyj1 : (0 : ℝ) < (valOrbitState a (j + 1) : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 (j + 1)
      have hstepR : (2 : ℝ) ^ valAt a j * (valOrbitState a (j + 1) : ℝ) =
          3 * (valOrbitState a j : ℝ) + d := by
        dsimp only [d]; exact_mod_cast valOrbitState_step hK h32 j
      have hratio : (valOrbitState a (j + 1) : ℝ) / (valOrbitState a j : ℝ) =
          (3 / (2 : ℝ) ^ valAt a j) * (1 + d / (3 * (valOrbitState a j : ℝ))) := by
        have h2p : (2 : ℝ) ^ valAt a j ≠ 0 := by positivity
        field_simp [hyj.ne', h2p]; linarith
      have hdiv : (valOrbitState a (j + 1) : ℝ) / (valOrbitState a 0 : ℝ) =
          ((valOrbitState a j : ℝ) / (valOrbitState a 0 : ℝ)) *
          ((valOrbitState a (j + 1) : ℝ) / (valOrbitState a j : ℝ)) := by
        field_simp [hy0.ne', hyj.ne']
      rw [hdiv, Real.log_mul (by positivity) (by positivity), ih, hratio,
          Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num) (by positivity),
          Real.log_pow, cyclicFactor_concat, List.sum_append, List.sum_singleton,
          Finset.sum_range_succ, Nat.zero_add]
      push_cast; ring
  have hK_eq := htele K
  have hwrap : valOrbitState a K = valOrbitState a 0 := by
    rw [← valOrbitState_mod a K, Nat.mod_self, ← valOrbitState_mod a 0, Nat.zero_mod]
  have hy0 : (valOrbitState a 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast valOrbitState_pos hK h32 0)
  rw [hwrap, div_self hy0, Real.log_one, cyclicFactor_zero_self] at hK_eq
  have hgap_eq : (a.sum : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      ∑ ℓ ∈ Finset.range K, Real.log (1 + d / (3 * (valOrbitState a ℓ : ℝ))) := by linarith
  rw [hgap_eq]
  have hlt_term : ∀ ℓ ∈ Finset.range K,
      Real.log (1 + d / (3 * (valOrbitState a ℓ : ℝ))) < d / (3 * (valOrbitMin a : ℝ)) := by
    intro ℓ _
    have hyℓ : (0 : ℝ) < (valOrbitState a ℓ : ℝ) := by exact_mod_cast valOrbitState_pos hK h32 ℓ
    have hu_pos : 0 < d / (3 * (valOrbitState a ℓ : ℝ)) := by positivity
    have hlog_lt : Real.log (1 + d / (3 * (valOrbitState a ℓ : ℝ))) <
        d / (3 * (valOrbitState a ℓ : ℝ)) := by
      have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + d / (3 * (valOrbitState a ℓ : ℝ)))
        (by linarith)
      linarith
    have hle_min : d / (3 * (valOrbitState a ℓ : ℝ)) ≤ d / (3 * (valOrbitMin a : ℝ)) := by
      have hmin : (valOrbitMin a : ℝ) ≤ (valOrbitState a ℓ : ℝ) := by exact_mod_cast valOrbitMin_le hK ℓ
      exact div_le_div_of_nonneg_left hd_pos.le (by positivity) (by linarith)
    exact lt_of_lt_of_le hlog_lt hle_min
  have hne_K : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  calc ∑ ℓ ∈ Finset.range K, Real.log (1 + d / (3 * (valOrbitState a ℓ : ℝ)))
      < ∑ _ℓ ∈ Finset.range K, (d / (3 * (valOrbitMin a : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty hne_K hlt_term
    _ = (K : ℝ) * d / (3 * (valOrbitMin a : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma valOrbit_span_ge {a : List ℕ} (ha : IsPrimitivePosValWord a) :
    2 * (a.length - 1) ≤ valOrbitMax a - valOrbitMin a := by
  have ⟨hK, hpos, h32, _⟩ := ha
  have hmin_odd : valOrbitMin a % 2 = 1 := by
    have hne : ((Finset.range a.length).image (valOrbitState a)).Nonempty :=
      ⟨valOrbitState a 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    unfold valOrbitMin; simp only [hne, ↓reduceDIte]
    rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨i, _, hi⟩
    rw [← hi]; exact valOrbitState_odd hK hpos h32 i
  set M := (valOrbitMax a - valOrbitMin a) / 2 + 1
  have hcard : (Finset.range a.length).card ≤ (Finset.range M).card := by
    refine Finset.card_le_card_of_injOn (fun i => (valOrbitState a i - valOrbitMin a) / 2) ?_ ?_
    · intro i _
      simp only [Finset.mem_coe, Finset.mem_range]
      have hle := le_valOrbitMax hK i
      have hge := valOrbitMin_le hK i
      dsimp only [M]; omega
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      have hoi := valOrbitState_odd hK hpos h32 i
      have hoj := valOrbitState_odd hK hpos h32 j
      have hgi := valOrbitMin_le hK i
      have hgj := valOrbitMin_le hK j
      have hy_eq : valOrbitState a i = valOrbitState a j := by dsimp only at heq; omega
      exact valOrbitState_injOn ha (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hy_eq
  rw [Finset.card_range, Finset.card_range] at hcard
  dsimp only [M] at hcard; omega

/-- Fast structural-recursion helper finding the largest power of `2` not exceeding `n`. -/
def pow2FloorAux : ℕ → ℕ → ℕ → ℕ
  | 0, p, _ => p
  | fuel + 1, p, n => if 2 * p ≤ n then pow2FloorAux fuel (2 * p) n else p

/-- Largest power of `2` not exceeding `3 ^ d` (i.e. `2 ^ ⌊d * log₂ 3⌋`). -/
def pow2Floor3 (d : ℕ) : ℕ :=
  pow2FloorAux (2 * d) 1 (3 ^ d)

/-- Exact pure-`ℕ` positive-shift ambiguity test for `B = 2801 / 1000`. -/
def hitPos2801 (d : ℕ) : Bool :=
  decide (2000 * 3 ^ d ≤ 2801 * pow2Floor3 d)

/-- Exact pure-`ℕ` negative-shift ambiguity test for `B = 2801 / 1000`. -/
def hitNeg2801 (d : ℕ) : Bool :=
  decide (4000 * pow2Floor3 d ≤ 2801 * 3 ^ d)

/-- Exact pure-`ℕ` ambiguity count `E_{2.801}(t, i)` for `i ≤ t`. -/
def ambigCount2801 (t i : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun j =>
    j ≠ i ∧ (if i < j then hitPos2801 (j - i) else hitNeg2801 (i - j)) = true)).card

/-- Fast list-based version of `ambigCount2801` for `decide +kernel`. -/
def ambigCount2801List (t i : ℕ) : ℕ :=
  (List.range (t + 1)).countP (fun j =>
    j != i && (if i < j then hitPos2801 (j - i) else hitNeg2801 (i - j)))

/-- Pure-`ℕ` discrepancy-lift complexity bound `P_{2.801}(t)` for `decide +kernel`. -/
def complexityBound2801 (t : ℕ) : ℕ :=
  ((List.range (t + 1)).map (fun i => 2 ^ ambigCount2801List t i)).sum

private lemma pow2FloorAux_spec :
    ∀ (fuel k n : ℕ), 2 ^ k ≤ n → n < 2 ^ (k + fuel + 1) →
      ∃ e : ℕ, pow2FloorAux fuel (2 ^ k) n = 2 ^ e ∧ 2 ^ e ≤ n ∧ n < 2 ^ (e + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k n hle hlt
    exact ⟨k, rfl, hle, by simpa using hlt⟩
  | succ fuel ih =>
    intro k n hle hlt
    unfold pow2FloorAux
    have h2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    rw [h2]
    by_cases h : 2 ^ (k + 1) ≤ n
    · simp only [h, ↓reduceIte]
      exact ih (k + 1) n h (by rw [show k + 1 + fuel + 1 = k + (fuel + 1) + 1 by omega]; exact hlt)
    · simp only [h, ↓reduceIte]
      exact ⟨k, rfl, hle, by omega⟩

private lemma pow2Floor3_spec (d : ℕ) :
    ∃ e : ℕ, pow2Floor3 d = 2 ^ e ∧ 2 ^ e ≤ 3 ^ d ∧ 3 ^ d < 2 ^ (e + 1) := by
  unfold pow2Floor3
  have h1 : 2 ^ 0 ≤ 3 ^ d := by rw [pow_zero]; exact Nat.one_le_pow d 3 (by decide)
  have h2 : 3 ^ d < 2 ^ (0 + 2 * d + 1) := by
    have h34 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
    have h42 : 4 ^ d = 2 ^ (2 * d) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hlt : 2 ^ (2 * d) < 2 ^ (2 * d + 1) := by
      rw [pow_succ']
      have hpos2 : 0 < 2 ^ (2 * d) := by positivity
      omega
    rw [Nat.zero_add]; omega
  exact pow2FloorAux_spec (2 * d) 0 (3 ^ d) h1 h2

private lemma three_pow_ne_two_pow {d e : ℕ} (hd : 1 ≤ d) : 3 ^ d ≠ 2 ^ e := by
  intro h
  cases e with
  | zero =>
    rw [pow_zero] at h
    have : 3 ≤ 3 ^ d := by calc 3 = 3 ^ 1 := by ring
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  | succ e =>
    have h3all : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have h3 : 3 ^ d % 2 = 1 := h3all d
    have h2 : 2 ^ (e + 1) % 2 = 0 := by rw [pow_succ']; exact Nat.mul_mod_right 2 _
    omega

private lemma fract_pos_alpha_le_iff {d : ℕ} (_hd : 1 ≤ d) :
    Int.fract ((d : ℝ) * alpha) ≤ Real.log ((2801 / 1000 : ℝ) / 2) / Real.log 2 ↔
      hitPos2801 d = true := by
  obtain ⟨e, he_eq, hle, hlt⟩ := pow2Floor3_spec d
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (e : ℝ) ≤ (d : ℝ) * alpha := by
    unfold alpha; rw [mul_div_assoc', le_div_iff₀ hlog2]
    have hR : (2 : ℝ) ^ e ≤ (3 : ℝ) ^ d := by exact_mod_cast hle
    have h := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hhi : (d : ℝ) * alpha < (e : ℝ) + 1 := by
    unfold alpha; rw [mul_div_assoc', div_lt_iff₀ hlog2]
    have hR : (3 : ℝ) ^ d < (2 : ℝ) ^ (e + 1) := by exact_mod_cast hlt
    have h := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hfl : ⌊(d : ℝ) * alpha⌋ = (e : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hfr : Int.fract ((d : ℝ) * alpha) = Real.log ((3 : ℝ) ^ d / (2 : ℝ) ^ e) / Real.log 2 := by
    rw [Int.fract, hfl, Int.cast_natCast, Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, sub_div, mul_div_cancel_right₀ _ hlog2.ne']
    unfold alpha; ring
  rw [hfr, div_le_div_iff_of_pos_right hlog2, Real.log_le_log_iff (by positivity) (by norm_num)]
  unfold hitPos2801
  rw [decide_eq_true_eq, he_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  rw [div_le_iff₀ h2pos]
  constructor
  · intro h
    have hR : (2000 : ℝ) * (3 : ℝ) ^ d ≤ 2801 * (2 : ℝ) ^ e := by linarith
    exact_mod_cast hR
  · intro h
    have hR : (2000 : ℝ) * (3 : ℝ) ^ d ≤ 2801 * (2 : ℝ) ^ e := by exact_mod_cast h
    linarith

private lemma fract_neg_alpha_le_iff {d : ℕ} (hd : 1 ≤ d) :
    Int.fract (-(d : ℝ) * alpha) ≤ Real.log ((2801 / 1000 : ℝ) / 2) / Real.log 2 ↔
      hitNeg2801 d = true := by
  obtain ⟨e, he_eq, hle, hlt⟩ := pow2Floor3_spec d
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstrict : 2 ^ e < 3 ^ d := lt_of_le_of_ne hle (three_pow_ne_two_pow hd).symm
  have hlo : (e : ℝ) < (d : ℝ) * alpha := by
    unfold alpha; rw [mul_div_assoc', lt_div_iff₀ hlog2]
    have hR : (2 : ℝ) ^ e < (3 : ℝ) ^ d := by exact_mod_cast hstrict
    have h := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hhi : (d : ℝ) * alpha < (e : ℝ) + 1 := by
    unfold alpha; rw [mul_div_assoc', div_lt_iff₀ hlog2]
    have hR : (3 : ℝ) ^ d < (2 : ℝ) ^ (e + 1) := by exact_mod_cast hlt
    have h := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hfl : ⌊-(d : ℝ) * alpha⌋ = -((e + 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hfr : Int.fract (-(d : ℝ) * alpha) = Real.log ((2 : ℝ) ^ (e + 1) / (3 : ℝ) ^ d) / Real.log 2 := by
    rw [Int.fract, hfl, Int.cast_neg, Int.cast_natCast, Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, sub_div, mul_div_cancel_right₀ _ hlog2.ne']
    unfold alpha; push_cast; ring
  rw [hfr, div_le_div_iff_of_pos_right hlog2, Real.log_le_log_iff (by positivity) (by norm_num)]
  unfold hitNeg2801
  rw [decide_eq_true_eq, he_eq]
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  rw [div_le_iff₀ h3pos, pow_succ']
  constructor
  · intro h
    have hR : (4000 : ℝ) * (2 : ℝ) ^ e ≤ 2801 * (3 : ℝ) ^ d := by linarith
    exact_mod_cast hR
  · intro h
    have hR : (4000 : ℝ) * (2 : ℝ) ^ e ≤ 2801 * (3 : ℝ) ^ d := by exact_mod_cast h
    linarith

private lemma ambigCount2801List_eq_card (t i : ℕ) :
    ambigCount2801List t i = (ambigSet (2801 / 1000) t i).card := by
  have h1 : ambigCount2801List t i = ambigCount2801 t i := by
    unfold ambigCount2801List ambigCount2801
    rw [List.countP_eq_length_filter]
    have hnodup : (List.range (t + 1)).Nodup := List.nodup_range
    have hto : ((List.range (t + 1)).filter (fun j =>
        j != i && (if i < j then hitPos2801 (j - i) else hitNeg2801 (i - j)))).toFinset =
        (Finset.range (t + 1)).filter (fun j =>
          j ≠ i ∧ (if i < j then hitPos2801 (j - i) else hitNeg2801 (i - j)) = true) := by
      ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
        Finset.mem_range, Bool.and_eq_true, bne_iff_ne]
    rw [← hto, List.toFinset_card_of_nodup (hnodup.filter _)]
  rw [h1]
  unfold ambigCount2801 ambigSet
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _ hne
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    have hsub : ((((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * alpha) = ((j - i : ℕ) : ℝ) * alpha := by
      rw [Nat.cast_sub (le_of_lt hij)]; push_cast; ring
    rw [hsub]
    exact (fract_pos_alpha_le_iff (by omega)).symm
  · simp only [hij, ↓reduceIte]
    have hji : j < i := by omega
    have hsub : ((((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * alpha) = -((i - j : ℕ) : ℝ) * alpha := by
      rw [Nat.cast_sub (le_of_lt hji)]; push_cast; ring
    rw [hsub]
    exact (fract_neg_alpha_le_iff (by omega)).symm

private lemma complexityBound2801_eq (t : ℕ) :
    complexityBound2801 t = discrepancyLiftBound (2801 / 1000) t := by
  unfold complexityBound2801 discrepancyLiftBound
  have hsum : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Finset.sum_range_succ, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ambigCount2801List_eq_card]

/-- Pure-`ℕ` finite complexity check covering `26 ≤ t ≤ 57` for `B = 2801 / 1000`. -/
def checkFiniteComplexity2801 : Bool :=
  (List.range 32).all (fun k =>
    let t := k + 26
    decide (complexityBound2801 t ^ 5 < 100 * 3 ^ (2 * t - 2)))

private lemma finite_complexity_2801_cert :
    ∀ t : ℕ, 26 ≤ t → t ≤ 57 →
      (discrepancyLiftBound (2801 / 1000) t) ^ 5 < 100 * 3 ^ (2 * t - 2) := by
  have hcert : checkFiniteComplexity2801 = true := by decide +kernel
  intro t ht1 ht2
  rw [← complexityBound2801_eq]
  unfold checkFiniteComplexity2801 at hcert
  rw [List.all_eq_true] at hcert
  have hmem : t - 26 ∈ List.range 32 := List.mem_range.mpr (by omega)
  have h := hcert (t - 26) hmem
  simp only [show t - 26 + 26 = t by omega, decide_eq_true_eq] at h
  exact h

/-- 12-step ambiguity upper bound for `B = 2801 / 1000` via 6-step pairing (`{6 α} ∈ (1/2, 51/100)`). -/
private lemma discrepancyLiftBound_2801_le (t : ℕ) :
    discrepancyLiftBound (2801 / 1000) t ≤ (t + 1) * 2 ^ ((t + 1) / 2 + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log ((2801 / 1000 : ℝ) / 2) / Real.log 2 ≤ 243 / 500 := by
    rw [div_le_iff₀ hlog2]
    have hpow : (2801 : ℕ) ^ 500 < 2 ^ 243 * 2000 ^ 500 := by decide +kernel
    have hR : ((2801 / 2000 : ℝ)) ^ (500 : ℕ) < (2 : ℝ) ^ (243 : ℕ) := by
      have h' : (2801 : ℝ) ^ (500 : ℕ) < (2 : ℝ) ^ (243 : ℕ) * (2000 : ℝ) ^ (500 : ℕ) := by
        exact_mod_cast hpow
      rw [div_pow, div_lt_iff₀ (by positivity)]; exact h'
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    have heq : ((2801 / 1000 : ℝ) / 2) = 2801 / 2000 := by norm_num
    rw [heq]; linarith
  -- `{6 * alpha} ∈ (1/2, 51/100)` from `2 * 512^2 < 729^2` and `729^100 < 2^51 * 512^100`:
  have h6_lo : (9 : ℝ) + 1 / 2 < 6 * alpha := by
    unfold alpha; rw [mul_div_assoc', lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
  have h6_hi : 6 * alpha < (9 : ℝ) + 51 / 100 := by
    unfold alpha; rw [mul_div_assoc', div_lt_iff₀ hlog2]
    have hpow : (3 : ℕ) ^ 600 < 2 ^ 951 := by decide +kernel
    have hR : (3 : ℝ) ^ (600 : ℕ) < (2 : ℝ) ^ (951 : ℕ) := by exact_mod_cast hpow
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
  have hpair_disj : ∀ x : ℝ, ¬ (Int.fract x ≤ 243 / 500 ∧ Int.fract (x + 6 * alpha) ≤ 243 / 500) := by
    rintro x ⟨hx, hx6⟩
    set n : ℤ := ⌊x⌋
    set f : ℝ := Int.fract x
    have hf_nn : 0 ≤ f := Int.fract_nonneg x
    have hdecomp : x + 6 * alpha = ((n + 9 : ℤ) : ℝ) + (f + (6 * alpha - 9)) := by
      dsimp only [n, f, Int.fract]; push_cast; ring
    have hlo' : (1 / 2 : ℝ) < f + (6 * alpha - 9) := by linarith
    have hhi' : f + (6 * alpha - 9) < 1 := by linarith
    have hfl : ⌊x + 6 * alpha⌋ = n + 9 := by
      rw [Int.floor_eq_iff, hdecomp]; push_cast; exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract (x + 6 * alpha) = f + (6 * alpha - 9) := by
      rw [Int.fract, hfl, hdecomp]; push_cast; ring
    linarith
  have hrem_le : ∀ (x : ℝ) (r : ℕ), r ≤ 12 →
      ((Finset.range r).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500)).card ≤ min r 6 := by
    intro x r hr
    by_cases hr6 : r ≤ 6
    · rw [min_eq_left hr6]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    · rw [min_eq_right (by omega)]
      -- Map `k ∈ range r` to `k % 6 ∈ range 6`; fibers have size ≤ 1 by `hpair_disj`!
      have hcard : ((Finset.range r).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500)).card ≤
          (Finset.range 6).card := by
        refine Finset.card_le_card_of_injOn (fun k => k % 6) ?_ ?_
        · intro k _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt k (by decide)))
        · intro k₁ hk₁ k₂ hk₂ hmod
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
          by_contra hne
          dsimp only at hmod
          have hdiff : (k₂ = k₁ + 6) ∨ (k₁ = k₂ + 6) := by omega
          rcases hdiff with rfl | rfl
          · apply hpair_disj (x + (k₁ : ℝ) * alpha)
            refine ⟨hk₁.2, ?_⟩
            have heq : x + ((k₁ + 6 : ℕ) : ℝ) * alpha = (x + (k₁ : ℝ) * alpha) + 6 * alpha := by
              push_cast; ring
            rw [← heq]; exact hk₂.2
          · apply hpair_disj (x + (k₂ : ℝ) * alpha)
            refine ⟨hk₂.2, ?_⟩
            have heq : x + ((k₂ + 6 : ℕ) : ℝ) * alpha = (x + (k₂ : ℝ) * alpha) + 6 * alpha := by
              push_cast; ring
            rw [← heq]; exact hk₁.2
      rwa [Finset.card_range] at hcard
  have hgen_le : ∀ (q : ℕ) (x : ℝ) (r : ℕ), r < 12 →
      ((Finset.range (12 * q + r)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500)).card ≤
        6 * q + min r 6 := by
    intro q
    induction q with
    | zero =>
      intro x r hr; simpa using hrem_le x r (le_of_lt hr)
    | succ q ih =>
      intro x r hr
      set N := 12 * q + r
      have hsplit : (Finset.range (12 * (q + 1) + r)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500) =
          ((Finset.range N).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500)) ∪
          ((Finset.Ico N (N + 12)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hk, hp⟩
          by_cases hN : k < N
          · exact Or.inl ⟨hN, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
        · rintro (⟨hk, hp⟩ | ⟨⟨_, hk⟩, hp⟩) <;> exact ⟨by omega, hp⟩
      rw [hsplit]
      have hcard_u := Finset.card_union_le
        ((Finset.range N).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500))
        ((Finset.Ico N (N + 12)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500))
      have htail : ((Finset.Ico N (N + 12)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500)).card =
          ((Finset.range 12).filter (fun k : ℕ => Int.fract ((x + (N : ℝ) * alpha) + (k : ℝ) * alpha) ≤ 243 / 500)).card := by
        refine Finset.card_bij (fun k _ => k - N) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
          refine ⟨by omega, ?_⟩
          have heq : (x + (N : ℝ) * alpha) + ((k - N : ℕ) : ℝ) * alpha = x + (k : ℝ) * alpha := by
            rw [Nat.cast_sub hk.1.1]; ring
          rw [heq]; exact hk.2
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂; omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_range] at hb
          refine ⟨N + b, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have heq : x + ((N + b : ℕ) : ℝ) * alpha = (x + (N : ℝ) * alpha) + (b : ℝ) * alpha := by
            push_cast; ring
          rw [heq]; exact hb.2
      have h12 := hrem_le (x + (N : ℝ) * alpha) 12 le_rfl
      rw [min_eq_right (by decide : 6 ≤ 12)] at h12
      have hih := ih x r hr
      change ((Finset.range N).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 243 / 500)).card ≤
          6 * q + min r 6 at hih
      omega
  unfold discrepancyLiftBound
  calc ∑ i ∈ Finset.range (t + 1), 2 ^ (ambigSet (2801 / 1000) t i).card
      ≤ ∑ _i ∈ Finset.range (t + 1), 2 ^ ((t + 1) / 2 + 2) := by
        refine Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide) ?_
        have hi_lt : i < t + 1 := Finset.mem_range.mp hi
        set S_all := (Finset.range (t + 1)).filter (fun j : ℕ => Int.fract (-(i : ℝ) * alpha + (j : ℝ) * alpha) ≤ 243 / 500)
        have hsub : ambigSet (2801 / 1000) t i ⊆ S_all.erase i := by
          intro j hj
          simp only [ambigSet, Finset.mem_filter, Finset.mem_range] at hj
          refine Finset.mem_erase.mpr ⟨hj.2.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, ?_⟩⟩
          have heq : -(i : ℝ) * alpha + (j : ℝ) * alpha = (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * alpha := by
            push_cast; ring
          rw [heq]; exact hj.2.2.trans hL
        have hi_mem : i ∈ S_all := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ?_⟩
          have : -(i : ℝ) * alpha + (i : ℝ) * alpha = 0 := by ring
          rw [this, Int.fract_zero]; norm_num
        have hcard_le : (ambigSet (2801 / 1000) t i).card ≤ S_all.card - 1 := by
          calc (ambigSet (2801 / 1000) t i).card ≤ (S_all.erase i).card := Finset.card_le_card hsub
            _ = S_all.card - 1 := Finset.card_erase_of_mem hi_mem
        have hdiv := Nat.div_add_mod (t + 1) 12
        have hmod_lt := Nat.mod_lt (t + 1) (by decide : 0 < 12)
        have hS_le : S_all.card ≤ 6 * ((t + 1) / 12) + min ((t + 1) % 12) 6 := by
          have := hgen_le ((t + 1) / 12) (-(i : ℝ) * alpha) ((t + 1) % 12) hmod_lt
          rwa [hdiv] at this
        omega
    _ = (t + 1) * 2 ^ ((t + 1) / 2 + 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- General circle-grid pigeonhole bound: if `Nat.Coprime p q`, `0 ≤ q * α - p ≤ ε`,
`L + ε < 1`, and `q * (L + ε) < m`, then ANY `q` consecutive shifts `x + r * α` hit
`[0, L]` at most `m` times! -/
private lemma circle_grid_hit_bound {p q m : ℕ} {L ε : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hlo : 0 ≤ (q : ℝ) * alpha - (p : ℝ)) (hhi : (q : ℝ) * alpha - (p : ℝ) ≤ ε)
    (hL0 : 0 ≤ L) (hε0 : 0 ≤ ε) (_hsum1 : L + ε < 1)
    (hm : (q : ℝ) * (L + ε) < (m : ℝ)) (x : ℝ) :
    ((Finset.range q).filter (fun r : ℕ => Int.fract (x + (r : ℝ) * alpha) ≤ L)).card ≤ m := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set δ : ℝ := ((q : ℝ) * alpha - (p : ℝ)) / (q : ℝ)
  have hδ_nn : 0 ≤ δ := div_nonneg hlo hqpos.le
  set qx : ℝ := (q : ℝ) * x
  set t0 : ℝ := Int.fract qx / (q : ℝ)
  have ht0_nn : 0 ≤ t0 := div_nonneg (Int.fract_nonneg qx) hqpos.le
  have ht0_lt : t0 < 1 / (q : ℝ) := div_lt_div_of_pos_right (Int.fract_lt_one qx) hqpos
  -- For each `r < q`, let `k(r) := ((⌊qx⌋ + r * p) % q).toNat ∈ range q`!
  let kOf : ℕ → ℕ := fun r => ((⌊qx⌋ + (r : ℤ) * (p : ℤ)) % (q : ℤ)).toNat
  have hkOf_lt : ∀ r, kOf r < q := by
    intro r
    have hnn : 0 ≤ (⌊qx⌋ + (r : ℤ) * (p : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (show q ≠ 0 by omega))
    have hlt : (⌊qx⌋ + (r : ℤ) * (p : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast (show 0 < q by omega))
    dsimp only [kOf]; omega
  have hkOf_inj : Set.InjOn kOf ↑(Finset.range q) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hnn1 : 0 ≤ (⌊qx⌋ + (r₁ : ℤ) * (p : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ (⌊qx⌋ + (r₂ : ℤ) * (p : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_eq : (⌊qx⌋ + (r₁ : ℤ) * (p : ℤ)) % (q : ℤ) = (⌊qx⌋ + (r₂ : ℤ) * (p : ℤ)) % (q : ℤ) := by
      dsimp only [kOf] at heq; omega
    have hdvd : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (p : ℤ) := by
      have hsub : ((⌊qx⌋ + (r₁ : ℤ) * (p : ℤ)) - (⌊qx⌋ + (r₂ : ℤ) * (p : ℤ))) % (q : ℤ) = 0 := by
        rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
      have h1 : (q : ℤ) ∣ (⌊qx⌋ + (r₁ : ℤ) * (p : ℤ)) - (⌊qx⌋ + (r₂ : ℤ) * (p : ℤ)) :=
        Int.dvd_of_emod_eq_zero hsub
      simpa only [show (⌊qx⌋ + (r₁ : ℤ) * (p : ℤ)) - (⌊qx⌋ + (r₂ : ℤ) * (p : ℤ)) =
        ((r₁ : ℤ) - (r₂ : ℤ)) * (p : ℤ) by ring] using h1
    have hcopZ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hdvd_diff : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
    rcases hdvd_diff with ⟨c, hc⟩
    have hc0 : c = 0 := by
      by_contra hne
      have habs : 1 ≤ |c| := Int.one_le_abs hne
      have h1 : (q : ℤ) ≤ |(r₁ : ℤ) - (r₂ : ℤ)| := by
        rw [hc, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ))]; nlinarith
      have h2 : |(r₁ : ℤ) - (r₂ : ℤ)| < (q : ℤ) := by rw [abs_lt]; omega
      omega
    rw [hc0, mul_zero] at hc; omega
  -- For any `r < q`, `u_r := kOf r / q + t0 ∈ [0, 1)` satisfies `fract(x + r*alpha) = fract(u_r + r*δ)`!
  have hhit_u : ∀ r ∈ Finset.range q, Int.fract (x + (r : ℝ) * alpha) ≤ L →
      (kOf r : ℝ) / (q : ℝ) + t0 ≤ L ∨ 1 - ε ≤ (kOf r : ℝ) / (q : ℝ) + t0 := by
    intro r hr hfr
    have hr_lt : r < q := Finset.mem_range.mp hr
    set u : ℝ := (kOf r : ℝ) / (q : ℝ) + t0
    have hu_nn : 0 ≤ u := by positivity
    have hu_lt1 : u < 1 := by
      have hk1 : (kOf r : ℝ) ≤ (q : ℝ) - 1 := by
        have h' : ((kOf r + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkOf_lt r
        push_cast at h'; linarith
      have : (kOf r : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := div_le_div_of_nonneg_right hk1 hqpos.le
      have hdiv : ((q : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) = 1 := by field_simp [hqpos.ne']; ring
      linarith
    have hxr_eq : ∃ n : ℤ, x + (r : ℝ) * alpha = (n : ℝ) + (u + (r : ℝ) * δ) := by
      set M : ℤ := ⌊qx⌋ + (r : ℤ) * (p : ℤ)
      refine ⟨M / (q : ℤ), ?_⟩
      have hdiv_M : (M : ℝ) = (q : ℝ) * ((M / (q : ℤ) : ℤ) : ℝ) + ((M % (q : ℤ) : ℤ) : ℝ) := by
        have h1 : (q : ℤ) * (M / (q : ℤ)) + M % (q : ℤ) = M := Int.mul_ediv_add_emod M (q : ℤ)
        exact_mod_cast h1.symm
      have hk_eq : (kOf r : ℝ) = ((M % (q : ℤ) : ℤ) : ℝ) := by
        have hnn : 0 ≤ M % (q : ℤ) := Int.emod_nonneg M (by omega)
        have : ((M % (q : ℤ)).toNat : ℤ) = M % (q : ℤ) := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      have hq_alpha : (q : ℝ) * alpha = (p : ℝ) + (q : ℝ) * δ := by
        dsimp only [δ]; field_simp [hqpos.ne']; ring
      have hqx_eq : (q : ℝ) * x = (⌊qx⌋ : ℝ) + Int.fract qx := (Int.floor_add_fract qx).symm
      have hmul : (q : ℝ) * (x + (r : ℝ) * alpha) = (q : ℝ) * (((M / (q : ℤ) : ℤ) : ℝ) + (u + (r : ℝ) * δ)) := by
        dsimp only [u, t0]
        rw [mul_add, show (q : ℝ) * ((r : ℝ) * alpha) = (r : ℝ) * ((q : ℝ) * alpha) by ring, hq_alpha]
        have hqmul : (q : ℝ) * (((M / (q : ℤ) : ℤ) : ℝ) + ((kOf r : ℝ) / (q : ℝ) + Int.fract qx / (q : ℝ) + (r : ℝ) * δ)) =
            (q : ℝ) * ((M / (q : ℤ) : ℤ) : ℝ) + (kOf r : ℝ) + Int.fract qx + (r : ℝ) * ((q : ℝ) * δ) := by
          field_simp [hqpos.ne']; ring
        rw [hqmul, hk_eq, ← hdiv_M]
        have hMR : (M : ℝ) = (⌊qx⌋ : ℝ) + (r : ℝ) * (p : ℝ) := by dsimp only [M]; push_cast; ring
        rw [hMR]
        linarith
      exact mul_left_cancel₀ hqpos.ne' hmul
    rcases hxr_eq with ⟨n, hn⟩
    have hrδ_nn : 0 ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg r) hδ_nn
    by_contra hmid
    push Not at hmid
    rcases hmid with ⟨hu_gt, hu_lt⟩
    have hrδ_le : (r : ℝ) * δ ≤ ε := by
      have hr_leR : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_lt hr_lt)
      calc (r : ℝ) * δ ≤ (q : ℝ) * δ := mul_le_mul_of_nonneg_right hr_leR hδ_nn
        _ = (q : ℝ) * alpha - (p : ℝ) := by dsimp only [δ]; field_simp [hqpos.ne']
        _ ≤ ε := hhi
    have hsum_lt1 : u + (r : ℝ) * δ < 1 := by linarith
    have hsum_nn : 0 ≤ u + (r : ℝ) * δ := by linarith
    have hfl : ⌊x + (r : ℝ) * alpha⌋ = n := by
      rw [Int.floor_eq_iff, hn]; exact ⟨by linarith, by linarith⟩
    have hfr_eq : Int.fract (x + (r : ℝ) * alpha) = u + (r : ℝ) * δ := by
      rw [Int.fract, hfl, hn]; ring
    linarith
  -- Map hitting `r` to `z(r) ∈ ℤ` in `[-q * ε - q * t0, q * L - q * t0]`!
  set H := (Finset.range q).filter (fun r : ℕ => Int.fract (x + (r : ℝ) * alpha) ≤ L)
  let zOf : ℕ → ℤ := fun r =>
    if (kOf r : ℝ) / (q : ℝ) + t0 ≤ L then (kOf r : ℤ) else (kOf r : ℤ) - (q : ℤ)
  have hz_inj : Set.InjOn zOf ↑H := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁' := (Finset.mem_filter.mp hr₁).1
    have hr₂' := (Finset.mem_filter.mp hr₂).1
    have hk1 := hkOf_lt r₁
    have hk2 := hkOf_lt r₂
    dsimp only [zOf] at heq
    split_ifs at heq with c1 c2
    · exact hkOf_inj hr₁' hr₂' (by omega)
    · omega
    · omega
    · exact hkOf_inj hr₁' hr₂' (by omega)
  have hz_bounds : ∀ r ∈ H,
      -(q : ℝ) * ε - (q : ℝ) * t0 ≤ (zOf r : ℝ) ∧ (zOf r : ℝ) ≤ (q : ℝ) * L - (q : ℝ) * t0 := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hu := hhit_u r hr'.1 hr'.2
    dsimp only [zOf]
    split_ifs with c
    · refine ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ (kOf r : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ (q : ℝ) * ε := mul_nonneg hqpos.le hε0
        have : 0 ≤ (q : ℝ) * t0 := mul_nonneg hqpos.le ht0_nn
        push_cast; linarith
      · have h1 := mul_le_mul_of_nonneg_left c hqpos.le
        have h2 : (q : ℝ) * ((kOf r : ℝ) / (q : ℝ) + t0) = (kOf r : ℝ) + (q : ℝ) * t0 := by
          field_simp [hqpos.ne']
        push_cast; linarith
    · have hge : 1 - ε ≤ (kOf r : ℝ) / (q : ℝ) + t0 := hu.resolve_left c
      refine ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left hge hqpos.le
        have h2 : (q : ℝ) * ((kOf r : ℝ) / (q : ℝ) + t0) = (kOf r : ℝ) + (q : ℝ) * t0 := by
          field_simp [hqpos.ne']
        push_cast; linarith
      · have hk1 : (kOf r : ℝ) < (q : ℝ) := by exact_mod_cast hkOf_lt r
        have hqt1 : (q : ℝ) * t0 < 1 := by
          have := mul_lt_mul_of_pos_left ht0_lt hqpos
          rwa [mul_one_div_cancel hqpos.ne'] at this
        have : (kOf r : ℤ) - (q : ℤ) ≤ -1 := by have := hkOf_lt r; omega
        have hneg1 : ((kOf r : ℤ) - (q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
        have hqL : 0 ≤ (q : ℝ) * L := mul_nonneg hqpos.le hL0
        push_cast at hneg1 ⊢; linarith
  rcases H.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le m
  · set Z := H.image zOf
    have hZ_card : Z.card = H.card := Finset.card_image_of_injOn hz_inj
    have hZ_ne : Z.Nonempty := hne.image zOf
    set zmin := Z.min' hZ_ne
    set zmax := Z.max' hZ_ne
    have hmin_mem : zmin ∈ Z := Finset.min'_mem Z hZ_ne
    have hmax_mem : zmax ∈ Z := Finset.max'_mem Z hZ_ne
    rcases Finset.mem_image.mp hmin_mem with ⟨rmin, hrmin, hrmin_eq⟩
    rcases Finset.mem_image.mp hmax_mem with ⟨rmax, hrmax, hrmax_eq⟩
    have hlo_z := (hz_bounds rmin hrmin).1
    have hhi_z := (hz_bounds rmax hrmax).2
    rw [hrmin_eq] at hlo_z
    rw [hrmax_eq] at hhi_z
    have hspan_lt : (zmax : ℝ) - (zmin : ℝ) < (m : ℝ) := by linarith
    have hspan_int : zmax - zmin < (m : ℤ) := by exact_mod_cast hspan_lt
    have hZ_sub : Z ⊆ Finset.Icc zmin zmax := fun z hz =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le Z z hz, Finset.le_max' Z z hz⟩
    have hcard_le : Z.card ≤ (Finset.Icc zmin zmax).card := Finset.card_le_card hZ_sub
    rw [hZ_card, Int.card_Icc] at hcard_le
    omega

/-- All-height ambiguity upper bound for `B = 22305 / 10000` via `q = 665` (`≤ 105`) and `q = 53` (`≤ 9`). -/
private lemma discrepancyLiftBound_22305_le (t : ℕ) :
    discrepancyLiftBound (22305 / 10000) t ≤ (t + 1) * 2 ^ (3 * (t + 1) / 19 + 17) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log ((22305 / 10000 : ℝ) / 2) / Real.log 2 ≤ 63 / 400 := by
    rw [div_le_iff₀ hlog2]
    have hpow : (4461 : ℕ) ^ 400 < 2 ^ 63 * 4000 ^ 400 := by decide +kernel
    have hR : ((4461 / 4000 : ℝ)) ^ (400 : ℕ) < (2 : ℝ) ^ (63 : ℕ) := by
      have h' : (4461 : ℝ) ^ (400 : ℕ) < (2 : ℝ) ^ (63 : ℕ) * (4000 : ℝ) ^ (400 : ℕ) := by
        exact_mod_cast hpow
      rw [div_pow, div_lt_iff₀ (by positivity)]; exact h'
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    have heq : ((22305 / 10000 : ℝ) / 2) = 4461 / 4000 := by norm_num
    rw [heq]; linarith
  -- Use T13's 20-digit log enclosure for `0 ≤ 665 α - 1054 ≤ 1/10000` and `0 ≤ 53 α - 84 ≤ 1/250`:
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log_two_three_enclosure 20 25 20
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (20 : ℕ) := by positivity
  have h665_lo : 0 ≤ (665 : ℝ) * alpha - (1054 : ℝ) := by
    unfold alpha; rw [sub_nonneg, mul_div_assoc', le_div_iff₀ hlog2]
    have hcert : 1054 * log2Hi 20 25 20 ≤ 665 * log3Lo 20 25 20 := by decide +kernel
    have hR : (1054 : ℝ) * (log2Hi 20 25 20 : ℝ) ≤ 665 * (log3Lo 20 25 20 : ℝ) := by exact_mod_cast hcert
    have : (10 : ℝ) ^ (20 : ℕ) * ((1054 : ℝ) * Real.log 2) ≤ (10 : ℝ) ^ (20 : ℕ) * (665 * Real.log 3) := by
      nlinarith
    exact le_of_mul_le_mul_left this h10
  have h665_hi : (665 : ℝ) * alpha - (1054 : ℝ) ≤ 1 / 10000 := by
    unfold alpha
    have hcert : 10000 * 665 * log3Hi 20 25 20 ≤ (10000 * 1054 + 1) * log2Lo 20 25 20 := by decide +kernel
    have hR : (10000 : ℝ) * 665 * (log3Hi 20 25 20 : ℝ) ≤ (10000 * 1054 + 1) * (log2Lo 20 25 20 : ℝ) := by
      exact_mod_cast hcert
    have hmul : (10 : ℝ) ^ (20 : ℕ) * (10000 * 665 * Real.log 3) ≤
        (10 : ℝ) ^ (20 : ℕ) * ((10000 * 1054 + 1) * Real.log 2) := by nlinarith
    have hlog := le_of_mul_le_mul_left hmul h10
    have hdiv : (665 : ℝ) * (Real.log 3 / Real.log 2) ≤ (1054 : ℝ) + 1 / 10000 := by
      rw [mul_div_assoc', div_le_iff₀ hlog2]; linarith
    linarith
  have h53_lo : 0 ≤ (53 : ℝ) * alpha - (84 : ℝ) := by
    unfold alpha; rw [sub_nonneg, mul_div_assoc', le_div_iff₀ hlog2]
    have hcert : 84 * log2Hi 20 25 20 ≤ 53 * log3Lo 20 25 20 := by decide +kernel
    have hR : (84 : ℝ) * (log2Hi 20 25 20 : ℝ) ≤ 53 * (log3Lo 20 25 20 : ℝ) := by exact_mod_cast hcert
    have : (10 : ℝ) ^ (20 : ℕ) * ((84 : ℝ) * Real.log 2) ≤ (10 : ℝ) ^ (20 : ℕ) * (53 * Real.log 3) := by
      nlinarith
    exact le_of_mul_le_mul_left this h10
  have h53_hi : (53 : ℝ) * alpha - (84 : ℝ) ≤ 1 / 250 := by
    unfold alpha
    have hcert : 250 * 53 * log3Hi 20 25 20 ≤ (250 * 84 + 1) * log2Lo 20 25 20 := by decide +kernel
    have hR : (250 : ℝ) * 53 * (log3Hi 20 25 20 : ℝ) ≤ (250 * 84 + 1) * (log2Lo 20 25 20 : ℝ) := by
      exact_mod_cast hcert
    have hmul : (10 : ℝ) ^ (20 : ℕ) * (250 * 53 * Real.log 3) ≤
        (10 : ℝ) ^ (20 : ℕ) * ((250 * 84 + 1) * Real.log 2) := by nlinarith
    have hlog := le_of_mul_le_mul_left hmul h10
    have hdiv : (53 : ℝ) * (Real.log 3 / Real.log 2) ≤ (84 : ℝ) + 1 / 250 := by
      rw [mul_div_assoc', div_le_iff₀ hlog2]; linarith
    linarith
  have hb665 : ∀ x : ℝ, ((Finset.range 665).filter (fun r : ℕ => Int.fract (x + (r : ℝ) * alpha) ≤ 63 / 400)).card ≤ 105 :=
    fun x => circle_grid_hit_bound (p := 1054) (q := 665) (m := 105) (L := 63 / 400) (ε := 1 / 10000)
      (by decide) (by decide) h665_lo h665_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  have hb53 : ∀ x : ℝ, ((Finset.range 53).filter (fun r : ℕ => Int.fract (x + (r : ℝ) * alpha) ≤ 63 / 400)).card ≤ 9 :=
    fun x => circle_grid_hit_bound (p := 84) (q := 53) (m := 9) (L := 63 / 400) (ε := 1 / 250)
      (by decide) (by decide) h53_lo h53_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  -- Block-additivity helper:
  have hblock_add : ∀ (N M : ℕ) (x : ℝ),
      ((Finset.range (N + M)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)).card ≤
      ((Finset.range N).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)).card +
      ((Finset.range M).filter (fun k : ℕ => Int.fract ((x + (N : ℝ) * alpha) + (k : ℝ) * alpha) ≤ 63 / 400)).card := by
    intro N M x
    have hsplit : (Finset.range (N + M)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400) =
        ((Finset.range N).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)) ∪
        ((Finset.Ico N (N + M)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hk, hp⟩
        by_cases hN : k < N
        · exact Or.inl ⟨hN, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      · rintro (⟨hk, hp⟩ | ⟨⟨_, hk⟩, hp⟩) <;> exact ⟨by omega, hp⟩
    rw [hsplit]
    have hle := Finset.card_union_le
      ((Finset.range N).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400))
      ((Finset.Ico N (N + M)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400))
    have hbij : ((Finset.Ico N (N + M)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)).card =
        ((Finset.range M).filter (fun k : ℕ => Int.fract ((x + (N : ℝ) * alpha) + (k : ℝ) * alpha) ≤ 63 / 400)).card := by
      refine Finset.card_bij (fun k _ => k - N) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
        refine ⟨by omega, ?_⟩
        have : (x + (N : ℝ) * alpha) + ((k - N : ℕ) : ℝ) * alpha = x + (k : ℝ) * alpha := by
          rw [Nat.cast_sub hk.1.1]; ring
        rw [this]; exact hk.2
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂; omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        refine ⟨N + b, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have : x + ((N + b : ℕ) : ℝ) * alpha = (x + (N : ℝ) * alpha) + (b : ℝ) * alpha := by
          push_cast; ring
        rw [this]; exact hb.2
    omega
  have hmul665 : ∀ (Q : ℕ) (x : ℝ),
      ((Finset.range (665 * Q)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)).card ≤ 105 * Q := by
    intro Q
    induction Q with
    | zero => intro x; simp
    | succ Q ih =>
      intro x
      rw [show 665 * (Q + 1) = 665 * Q + 665 by ring]
      have h1 := hblock_add (665 * Q) 665 x
      have h2 := ih x
      have h3 := hb665 (x + (665 * Q : ℕ) * alpha)
      omega
  have hmul53 : ∀ (q2 : ℕ) (x : ℝ),
      ((Finset.range (53 * q2)).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)).card ≤ 9 * q2 := by
    intro q2
    induction q2 with
    | zero => intro x; simp
    | succ q2 ih =>
      intro x
      rw [show 53 * (q2 + 1) = 53 * q2 + 53 by ring]
      have h1 := hblock_add (53 * q2) 53 x
      have h2 := ih x
      have h3 := hb53 (x + (53 * q2 : ℕ) * alpha)
      omega
  have hcount_all : ∀ (n : ℕ) (x : ℝ),
      ((Finset.range n).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)).card ≤
        3 * n / 19 + 17 := by
    intro n x
    set Q := n / 665
    set R := n % 665
    have hn : 665 * Q + R = n := Nat.div_add_mod n 665
    have hR_lt : R < 665 := Nat.mod_lt n (by decide)
    set q2 := R / 53
    set r2 := R % 53
    have hR : 53 * q2 + r2 = R := Nat.div_add_mod R 53
    have hr2_lt : r2 < 53 := Nat.mod_lt R (by decide)
    have hstep1 : ((Finset.range n).filter (fun k : ℕ => Int.fract (x + (k : ℝ) * alpha) ≤ 63 / 400)).card ≤
        105 * Q + ((Finset.range R).filter (fun k : ℕ => Int.fract ((x + (665 * Q : ℕ) * alpha) + (k : ℝ) * alpha) ≤ 63 / 400)).card := by
      rw [← hn]
      exact (hblock_add (665 * Q) R x).trans (Nat.add_le_add_right (hmul665 Q x) _)
    set x' := x + (665 * Q : ℕ) * alpha
    have hstep2 : ((Finset.range R).filter (fun k : ℕ => Int.fract (x' + (k : ℝ) * alpha) ≤ 63 / 400)).card ≤
        9 * q2 + 9 := by
      rw [← hR]
      have h1 := hblock_add (53 * q2) r2 x'
      have h2 := hmul53 q2 x'
      have h3 : ((Finset.range r2).filter (fun k : ℕ => Int.fract ((x' + (53 * q2 : ℕ) * alpha) + (k : ℝ) * alpha) ≤ 63 / 400)).card ≤ 9 := by
        have hsub : (Finset.range r2).filter (fun k : ℕ => Int.fract ((x' + (53 * q2 : ℕ) * alpha) + (k : ℝ) * alpha) ≤ 63 / 400) ⊆
            (Finset.range 53).filter (fun k : ℕ => Int.fract ((x' + (53 * q2 : ℕ) * alpha) + (k : ℝ) * alpha) ≤ 63 / 400) :=
          Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hr2_lt))
        exact (Finset.card_le_card hsub).trans (hb53 _)
      omega
    have hq2_le : q2 ≤ 12 := by omega
    have hfinal : 105 * Q + 9 * q2 + 9 ≤ 3 * n / 19 + 17 := by omega
    omega
  unfold discrepancyLiftBound
  calc ∑ i ∈ Finset.range (t + 1), 2 ^ (ambigSet (22305 / 10000) t i).card
      ≤ ∑ _i ∈ Finset.range (t + 1), 2 ^ (3 * (t + 1) / 19 + 17) := by
        refine Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) ?_
        have hsub : ambigSet (22305 / 10000) t i ⊆
            (Finset.range (t + 1)).filter (fun j : ℕ => Int.fract (-(i : ℝ) * alpha + (j : ℝ) * alpha) ≤ 63 / 400) := by
          intro j hj
          simp only [ambigSet, Finset.mem_filter, Finset.mem_range] at hj ⊢
          refine ⟨hj.1, ?_⟩
          have heq : -(i : ℝ) * alpha + (j : ℝ) * alpha = (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * alpha := by
            push_cast; ring
          rw [heq]; exact hj.2.2.trans hL
        exact (Finset.card_le_card hsub).trans (hcount_all (t + 1) (-(i : ℝ) * alpha))
    _ = (t + 1) * 2 ^ (3 * (t + 1) / 19 + 17) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma exp_le_inv_one_sub {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.exp u ≤ 1 / (1 - u) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have h1pos : 0 < 1 - u := by linarith
  have hexp : Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hexp, one_div]
  exact inv_anti₀ h1pos h1

private lemma asymp_w1_ineq (t : ℕ) (ht : 58 ≤ t) :
    (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) < 10000 * 3 ^ (4 * (t - 1)) := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have hstep : (t + 2) ^ 10 * 32 < (t + 1) ^ 10 * 81 := by
      have h60 : 60 ^ 10 * 32 < 59 ^ 10 * 81 := by norm_num
      have hmono : (t + 2) * 59 ≤ (t + 1) * 60 := by omega
      have hpow := Nat.pow_le_pow_left hmono 10
      rw [mul_pow, mul_pow] at hpow
      have h1 : (t + 2) ^ 10 * 59 ^ 10 * 32 ≤ (t + 1) ^ 10 * 60 ^ 10 * 32 := by
        have := Nat.mul_le_mul_right 32 hpow; simpa [Nat.mul_assoc] using this
      have h2 : (t + 1) ^ 10 * (60 ^ 10 * 32) < (t + 1) ^ 10 * (59 ^ 10 * 81) :=
        Nat.mul_lt_mul_of_pos_left h60 (by positivity)
      have h3 : (t + 2) ^ 10 * 32 * 59 ^ 10 < (t + 1) ^ 10 * 81 * 59 ^ 10 := by linarith
      exact Nat.lt_of_mul_lt_mul_right h3
    have hexp1 : 5 * (t + 1 + 5) = 5 * (t + 5) + 5 := by omega
    have hexp2 : 4 * (t + 1 - 1) = 4 * (t - 1) + 4 := by omega
    rw [hexp1, hexp2, pow_add, pow_add]
    have hmul : (t + 1 + 1) ^ 10 * (2 ^ (5 * (t + 5)) * 2 ^ 5) <
        (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) * 3 ^ 4 := by
      have : (t + 2) ^ 10 * 32 * 2 ^ (5 * (t + 5)) < (t + 1) ^ 10 * 81 * 2 ^ (5 * (t + 5)) :=
        Nat.mul_lt_mul_of_pos_right hstep (by positivity)
      have h25 : 2 ^ 5 = 32 := by decide
      have h34 : 3 ^ 4 = 81 := by decide
      rw [h25, h34]; linarith
    have hmul2 : (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) * 3 ^ 4 < 10000 * 3 ^ (4 * (t - 1)) * 3 ^ 4 :=
      Nat.mul_lt_mul_of_pos_right ih (by positivity)
    linarith

private lemma asymp_w2_ineq (t : ℕ) (ht : 100 ≤ t) :
    (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) * 15 ^ 4 < 3 ^ (4 * (t - 1)) := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have hstep : (t + 2) ^ 10 * 32 < (t + 1) ^ 10 * 81 := by
      have h60 : 60 ^ 10 * 32 < 59 ^ 10 * 81 := by norm_num
      have hmono : (t + 2) * 59 ≤ (t + 1) * 60 := by omega
      have hpow := Nat.pow_le_pow_left hmono 10
      rw [mul_pow, mul_pow] at hpow
      have h1 : (t + 2) ^ 10 * 59 ^ 10 * 32 ≤ (t + 1) ^ 10 * 60 ^ 10 * 32 := by
        have := Nat.mul_le_mul_right 32 hpow; simpa [Nat.mul_assoc] using this
      have h2 : (t + 1) ^ 10 * (60 ^ 10 * 32) < (t + 1) ^ 10 * (59 ^ 10 * 81) :=
        Nat.mul_lt_mul_of_pos_left h60 (by positivity)
      have h3 : (t + 2) ^ 10 * 32 * 59 ^ 10 < (t + 1) ^ 10 * 81 * 59 ^ 10 := by linarith
      exact Nat.lt_of_mul_lt_mul_right h3
    have hexp1 : 5 * (t + 1 + 5) = 5 * (t + 5) + 5 := by omega
    have hexp2 : 4 * (t + 1 - 1) = 4 * (t - 1) + 4 := by omega
    rw [hexp1, hexp2, pow_add, pow_add]
    have h25 : 2 ^ 5 = 32 := by decide
    have h34 : 3 ^ 4 = 81 := by decide
    have hmul : (t + 2) ^ 10 * (2 ^ (5 * (t + 5)) * 32) * 15 ^ 4 <
        (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) * 15 ^ 4 * 81 := by
      have := Nat.mul_lt_mul_of_pos_right hstep (by positivity : 0 < 2 ^ (5 * (t + 5)) * 15 ^ 4)
      linarith
    have hmul2 : (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) * 15 ^ 4 * 81 < 3 ^ (4 * (t - 1)) * 81 :=
      Nat.mul_lt_mul_of_pos_right ih (by decide)
    rw [h25, h34]; linarith

private lemma t_sq_bound_w1 (t : ℕ) (ht : 26 ≤ t) : 36 ^ 5 * t ^ 10 < 100 * 3 ^ (2 * t - 2) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : (t + 1) ^ 10 < 9 * t ^ 10 := by
      have h27 : 27 ^ 10 < 9 * 26 ^ 10 := by norm_num
      have hmono : (t + 1) * 26 ≤ t * 27 := by omega
      have hpow := Nat.pow_le_pow_left hmono 10
      rw [mul_pow, mul_pow] at hpow
      have h1 : (t + 1) ^ 10 * 26 ^ 10 < t ^ 10 * (9 * 26 ^ 10) :=
        lt_of_le_of_lt hpow (Nat.mul_lt_mul_of_pos_left h27 (by positivity))
      exact Nat.lt_of_mul_lt_mul_right (by linarith : (t + 1) ^ 10 * 26 ^ 10 < 9 * t ^ 10 * 26 ^ 10)
    have hexp : 2 * (t + 1) - 2 = (2 * t - 2) + 2 := by omega
    rw [hexp, pow_add]
    have h1 : 36 ^ 5 * (t + 1) ^ 10 < 36 ^ 5 * (9 * t ^ 10) := Nat.mul_lt_mul_of_pos_left hstep (by decide)
    have h2 : 36 ^ 5 * t ^ 10 * 9 < 100 * 3 ^ (2 * t - 2) * 9 := Nat.mul_lt_mul_of_pos_right ih (by decide)
    have h32 : 3 ^ 2 = 9 := by decide
    rw [h32]; linarith

private lemma t_sq_bound_w2 (t : ℕ) (ht : 100 ≤ t) : 225 * 36 ^ 5 * t ^ 10 < 3 ^ (2 * t - 2) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : (t + 1) ^ 10 < 9 * t ^ 10 := by
      have h27 : 27 ^ 10 < 9 * 26 ^ 10 := by norm_num
      have hmono : (t + 1) * 26 ≤ t * 27 := by omega
      have hpow := Nat.pow_le_pow_left hmono 10
      rw [mul_pow, mul_pow] at hpow
      have h1 : (t + 1) ^ 10 * 26 ^ 10 < t ^ 10 * (9 * 26 ^ 10) :=
        lt_of_le_of_lt hpow (Nat.mul_lt_mul_of_pos_left h27 (by positivity))
      exact Nat.lt_of_mul_lt_mul_right (by linarith : (t + 1) ^ 10 * 26 ^ 10 < 9 * t ^ 10 * 26 ^ 10)
    have hexp : 2 * (t + 1) - 2 = (2 * t - 2) + 2 := by omega
    rw [hexp, pow_add]
    have h1 : 225 * 36 ^ 5 * (t + 1) ^ 10 < 225 * 36 ^ 5 * (9 * t ^ 10) :=
      Nat.mul_lt_mul_of_pos_left hstep (by decide)
    have h2 : 225 * 36 ^ 5 * t ^ 10 * 9 < 3 ^ (2 * t - 2) * 9 := Nat.mul_lt_mul_of_pos_right ih (by decide)
    have h32 : 3 ^ 2 = 9 := by decide
    rw [h32]; linarith

/-- **Pillar 1D (`bounded_ratio_denom_lower_bound_windows` — Windows 1 & 2, `190537 ≤ K ≤ 10^{3500}`):**
For EVERY primitive cyclic positive valuation word `a` with `190537 ≤ a.length ≤ 10^{3500}`:
if `5 * valOrbitMax a ≤ 14 * valOrbitMin a` (`R ≤ 14/5 = 2.8`), then
`a.length < 62500 * (valReducedDenom a) ^ 2` (`62500 d^2 > K`)! -/
theorem bounded_ratio_denom_lower_bound_windows {a : List ℕ} (ha : IsPrimitivePosValWord a)
    (hK_lo : 190537 ≤ a.length) (hK_hi : a.length ≤ 10 ^ 3500)
    (hR : 5 * valOrbitMax a ≤ 14 * valOrbitMin a) :
    a.length < 62500 * (valReducedDenom a) ^ 2 := by
  by_contra hle
  push Not at hle
  set K := a.length
  set d := valReducedDenom a
  set ymin := valOrbitMin a
  set ymax := valOrbitMax a
  have hd_pos : 0 < d := valReducedDenom_pos ha.2.2.1
  have hymin_pos : 0 < ymin := valOrbitMin_pos ha.1 ha.2.2.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hyminR_pos : (0 : ℝ) < (ymin : ℝ) := by exact_mod_cast hymin_pos
  -- Step 1: `ymin ≥ K` and `X = ymin / d ≥ 250 * √K`!
  have hspan_ge : 2 * (K - 1) ≤ ymax - ymin := valOrbit_span_ge ha
  have hspan_le : 5 * (ymax - ymin) ≤ 9 * ymin := by omega
  have hymin_ge_K : K ≤ ymin := by omega
  have hd_sq_R : (62500 : ℝ) * (d : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast hle
  have hd_le_sqrt : (250 : ℝ) * (d : ℝ) ≤ Real.sqrt (K : ℝ) := by
    have hsq : ((250 : ℝ) * (d : ℝ)) ^ 2 ≤ (K : ℝ) := by nlinarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 250 * (d : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  set X : ℝ := (ymin : ℝ) / (d : ℝ)
  have hX_ge : 250 * Real.sqrt (K : ℝ) ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ hdR_pos]
    have h1 : 250 * Real.sqrt (K : ℝ) * (d : ℝ) = Real.sqrt (K : ℝ) * (250 * (d : ℝ)) := by ring
    rw [h1]
    calc Real.sqrt (K : ℝ) * (250 * (d : ℝ)) ≤ Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
          mul_le_mul_of_nonneg_left hd_le_sqrt (Real.sqrt_nonneg _)
      _ = (K : ℝ) := Real.mul_self_sqrt hKpos.le
      _ ≤ (ymin : ℝ) := by exact_mod_cast hymin_ge_K
  obtain ⟨hgap_pos, hgap_lt⟩ := valWord_log_gap_bounds ha
  -- Split into Window 1 (`K ≤ 10^{105}`) and Window 2 (`10^{105} < K ≤ 10^{3500}`):
  by_cases h105 : K ≤ 10 ^ 105
  · -- Window 1: T13 sharp gives `X < (82 / 3) * K^2` and `ymax - ymin < (1/5) * K^{5/2}`
    have h2log := two_log_window_sharp_nat a.sum K (by omega) h105
    rw [abs_of_pos hgap_pos] at h2log
    have hX_lt : X < (82 / 3 : ℝ) * (K : ℝ) ^ 2 := by
      have h1 : 1 / (82 * (K : ℝ)) < (K : ℝ) / (3 * X) := by
        have : (K : ℝ) * (d : ℝ) / (3 * (ymin : ℝ)) = (K : ℝ) / (3 * X) := by
          dsimp only [X]; field_simp [hdR_pos.ne', hyminR_pos.ne']
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      linarith
    have hspan_R : ((ymax - ymin : ℕ) : ℝ) < (1 / 5 : ℝ) * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ) := by
      have h1 : ((ymax - ymin : ℕ) : ℝ) ≤ (9 / 5 : ℝ) * ((d : ℝ) * X) := by
        have h' : (5 : ℝ) * ((ymax - ymin : ℕ) : ℝ) ≤ 9 * (ymin : ℝ) := by exact_mod_cast hspan_le
        have hdX : (d : ℝ) * X = (ymin : ℝ) := by dsimp only [X]; field_simp [hdR_pos.ne']
        linarith
      have h2 : (d : ℝ) * X < (Real.sqrt (K : ℝ) / 250) * ((82 / 3 : ℝ) * (K : ℝ) ^ 2) := by
        have hd_le : (d : ℝ) ≤ Real.sqrt (K : ℝ) / 250 := by linarith
        have hX_pos : 0 < X := div_pos hyminR_pos hdR_pos
        calc (d : ℝ) * X ≤ (Real.sqrt (K : ℝ) / 250) * X := mul_le_mul_of_nonneg_right hd_le hX_pos.le
          _ < (Real.sqrt (K : ℝ) / 250) * ((82 / 3 : ℝ) * (K : ℝ) ^ 2) :=
              mul_lt_mul_of_pos_left hX_lt (by positivity)
      have hKsq : 0 < (K : ℝ) ^ 2 * Real.sqrt (K : ℝ) := by positivity
      linarith
    -- Pick minimal `t` with `100 * 3^(2 * t) ≥ K^5`!
    have hex_t : ∃ t : ℕ, K ^ 5 ≤ 100 * 3 ^ (2 * t) := by
      refine ⟨K ^ 5, ?_⟩
      have h1 : K ^ 5 < 3 ^ (K ^ 5) := Nat.lt_pow_self (by decide : 1 < 3)
      have h2 : 3 ^ (K ^ 5) ≤ 3 ^ (2 * K ^ 5) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let t := Nat.find hex_t
    have ht_spec : K ^ 5 ≤ 100 * 3 ^ (2 * t) := Nat.find_spec hex_t
    have ht_ge26 : 26 ≤ t := by
      by_contra hlt26
      have ht25 : t ≤ 25 := by omega
      have hpow : 100 * 3 ^ (2 * t) ≤ 100 * 3 ^ 50 :=
        Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (by decide) (by omega))
      have hK5 : 190537 ^ 5 ≤ K ^ 5 := Nat.pow_le_pow_left hK_lo 5
      have hnum : 100 * 3 ^ 50 < 190537 ^ 5 := by norm_num
      omega
    have ht_min : 100 * 3 ^ (2 * t - 2) < K ^ 5 := by
      have h := Nat.find_min hex_t (show t - 1 < t by omega)
      have hexp : 2 * (t - 1) = 2 * t - 2 := by omega
      rw [hexp] at h; omega
    -- `ymax - ymin < 2 * 3^t`, so `p_a(t) = K`!
    have hspan_lt_3t : ymax - ymin < 2 * 3 ^ t := by
      have hsq : ((1 / 5 : ℝ) * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) ^ 2 ≤ ((2 * 3 ^ t : ℕ) : ℝ) ^ 2 := by
        have hK5R : (K : ℝ) ^ 5 ≤ 100 * (3 : ℝ) ^ (2 * t) := by exact_mod_cast ht_spec
        have hL : ((1 / 5 : ℝ) * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) ^ 2 = (1 / 25 : ℝ) * (K : ℝ) ^ 5 := by
          have : (Real.sqrt (K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt hKpos.le
          calc ((1 / 5 : ℝ) * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) ^ 2
              = (1 / 25 : ℝ) * (K : ℝ) ^ 4 * (Real.sqrt (K : ℝ)) ^ 2 := by ring
            _ = (1 / 25 : ℝ) * (K : ℝ) ^ 4 * (K : ℝ) := by rw [this]
            _ = (1 / 25 : ℝ) * (K : ℝ) ^ 5 := by ring
        have hR' : ((2 * 3 ^ t : ℕ) : ℝ) ^ 2 = 4 * (3 : ℝ) ^ (2 * t) := by
          push_cast; rw [mul_pow, ← pow_mul, Nat.mul_comm t 2]; norm_num
        rw [hL, hR']; linarith
      have hle_R : (1 / 5 : ℝ) * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ) ≤ ((2 * 3 ^ t : ℕ) : ℝ) :=
        le_of_sq_le_sq hsq (by positivity)
      exact_mod_cast (lt_of_lt_of_le hspan_R hle_R)
    have hpa_eq : (cyclicFactors a t).card = K := factor_card_eq_period_of_small_span ha hspan_lt_3t
    -- `36 * t^2 ≤ K`, so `R * exp(t / (3 X)) ≤ 2801 / 1000`!
    have h36t : 36 * t ^ 2 ≤ K := by
      by_contra hgt
      have hKlt : K < 36 * t ^ 2 := by omega
      have hpow : K ^ 5 < (36 * t ^ 2) ^ 5 := Nat.pow_lt_pow_left hKlt (by decide)
      have hrew : (36 * t ^ 2) ^ 5 = 36 ^ 5 * t ^ 10 := by ring
      have htb := t_sq_bound_w1 t ht_ge26
      omega
    have ht_le_sqrt : (t : ℝ) ≤ Real.sqrt (K : ℝ) / 6 := by
      have hsq : (6 * (t : ℝ)) ^ 2 ≤ (K : ℝ) := by
        have : (36 : ℝ) * (t : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast h36t
        linarith
      have h1 : 6 * (t : ℝ) ≤ Real.sqrt (K : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * (t : ℝ))]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have hRB : ((ymax : ℝ) / (ymin : ℝ)) * Real.exp ((t : ℝ) / (3 * X)) ≤ 2801 / 1000 := by
      have hR_le : (ymax : ℝ) / (ymin : ℝ) ≤ 14 / 5 := by
        rw [div_le_iff₀ hyminR_pos]
        have h' : (5 : ℝ) * (ymax : ℝ) ≤ 14 * (ymin : ℝ) := by exact_mod_cast hR
        linarith
      have hu_le : (t : ℝ) / (3 * X) ≤ 1 / 4500 := by
        have hX_pos : 0 < X := div_pos hyminR_pos hdR_pos
        rw [div_le_iff₀ (by positivity)]
        have h1 : 750 * Real.sqrt (K : ℝ) ≤ 3 * X := by linarith
        linarith
      have hexp_le : Real.exp ((t : ℝ) / (3 * X)) ≤ 2801 / 2800 := by
        have h1 := exp_le_inv_one_sub (by positivity : 0 ≤ (t : ℝ) / (3 * X)) (by linarith)
        have h2 : 1 / (1 - (t : ℝ) / (3 * X)) ≤ 1 / (1 - (1 / 4500 : ℝ)) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [show (1 / (1 - (1 / 4500 : ℝ))) ≤ 2801 / 2800 by norm_num]
      calc ((ymax : ℝ) / (ymin : ℝ)) * Real.exp ((t : ℝ) / (3 * X))
          ≤ (14 / 5 : ℝ) * (2801 / 2800 : ℝ) :=
            mul_le_mul hR_le hexp_le (Real.exp_pos _).le (by norm_num)
        _ = 2801 / 1000 := by norm_num
    have hK_le_P : K ≤ discrepancyLiftBound (2801 / 1000) t := by
      rw [← hpa_eq]
      exact factor_card_le_discrepancy_lifts ha (by norm_num) (by norm_num) hRB
    by_cases ht57 : t ≤ 57
    · have hfin := finite_complexity_2801_cert t ht_ge26 ht57
      have hK5 : K ^ 5 ≤ (discrepancyLiftBound (2801 / 1000) t) ^ 5 := Nat.pow_le_pow_left hK_le_P 5
      omega
    · have ht58 : 58 ≤ t := by omega
      have hP_le := discrepancyLiftBound_2801_le t
      have hK_le : K ≤ (t + 1) * 2 ^ ((t + 1) / 2 + 2) := hK_le_P.trans hP_le
      have hK10_le : K ^ 10 ≤ (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) := by
        have h1 := Nat.pow_le_pow_left hK_le 10
        rw [mul_pow, ← pow_mul] at h1
        have h2 : ((t + 1) / 2 + 2) * 10 ≤ 5 * (t + 5) := by omega
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h2))
      have hK10_gt : 10000 * 3 ^ (4 * (t - 1)) < K ^ 10 := by
        have hsq := Nat.pow_lt_pow_left ht_min (by decide : 2 ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul] at hsq
        have hexp : (2 * t - 2) * 2 = 4 * (t - 1) := by omega
        rw [hexp] at hsq
        norm_num at hsq; exact hsq
      have hasymp := asymp_w1_ineq t ht58
      omega
  · -- Window 2: `10^{105} < K ≤ 10^{3500}`, T13 large gives `X < 4000 * K^2` and `ymax - ymin < 30 * K^{5/2}`
    have hK_gt105 : 10 ^ 105 < K := Nat.lt_of_not_ge h105
    have h2log := two_log_window_large_nat a.sum K (by omega) hK_hi
    rw [abs_of_pos hgap_pos] at h2log
    have hX_lt : X < 4000 * (K : ℝ) ^ 2 := by
      have h1 : 1 / (12000 * (K : ℝ)) < (K : ℝ) / (3 * X) := by
        have : (K : ℝ) * (d : ℝ) / (3 * (ymin : ℝ)) = (K : ℝ) / (3 * X) := by
          dsimp only [X]; field_simp [hdR_pos.ne', hyminR_pos.ne']
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      linarith
    have hspan_R : ((ymax - ymin : ℕ) : ℝ) < 30 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ) := by
      have h1 : ((ymax - ymin : ℕ) : ℝ) ≤ (9 / 5 : ℝ) * ((d : ℝ) * X) := by
        have h' : (5 : ℝ) * ((ymax - ymin : ℕ) : ℝ) ≤ 9 * (ymin : ℝ) := by exact_mod_cast hspan_le
        have hdX : (d : ℝ) * X = (ymin : ℝ) := by dsimp only [X]; field_simp [hdR_pos.ne']
        linarith
      have h2 : (d : ℝ) * X < (Real.sqrt (K : ℝ) / 250) * (4000 * (K : ℝ) ^ 2) := by
        have hd_le : (d : ℝ) ≤ Real.sqrt (K : ℝ) / 250 := by linarith
        have hX_pos : 0 < X := div_pos hyminR_pos hdR_pos
        calc (d : ℝ) * X ≤ (Real.sqrt (K : ℝ) / 250) * X := mul_le_mul_of_nonneg_right hd_le hX_pos.le
          _ < (Real.sqrt (K : ℝ) / 250) * (4000 * (K : ℝ) ^ 2) :=
              mul_lt_mul_of_pos_left hX_lt (by positivity)
      have hKsq : 0 < (K : ℝ) ^ 2 * Real.sqrt (K : ℝ) := by positivity
      linarith
    -- Pick minimal `t` with `225 * K^5 ≤ 3^(2 * t)`!
    have hex_t : ∃ t : ℕ, 225 * K ^ 5 ≤ 3 ^ (2 * t) := by
      refine ⟨225 * K ^ 5, ?_⟩
      have h1 : 225 * K ^ 5 < 3 ^ (225 * K ^ 5) := Nat.lt_pow_self (by decide : 1 < 3)
      have h2 : 3 ^ (225 * K ^ 5) ≤ 3 ^ (2 * (225 * K ^ 5)) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let t := Nat.find hex_t
    have ht_spec : 225 * K ^ 5 ≤ 3 ^ (2 * t) := Nat.find_spec hex_t
    have ht_ge100 : 100 ≤ t := by
      by_contra hlt100
      have ht99 : t ≤ 99 := by omega
      have hpow : 3 ^ (2 * t) ≤ 3 ^ 200 := Nat.pow_le_pow_right (by decide) (by omega)
      have hK5 : (10 ^ 105) ^ 5 ≤ K ^ 5 := Nat.pow_le_pow_left (le_of_lt hK_gt105) 5
      have hnum : 3 ^ 200 < 225 * 10 ^ 525 := by decide +kernel
      rw [← pow_mul] at hK5
      omega
    have ht_min : 3 ^ (2 * t - 2) < 225 * K ^ 5 := by
      have h := Nat.find_min hex_t (show t - 1 < t by omega)
      have hexp : 2 * (t - 1) = 2 * t - 2 := by omega
      rw [hexp] at h; omega
    have hspan_lt_3t : ymax - ymin < 2 * 3 ^ t := by
      have hsq : (30 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) ^ 2 ≤ ((2 * 3 ^ t : ℕ) : ℝ) ^ 2 := by
        have hK5R : 225 * (K : ℝ) ^ 5 ≤ (3 : ℝ) ^ (2 * t) := by exact_mod_cast ht_spec
        have hL : (30 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) ^ 2 = 900 * (K : ℝ) ^ 5 := by
          have : (Real.sqrt (K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt hKpos.le
          calc (30 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) ^ 2
              = 900 * (K : ℝ) ^ 4 * (Real.sqrt (K : ℝ)) ^ 2 := by ring
            _ = 900 * (K : ℝ) ^ 4 * (K : ℝ) := by rw [this]
            _ = 900 * (K : ℝ) ^ 5 := by ring
        have hR' : ((2 * 3 ^ t : ℕ) : ℝ) ^ 2 = 4 * (3 : ℝ) ^ (2 * t) := by
          push_cast; rw [mul_pow, ← pow_mul, Nat.mul_comm t 2]; norm_num
        rw [hL, hR']; linarith
      have hle_R : 30 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ) ≤ ((2 * 3 ^ t : ℕ) : ℝ) :=
        le_of_sq_le_sq hsq (by positivity)
      exact_mod_cast (lt_of_lt_of_le hspan_R hle_R)
    have hpa_eq : (cyclicFactors a t).card = K := factor_card_eq_period_of_small_span ha hspan_lt_3t
    have h36t : 36 * t ^ 2 ≤ K := by
      by_contra hgt
      have hKlt : K < 36 * t ^ 2 := by omega
      have hpow : K ^ 5 < (36 * t ^ 2) ^ 5 := Nat.pow_lt_pow_left hKlt (by decide)
      have hrew : 225 * (36 * t ^ 2) ^ 5 = 225 * 36 ^ 5 * t ^ 10 := by ring
      have htb := t_sq_bound_w2 t ht_ge100
      omega
    have ht_le_sqrt : (t : ℝ) ≤ Real.sqrt (K : ℝ) / 6 := by
      have hsq : (6 * (t : ℝ)) ^ 2 ≤ (K : ℝ) := by
        have : (36 : ℝ) * (t : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast h36t
        linarith
      have h1 : 6 * (t : ℝ) ≤ Real.sqrt (K : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * (t : ℝ))]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have hRB : ((ymax : ℝ) / (ymin : ℝ)) * Real.exp ((t : ℝ) / (3 * X)) ≤ 2801 / 1000 := by
      have hR_le : (ymax : ℝ) / (ymin : ℝ) ≤ 14 / 5 := by
        rw [div_le_iff₀ hyminR_pos]
        have h' : (5 : ℝ) * (ymax : ℝ) ≤ 14 * (ymin : ℝ) := by exact_mod_cast hR
        linarith
      have hu_le : (t : ℝ) / (3 * X) ≤ 1 / 4500 := by
        have hX_pos : 0 < X := div_pos hyminR_pos hdR_pos
        rw [div_le_iff₀ (by positivity)]
        have h1 : 750 * Real.sqrt (K : ℝ) ≤ 3 * X := by linarith
        linarith
      have hexp_le : Real.exp ((t : ℝ) / (3 * X)) ≤ 2801 / 2800 := by
        have h1 := exp_le_inv_one_sub (by positivity : 0 ≤ (t : ℝ) / (3 * X)) (by linarith)
        have h2 : 1 / (1 - (t : ℝ) / (3 * X)) ≤ 1 / (1 - (1 / 4500 : ℝ)) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [show (1 / (1 - (1 / 4500 : ℝ))) ≤ 2801 / 2800 by norm_num]
      calc ((ymax : ℝ) / (ymin : ℝ)) * Real.exp ((t : ℝ) / (3 * X))
          ≤ (14 / 5 : ℝ) * (2801 / 2800 : ℝ) :=
            mul_le_mul hR_le hexp_le (Real.exp_pos _).le (by norm_num)
        _ = 2801 / 1000 := by norm_num
    have hK_le_P : K ≤ discrepancyLiftBound (2801 / 1000) t := by
      rw [← hpa_eq]; exact factor_card_le_discrepancy_lifts ha (by norm_num) (by norm_num) hRB
    have hK_le : K ≤ (t + 1) * 2 ^ ((t + 1) / 2 + 2) :=
      hK_le_P.trans (discrepancyLiftBound_2801_le t)
    have hK10_le : K ^ 10 ≤ (t + 1) ^ 10 * 2 ^ (5 * (t + 5)) := by
      have h1 := Nat.pow_le_pow_left hK_le 10
      rw [mul_pow, ← pow_mul] at h1
      have h2 : ((t + 1) / 2 + 2) * 10 ≤ 5 * (t + 5) := by omega
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h2))
    have hK10_gt : 3 ^ (4 * (t - 1)) < 15 ^ 4 * K ^ 10 := by
      have hsq := Nat.pow_lt_pow_left ht_min (by decide : 2 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at hsq
      have hexp : (2 * t - 2) * 2 = 4 * (t - 1) := by omega
      rw [hexp] at hsq
      have h225 : 225 ^ 2 = 15 ^ 4 := by decide
      rw [h225] at hsq; exact hsq
    have hasymp := asymp_w2_ineq t ht_ge100
    have hmul := Nat.mul_le_mul_right (15 ^ 4) hK10_le
    omega

private lemma nat_le_two_pow_div4000 (n : ℕ) (hn : 70000 ≤ n) : n ^ 4000 ≤ 2 ^ n := by
  have hbase : ∀ d : ℕ, (2000 * (35 + d + 1)) ^ 2 ≤ 2 ^ (35 + d) := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
      have hstep : (2000 * (35 + (d + 1) + 1)) ^ 2 ≤ 2 * (2000 * (35 + d + 1)) ^ 2 := by
        have h1 : (35 + (d + 1) + 1) ^ 2 ≤ 2 * (35 + d + 1) ^ 2 := by
          have hdiff : 2 * (35 + d + 1) ^ 2 = (35 + (d + 1) + 1) ^ 2 + (d ^ 2 + 70 * d + 1223) := by ring
          omega
        rw [mul_pow, mul_pow]
        calc 2000 ^ 2 * (35 + (d + 1) + 1) ^ 2
            ≤ 2000 ^ 2 * (2 * (35 + d + 1) ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 2 * (2000 ^ 2 * (35 + d + 1) ^ 2) := by ring
      calc (2000 * (35 + (d + 1) + 1)) ^ 2
          ≤ 2 * (2000 * (35 + d + 1)) ^ 2 := hstep
        _ ≤ 2 * 2 ^ (35 + d) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (35 + (d + 1)) := by rw [show 35 + (d + 1) = (35 + d) + 1 by omega, pow_succ']
  set k := n / 2000
  have hk35 : 35 ≤ k := by dsimp only [k]; omega
  have hn_le : n ≤ 2000 * (k + 1) := by dsimp only [k]; omega
  have h2 : n ^ 2 ≤ 2 ^ k := by
    have hk_eq : k = 35 + (k - 35) := by omega
    calc n ^ 2 ≤ (2000 * (k + 1)) ^ 2 := Nat.pow_le_pow_left hn_le 2
      _ = (2000 * (35 + (k - 35) + 1)) ^ 2 := by rw [← hk_eq]
      _ ≤ 2 ^ (35 + (k - 35)) := hbase (k - 35)
      _ = 2 ^ k := by rw [← hk_eq]
  have h4000 : (n ^ 2) ^ 2000 ≤ (2 ^ k) ^ 2000 := by gcongr
  have hL : (n ^ 2) ^ 2000 = n ^ 4000 := by rw [← pow_mul]
  have hR : (2 ^ k) ^ 2000 = 2 ^ (k * 2000) := by rw [← pow_mul]
  rw [hL, hR] at h4000
  have hk_le : k * 2000 ≤ n := Nat.div_mul_le_self n 2000
  exact h4000.trans (Nat.pow_le_pow_right (by decide) hk_le)

private lemma t_all_height_exp_bound (t : ℕ) (ht : 70000 ≤ t) :
    (1487 * t) ^ 200 < 3 ^ (19 * (t - 1)) := by
  have h1 : 1487 * t < 2 ^ (t / 2000 + 11) := by
    have h2 := nat_le_two_pow_div4000 t ht
    have ht_lt : t < 2 ^ (t / 4000 + 1) := by
      by_contra hge
      have hle : 2 ^ (t / 4000 + 1) ≤ t := Nat.le_of_not_lt hge
      have hp : (2 ^ (t / 4000 + 1)) ^ 4000 ≤ t ^ 4000 := by gcongr
      rw [← pow_mul] at hp
      have hexp : t < (t / 4000 + 1) * 4000 := by omega
      have hlt : 2 ^ t < 2 ^ ((t / 4000 + 1) * 4000) := Nat.pow_lt_pow_right (by decide) hexp
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (hp.trans h2))
    have h1487 : 1487 < 2 ^ 11 := by norm_num
    have hmul := Nat.mul_lt_mul'' h1487 ht_lt
    rw [← pow_add] at hmul
    exact hmul.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 200 ≠ 0)
  rw [← pow_mul] at hpow
  have h2le3 : 2 ^ ((t / 2000 + 11) * 200) ≤ 3 ^ (19 * (t - 1)) := by
    calc 2 ^ ((t / 2000 + 11) * 200) ≤ 2 ^ (19 * (t - 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 3 ^ (19 * (t - 1)) := Nat.pow_le_pow_left (by decide) _
  exact lt_of_lt_of_le hpow h2le3

private lemma ten_le_ten_pow (m : ℕ) (hm : 1 ≤ m) : 10 ≤ 10 ^ m := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hm

private lemma all_height_exp_omega (t : ℕ) (ht : 70000 < t) :
    (t + 1) + 4000 * (3 * (t + 1) / 19 + 17) ≤ 198 * (400 * (t - 1) / 125) := by
  omega

/-- **Pillar 1E (`bounded_ratio_denom_lower_bound_all_height` — All-Height `K > 10^{3500}`):**
For EVERY primitive cyclic positive valuation word `a` with `10^{3500} < a.length`:
if `100 * valOrbitMax a ≤ 223 * valOrbitMin a` (`R ≤ 223/100 = 2.23`), then
`a.length < (valReducedDenom a) ^ 20` (`d^{20} > K`)! -/
theorem bounded_ratio_denom_lower_bound_all_height {a : List ℕ} (ha : IsPrimitivePosValWord a)
    (hK_hi : 10 ^ 3500 < a.length) (hR : 100 * valOrbitMax a ≤ 223 * valOrbitMin a) :
    a.length < (valReducedDenom a) ^ 20 := by
  by_contra hle
  push Not at hle
  set K := a.length
  set d := valReducedDenom a
  set ymin := valOrbitMin a
  set ymax := valOrbitMax a
  have h10_3500 : 10 ≤ 10 ^ 3500 := ten_le_ten_pow 3500 (by decide)
  have hK2 : 2 ≤ K := le_trans (by decide : 2 ≤ 10) (le_of_lt (lt_of_le_of_lt h10_3500 hK_hi))
  have hd_pos : 0 < d := valReducedDenom_pos ha.2.2.1
  have hymin_pos : 0 < ymin := valOrbitMin_pos ha.1 ha.2.2.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hyminR_pos : (0 : ℝ) < (ymin : ℝ) := by exact_mod_cast hymin_pos
  set X : ℝ := (ymin : ℝ) / (d : ℝ)
  have hX_pos : 0 < X := div_pos hyminR_pos hdR_pos
  -- Step 1: `ymin ≥ K` and `d ≤ K^{1/20}`, hence `X ≥ K^{19/20}`!
  have hspan_ge : 2 * (K - 1) ≤ ymax - ymin := valOrbit_span_ge ha
  have hspan_le : 100 * (ymax - ymin) ≤ 123 * ymin := by omega
  have hymin_ge_K : K ≤ ymin := by
    have hK10 : 10 < K := lt_of_le_of_lt h10_3500 hK_hi
    omega
  have hd_le_rpow : (d : ℝ) ≤ (K : ℝ) ^ (1 / 20 : ℝ) := by
    have h20 : (d : ℝ) ^ (20 : ℕ) ≤ ((K : ℝ) ^ (1 / 20 : ℝ)) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 20 : ℝ)) 20, ← Real.rpow_mul hKpos.le]
      norm_num
      exact_mod_cast hle
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) h20
  have hX_ge : (K : ℝ) ^ (19 / 20 : ℝ) ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ hdR_pos]
    calc (K : ℝ) ^ (19 / 20 : ℝ) * (d : ℝ)
        ≤ (K : ℝ) ^ (19 / 20 : ℝ) * (K : ℝ) ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hd_le_rpow (by positivity)
      _ = (K : ℝ) ^ ((19 / 20 : ℝ) + 1 / 20) := (Real.rpow_add hKpos _ _).symm
      _ = (K : ℝ) := by norm_num
      _ ≤ (ymin : ℝ) := by exact_mod_cast hymin_ge_K
  -- Step 2: T13 `two_log_power_bound_sub_nine_of_two_le` gives `X < (1/3) * K^{199/20}`!
  obtain ⟨hgap_pos, hgap_lt⟩ := valWord_log_gap_bounds ha
  have h2log := two_log_power_bound_sub_nine_of_two_le a.sum K hK2
  rw [abs_of_pos hgap_pos] at h2log
  have hX_lt : X < (1 / 3 : ℝ) * (K : ℝ) ^ (199 / 20 : ℝ) := by
    have h1 : 1 / (K : ℝ) ^ (179 / 20 : ℝ) < (K : ℝ) / (3 * X) := by
      have : (K : ℝ) * (d : ℝ) / (3 * (ymin : ℝ)) = (K : ℝ) / (3 * X) := by
        dsimp only [X]; field_simp [hdR_pos.ne', hyminR_pos.ne']
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have hmul : (K : ℝ) * (K : ℝ) ^ (179 / 20 : ℝ) = (K : ℝ) ^ (199 / 20 : ℝ) := by
      have h1' : (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (179 / 20 : ℝ) = (K : ℝ) ^ (199 / 20 : ℝ) := by
        rw [← Real.rpow_add hKpos]; norm_num
      rwa [Real.rpow_one] at h1'
    linarith
  have hspan_lt_2K10 : ymax - ymin < 2 * K ^ 10 := by
    have h1 : ((ymax - ymin : ℕ) : ℝ) ≤ (123 / 100 : ℝ) * ((d : ℝ) * X) := by
      have h' : (100 : ℝ) * ((ymax - ymin : ℕ) : ℝ) ≤ 123 * (ymin : ℝ) := by exact_mod_cast hspan_le
      have hdX : (d : ℝ) * X = (ymin : ℝ) := by dsimp only [X]; field_simp [hdR_pos.ne']
      linarith
    have h2 : (d : ℝ) * X < (1 / 3 : ℝ) * (K : ℝ) ^ (10 : ℕ) := by
      calc (d : ℝ) * X ≤ (K : ℝ) ^ (1 / 20 : ℝ) * X := mul_le_mul_of_nonneg_right hd_le_rpow hX_pos.le
        _ < (K : ℝ) ^ (1 / 20 : ℝ) * ((1 / 3 : ℝ) * (K : ℝ) ^ (199 / 20 : ℝ)) :=
            mul_lt_mul_of_pos_left hX_lt (by positivity)
        _ = (1 / 3 : ℝ) * ((K : ℝ) ^ (1 / 20 : ℝ) * (K : ℝ) ^ (199 / 20 : ℝ)) := by ring
        _ = (1 / 3 : ℝ) * (K : ℝ) ^ ((1 / 20 : ℝ) + 199 / 20) := by rw [← Real.rpow_add hKpos]
        _ = (1 / 3 : ℝ) * (K : ℝ) ^ (10 : ℕ) := by
            rw [show (1 / 20 : ℝ) + 199 / 20 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hR' : ((ymax - ymin : ℕ) : ℝ) < ((2 * K ^ 10 : ℕ) : ℝ) := by
      push_cast; have : (0 : ℝ) < (K : ℝ) ^ (10 : ℕ) := by positivity
      linarith
    exact_mod_cast hR'
  -- Step 3: Pick minimal `t` with `K^10 ≤ 3^t`!
  have hex_t : ∃ t : ℕ, K ^ 10 ≤ 3 ^ t := ⟨K ^ 10, le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))⟩
  let t := Nat.find hex_t
  have ht_spec : K ^ 10 ≤ 3 ^ t := Nat.find_spec hex_t
  have ht_gt70000 : 70000 < t := by
    have hpow3_lt : ∀ a m : ℕ, 1 ≤ m → a ≤ 2 * m → 3 ^ a < 10 ^ m := fun a m hm ha =>
      calc 3 ^ a ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by decide) ha
        _ = (3 ^ 2) ^ m := by rw [pow_mul]
        _ = 9 ^ m := by rw [show (3 : ℕ) ^ 2 = 9 by decide]
        _ < 10 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    by_contra hle70
    have h3lt : 3 ^ t < 10 ^ 35000 := hpow3_lt t 35000 (by decide) (by omega)
    have hK10 : 10 ^ 35000 < K ^ 10 := by
      rw [show (35000 : ℕ) = 3500 * 10 by decide, pow_mul]
      exact Nat.pow_lt_pow_left hK_hi (by decide)
    exact lt_irrefl _ (lt_of_lt_of_le (lt_trans h3lt hK10) ht_spec)
  have ht_min : 3 ^ (t - 1) < K ^ 10 := by
    have h := Nat.find_min hex_t (show t - 1 < t by omega)
    omega
  have hpa_eq : (cyclicFactors a t).card = K :=
    factor_card_eq_period_of_small_span ha (lt_of_lt_of_le hspan_lt_2K10 (Nat.mul_le_mul_left 2 ht_spec))
  -- Step 4: Verify `R * exp(t / (3 X)) ≤ 22305 / 10000`!
  have h1487t_le_X : (1487 : ℝ) * (t : ℝ) ≤ X := by
    have hpow200 : ((1487 * t : ℕ) : ℝ) ^ (200 : ℕ) < (X : ℝ) ^ (200 : ℕ) := by
      have h1 : (1487 * t) ^ 200 < (K ^ 10) ^ 19 :=
        (t_all_height_exp_bound t (by omega)).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left ht_min (by decide))
      have h1R : ((1487 * t : ℕ) : ℝ) ^ (200 : ℕ) < ((K : ℝ) ^ (19 / 20 : ℝ)) ^ (200 : ℕ) := by
        rw [← Real.rpow_natCast ((K : ℝ) ^ (19 / 20 : ℝ)) 200, ← Real.rpow_mul hKpos.le]
        have hexp : (19 / 20 : ℝ) * ((200 : ℕ) : ℝ) = ((190 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        have h1' : (1487 * t) ^ 200 < K ^ 190 := by rw [← pow_mul] at h1; exact h1
        exact_mod_cast h1'
      exact lt_of_lt_of_le h1R (pow_le_pow_left₀ (by positivity) hX_ge 200)
    have hle' := le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) hX_pos.le hpow200.le
    push_cast at hle'; exact hle'
  have hRB : ((ymax : ℝ) / (ymin : ℝ)) * Real.exp ((t : ℝ) / (3 * X)) ≤ 22305 / 10000 := by
    have hR_le : (ymax : ℝ) / (ymin : ℝ) ≤ 223 / 100 := by
      rw [div_le_iff₀ hyminR_pos]
      have h' : (100 : ℝ) * (ymax : ℝ) ≤ 223 * (ymin : ℝ) := by exact_mod_cast hR
      linarith
    have hu_le : (t : ℝ) / (3 * X) ≤ 1 / 4461 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hexp_le : Real.exp ((t : ℝ) / (3 * X)) ≤ 4461 / 4460 := by
      have h1 := exp_le_inv_one_sub (by positivity : 0 ≤ (t : ℝ) / (3 * X)) (by linarith)
      have h2 : 1 / (1 - (t : ℝ) / (3 * X)) ≤ 1 / (1 - (1 / 4461 : ℝ)) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [show (1 / (1 - (1 / 4461 : ℝ))) = 4461 / 4460 by norm_num]
    calc ((ymax : ℝ) / (ymin : ℝ)) * Real.exp ((t : ℝ) / (3 * X))
        ≤ (223 / 100 : ℝ) * (4461 / 4460 : ℝ) :=
          mul_le_mul hR_le hexp_le (Real.exp_pos _).le (by norm_num)
      _ = 22305 / 10000 := by norm_num
  -- Step 5: Contradiction `P_{2.2305}(t)^{10} < 3^{t - 1} < K^{10}`!
  set n := t + 1
  have hn_ge : 70000 ≤ n := by omega
  have hK_le_P : K ≤ discrepancyLiftBound (22305 / 10000) t := by
    rw [← hpa_eq]; exact factor_card_le_discrepancy_lifts ha (by norm_num) (by norm_num) hRB
  have hK_le : K ≤ n * 2 ^ (3 * n / 19 + 17) :=
    hK_le_P.trans (discrepancyLiftBound_22305_le t)
  have hK4000_le : K ^ 4000 ≤ 2 ^ (n + 4000 * (3 * n / 19 + 17)) := by
    have hpow_combine : ∀ e m : ℕ, K ≤ n * 2 ^ m → n ^ e ≤ 2 ^ n → K ^ e ≤ 2 ^ (n + e * m) := by
      intro e m hKm hne
      calc K ^ e ≤ (n * 2 ^ m) ^ e := Nat.pow_le_pow_left hKm e
        _ = n ^ e * (2 ^ m) ^ e := mul_pow _ _ _
        _ = n ^ e * 2 ^ (e * m) := by rw [← pow_mul, Nat.mul_comm m e]
        _ ≤ 2 ^ n * 2 ^ (e * m) := Nat.mul_le_mul_right _ hne
        _ = 2 ^ (n + e * m) := (pow_add 2 _ _).symm
    exact hpow_combine 4000 (3 * n / 19 + 17) hK_le (nat_le_two_pow_div4000 n hn_ge)
  have hK4000_gt : 3 ^ (400 * (t - 1)) < K ^ 4000 := by
    have hpow_gt : ∀ e : ℕ, e ≠ 0 → 3 ^ (e * (t - 1)) < K ^ (10 * e) := by
      intro e he
      have h := Nat.pow_lt_pow_left ht_min he
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (t - 1) e] at h
      exact h
    rw [show (4000 : ℕ) = 10 * 400 by decide]
    exact hpow_gt 400 (by decide)
  have h2_198 : 2 ^ 198 < 3 ^ 125 := by norm_num
  have hpow_cmp : 2 ^ (n + 4000 * (3 * n / 19 + 17)) < 3 ^ (400 * (t - 1)) := by
    set q := 400 * (t - 1) / 125
    have hq_pos : 0 < q := by dsimp only [q]; omega
    have h1 : n + 4000 * (3 * n / 19 + 17) ≤ 198 * q := all_height_exp_omega t ht_gt70000
    calc 2 ^ (n + 4000 * (3 * n / 19 + 17)) ≤ 2 ^ (198 * q) := Nat.pow_le_pow_right (by decide) h1
      _ = (2 ^ 198) ^ q := pow_mul 2 198 q
      _ < (3 ^ 125) ^ q := Nat.pow_lt_pow_left h2_198 (by omega)
      _ = 3 ^ (125 * q) := (pow_mul 3 125 q).symm
      _ ≤ 3 ^ (400 * (t - 1)) := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hK4000_gt (hK4000_le.trans hpow_cmp.le))

end Pillar1ComplexityCertificates

/-! ### 1.3 Frozen-`Collatz.iter` Corollaries (`R > 2.8` below `10^{3500}` & `R > 2.23` All-Height) -/

section Pillar1FrozenCorollaries

/-- Maximum state of a primitive nontrivial frozen cycle `(n, L)`. -/
noncomputable def cycleMax (n L : ℕ) : ℕ :=
  if h : (frozenOrbit n L).Nonempty then (frozenOrbit n L).max' h else n

/-- Maximum odd state of a primitive nontrivial frozen cycle `(n, L)`. -/
noncomputable def cycleOddMax (n L : ℕ) : ℕ :=
  if h : ((frozenOrbit n L).filter (fun x => x % 2 = 1)).Nonempty then
    ((frozenOrbit n L).filter (fun x => x % 2 = 1)).max' h
  else n

private lemma twoVal_spec' : ∀ n : ℕ, 0 < n → 2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ k =>
      unfold twoVal
      by_cases hev : (k + 1) % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hhalf_pos : 0 < (k + 1) / 2 := by omega
        have hhalf_lt : (k + 1) / 2 < k + 1 := by omega
        obtain ⟨h1, h2⟩ := ih ((k + 1) / 2) hhalf_lt hhalf_pos
        have hdiv : (k + 1) / 2 ^ (twoVal ((k + 1) / 2) + 1) = ((k + 1) / 2) / 2 ^ twoVal ((k + 1) / 2) := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]
        refine ⟨?_, h2⟩
        rw [pow_succ', mul_assoc, h1]; omega
      · simp only [hev, ↓reduceIte, pow_zero, Nat.div_one, one_mul]
        exact ⟨trivial, by omega⟩

private lemma syrC_spec' {c x : ℕ} :
    2 ^ syrCVal c x * syrC c x = c * x + 1 ∧ (syrC c x) % 2 = 1 :=
  twoVal_spec' (c * x + 1) (Nat.succ_pos (c * x))

private lemma syrCVal_pos' {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    1 ≤ syrCVal c x := by
  have hspec := (syrC_spec' (c := c) (x := x)).1
  have hodd := (syrC_spec' (c := c) (x := x)).2
  have hev : (c * x + 1) % 2 = 0 := by
    have : (c * x) % 2 = 1 := by rw [Nat.mul_mod, hc, hx]
    omega
  by_contra h0
  have hv0 : syrCVal c x = 0 := by omega
  rw [hv0, pow_zero, one_mul] at hspec
  omega

private lemma shortIter_add' (a b x : ℕ) : shortIter (a + b) x = shortIter b (shortIter a x) := by
  induction a generalizing x with
  | zero => simp [shortIter]
  | succ a ih => rw [Nat.succ_add, shortIter, ih]; rfl

private lemma shortIter_pow2_mul (k y : ℕ) : shortIter k (2 ^ k * y) = y := by
  induction k with
  | zero => simp [shortIter]
  | succ k ih =>
    rw [pow_succ', mul_assoc, shortIter]
    have hev : (2 * (2 ^ k * y)) % 2 = 0 := Nat.mul_mod_right 2 _
    have hstep : shortStep (2 * (2 ^ k * y)) = 2 ^ k * y := by
      unfold shortStep; simp [hev]
    rw [hstep, ih]

private lemma shortIter_syrCVal_eq_syrC {x : ℕ} (hx : x % 2 = 1) :
    shortIter (syrCVal 3 x) x = syrC 3 x ∧
    (∀ r : ℕ, 0 < r → r < syrCVal 3 x → shortIter r x % 2 = 0) := by
  have hv_pos : 1 ≤ syrCVal 3 x := syrCVal_pos' (by decide) hx
  obtain ⟨hfac, hodd⟩ := syrC_spec' (c := 3) (x := x)
  have hstep0 : shortStep x = 2 ^ (syrCVal 3 x - 1) * syrC 3 x := by
    have hne : ¬ (x % 2 = 0) := by omega
    unfold shortStep; simp only [hne, ↓reduceIte]
    have h2 : 2 ^ syrCVal 3 x = 2 * 2 ^ (syrCVal 3 x - 1) := by
      conv_lhs => rw [show syrCVal 3 x = (syrCVal 3 x - 1) + 1 by omega, pow_succ']
    rw [h2, mul_assoc] at hfac; omega
  constructor
  · conv_lhs => rw [show syrCVal 3 x = 1 + (syrCVal 3 x - 1) by omega]
    rw [shortIter_add']
    change shortIter (syrCVal 3 x - 1) (shortStep x) = syrC 3 x
    rw [hstep0, shortIter_pow2_mul]
  · intro r hr0 hrlt
    conv_lhs => rw [show r = 1 + (r - 1) by omega]
    rw [shortIter_add']
    change shortIter (r - 1) (shortStep x) % 2 = 0
    rw [hstep0]
    have hsplit : 2 ^ (syrCVal 3 x - 1) * syrC 3 x =
        2 ^ (r - 1) * (2 ^ (syrCVal 3 x - r) * syrC 3 x) := by
      rw [← mul_assoc, ← pow_add, show (r - 1) + (syrCVal 3 x - r) = syrCVal 3 x - 1 by omega]
    rw [hsplit, shortIter_pow2_mul]
    have h2 : 2 ∣ 2 ^ (syrCVal 3 x - r) := dvd_pow_self 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 _)

private lemma shortIter_syrCValSum_eq {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    shortIter (syrCValSum 3 x k) x = syrCIter 3 k x ∧
    shortOddCount (syrCValSum 3 x k) x = k := by
  induction k generalizing x with
  | zero => simp [syrCValSum, syrCIter, shortIter, shortOddCount]
  | succ k ih =>
    simp only [syrCValSum, syrCIter]
    have h1 := shortIter_syrCVal_eq_syrC hx
    have h2 := ih (syrC_spec' (c := 3) (x := x)).2
    rw [shortIter_add', h1.1]
    refine ⟨h2.1, ?_⟩
    -- Prove `shortOddCount (a + b) x = shortOddCount a x + shortOddCount b (shortIter a x)`
    have hadd_odd : ∀ u v y : ℕ, shortOddCount (u + v) y = shortOddCount u y + shortOddCount v (shortIter u y) := by
      intro u; induction u with
      | zero => intro v y; simp [shortOddCount, shortIter]
      | succ u ihu =>
        intro v y
        rw [Nat.succ_add, shortOddCount, shortOddCount, shortIter, ihu, Nat.add_assoc]
    rw [hadd_odd, h1.1, h2.2]
    have hodd_one : shortOddCount (syrCVal 3 x) x = 1 := by
      have hv_pos : 1 ≤ syrCVal 3 x := syrCVal_pos' (by decide) hx
      conv_lhs => rw [show syrCVal 3 x = 1 + (syrCVal 3 x - 1) by omega]
      rw [hadd_odd]
      have h1_odd : shortOddCount 1 x = 1 := by simp [shortOddCount, hx]
      have hrem_zero : ∀ m y : ℕ, (∀ j < m, shortIter j y % 2 = 0) → shortOddCount m y = 0 := by
        intro m; induction m with
        | zero => intro _ _; simp [shortOddCount]
        | succ m ihm =>
          intro y hy
          rw [shortOddCount]
          have hy0 : y % 2 = 0 := hy 0 (Nat.succ_pos m)
          have hy1 : ¬ (y % 2 = 1) := by omega
          simp only [hy1, ↓reduceIte, zero_add]
          exact ihm (shortStep y) fun j hj => by
            have := hy (j + 1) (by omega); simpa [shortIter] using this
      rw [h1_odd, hrem_zero (syrCVal 3 x - 1) (shortIter 1 x) (fun j hj => by
        have := h1.2 (j + 1) (by omega) (by omega)
        rwa [show j + 1 = 1 + j by omega, shortIter_add'] at this)]
    omega

/-- **Bridge from Frozen `Collatz.iter` to Primitive Valuation Words:**
Every primitive nontrivial frozen cycle `(n, L)` produces a primitive positive valuation word `a`
with `a.length = oddCount L n`, `a.sum = evenCount L n`, `valReducedDenom a = 1`,
`valOrbitMin a = cycleMin n L`, and `valOrbitMax a = cycleOddMax n L ≤ cycleMax n L`. -/
private lemma primitive_frozen_cycle_to_valWord {n L : ℕ} (h : IsPrimitiveNontrivialFrozenCycle n L) :
    ∃ a : List ℕ, IsPrimitivePosValWord a ∧
      a.length = oddCount L n ∧
      a.sum = evenCount L n ∧
      valReducedDenom a = 1 ∧
      valOrbitMin a = cycleMin n L ∧
      valOrbitMax a = cycleOddMax n L ∧
      cycleOddMax n L ≤ cycleMax n L := by
  have hsc := primitive_cycle_shortcut_spec h
  set x₀ := cycleMin n L
  set K := oddCount L n
  set S := evenCount L n
  set O := cycleShortcutSet n L
  obtain ⟨hK1, hKS, hKL, h32, hx₀_odd, hx₀_fl, hticks, hretS, hO_sub, hO_card, hO_odd_card,
    hO_prop, hO_inj, _⟩ := hsc
  -- Define `a := List.ofFn (fun i : Fin K => syrCVal 3 (syrCIter 3 i.1 x₀))`!
  let a : List ℕ := List.ofFn (fun i : Fin K => syrCVal 3 (syrCIter 3 i.1 x₀))
  have ha_len : a.length = K := by simp [a]
  have hx_odd_all : ∀ i y : ℕ, y % 2 = 1 → syrCIter 3 i y % 2 = 1 := by
    intro i; induction i with
    | zero => intro y hy; exact hy
    | succ i ih => intro y _; exact ih (syrC 3 y) (syrC_spec' (c := 3) (x := y)).2
  have hx_odd : ∀ i : ℕ, syrCIter 3 i x₀ % 2 = 1 := fun i => hx_odd_all i x₀ hx₀_odd
  have ha_pos : ∀ v ∈ a, 1 ≤ v := by
    intro v hv
    simp only [a, List.mem_ofFn] at hv
    rcases hv with ⟨i, rfl⟩
    exact syrCVal_pos' (by decide) (hx_odd i.1)
  -- Key: `syrCValSum 3 x₀ K = S` and `syrCIter 3 K x₀ = x₀`!
  have hsum_eq_S : syrCValSum 3 x₀ K = S := by
    -- `shortOddCount S x₀ = K` and `shortIter S x₀ = x₀` (odd), while `shortOddCount (syrCValSum 3 x₀ K) x₀ = K`
    -- and `shortIter (syrCValSum 3 x₀ K) x₀ = syrCIter 3 K x₀` (odd)!
    have hSO : shortOddCount S x₀ = K := by
      have hO_eq : O = (Finset.range S).image (fun j => shortIter j x₀) := rfl
      have hbij : Set.InjOn (fun j => shortIter j x₀) ↑(Finset.range S) := by
        -- From `O.card = S` and `O = (range S).image ...`:
        have h := Finset.card_image_iff.mp (by rw [← hO_eq, hO_card, Finset.card_range])
        exact h
      -- Also `shortOddCount S x₀ = ((range S).filter (fun j => shortIter j x₀ % 2 = 1)).card`:
      have hcnt : ∀ m y : ℕ, shortOddCount m y = ((Finset.range m).filter (fun j => shortIter j y % 2 = 1)).card := by
        intro m; induction m with
        | zero => intro y; simp [shortOddCount]
        | succ m ihm =>
          intro y
          rw [shortOddCount, ihm (shortStep y)]
          have hsp : (Finset.range (m + 1)).filter (fun j => shortIter j y % 2 = 1) =
              ((Finset.range 1).filter (fun j => shortIter j y % 2 = 1)) ∪
              ((Finset.Ico 1 (m + 1)).filter (fun j => shortIter j y % 2 = 1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨hj, ho⟩
              rcases Nat.eq_zero_or_pos j with rfl | hpos
              · exact Or.inl ⟨by omega, ho⟩
              · exact Or.inr ⟨⟨hpos, hj⟩, ho⟩
            · rintro (⟨hj, ho⟩ | ⟨⟨_, hj⟩, ho⟩) <;> exact ⟨by omega, ho⟩
          have hdisj : Disjoint ((Finset.range 1).filter (fun j => shortIter j y % 2 = 1))
              ((Finset.Ico 1 (m + 1)).filter (fun j => shortIter j y % 2 = 1)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hsp, Finset.card_union_of_disjoint hdisj]
          congr 1
          · by_cases hy : y % 2 = 1
            · simp only [hy, ↓reduceIte]
              have hs : (Finset.range 1).filter (fun j => shortIter j y % 2 = 1) = {0} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
                exact ⟨fun ⟨h, _⟩ => by omega, fun h => by subst h; exact ⟨by omega, by simpa [shortIter] using hy⟩⟩
              rw [hs, Finset.card_singleton]
            · simp only [hy, ↓reduceIte]
              have hs : (Finset.range 1).filter (fun j => shortIter j y % 2 = 1) = ∅ := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
                rintro ⟨h1, ho⟩; have hj0 : j = 0 := by omega
                subst hj0; exact hy (by simpa [shortIter] using ho)
              rw [hs, Finset.card_empty]
          · symm
            refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
              refine ⟨by omega, ?_⟩
              have hstep : shortIter (j - 1) (shortStep y) = shortIter j y := by
                rw [show j = (j - 1) + 1 by omega]; rfl
              rw [hstep]; exact hj.2
            · intro j₁ hj₁ j₂ hj₂ h
              simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂; omega
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
              exact ⟨j + 1, ⟨⟨by omega, by omega⟩, by simpa [shortIter] using hj.2⟩, by omega⟩
      rw [hcnt S x₀]
      have himg : O.filter (fun x => x % 2 = 1) =
          ((Finset.range S).filter (fun j => shortIter j x₀ % 2 = 1)).image (fun j => shortIter j x₀) := by
        ext x; simp only [hO_eq, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, ho⟩; exact ⟨j, ⟨hj, ho⟩, rfl⟩
        · rintro ⟨j, ⟨hj, ho⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, ho⟩
      rw [← hO_odd_card, himg, Finset.card_image_of_injOn (hbij.mono (fun j hj => (Finset.mem_filter.mp hj).1))]
    have hmono_strict : ∀ u v : ℕ, u < v → shortIter u x₀ % 2 = 1 →
        shortOddCount u x₀ < shortOddCount v x₀ := by
      intro u v huv hu
      have hadd_odd : ∀ p q y : ℕ, shortOddCount (p + q) y = shortOddCount p y + shortOddCount q (shortIter p y) := by
        intro p; induction p with
        | zero => intro q y; simp [shortOddCount, shortIter]
        | succ p ihp =>
          intro q y; rw [Nat.succ_add, shortOddCount, shortOddCount, shortIter, ihp, Nat.add_assoc]
      rw [show v = u + (v - u) by omega, hadd_odd]
      obtain ⟨d, hd⟩ : ∃ d, v - u = d + 1 := ⟨v - u - 1, by omega⟩
      rw [hd, shortOddCount, hu]; simp
    have hK_odd := (shortIter_syrCValSum_eq hx₀_odd K).2
    have hK_val := (shortIter_syrCValSum_eq hx₀_odd K).1
    rcases lt_trichotomy (syrCValSum 3 x₀ K) S with hlt | heq | hgt
    · have := hmono_strict (syrCValSum 3 x₀ K) S hlt (by rw [hK_val]; exact hx_odd K); omega
    · exact heq
    · have := hmono_strict S (syrCValSum 3 x₀ K) hgt (by rw [hretS]; exact hx₀_odd); omega
  have ha_sum : a.sum = S := by
    rw [← hsum_eq_S]
    have hsum_fn : ∀ k y : ℕ, (List.ofFn (fun i : Fin k => syrCVal 3 (syrCIter 3 i.1 y))).sum =
        syrCValSum 3 y k := by
      intro k; induction k with
      | zero => intro y; simp [syrCValSum]
      | succ k ih =>
        intro y
        rw [List.ofFn_succ, List.sum_cons, syrCValSum]
        simp only [Fin.val_zero, Fin.val_succ, syrCIter]
        congr 1
        exact ih (syrC 3 y)
    exact hsum_fn K x₀
  have hret_K : syrCIter 3 K x₀ = x₀ := by
    rw [← (shortIter_syrCValSum_eq hx₀_odd K).1, hsum_eq_S, hretS]
  have hper_syr : ∀ i : ℕ, syrCIter 3 (i % K) x₀ = syrCIter 3 i x₀ := by
    have hmul : ∀ q, syrCIter 3 (q * K) x₀ = x₀ := by
      intro q; induction q with
      | zero => simp [syrCIter]
      | succ q ih =>
        have hadd : ∀ u v y, syrCIter 3 (u + v) y = syrCIter 3 v (syrCIter 3 u y) := by
          intro u; induction u with
          | zero => intro v y; simp [syrCIter]
          | succ u ihu => intro v y; rw [Nat.succ_add, syrCIter, syrCIter, ihu]
        rw [Nat.succ_mul, hadd, ih, hret_K]
    intro i
    have hadd : ∀ u v y, syrCIter 3 (u + v) y = syrCIter 3 v (syrCIter 3 u y) := by
      intro u; induction u with
      | zero => intro v y; simp [syrCIter]
      | succ u ihu => intro v y; rw [Nat.succ_add, syrCIter, syrCIter, ihu]
    have hdiv : i = (i / K) * K + i % K := by have := Nat.div_add_mod i K; linarith
    conv_rhs => rw [hdiv, hadd, hmul]
  -- Pairwise distinctness of `syrCIter 3 i x₀` for `i < K`!
  have hsyr_inj : Set.InjOn (fun i => syrCIter 3 i x₀) ↑(Finset.range K) := by
    have hO_eq : O = (Finset.range S).image (fun j => shortIter j x₀) := rfl
    have hbij : Set.InjOn (fun j => shortIter j x₀) ↑(Finset.range S) :=
      Finset.card_image_iff.mp (by rw [← hO_eq, hO_card, Finset.card_range])
    have hsum_lt : ∀ i < K, syrCValSum 3 x₀ i < S := by
      intro i hi
      rw [← hsum_eq_S]
      have hadd_sum : ∀ u v y, syrCValSum 3 y (u + v) = syrCValSum 3 y u + syrCValSum 3 (syrCIter 3 u y) v := by
        intro u; induction u with
        | zero => intro v y; simp [syrCValSum, syrCIter]
        | succ u ihu => intro v y; rw [Nat.succ_add, syrCValSum, syrCValSum, syrCIter, ihu, Nat.add_assoc]
      rw [show K = i + (K - i) by omega, hadd_sum]
      obtain ⟨d, hd⟩ : ∃ d, K - i = d + 1 := ⟨K - i - 1, by omega⟩
      rw [hd, syrCValSum]
      have := syrCVal_pos' (c := 3) (by decide) (hx_odd i); omega
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have h1 := (shortIter_syrCValSum_eq hx₀_odd i₁).1
    have h2 := (shortIter_syrCValSum_eq hx₀_odd i₂).1
    dsimp only at heq
    rw [← h1, ← h2] at heq
    have hsum_eq := hbij (Finset.mem_range.mpr (hsum_lt i₁ hi₁)) (Finset.mem_range.mpr (hsum_lt i₂ hi₂)) heq
    have ho1 := (shortIter_syrCValSum_eq hx₀_odd i₁).2
    have ho2 := (shortIter_syrCValSum_eq hx₀_odd i₂).2
    rw [hsum_eq] at ho1; omega
  -- Exact block identity for `syrCIter 3`: `2^{a.sum} * x_i = 3^K * x_i + valOffset (cyclicFactor a i K)`!
  have hvalAt_eq : ∀ i : ℕ, valAt a i = syrCVal 3 (syrCIter 3 i x₀) := by
    intro i
    unfold valAt
    have hlt : i % a.length < a.length := Nat.mod_lt i (by omega)
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [a, List.getElem_ofFn, ha_len]
    rw [hper_syr]
  have hsyr_block : ∀ i t : ℕ,
      2 ^ (cyclicFactor a i t).sum * syrCIter 3 (i + t) x₀ =
        3 ^ t * syrCIter 3 i x₀ + valOffset (cyclicFactor a i t) := by
    intro i t
    induction t with
    | zero => simp [cyclicFactor_zero, valOffset_nil]
    | succ t ih =>
      rw [cyclicFactor_concat, List.sum_append, List.sum_singleton, valOffset_concat, pow_add, hvalAt_eq]
      have hstep : 2 ^ syrCVal 3 (syrCIter 3 (i + t) x₀) * syrCIter 3 (i + (t + 1)) x₀ =
          3 * syrCIter 3 (i + t) x₀ + 1 := by
        have hadd : syrCIter 3 (i + (t + 1)) x₀ = syrC 3 (syrCIter 3 (i + t) x₀) := by
          have : ∀ u y, syrCIter 3 (u + 1) y = syrC 3 (syrCIter 3 u y) := by
            intro u; induction u with
            | zero => intro y; simp [syrCIter]
            | succ u ihu => intro y; rw [syrCIter, ihu]; rfl
          rw [show i + (t + 1) = (i + t) + 1 by omega, this]
        rw [hadd]; exact (syrC_spec' (c := 3) (x := syrCIter 3 (i + t) x₀)).1
      calc 2 ^ (cyclicFactor a i t).sum * 2 ^ syrCVal 3 (syrCIter 3 (i + t) x₀) * syrCIter 3 (i + (t + 1)) x₀
          = 2 ^ (cyclicFactor a i t).sum *
              (2 ^ syrCVal 3 (syrCIter 3 (i + t) x₀) * syrCIter 3 (i + (t + 1)) x₀) := by ring
        _ = 2 ^ (cyclicFactor a i t).sum * (3 * syrCIter 3 (i + t) x₀ + 1) := by rw [hstep]
        _ = 3 * (2 ^ (cyclicFactor a i t).sum * syrCIter 3 (i + t) x₀) +
              2 ^ (cyclicFactor a i t).sum := by ring
        _ = 3 * (3 ^ t * syrCIter 3 i x₀ + valOffset (cyclicFactor a i t)) +
              2 ^ (cyclicFactor a i t).sum := by rw [ih]
        _ = 3 ^ (t + 1) * syrCIter 3 i x₀ +
              (3 * valOffset (cyclicFactor a i t) + 2 ^ (cyclicFactor a i t).sum) := by
            rw [pow_succ']; ring
  have hoff_eq : ∀ i : ℕ, valOffset (cyclicFactor a i K) = valDenom a * syrCIter 3 i x₀ := by
    intro i
    have hb := hsyr_block i K
    have hwrap : syrCIter 3 (i + K) x₀ = syrCIter 3 i x₀ := by
      rw [← hper_syr (i + K), Nat.add_mod_right, hper_syr]
    have hsum_i : (cyclicFactor a i K).sum = a.sum := by
      rw [← ha_len]; exact cyclicFactor_full_sum a i
    rw [hwrap, hsum_i] at hb
    unfold valDenom
    rw [ha_len]
    have h32' : 3 ^ K < 2 ^ a.sum := by rw [ha_sum]; exact h32
    have hsub : (2 ^ a.sum - 3 ^ K) * syrCIter 3 i x₀ + 3 ^ K * syrCIter 3 i x₀ =
        2 ^ a.sum * syrCIter 3 i x₀ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h32')]
    omega
  have hoff0 : valOffset a = valDenom a * x₀ := by
    have h := hoff_eq 0
    rw [← ha_len, cyclicFactor_zero_self] at h
    simpa [syrCIter] using h
  have hD_pos : 0 < valDenom a := by unfold valDenom; rw [ha_len, ha_sum]; omega
  have hgcd_eq : Nat.gcd (valDenom a) (valOffset a) = valDenom a := by
    rw [hoff0]; exact Nat.gcd_eq_left (dvd_mul_right _ _)
  have hd_eq1 : valReducedDenom a = 1 := by
    unfold valReducedDenom; rw [hgcd_eq, Nat.div_self hD_pos]
  have hy_eq : ∀ i : ℕ, valOrbitState a i = syrCIter 3 i x₀ := by
    intro i
    unfold valOrbitState
    rw [ha_len, hoff_eq i, hgcd_eq, Nat.mul_div_cancel_left _ hD_pos]
  have ha_prim : IsPrimitivePosValWord a := by
    refine ⟨by omega, ha_pos, by rw [ha_len, ha_sum]; exact h32, fun r hr0 hrK heq => ?_⟩
    have hoff_r : valOffset (cyclicFactor a r K) = valOffset a := by
      rw [← ha_len]; exact congrArg valOffset heq
    rw [hoff_eq r, hoff0] at hoff_r
    have hx_r : syrCIter 3 r x₀ = syrCIter 3 0 x₀ := Nat.eq_of_mul_eq_mul_left hD_pos hoff_r
    have := hsyr_inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hx_r
    omega
  -- Identify the image `{valOrbitState a i | i < K}` with `(frozenOrbit n L).filter (· % 2 = 1)`!
  have himg_eq : (Finset.range a.length).image (valOrbitState a) =
      (frozenOrbit n L).filter (fun x => x % 2 = 1) := by
    have hsub1 : (Finset.range a.length).image (valOrbitState a) ⊆ O.filter (fun x => x % 2 = 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_range, ha_len] at hi
      rw [hy_eq i, Finset.mem_filter]
      refine ⟨?_, hx_odd i⟩
      rw [← (shortIter_syrCValSum_eq hx₀_odd i).1]
      -- `syrCValSum 3 x₀ i < S` so `shortIter (...) x₀ ∈ O`!
      have hlt : syrCValSum 3 x₀ i < S := by
        rw [← hsum_eq_S]
        have hadd_sum : ∀ u v y, syrCValSum 3 y (u + v) = syrCValSum 3 y u + syrCValSum 3 (syrCIter 3 u y) v := by
          intro u; induction u with
          | zero => intro v y; simp [syrCValSum, syrCIter]
          | succ u ihu => intro v y; rw [Nat.succ_add, syrCValSum, syrCValSum, syrCIter, ihu, Nat.add_assoc]
        rw [show K = i + (K - i) by omega, hadd_sum]
        obtain ⟨d, hd⟩ : ∃ d, K - i = d + 1 := ⟨K - i - 1, by omega⟩
        rw [hd, syrCValSum]; have := syrCVal_pos' (c := 3) (by decide) (hx_odd i); omega
      exact Finset.mem_image.mpr ⟨syrCValSum 3 x₀ i, Finset.mem_range.mpr hlt, rfl⟩
    have hcard1 : ((Finset.range a.length).image (valOrbitState a)).card = K := by
      rw [Finset.card_image_of_injOn (valOrbitState_injOn ha_prim), Finset.card_range, ha_len]
    have heq_O : (Finset.range a.length).image (valOrbitState a) = O.filter (fun x => x % 2 = 1) :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [hcard1, hO_odd_card])
    -- Also `O.filter (· % 2 = 1) = (frozenOrbit n L).filter (· % 2 = 1)` because both have card `K`!
    have hsub2 : O.filter (fun x => x % 2 = 1) ⊆ (frozenOrbit n L).filter (fun x => x % 2 = 1) :=
      Finset.filter_subset_filter _ hO_sub
    have hforb_odd_card : ((frozenOrbit n L).filter (fun x => x % 2 = 1)).card = K := by
      have hinj_f : Set.InjOn (fun j => Collatz.iter j n) ↑(Finset.range L) := by
        have hlt_ne : ∀ j₁ j₂, j₁ < j₂ → j₂ < L → Collatz.iter j₁ n ≠ Collatz.iter j₂ n := by
          intro j₁ j₂ hlt hj₂ heq
          have hiadd : ∀ u v y, Collatz.iter (u + v) y = Collatz.iter v (Collatz.iter u y) := by
            intro u; induction u with
            | zero => intro v y; simp [Collatz.iter]
            | succ u ihu => intro v y; rw [Nat.succ_add, Collatz.iter, ihu]; rfl
          have hstep : Collatz.iter (j₂ - j₁) (Collatz.iter j₁ n) = Collatz.iter j₁ n := by
            rw [← hiadd, show j₁ + (j₂ - j₁) = j₂ by omega, heq]
          have hret : Collatz.iter (j₂ - j₁) n = n := by
            calc Collatz.iter (j₂ - j₁) n
                = Collatz.iter (j₂ - j₁) (Collatz.iter L n) := by rw [h.1.2.1]
              _ = Collatz.iter (L + (j₂ - j₁)) n := (hiadd _ _ _).symm
              _ = Collatz.iter (j₁ + (j₂ - j₁) + (L - j₁)) n := by congr 1; omega
              _ = Collatz.iter (L - j₁) (Collatz.iter (j₂ - j₁) (Collatz.iter j₁ n)) := by rw [hiadd, hiadd]
              _ = Collatz.iter (L - j₁) (Collatz.iter j₁ n) := by rw [hstep]
              _ = Collatz.iter L n := by rw [← hiadd, show j₁ + (L - j₁) = L by omega]
              _ = n := h.1.2.1
          exact h.2 (j₂ - j₁) (by omega) (by omega) hret
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact absurd heq (hlt_ne j₁ j₂ hlt hj₂)
        · rfl
        · exact absurd heq.symm (hlt_ne j₂ j₁ hgt hj₁)
      have himg_f : (frozenOrbit n L).filter (fun x => x % 2 = 1) =
          ((Finset.range L).filter (fun j => Collatz.iter j n % 2 = 1)).image (fun j => Collatz.iter j n) := by
        ext x; simp only [frozenOrbit, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, ho⟩; exact ⟨j, ⟨hj, ho⟩, rfl⟩
        · rintro ⟨j, ⟨hj, ho⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, ho⟩
      rw [himg_f, Finset.card_image_of_injOn (hinj_f.mono (fun j hj => (Finset.mem_filter.mp hj).1))]
      rfl
    rw [heq_O]
    exact Finset.eq_of_subset_of_card_le hsub2 (by rw [hforb_odd_card, hO_odd_card])
  have hne_odd : ((frozenOrbit n L).filter (fun x => x % 2 = 1)).Nonempty := by
    rw [← himg_eq]
    exact ⟨valOrbitState a 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hne_orb : (frozenOrbit n L).Nonempty := ⟨n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr h.1.1, rfl⟩⟩
  have hmin_eq : valOrbitMin a = x₀ := by
    have hx₀_in_img : x₀ ∈ (Finset.range a.length).image (valOrbitState a) := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hy_eq 0]; rfl
    have hne_img : ((Finset.range a.length).image (valOrbitState a)).Nonempty := ⟨x₀, hx₀_in_img⟩
    unfold valOrbitMin; simp only [hne_img, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.min'_le _ _ hx₀_in_img
    · have hmem : ((Finset.range a.length).image (valOrbitState a)).min' hne_img ∈ frozenOrbit n L := by
        have h1 : ((Finset.range a.length).image (valOrbitState a)).min' hne_img ∈
            (frozenOrbit n L).filter (fun x => x % 2 = 1) := by
          rw [← himg_eq]; exact Finset.min'_mem _ hne_img
        exact (Finset.mem_filter.mp h1).1
      change cycleMin n L ≤ _
      unfold cycleMin; simp only [hne_orb, ↓reduceDIte]
      exact Finset.min'_le _ _ hmem
  have hmax_eq : valOrbitMax a = cycleOddMax n L := by
    unfold valOrbitMax cycleOddMax
    simp only [himg_eq, hne_odd, ↓reduceDIte]
  have hodd_le_max : cycleOddMax n L ≤ cycleMax n L := by
    unfold cycleOddMax cycleMax
    simp only [hne_odd, hne_orb, ↓reduceDIte]
    have hmem := Finset.max'_mem _ hne_odd
    exact Finset.le_max' _ _ (Finset.mem_filter.mp hmem).1
  exact ⟨a, ha_prim, ha_len, ha_sum, hd_eq1, hmin_eq, hmax_eq, hodd_le_max⟩

/-- **Pillar 1F — Landmark Frozen-`Collatz.iter` Corollary (`nontrivial_cycle_height_ratio_gt_28_below_10_3500`):**
For EVERY nontrivial primitive positive cycle `(n, L)` of frozen `Collatz.iter` with
`oddCount L n ≤ 10^{3500}`:
- `14 * cycleMin n L < 5 * cycleOddMax n L` (odd-state ratio `> 2.8`), AND
- `14 * cycleMin n L < 5 * cycleMax n L` (full orbit ratio `x_max / x_min > 2.8`). -/
theorem nontrivial_cycle_height_ratio_gt_28_below_10_3500 {n L : ℕ}
    (h : IsPrimitiveNontrivialFrozenCycle n L) (hK_hi : oddCount L n ≤ 10 ^ 3500) :
    14 * cycleMin n L < 5 * cycleOddMax n L ∧ 14 * cycleMin n L < 5 * cycleMax n L := by
  have hK_lo : 190537 ≤ oddCount L n := (unconditional_frozen_cycle_length_ge_492531 h.1).2.2.1
  obtain ⟨a, ha, ha_len, _, hd1, hmin, hmax, hle⟩ := primitive_frozen_cycle_to_valWord h
  have hlt : 14 * cycleMin n L < 5 * cycleOddMax n L := by
    by_contra hge
    have hR : 5 * valOrbitMax a ≤ 14 * valOrbitMin a := by rw [hmin, hmax]; omega
    have hden := bounded_ratio_denom_lower_bound_windows ha (by omega) (by omega) hR
    rw [hd1, ha_len] at hden
    omega
  exact ⟨hlt, by omega⟩

/-- **Pillar 1G — Landmark All-Height Frozen-`Collatz.iter` Corollary (`nontrivial_cycle_height_ratio_gt_223_all_height`):**
For **EVERY** nontrivial primitive positive cycle `(n, L)` of frozen `Collatz.iter` (ALL heights to `∞`,
100% unconditionally, ZERO `RawFloor`!):
- `223 * cycleMin n L < 100 * cycleOddMax n L` (odd-state ratio `> 2.23`), AND
- `223 * cycleMin n L < 100 * cycleMax n L` (full orbit ratio `x_max / x_min > 2.23`). -/
theorem nontrivial_cycle_height_ratio_gt_223_all_height {n L : ℕ}
    (h : IsPrimitiveNontrivialFrozenCycle n L) :
    223 * cycleMin n L < 100 * cycleOddMax n L ∧ 223 * cycleMin n L < 100 * cycleMax n L := by
  by_cases hK : oddCount L n ≤ 10 ^ 3500
  · obtain ⟨h1, h2⟩ := nontrivial_cycle_height_ratio_gt_28_below_10_3500 h hK
    exact ⟨by omega, by omega⟩
  · have hK_hi : 10 ^ 3500 < oddCount L n := Nat.lt_of_not_ge hK
    obtain ⟨a, ha, ha_len, _, hd1, hmin, hmax, hle⟩ := primitive_frozen_cycle_to_valWord h
    have hlt : 223 * cycleMin n L < 100 * cycleOddMax n L := by
      by_contra hge
      have hR : 100 * valOrbitMax a ≤ 223 * valOrbitMin a := by rw [hmin, hmax]; omega
      have hden := bounded_ratio_denom_lower_bound_all_height ha (by omega) hR
      rw [hd1, ha_len] at hden
      have h1_lt : 1 < 10 ^ 3500 := lt_of_lt_of_le (by decide : 1 < 10) (ten_le_ten_pow 3500 (by decide))
      have h1_eq : (1 : ℕ) ^ 20 = 1 := by norm_num
      rw [h1_eq] at hden
      exact Nat.lt_irrefl _ (lt_trans h1_lt (lt_trans hK_hi hden))
    exact ⟨hlt, by omega⟩

end Pillar1FrozenCorollaries

/-! ## Section 2: Pillar 2 — Sub-Quadratic Distinguished-Residue Bound (`Theorem A`) -/

section Pillar2SubquadraticResidues

/-- Count of odd cycle states in `P` strictly below `3 * 2^m`. -/
def oddCountBelow (P : Finset ℕ) (m : ℕ) : ℕ :=
  (P.filter (fun x => x < 3 * 2 ^ m)).card

/-- Single-class binomial tail `B(m, h) = ∑_{j = ⌊200(m - h)/317⌋}^{m - 1} C(m - 1, j)`. -/
def syrTailBinom (m h : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (200 * (m - h) / 317) (m - 1), Nat.choose (m - 1) j

/-- Zero-residue surviving binary words `{w ∈ BinWord S K | (2^S - 3^K) ∣ binOffset S K w}` (`N_0^{bin}`). -/
def ZeroResidueBinWord (S K : ℕ) : Finset (Fin S → Bool) :=
  (BinWord S K).filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)

private lemma syrCValSum_eq_vec_sum' (c x K : ℕ) :
    syrCValSum c x K = (syrCValVec c x K).sum := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValSum, syrCValVec, ih]

private lemma syrCValVec_length' (c x K : ℕ) : (syrCValVec c x K).length = K := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValVec, ih]

private lemma syrCValVec_pos' {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (K : ℕ) :
    ∀ b ∈ syrCValVec c x K, 1 ≤ b := by
  induction K generalizing x with
  | zero => intro b hb; cases hb
  | succ k ih =>
    intro b hb
    simp only [syrCValVec, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · exact syrCVal_pos' hc hx
    · exact ih (syrC_spec' (c := c) (x := x)).2 b hb'

/-- **Pillar 2A (`periodic_odd_count_recurrence`):**
For any finite set `P : Finset ℕ` of odd positive non-multiples of `3` above `verifiedFloor`
(`6,174,023,680`) that is mapped bijectively onto itself by the Syracuse map `syrC 3`:
1. `oddCountBelow P m = 0` for all `m ≤ 30`.
2. For all `m ≥ 31` and `h ∈ {1, 2, 3, 4}`:
   `oddCountBelow P m ≤ oddCountBelow P (m - h) + 2 * syrTailBinom m h`. -/
theorem periodic_odd_count_recurrence {P : Finset ℕ}
    (hP : ∀ x ∈ P, verifiedFloor < x ∧ x % 2 = 1 ∧ ¬ (3 ∣ x))
    (hbij : Set.BijOn (syrC 3) ↑P ↑P) :
    (∀ m ≤ 30, oddCountBelow P m = 0) ∧
    (∀ m : ℕ, 31 ≤ m → ∀ h : ℕ, 1 ≤ h → h ≤ 4 →
      oddCountBelow P m ≤ oddCountBelow P (m - h) + 2 * syrTailBinom m h) := by
  constructor
  · intro m hm
    unfold oddCountBelow
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    have hfl := (hP x hx).1
    have hle : 3 * 2 ^ m ≤ 3 * 2 ^ 30 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hm)
    have hnum : 3 * 2 ^ 30 ≤ verifiedFloor := by unfold verifiedFloor; norm_num
    omega
  · intro m hm h hh1 hh4
    set k := 200 * (m - h) / 317
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have hkm : k ≤ m - 1 := by dsimp only [k]; omega
    set Pm := P.filter (fun x => x < 3 * 2 ^ m)
    set Phi := Pm.filter (fun x => m ≤ syrCValSum 3 x k)
    set Plo := Pm.filter (fun x => syrCValSum 3 x k ≤ m - 1)
    have hsplit : Pm = Phi ∪ Plo := by
      ext x; simp only [Phi, Plo, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; by_cases hge : m ≤ syrCValSum 3 x k
        · exact Or.inl ⟨hx, hge⟩
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hcard_le : oddCountBelow P m ≤ Phi.card + Plo.card := by
      change Pm.card ≤ Phi.card + Plo.card
      rw [hsplit]; exact Finset.card_union_le Phi Plo
    -- Part A: `syrCIter 3 k` maps `Phi` injectively into `P.filter (· < 3 * 2^(m - h))`!
    have hiter_bij : ∀ j : ℕ, (∀ x ∈ P, syrCIter 3 j x ∈ P) ∧ Set.InjOn (syrCIter 3 j) ↑P := by
      intro j; induction j with
      | zero => exact ⟨fun x hx => hx, fun _ _ _ _ heq => heq⟩
      | succ j ih =>
        refine ⟨fun x hx => ih.1 (syrC 3 x) (hbij.mapsTo hx), ?_⟩
        intro x₁ hx₁ x₂ hx₂ heq
        exact hbij.injOn hx₁ hx₂ (ih.2 (hbij.mapsTo hx₁) (hbij.mapsTo hx₂) heq)
    have hgrowth : ∀ j : ℕ, ∀ x ∈ P,
        2 ^ syrCValSum 3 x j * syrCIter 3 j x * verifiedFloor ^ j ≤
          (3 * verifiedFloor + 1) ^ j * x := by
      intro j; induction j with
      | zero => intro x _; simp [syrCValSum, syrCIter]
      | succ j ih =>
        intro x hx
        have hy_mem : syrC 3 x ∈ P := hbij.mapsTo hx
        have hih := ih (syrC 3 x) hy_mem
        have hspec := (syrC_spec' (c := 3) (x := x)).1
        have hxF : verifiedFloor < x := (hP x hx).1
        have hstep1 : 2 ^ syrCVal 3 x * syrC 3 x * verifiedFloor ≤ (3 * verifiedFloor + 1) * x := by
          rw [hspec]; nlinarith
        simp only [syrCValSum, syrCIter]
        rw [pow_add, pow_succ', pow_succ']
        calc 2 ^ syrCVal 3 x * 2 ^ syrCValSum 3 (syrC 3 x) j * syrCIter 3 j (syrC 3 x) *
              (verifiedFloor * verifiedFloor ^ j)
            = (2 ^ syrCVal 3 x * verifiedFloor) *
              (2 ^ syrCValSum 3 (syrC 3 x) j * syrCIter 3 j (syrC 3 x) * verifiedFloor ^ j) := by ring
          _ ≤ (2 ^ syrCVal 3 x * verifiedFloor) * ((3 * verifiedFloor + 1) ^ j * syrC 3 x) :=
              Nat.mul_le_mul_left _ hih
          _ = (3 * verifiedFloor + 1) ^ j * (2 ^ syrCVal 3 x * syrC 3 x * verifiedFloor) := by ring
          _ ≤ (3 * verifiedFloor + 1) ^ j * ((3 * verifiedFloor + 1) * x) :=
              Nat.mul_le_mul_left _ hstep1
          _ = (3 * verifiedFloor + 1) * (3 * verifiedFloor + 1) ^ j * x := by ring
    have hF200 : (3 * verifiedFloor + 1) ^ 200 < 2 ^ 317 * verifiedFloor ^ 200 := by
      unfold verifiedFloor; decide +kernel
    have hPhi_le : Phi.card ≤ oddCountBelow P (m - h) := by
      refine Finset.card_le_card_of_injOn (syrCIter 3 k) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Phi, Pm, Finset.mem_filter] at hx ⊢
        obtain ⟨⟨hxP, hxlt⟩, hsge⟩ := hx
        refine ⟨(hiter_bij k).1 x hxP, ?_⟩
        set y := syrCIter 3 k x
        set s := syrCValSum 3 x k
        have hg := hgrowth k x hxP
        have h200 := Nat.pow_le_pow_left hg 200
        have hFpow : ((3 * verifiedFloor + 1) ^ 200) ^ k < (2 ^ 317 * verifiedFloor ^ 200) ^ k :=
          Nat.pow_lt_pow_left hF200 (by omega)
        have hx_pos : 0 < x ^ 200 := by
          have : 0 < x := lt_trans (by unfold verifiedFloor; decide) (hP x hxP).1; positivity
        have hL_rew : (2 ^ s * y * verifiedFloor ^ k) ^ 200 =
            2 ^ (200 * s) * y ^ 200 * (verifiedFloor ^ 200) ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm s 200, Nat.mul_comm k 200]
        have hR_rew : ((3 * verifiedFloor + 1) ^ k * x) ^ 200 =
            ((3 * verifiedFloor + 1) ^ 200) ^ k * x ^ 200 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k 200]
        have hR2_rew : (2 ^ 317 * verifiedFloor ^ 200) ^ k * x ^ 200 =
            2 ^ (317 * k) * x ^ 200 * (verifiedFloor ^ 200) ^ k := by
          rw [mul_pow, ← pow_mul]; ring
        rw [hL_rew, hR_rew] at h200
        have hstrict := lt_of_le_of_lt h200 (Nat.mul_lt_mul_of_pos_right hFpow hx_pos)
        rw [hR2_rew] at hstrict
        have hcancel := Nat.lt_of_mul_lt_mul_right hstrict
        have hs_pow : 2 ^ (200 * m) ≤ 2 ^ (200 * s) := Nat.pow_le_pow_right (by decide) (by omega)
        have hk_pow : 2 ^ (317 * k) ≤ 2 ^ (200 * (m - h)) :=
          Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega)
        have hx_pow : x ^ 200 ≤ (3 * 2 ^ m) ^ 200 := Nat.pow_le_pow_left (le_of_lt hxlt) 200
        have hchain : 2 ^ (200 * m) * y ^ 200 < 2 ^ (200 * (m - h)) * (3 * 2 ^ m) ^ 200 := by
          calc 2 ^ (200 * m) * y ^ 200 ≤ 2 ^ (200 * s) * y ^ 200 := Nat.mul_le_mul_right _ hs_pow
            _ < 2 ^ (317 * k) * x ^ 200 := hcancel
            _ ≤ 2 ^ (200 * (m - h)) * (3 * 2 ^ m) ^ 200 := Nat.mul_le_mul hk_pow hx_pow
        have hR_eq : 2 ^ (200 * (m - h)) * (3 * 2 ^ m) ^ 200 =
            2 ^ (200 * m) * (3 * 2 ^ (m - h)) ^ 200 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m 200, Nat.mul_comm (m - h) 200]; ring
        rw [hR_eq] at hchain
        have hy200 := Nat.lt_of_mul_lt_mul_left hchain
        exact (Nat.pow_lt_pow_iff_left (by decide : 200 ≠ 0)).mp hy200
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁ ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1
        have h2 : x₂ ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1
        exact (hiter_bij k).2 h1 h2 heq
    -- Part B: `Plo.card ≤ 2 * syrTailBinom m h` via Wave 18D's `syracuse_short_sum_exact_binomial`!
    set Rgood := (Finset.range (2 ^ (m - 1))).filter (fun j => syrCValSum 3 (2 * j + 1) k ≤ m - 1)
    have hRgood_card : Rgood.card = syrTailBinom m h := by
      have h1 := (syracuse_short_sum_exact_binomial (c := 3) (K := k) (M := m - 1) (by decide) hk1 hkm).1
      exact h1
    let jOf : ℕ → ℕ := fun x => (x % 2 ^ m) / 2
    have hmaps : ∀ x ∈ Plo, jOf x ∈ Rgood := by
      intro x hx
      simp only [Plo, Pm, Finset.mem_filter] at hx
      obtain ⟨⟨hxP, _⟩, hsle⟩ := hx
      have hx_odd : x % 2 = 1 := (hP x hxP).2.1
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hmod_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (by positivity)
      have hmod_odd : (x % 2 ^ m) % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ m := ⟨2 ^ (m - 1), h2m⟩
        rw [Nat.mod_mod_of_dvd _ h2d]; exact hx_odd
      have hj_lt : jOf x < 2 ^ (m - 1) := by dsimp only [jOf]; omega
      have h2j1 : 2 * jOf x + 1 = x % 2 ^ m := by dsimp only [jOf]; omega
      set pat := syrCValVec 3 x k
      have hpat_len : pat.length = k := syrCValVec_length' 3 x k
      have hpat_pos : ∀ b ∈ pat, 1 ≤ b := syrCValVec_pos' (by decide) hx_odd k
      have hpat_sum : pat.sum ≤ m - 1 := by rw [← syrCValSum_eq_vec_sum']; exact hsle
      obtain ⟨⟨r, ⟨_, _, hr_iff⟩, _⟩, _, _⟩ := syracuse_prefix_residue_count (c := 3) (by decide) pat hpat_pos
      have hdvd_pow : 2 ^ (pat.sum + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      have hmod_eq : (2 * jOf x + 1) % 2 ^ (pat.sum + 1) = x % 2 ^ (pat.sum + 1) := by
        rw [h2j1, Nat.mod_mod_of_dvd _ hdvd_pow]
      have hx_r : x % 2 ^ (pat.sum + 1) = r := (hr_iff x hx_odd).mp (by rw [hpat_len])
      have hvec_eq : syrCValVec 3 (2 * jOf x + 1) k = pat := by
        rw [← hpat_len]; exact (hr_iff (2 * jOf x + 1) (by omega)).mpr (hmod_eq.trans hx_r)
      have hsum_j : syrCValSum 3 (2 * jOf x + 1) k ≤ m - 1 := by
        rw [syrCValSum_eq_vec_sum', hvec_eq]; exact hpat_sum
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hsum_j⟩
    have hfiber_le2 : ∀ j ∈ Rgood, (Plo.filter (fun x => jOf x = j)).card ≤ 2 := by
      intro j _
      set F := Plo.filter (fun x => jOf x = j)
      have hq_inj : Set.InjOn (fun x => x / 2 ^ m) ↑F := by
        intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, F, Plo, Pm, Finset.mem_filter] at hx₁ hx₂
        have ho1 : x₁ % 2 = 1 := (hP x₁ hx₁.1.1.1).2.1
        have ho2 : x₂ % 2 = 1 := (hP x₂ hx₂.1.1.1).2.1
        have h2d : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
        have hm1 : (x₁ % 2 ^ m) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2d]; exact ho1
        have hm2 : (x₂ % 2 ^ m) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2d]; exact ho2
        have hmod_eq : x₁ % 2 ^ m = x₂ % 2 ^ m := by
          have hj1 : (x₁ % 2 ^ m) / 2 = j := hx₁.2
          have hj2 : (x₂ % 2 ^ m) / 2 = j := hx₂.2
          omega
        have hd1 := Nat.div_add_mod x₁ (2 ^ m)
        have hd2 := Nat.div_add_mod x₂ (2 ^ m)
        dsimp only at heq; rw [heq, hmod_eq] at hd1; omega
      have hq_sub : F.image (fun x => x / 2 ^ m) ⊆ Finset.range 3 := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        simp only [F, Plo, Pm, Finset.mem_filter] at hx
        have hlt : x < 3 * 2 ^ m := hx.1.1.2
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith))
      have hnot_all3 : F.image (fun x => x / 2 ^ m) ≠ Finset.range 3 := by
        intro heq_all
        have h2m_mod3 : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
          have hnot3 : ¬ (3 ∣ 2 ^ m) := by
            intro hd
            have hcop : Nat.Coprime 3 (2 ^ m) := Nat.Coprime.pow_right m (by decide)
            exact (by decide : ¬ (3 ∣ 1)) (hcop.dvd_of_dvd_mul_left (by simpa using hd))
          omega
        set r := 2 * j + 1
        have hex_q0 : ∃ q₀ < 3, (2 ^ m * q₀ + r) % 3 = 0 := by
          rcases h2m_mod3 with h1 | h2
          · rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with hr | hr | hr
            · exact ⟨0, by decide, by rw [Nat.add_mod, Nat.mul_mod, h1, hr]⟩
            · exact ⟨2, by decide, by rw [Nat.add_mod, Nat.mul_mod, h1, hr]⟩
            · exact ⟨1, by decide, by rw [Nat.add_mod, Nat.mul_mod, h1, hr]⟩
          · rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with hr | hr | hr
            · exact ⟨0, by decide, by rw [Nat.add_mod, Nat.mul_mod, h2, hr]⟩
            · exact ⟨1, by decide, by rw [Nat.add_mod, Nat.mul_mod, h2, hr]⟩
            · exact ⟨2, by decide, by rw [Nat.add_mod, Nat.mul_mod, h2, hr]⟩
        rcases hex_q0 with ⟨q₀, hq₀_lt, hq₀_div⟩
        have hmem : q₀ ∈ F.image (fun x => x / 2 ^ m) := by
          rw [heq_all]; exact Finset.mem_range.mpr hq₀_lt
        rcases Finset.mem_image.mp hmem with ⟨x, hxF, hx_q⟩
        simp only [F, Plo, Pm, Finset.mem_filter] at hxF
        have hno3 : ¬ (3 ∣ x) := (hP x hxF.1.1.1).2.2
        have ho : x % 2 = 1 := (hP x hxF.1.1.1).2.1
        have h2d : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
        have hmo : (x % 2 ^ m) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2d]; exact ho
        have hmod_r : x % 2 ^ m = r := by dsimp only [r, jOf] at *; omega
        have hx_eq : x = 2 ^ m * q₀ + r := by
          have hd := Nat.div_add_mod x (2 ^ m)
          rw [hx_q, hmod_r] at hd; exact hd.symm
        exact hno3 (Nat.dvd_of_mod_eq_zero (by rw [hx_eq]; exact hq₀_div))
      have hssub : F.image (fun x => x / 2 ^ m) ⊂ Finset.range 3 :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hq_sub, hnot_all3⟩
      have hlt3 := Finset.card_lt_card hssub
      rw [Finset.card_image_of_injOn hq_inj, Finset.card_range] at hlt3
      omega
    have hPlo_le : Plo.card ≤ 2 * syrTailBinom m h := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ j ∈ Rgood, (Plo.filter (fun x => jOf x = j)).card
          ≤ ∑ _j ∈ Rgood, 2 := Finset.sum_le_sum hfiber_le2
        _ = Rgood.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * syrTailBinom m h := by rw [hRgood_card]; ring
    omega

/-- **Pillar 2B (`tilted_binom_tail_bound` — Elementary Tilted Binomial Tail, `m ≥ 160`):**
For EVERY `m ≥ 160`,
`(syrTailBinom m 2 : ℝ) / (2 : ℝ) ^ m ≤ (1 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20)`. -/
theorem tilted_binom_tail_bound {m : ℕ} (hm : 160 ≤ m) :
    (syrTailBinom m 2 : ℝ) / (2 : ℝ) ^ m ≤ (1 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20) := by
  let bp : ℕ → ℕ → ℝ := fun n j =>
    (Nat.choose n j : ℝ) * (12 / 19 : ℝ) ^ j * (7 / 19 : ℝ) ^ (n - j)
  have hbp_base : ∀ j ≤ 159, bp 159 j ≤ 1 / 15 := by
    have hinc : ∀ j < 101, bp 159 j ≤ bp 159 (j + 1) := by
      intro j hj
      dsimp only [bp]
      have hch : Nat.choose 159 j * (159 - j) = Nat.choose 159 (j + 1) * (j + 1) := by
        have h1 := Nat.choose_succ_right_eq 159 j; linarith
      have hchR : (Nat.choose 159 j : ℝ) * ((159 - j : ℕ) : ℝ) =
          (Nat.choose 159 (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hch
      have hexp : 159 - j = (159 - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ, pow_succ]
      have hcmp : (7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (12 / 19 : ℝ) * ((159 - j : ℕ) : ℝ) := by
        have hnat : 7 * (j + 1) ≤ 12 * (159 - j) := by omega
        have hR : (7 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ 12 * ((159 - j : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hstep : (Nat.choose 159 j : ℝ) * (7 / 19 : ℝ) ≤ (Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ) := by
        have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hmul : (Nat.choose 159 j : ℝ) * (7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
            (Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          calc (Nat.choose 159 j : ℝ) * (7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ)
              = (Nat.choose 159 j : ℝ) * ((7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ)) := by ring
            _ ≤ (Nat.choose 159 j : ℝ) * ((12 / 19 : ℝ) * ((159 - j : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)
            _ = (12 / 19 : ℝ) * ((Nat.choose 159 j : ℝ) * ((159 - j : ℕ) : ℝ)) := by ring
            _ = (12 / 19 : ℝ) * ((Nat.choose 159 (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by rw [hchR]
            _ = (Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) := by ring
        exact le_of_mul_le_mul_right hmul hj1pos
      calc (Nat.choose 159 j : ℝ) * (12 / 19 : ℝ) ^ j * ((7 / 19 : ℝ) ^ (159 - (j + 1)) * (7 / 19 : ℝ))
          = ((Nat.choose 159 j : ℝ) * (7 / 19 : ℝ)) * ((12 / 19 : ℝ) ^ j * (7 / 19 : ℝ) ^ (159 - (j + 1))) := by ring
        _ ≤ ((Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ)) *
              ((12 / 19 : ℝ) ^ j * (7 / 19 : ℝ) ^ (159 - (j + 1))) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (Nat.choose 159 (j + 1) : ℝ) * ((12 / 19 : ℝ) ^ j * (12 / 19 : ℝ)) *
              (7 / 19 : ℝ) ^ (159 - (j + 1)) := by ring
    have hdec : ∀ j, 101 ≤ j → j < 159 → bp 159 (j + 1) ≤ bp 159 j := by
      intro j hj1 hj2
      dsimp only [bp]
      have hch : Nat.choose 159 j * (159 - j) = Nat.choose 159 (j + 1) * (j + 1) := by
        have h1 := Nat.choose_succ_right_eq 159 j; linarith
      have hchR : (Nat.choose 159 j : ℝ) * ((159 - j : ℕ) : ℝ) =
          (Nat.choose 159 (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hch
      have hexp : 159 - j = (159 - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ, pow_succ]
      have hcmp : (12 / 19 : ℝ) * ((159 - j : ℕ) : ℝ) ≤ (7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        have hnat : 12 * (159 - j) ≤ 7 * (j + 1) := by omega
        have hR : (12 : ℝ) * ((159 - j : ℕ) : ℝ) ≤ 7 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hstep : (Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ) ≤ (Nat.choose 159 j : ℝ) * (7 / 19 : ℝ) := by
        have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hmul : (Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
            (Nat.choose 159 j : ℝ) * (7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          calc (Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ)
              = (12 / 19 : ℝ) * ((Nat.choose 159 (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by ring
            _ = (12 / 19 : ℝ) * ((Nat.choose 159 j : ℝ) * ((159 - j : ℕ) : ℝ)) := by rw [← hchR]
            _ = (Nat.choose 159 j : ℝ) * ((12 / 19 : ℝ) * ((159 - j : ℕ) : ℝ)) := by ring
            _ ≤ (Nat.choose 159 j : ℝ) * ((7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)
            _ = (Nat.choose 159 j : ℝ) * (7 / 19 : ℝ) * ((j + 1 : ℕ) : ℝ) := by ring
        exact le_of_mul_le_mul_right hmul hj1pos
      calc (Nat.choose 159 (j + 1) : ℝ) * ((12 / 19 : ℝ) ^ j * (12 / 19 : ℝ)) * (7 / 19 : ℝ) ^ (159 - (j + 1))
          = ((Nat.choose 159 (j + 1) : ℝ) * (12 / 19 : ℝ)) *
              ((12 / 19 : ℝ) ^ j * (7 / 19 : ℝ) ^ (159 - (j + 1))) := by ring
        _ ≤ ((Nat.choose 159 j : ℝ) * (7 / 19 : ℝ)) *
              ((12 / 19 : ℝ) ^ j * (7 / 19 : ℝ) ^ (159 - (j + 1))) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (Nat.choose 159 j : ℝ) * (12 / 19 : ℝ) ^ j *
              ((7 / 19 : ℝ) ^ (159 - (j + 1)) * (7 / 19 : ℝ)) := by ring
    have hpeak : bp 159 101 ≤ 1 / 15 := by
      dsimp only [bp]
      have hch_eq : Nat.choose 159 101 = Nat.descFactorial 159 58 / Nat.factorial 58 := by
        rw [← Nat.choose_symm (by decide : 101 ≤ 159), Nat.choose_eq_descFactorial_div_factorial]
      have hcert' : 15 * (Nat.descFactorial 159 58 / Nat.factorial 58) * 12 ^ 101 * 7 ^ 58 < 19 ^ 159 := by
        decide +kernel
      have hcert : 15 * Nat.choose 159 101 * 12 ^ 101 * 7 ^ 58 < 19 ^ 159 := by
        rw [hch_eq]; exact hcert'
      have hR : (15 : ℝ) * (Nat.choose 159 101 : ℝ) * (12 : ℝ) ^ 101 * (7 : ℝ) ^ 58 < (19 : ℝ) ^ 159 := by
        exact_mod_cast hcert
      have h19 : (0 : ℝ) < (19 : ℝ) ^ 159 := by positivity
      have hrew : (Nat.choose 159 101 : ℝ) * (12 / 19 : ℝ) ^ 101 * (7 / 19 : ℝ) ^ (159 - 101) =
          ((Nat.choose 159 101 : ℝ) * (12 : ℝ) ^ 101 * (7 : ℝ) ^ 58) / (19 : ℝ) ^ 159 := by
        rw [show 159 - 101 = 58 by decide, div_pow, div_pow]
        have h19s : (19 : ℝ) ^ 101 * (19 : ℝ) ^ 58 = (19 : ℝ) ^ 159 := by rw [← pow_add]
        rw [← h19s]; ring
      rw [hrew, div_le_iff₀ h19]; linarith
    have hup : ∀ d : ℕ, d ≤ 101 → bp 159 (101 - d) ≤ bp 159 101 := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := hinc (101 - (d + 1)) (by omega)
        rw [show 101 - (d + 1) + 1 = 101 - d by omega] at h1
        exact h1.trans (ih (by omega))
    have hdn : ∀ d : ℕ, d ≤ 58 → bp 159 (101 + d) ≤ bp 159 101 := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := hdec (101 + d) (by omega) (by omega)
        rw [show 101 + (d + 1) = 101 + d + 1 by omega]
        exact h1.trans (ih (by omega))
    intro j hj
    by_cases h101 : j ≤ 101
    · have h := hup (101 - j) (by omega)
      rw [show 101 - (101 - j) = j by omega] at h
      exact h.trans hpeak
    · have h := hdn (j - 101) (by omega)
      rw [show 101 + (j - 101) = j by omega] at h
      exact h.trans hpeak
  have hbp_all : ∀ d : ℕ, ∀ j ≤ 159 + d, bp (159 + d) j ≤ 1 / 15 := by
    intro d; induction d with
    | zero => simpa using hbp_base
    | succ d ih =>
      set n := 159 + d
      intro j hj
      rw [show 159 + (d + 1) = n + 1 by omega] at hj ⊢
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · dsimp only [bp]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero, pow_succ]
        have h0 := ih 0 (Nat.zero_le n)
        dsimp only [bp] at h0
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero] at h0
        calc (7 / 19 : ℝ) ^ n * (7 / 19 : ℝ) ≤ (1 / 15 : ℝ) * 1 :=
              mul_le_mul h0 (by norm_num) (by norm_num) (by norm_num)
          _ = 1 / 15 := mul_one _
      · by_cases hjtop : j = n + 1
        · subst hjtop
          dsimp only [bp]
          simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, pow_succ]
          have hn := ih n le_rfl
          dsimp only [bp] at hn
          simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hn
          calc (12 / 19 : ℝ) ^ n * (12 / 19 : ℝ) ≤ (1 / 15 : ℝ) * 1 :=
                mul_le_mul hn (by norm_num) (by norm_num) (by norm_num)
            _ = 1 / 15 := mul_one _
        · have hj_le_n : j ≤ n := by omega
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have h1 := ih j' (by omega)
          have h2 := ih (j' + 1) hj_le_n
          dsimp only [bp] at h1 h2 ⊢
          rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_mul]
          have hsub1 : n + 1 - (j' + 1) = n - j' := by omega
          have hsub2 : n - j' = (n - (j' + 1)) + 1 := by omega
          have ht1 : (Nat.choose n j' : ℝ) * (12 / 19 : ℝ) ^ (j' + 1) * (7 / 19 : ℝ) ^ (n + 1 - (j' + 1)) =
              (12 / 19 : ℝ) * ((Nat.choose n j' : ℝ) * (12 / 19 : ℝ) ^ j' * (7 / 19 : ℝ) ^ (n - j')) := by
            rw [hsub1, pow_succ]; ring
          have ht2 : (Nat.choose n (j' + 1) : ℝ) * (12 / 19 : ℝ) ^ (j' + 1) * (7 / 19 : ℝ) ^ (n + 1 - (j' + 1)) =
              (7 / 19 : ℝ) * ((Nat.choose n (j' + 1) : ℝ) * (12 / 19 : ℝ) ^ (j' + 1) * (7 / 19 : ℝ) ^ (n - (j' + 1))) := by
            rw [hsub1, hsub2, pow_succ]; ring
          rw [ht1, ht2]
          linarith
  set k := 200 * (m - 2) / 317
  have hbp_m : ∀ j ≤ m - 1, bp (m - 1) j ≤ 1 / 15 := by
    have h := hbp_all (m - 1 - 159)
    rwa [show 159 + (m - 1 - 159) = m - 1 by omega] at h
  have hsum_le : (syrTailBinom m 2 : ℝ) ≤
      (1 / 15 : ℝ) * (19 / 7 : ℝ) ^ (m - 1) * ((12 / 5 : ℝ) * (7 / 12 : ℝ) ^ k) := by
    unfold syrTailBinom
    rw [Nat.cast_sum]
    have hterm : ∀ j ∈ Finset.Icc k (m - 1),
        (Nat.choose (m - 1) j : ℝ) ≤ (1 / 15 : ℝ) * (19 / 7 : ℝ) ^ (m - 1) * (7 / 12 : ℝ) ^ j := by
      intro j hj
      have hj_le : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
      have hbpj := hbp_m j hj_le
      have hid : (Nat.choose (m - 1) j : ℝ) = bp (m - 1) j * ((19 / 7 : ℝ) ^ (m - 1) * (7 / 12 : ℝ) ^ j) := by
        dsimp only [bp]
        have h19 : (19 : ℝ) ^ (m - 1) = (19 : ℝ) ^ j * (19 : ℝ) ^ (m - 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj_le]
        have h7 : (7 : ℝ) ^ (m - 1) = (7 : ℝ) ^ j * (7 : ℝ) ^ (m - 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj_le]
        rw [div_pow, div_pow, div_pow, div_pow, h19, h7]
        have hne1 : (19 : ℝ) ^ j ≠ 0 := by positivity
        have hne2 : (19 : ℝ) ^ (m - 1 - j) ≠ 0 := by positivity
        have hne3 : (7 : ℝ) ^ j ≠ 0 := by positivity
        have hne4 : (7 : ℝ) ^ (m - 1 - j) ≠ 0 := by positivity
        have hne5 : (12 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3, hne4, hne5]
      rw [hid, mul_assoc (1 / 15 : ℝ)]
      exact mul_le_mul_of_nonneg_right hbpj (by positivity)
    have hgeom : ∑ j ∈ Finset.Icc k (m - 1), (7 / 12 : ℝ) ^ j ≤ (12 / 5 : ℝ) * (7 / 12 : ℝ) ^ k := by
      have hshift : ∑ j ∈ Finset.Icc k (m - 1), (7 / 12 : ℝ) ^ j =
          (7 / 12 : ℝ) ^ k * ∑ i ∈ Finset.range (m - k), (7 / 12 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨k + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hjk : k ≤ j := (Finset.mem_Icc.mp hj).1
          rw [← pow_add, Nat.add_sub_of_le hjk]
      rw [hshift, geom_sum_eq (by norm_num : (7 / 12 : ℝ) ≠ 1)]
      have hpow_nn : (0 : ℝ) ≤ (7 / 12 : ℝ) ^ (m - k) := by positivity
      have hfrac : ((7 / 12 : ℝ) ^ (m - k) - 1) / (7 / 12 - 1) ≤ 12 / 5 := by
        rw [show (7 / 12 : ℝ) - 1 = -(5 / 12 : ℝ) by norm_num, div_neg, neg_le,
            le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 12)]
        linarith
      calc (7 / 12 : ℝ) ^ k * (((7 / 12 : ℝ) ^ (m - k) - 1) / (7 / 12 - 1))
          ≤ (7 / 12 : ℝ) ^ k * (12 / 5 : ℝ) := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (12 / 5 : ℝ) * (7 / 12 : ℝ) ^ k := mul_comm _ _
    calc ∑ j ∈ Finset.Icc k (m - 1), (Nat.choose (m - 1) j : ℝ)
        ≤ ∑ j ∈ Finset.Icc k (m - 1), ((1 / 15 : ℝ) * (19 / 7 : ℝ) ^ (m - 1) * (7 / 12 : ℝ) ^ j) :=
          Finset.sum_le_sum hterm
      _ = (1 / 15 : ℝ) * (19 / 7 : ℝ) ^ (m - 1) * ∑ j ∈ Finset.Icc k (m - 1), (7 / 12 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 15 : ℝ) * (19 / 7 : ℝ) ^ (m - 1) * ((12 / 5 : ℝ) * (7 / 12 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hcert_pre : 28 ^ 317 * 12 ^ 717 < 95 ^ 317 * 7 ^ 717 := by decide +kernel
  have hcert_rate : 2 ^ 317 * (19 ^ 317 * 7 ^ 200) ^ 20 < (14 ^ 317 * 12 ^ 200) ^ 20 := by decide +kernel
  have hpre_R : (14 / 19 : ℝ) * (12 / 7 : ℝ) ^ ((717 : ℝ) / 317) ≤ 5 / 2 := by
    have hpow : ((14 / 19 : ℝ) * (12 / 7 : ℝ) ^ ((717 : ℝ) / 317)) ^ (317 : ℕ) ≤ (5 / 2 : ℝ) ^ (317 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((12 / 7 : ℝ) ^ ((717 : ℝ) / 317)) 317, ← Real.rpow_mul (by norm_num)]
      have hexp : (717 : ℝ) / 317 * ((317 : ℕ) : ℝ) = ((717 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast, div_pow, div_pow, div_pow]
      have hR : (28 : ℝ) ^ 317 * (12 : ℝ) ^ 717 < (95 : ℝ) ^ 317 * (7 : ℝ) ^ 717 := by exact_mod_cast hcert_pre
      have h14 : (14 : ℝ) ^ 317 * (2 : ℝ) ^ 317 = (28 : ℝ) ^ 317 := by
        rw [← mul_pow, show (14 : ℝ) * 2 = 28 by norm_num]
      have h19 : (19 : ℝ) ^ 317 * (5 : ℝ) ^ 317 = (95 : ℝ) ^ 317 := by
        rw [← mul_pow, show (19 : ℝ) * 5 = 95 by norm_num]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hL : (14 : ℝ) ^ 317 * (12 : ℝ) ^ 717 * (2 : ℝ) ^ 317 = (28 : ℝ) ^ 317 * (12 : ℝ) ^ 717 := by
        rw [mul_right_comm, h14]
      have hR' : (5 : ℝ) ^ 317 * ((19 : ℝ) ^ 317 * (7 : ℝ) ^ 717) = (95 : ℝ) ^ 317 * (7 : ℝ) ^ 717 := by
        rw [← mul_assoc, mul_comm ((5 : ℝ) ^ 317), h19]
      rw [hL, hR']; exact hR.le
    exact le_of_pow_le_pow_left₀ (by decide : 317 ≠ 0) (by positivity) hpow
  have hrate_R : (19 / 14 : ℝ) * (7 / 12 : ℝ) ^ ((200 : ℝ) / 317) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hpow : ((19 / 14 : ℝ) * (7 / 12 : ℝ) ^ ((200 : ℝ) / 317)) ^ (6340 : ℕ) ≤
        ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ (6340 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((7 / 12 : ℝ) ^ ((200 : ℝ) / 317)) 6340, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 20 : ℝ))) 6340, ← Real.rpow_mul (by norm_num)]
      have he1 : (200 : ℝ) / 317 * ((6340 : ℕ) : ℝ) = ((4000 : ℕ) : ℝ) := by norm_num
      have he2 : -(1 / 20 : ℝ) * ((6340 : ℕ) : ℝ) = -((317 : ℕ) : ℝ) := by norm_num
      rw [he1, he2, Real.rpow_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, div_pow]
      have hR : (2 : ℝ) ^ 317 * ((19 : ℝ) ^ 317 * (7 : ℝ) ^ 200) ^ 20 <
          ((14 : ℝ) ^ 317 * (12 : ℝ) ^ 200) ^ 20 := by exact_mod_cast hcert_rate
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 317 * 20 = 6340 by decide, show 200 * 20 = 4000 by decide] at hR
      rw [div_mul_div_comm, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_comm ((19 : ℝ) ^ 6340 * (7 : ℝ) ^ 4000), one_mul]; exact hR.le
    exact le_of_pow_le_pow_left₀ (by decide : 6340 ≠ 0) (by positivity) hpow
  have hk_low : (200 * (m : ℝ) - 717) / 317 ≤ (k : ℝ) := by
    have hnat : 200 * m ≤ 317 * k + 717 := by dsimp only [k]; omega
    have hR : (200 : ℝ) * (m : ℝ) ≤ 317 * (k : ℝ) + 717 := by exact_mod_cast hnat
    linarith
  have h7k_le : (7 / 12 : ℝ) ^ k ≤
      (12 / 7 : ℝ) ^ ((717 : ℝ) / 317) * ((7 / 12 : ℝ) ^ ((200 : ℝ) / 317)) ^ m := by
    rw [← Real.rpow_natCast (7 / 12 : ℝ) k]
    have hmono : (7 / 12 : ℝ) ^ (k : ℝ) ≤ (7 / 12 : ℝ) ^ ((200 * (m : ℝ) - 717) / 317) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk_low
    have hsplit : (7 / 12 : ℝ) ^ ((200 * (m : ℝ) - 717) / 317) =
        (12 / 7 : ℝ) ^ ((717 : ℝ) / 317) * ((7 / 12 : ℝ) ^ ((200 : ℝ) / 317)) ^ m := by
      rw [← Real.rpow_natCast ((7 / 12 : ℝ) ^ ((200 : ℝ) / 317)) m, ← Real.rpow_mul (by norm_num)]
      have hinv : (12 / 7 : ℝ) ^ ((717 : ℝ) / 317) = (7 / 12 : ℝ) ^ (-((717 : ℝ) / 317)) := by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
      rw [hinv, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    exact hmono.trans_eq hsplit
  have h2m_split : (19 / 7 : ℝ) ^ (m - 1) / (2 : ℝ) ^ m = (1 / 2 : ℝ) * (14 / 19 : ℝ) * (19 / 14 : ℝ) ^ m := by
    have hm1 : (19 / 7 : ℝ) ^ m = (19 / 7 : ℝ) ^ (m - 1) * (19 / 7 : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have h2 : (19 / 14 : ℝ) ^ m = (19 / 7 : ℝ) ^ m / (2 : ℝ) ^ m := by
      rw [← div_pow]; norm_num
    rw [h2, hm1]
    have h2pos : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2pos]; ring
  calc (syrTailBinom m 2 : ℝ) / (2 : ℝ) ^ m
      ≤ ((1 / 15 : ℝ) * (19 / 7 : ℝ) ^ (m - 1) * ((12 / 5 : ℝ) * (7 / 12 : ℝ) ^ k)) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = (2 / 25 : ℝ) * ((14 / 19 : ℝ) * (19 / 14 : ℝ) ^ m * (7 / 12 : ℝ) ^ k) := by
        have : ((1 / 15 : ℝ) * (19 / 7 : ℝ) ^ (m - 1) * ((12 / 5 : ℝ) * (7 / 12 : ℝ) ^ k)) / (2 : ℝ) ^ m =
            (4 / 25 : ℝ) * ((19 / 7 : ℝ) ^ (m - 1) / (2 : ℝ) ^ m) * (7 / 12 : ℝ) ^ k := by ring
        rw [this, h2m_split]; ring
    _ ≤ (2 / 25 : ℝ) * ((14 / 19 : ℝ) * (19 / 14 : ℝ) ^ m *
          ((12 / 7 : ℝ) ^ ((717 : ℝ) / 317) * ((7 / 12 : ℝ) ^ ((200 : ℝ) / 317)) ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7k_le (by positivity)) (by norm_num)
    _ = (2 / 25 : ℝ) * ((14 / 19 : ℝ) * (12 / 7 : ℝ) ^ ((717 : ℝ) / 317)) *
          ((19 / 14 : ℝ) * (7 / 12 : ℝ) ^ ((200 : ℝ) / 317)) ^ m := by
        rw [mul_pow]; ring
    _ ≤ (2 / 25 : ℝ) * (5 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ m := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpre_R (by norm_num))
          (pow_le_pow_left₀ (by positivity) hrate_R m) (by positivity) (by positivity)
    _ = (1 / 5 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 20 : ℝ))) m, ← Real.rpow_mul (by norm_num)]
        have hexp : -(1 / 20 : ℝ) * (m : ℝ) = -(m : ℝ) / 20 := by ring
        rw [hexp]; ring

/-! ### 2.2 Compact 129-Entry Pascal Certificate (`Z_{31..159}`) & `∑ Λ_c < (11/5) u^{1/20}` -/

/-- Next row of Pascal's triangle: `[1, ..., 1]` of length `n + 1` → length `n + 2`. -/
def pascalNext (row : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

/-- Tail sum `∑_{j ≥ k} row[j]` of a Pascal row. -/
def listTailSum (row : List ℕ) (k : ℕ) : ℕ :=
  (row.drop k).sum

/-- Computes the reversed list `[Z_m, Z_{m-1}, ..., Z_0]` alongside Pascal row `m - 1` (`prevRow`). -/
def buildZTableStep : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, zs => zs
  | fuel + 1, prevRow, zs =>
    let m := zs.length
    let zNext :=
      if m ≤ 30 then 0
      else
        let c1 := zs.getD 0 0 + 2 * listTailSum prevRow (200 * (m - 1) / 317)
        let c2 := zs.getD 1 0 + 2 * listTailSum prevRow (200 * (m - 2) / 317)
        let c3 := zs.getD 2 0 + 2 * listTailSum prevRow (200 * (m - 3) / 317)
        let c4 := zs.getD 3 0 + 2 * listTailSum prevRow (200 * (m - 4) / 317)
        min (min c1 c2) (min c3 c4)
    buildZTableStep fuel (pascalNext prevRow) (zNext :: zs)

/-- Exact reversed 160-entry recurrence table `[Z_159, ..., Z_0]`. -/
def zTableRev160 : List ℕ :=
  buildZTableStep 159 [1] [0]

/-- Backward scaled tail check: starting from `S(160) = 33 * 2^151` (`= (33/512) * 2^160`),
checks `(2 * S(M))^20 * 2^M < 35^20 * 2^3200` for every `M = 159` down to `31`. -/
def checkScaledTails : ℕ → List ℕ → ℕ → Bool
  | _, [], _ => true
  | M, z :: rest, acc =>
    if M < 31 then true
    else
      let acc' := acc + z * 2 ^ (160 - M)
      decide ((2 * acc') ^ 20 * 2 ^ M < 35 ^ 20 * 2 ^ 3200) &&
        checkScaledTails (M - 1) rest acc'

/-- Master pure-`ℕ` 129-entry certificate verifying `Z_{158}, Z_{159} ≤ (11/20) 2^{19m/20}` and
all `129` scaled tail sums `M = 31..159` strictly below `(35/2) 2^{-M/20}`. -/
def checkZTableCert : Bool :=
  let rev := zTableRev160
  let z159 := rev.getD 0 0
  let z158 := rev.getD 1 0
  decide ((20 * z159) ^ 20 ≤ 11 ^ 20 * 2 ^ (19 * 159)) &&
  decide ((20 * z158) ^ 20 ≤ 11 ^ 20 * 2 ^ (19 * 158)) &&
  checkScaledTails 159 rev (33 * 2 ^ 151)

private lemma pascalNext_spec : ∀ n : ℕ, ∀ row : List ℕ,
    row.length = n + 1 → (∀ j ≤ n, row.getD j 0 = Nat.choose n j) →
    (pascalNext row).length = n + 2 ∧
    (∀ j ≤ n + 1, (pascalNext row).getD j 0 = Nat.choose (n + 1) j) := by
  intro n row hlen hget
  unfold pascalNext
  have hl1 : (0 :: row).length = n + 2 := by simp [hlen]
  have hl2 : (row ++ [0]).length = n + 2 := by simp [hlen]
  have hlen_zip : (List.zipWith (· + ·) (0 :: row) (row ++ [0])).length = n + 2 := by
    rw [List.length_zipWith, hl1, hl2, min_self]
  refine ⟨hlen_zip, fun j hj => ?_⟩
  have hj_lt : j < (List.zipWith (· + ·) (0 :: row) (row ++ [0])).length := by omega
  rw [List.getD_eq_getElem _ _ hj_lt, List.getElem_zipWith]
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero, zero_add, Nat.choose_zero_right]
    rw [List.getElem_append_left (by omega)]
    have h0 := hget 0 (Nat.zero_le n)
    rw [List.getD_eq_getElem _ _ (by omega), Nat.choose_zero_right] at h0
    exact h0
  | succ j =>
    simp only [List.getElem_cons_succ]
    have hleft : row[j]'(by omega) = Nat.choose n j := by
      have h := hget j (by omega)
      rwa [List.getD_eq_getElem _ _ (by omega)] at h
    by_cases htop : j + 1 = n + 1
    · have hj_eq : j = n := by omega
      subst hj_eq
      rw [List.getElem_append_right (by omega)]
      simp [hleft]
    · rw [List.getElem_append_left (by omega)]
      have hright : row[j + 1]'(by omega) = Nat.choose n (j + 1) := by
        have h := hget (j + 1) (by omega)
        rwa [List.getD_eq_getElem _ _ (by omega)] at h
      rw [hleft, hright, Nat.choose_succ_succ]

private lemma listTailSum_eq_choose {n : ℕ} {row : List ℕ} (hlen : row.length = n + 1)
    (hget : ∀ j ≤ n, row.getD j 0 = Nat.choose n j) (k : ℕ) :
    listTailSum row k = ∑ j ∈ Finset.Icc k n, Nat.choose n j := by
  unfold listTailSum
  have hsum_list : ∀ l : List ℕ, l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]; simp [Nat.add_comm]
  rw [hsum_list, List.length_drop, hlen]
  by_cases hkn : k ≤ n
  · refine Finset.sum_bij (fun i _ => k + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      exact ⟨j - k, by omega, by omega⟩
    · intro i hi; simp only [Finset.mem_range] at hi
      have hlt : i < (row.drop k).length := by rw [List.length_drop, hlen]; omega
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_drop, ← List.getD_eq_getElem _ 0 (by omega)]
      exact hget (k + i) (by omega)
  · have h0 : n + 1 - k = 0 := by omega
    have hemp : Finset.Icc k n = ∅ := by ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [h0, hemp]; simp

private lemma zTableRev160_sound {P : Finset ℕ}
    (hP : ∀ x ∈ P, verifiedFloor < x ∧ x % 2 = 1 ∧ ¬ (3 ∣ x))
    (hbij : Set.BijOn (syrC 3) ↑P ↑P) :
    zTableRev160.length = 160 ∧
    ∀ m < 160, oddCountBelow P m ≤ zTableRev160.getD (159 - m) 0 := by
  obtain ⟨hA0, hArec⟩ := periodic_odd_count_recurrence hP hbij
  suffices hinv : ∀ (fuel : ℕ) (prevRow zs : List ℕ),
      1 ≤ zs.length →
      prevRow.length = zs.length →
      (∀ j ≤ zs.length - 1, prevRow.getD j 0 = Nat.choose (zs.length - 1) j) →
      (∀ m < zs.length, oddCountBelow P m ≤ zs.getD (zs.length - 1 - m) 0) →
      (buildZTableStep fuel prevRow zs).length = zs.length + fuel ∧
      (∀ m < zs.length + fuel, oddCountBelow P m ≤ (buildZTableStep fuel prevRow zs).getD (zs.length + fuel - 1 - m) 0) by
    have h0 := hinv 159 [1] [0] (by simp) (by simp)
      (fun j hj => by
        simp only [List.length_singleton, Nat.sub_self, Nat.le_zero] at hj
        subst hj; rfl)
      (fun m hm => by
        simp only [List.length_singleton, Nat.lt_one_iff] at hm
        subst hm; simp [hA0 0 (by decide)])
    simpa [zTableRev160] using h0
  intro fuel
  induction fuel with
  | zero =>
    intro prevRow zs _ _ _ hzs
    simpa [buildZTableStep] using hzs
  | succ fuel ih =>
    intro prevRow zs hzs1 hlen hget hzs
    set m := zs.length
    have hrow_next := pascalNext_spec (m - 1) prevRow (by omega) hget
    set zNext :=
      if m ≤ 30 then 0
      else
        let c1 := zs.getD 0 0 + 2 * listTailSum prevRow (200 * (m - 1) / 317)
        let c2 := zs.getD 1 0 + 2 * listTailSum prevRow (200 * (m - 2) / 317)
        let c3 := zs.getD 2 0 + 2 * listTailSum prevRow (200 * (m - 3) / 317)
        let c4 := zs.getD 3 0 + 2 * listTailSum prevRow (200 * (m - 4) / 317)
        min (min c1 c2) (min c3 c4)
    have hAm_le : oddCountBelow P m ≤ zNext := by
      dsimp only [zNext]
      by_cases hm30 : m ≤ 30
      · simp only [hm30, ↓reduceIte]; rw [hA0 m hm30]
      · simp only [hm30, ↓reduceIte]
        have hm31 : 31 ≤ m := by omega
        have hstep_h : ∀ h : ℕ, 1 ≤ h → h ≤ 4 →
            oddCountBelow P m ≤ zs.getD (h - 1) 0 + 2 * listTailSum prevRow (200 * (m - h) / 317) := by
          intro h hh1 hh4
          have h1 := hArec m hm31 h hh1 hh4
          have h2 := hzs (m - h) (by omega)
          rw [show m - 1 - (m - h) = h - 1 by omega] at h2
          have h3 : listTailSum prevRow (200 * (m - h) / 317) = syrTailBinom m h :=
            listTailSum_eq_choose (by omega) hget (200 * (m - h) / 317)
          rw [h3]; omega
        refine le_min (le_min (hstep_h 1 (by decide) (by decide)) (hstep_h 2 (by decide) (by decide)))
          (le_min (hstep_h 3 (by decide) (by decide)) (hstep_h 4 (by decide) (by decide)))
    have hzs_next : ∀ k < (zNext :: zs).length,
        oddCountBelow P k ≤ (zNext :: zs).getD ((zNext :: zs).length - 1 - k) 0 := by
      intro k hk
      simp only [List.length_cons] at hk ⊢
      by_cases hkm : k = m
      · subst hkm
        rw [show m + 1 - 1 - m = 0 by omega, List.getD_cons_zero]
        exact hAm_le
      · have hlt : k < m := by omega
        have hidx : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
        rw [hidx, List.getD_cons_succ]
        exact hzs k hlt
    have hres := ih (pascalNext prevRow) (zNext :: zs) (by simp)
      (by rw [List.length_cons, hrow_next.1]; omega)
      (fun j hj => by
        have := hrow_next.2 j (by simp at hj; omega)
        rwa [show m - 1 + 1 = (zNext :: zs).length - 1 by simp; omega] at this)
      hzs_next
    have hres' : (buildZTableStep fuel (pascalNext prevRow) (zNext :: zs)).length = m + (fuel + 1) ∧
        ∀ k < m + (fuel + 1), oddCountBelow P k ≤
          (buildZTableStep fuel (pascalNext prevRow) (zNext :: zs)).getD (m + (fuel + 1) - 1 - k) 0 := by
      simpa only [m, List.length_cons, show zs.length + 1 + fuel = zs.length + (fuel + 1) by omega] using hres
    exact hres'

private lemma checkScaledTails_sound :
    ∀ (L : List ℕ) (M acc : ℕ),
      L.length = M + 1 →
      checkScaledTails M L acc = true →
      ∀ k : ℕ, 31 ≤ k → k ≤ M →
        (2 * (acc + ∑ j ∈ Finset.Icc k M, L.getD (M - j) 0 * 2 ^ (160 - j))) ^ 20 * 2 ^ k <
          35 ^ 20 * 2 ^ 3200 := by
  intro L
  induction L with
  | nil => intro M _ hlen _ _ _ _; simp at hlen
  | cons z rest ih =>
    intro M acc hlen hchk k hk31 hkM
    have hM31 : ¬ (M < 31) := by omega
    unfold checkScaledTails at hchk
    simp only [hM31, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hhead, hrest⟩ := hchk
    by_cases hk_eq : k = M
    · subst hk_eq
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, List.getD_cons_zero]
      exact hhead
    · have hk_lt : k ≤ M - 1 := by omega
      have hrest_len : rest.length = (M - 1) + 1 := by simp only [List.length_cons] at hlen; omega
      have hih := ih (M - 1) (acc + z * 2 ^ (160 - M)) hrest_len hrest k hk31 hk_lt
      have hsplit : Finset.Icc k M = insert M (Finset.Icc k (M - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_eq : ∑ j ∈ Finset.Icc k M, (z :: rest).getD (M - j) 0 * 2 ^ (160 - j) =
          z * 2 ^ (160 - M) + ∑ j ∈ Finset.Icc k (M - 1), rest.getD (M - 1 - j) 0 * 2 ^ (160 - j) := by
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self, List.getD_cons_zero]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ M - 1 := (Finset.mem_Icc.mp hj).2
        rw [show M - j = (M - 1 - j) + 1 by omega, List.getD_cons_succ]
      rw [hsum_eq, ← Nat.add_assoc]
      exact hih

private lemma checkZTableCert_true : checkZTableCert = true := by decide +kernel

private lemma checkZTableCert_parts :
    (20 * zTableRev160.getD 0 0) ^ 20 ≤ 11 ^ 20 * 2 ^ (19 * 159) ∧
    (20 * zTableRev160.getD 1 0) ^ 20 ≤ 11 ^ 20 * 2 ^ (19 * 158) ∧
    checkScaledTails 159 zTableRev160 (33 * 2 ^ 151) = true := by
  have hcert := checkZTableCert_true
  unfold checkZTableCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  exact ⟨hcert.1.1, hcert.1.2, hcert.2⟩

private lemma periodic_odd_tail_sum_lt {P : Finset ℕ}
    (hP : ∀ x ∈ P, verifiedFloor < x ∧ x % 2 = 1 ∧ ¬ (3 ∣ x))
    (hbij : Set.BijOn (syrC 3) ↑P ↑P) :
    (∀ m : ℕ, 158 ≤ m → (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20)) ∧
    (∀ M : ℕ, 31 ≤ M → ∃ U : ℝ, U < (35 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20) ∧
      ∀ N : ℕ, ∑ m ∈ Finset.Ico M N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m ≤ U) := by
  obtain ⟨hlen_rev, hA_le_Z⟩ := zTableRev160_sound hP hbij
  obtain ⟨_, hArec⟩ := periodic_odd_count_recurrence hP hbij
  -- Step 1: Prove `A_m / 2^m ≤ (11/20) * 2^(-m/20)` for ALL `m ≥ 158` by strong induction!
  have hbound_ge158 : ∀ m : ℕ, 158 ≤ m →
      (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm158 : m = 158
      · subst hm158
        have hA := hA_le_Z 158 (by decide)
        have hpow : (20 * oddCountBelow P 158) ^ 20 ≤ 11 ^ 20 * 2 ^ (19 * 158) :=
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left 20 hA) 20).trans checkZTableCert_parts.2.1
        have h20 : ((oddCountBelow P 158 : ℝ) / (2 : ℝ) ^ 158) ^ (20 : ℕ) ≤
            ((11 / 20 : ℝ) * (2 : ℝ) ^ (-(158 : ℝ) / 20)) ^ (20 : ℕ) := by
          rw [div_pow, mul_pow, div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(158 : ℝ) / 20)) 20,
              ← Real.rpow_mul (by norm_num)]
          have he : -(158 : ℝ) / 20 * ((20 : ℕ) : ℝ) = -((158 : ℕ) : ℝ) := by norm_num
          rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← pow_mul]
          have hR : (20 * (oddCountBelow P 158 : ℝ)) ^ 20 ≤ (11 : ℝ) ^ 20 * (2 : ℝ) ^ (19 * 158) := by
            exact_mod_cast hpow
          rw [mul_pow] at hR
          have h2split : (2 : ℝ) ^ (158 * 20) = (2 : ℝ) ^ 158 * (2 : ℝ) ^ (19 * 158) := by
            rw [← pow_add, show 158 + 19 * 158 = 158 * 20 by decide]
          rw [div_le_iff₀ (by positivity)]
          have hmul : (11 : ℝ) ^ 20 / (20 : ℝ) ^ 20 * ((2 : ℝ) ^ 158)⁻¹ * (2 : ℝ) ^ (158 * 20) =
              (11 : ℝ) ^ 20 * (2 : ℝ) ^ (19 * 158) / (20 : ℝ) ^ 20 := by
            rw [h2split, mul_assoc ((11 : ℝ) ^ 20 / (20 : ℝ) ^ 20), ← mul_assoc (((2 : ℝ) ^ 158)⁻¹),
                inv_mul_cancel₀ (by positivity), one_mul, div_mul_eq_mul_div]
          rw [hmul, le_div_iff₀ (by positivity), mul_comm ((oddCountBelow P 158 : ℝ) ^ 20)]
          exact hR
        exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) h20
      · by_cases hm159 : m = 159
        · subst hm159
          have hA := hA_le_Z 159 (by decide)
          have hpow : (20 * oddCountBelow P 159) ^ 20 ≤ 11 ^ 20 * 2 ^ (19 * 159) :=
            (Nat.pow_le_pow_left (Nat.mul_le_mul_left 20 hA) 20).trans checkZTableCert_parts.1
          have h20 : ((oddCountBelow P 159 : ℝ) / (2 : ℝ) ^ 159) ^ (20 : ℕ) ≤
              ((11 / 20 : ℝ) * (2 : ℝ) ^ (-(159 : ℝ) / 20)) ^ (20 : ℕ) := by
            rw [div_pow, mul_pow, div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(159 : ℝ) / 20)) 20,
                ← Real.rpow_mul (by norm_num)]
            have he : -(159 : ℝ) / 20 * ((20 : ℕ) : ℝ) = -((159 : ℕ) : ℝ) := by norm_num
            rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← pow_mul]
            have hR : (20 * (oddCountBelow P 159 : ℝ)) ^ 20 ≤ (11 : ℝ) ^ 20 * (2 : ℝ) ^ (19 * 159) := by
              exact_mod_cast hpow
            rw [mul_pow] at hR
            have h2split : (2 : ℝ) ^ (159 * 20) = (2 : ℝ) ^ 159 * (2 : ℝ) ^ (19 * 159) := by
              rw [← pow_add, show 159 + 19 * 159 = 159 * 20 by decide]
            rw [div_le_iff₀ (by positivity)]
            have hmul : (11 : ℝ) ^ 20 / (20 : ℝ) ^ 20 * ((2 : ℝ) ^ 159)⁻¹ * (2 : ℝ) ^ (159 * 20) =
                (11 : ℝ) ^ 20 * (2 : ℝ) ^ (19 * 159) / (20 : ℝ) ^ 20 := by
              rw [h2split, mul_assoc ((11 : ℝ) ^ 20 / (20 : ℝ) ^ 20), ← mul_assoc (((2 : ℝ) ^ 159)⁻¹),
                  inv_mul_cancel₀ (by positivity), one_mul, div_mul_eq_mul_div]
            rw [hmul, le_div_iff₀ (by positivity), mul_comm ((oddCountBelow P 159 : ℝ) ^ 20)]
            exact hR
          exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) h20
        · have hm160 : 160 ≤ m := by omega
          have hrec := hArec m (by omega) 2 (by decide) (by decide)
          have hrecR : (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m ≤
              (oddCountBelow P (m - 2) : ℝ) / (2 : ℝ) ^ (m - 2) / 4 +
              2 * ((syrTailBinom m 2 : ℝ) / (2 : ℝ) ^ m) := by
            have hR : (oddCountBelow P m : ℝ) ≤ (oddCountBelow P (m - 2) : ℝ) + 2 * (syrTailBinom m 2 : ℝ) := by
              exact_mod_cast hrec
            have h2split : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (m - 2) = m by omega]
            have hdiv := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
            rw [add_div, mul_div_assoc] at hdiv
            have h1 : (oddCountBelow P (m - 2) : ℝ) / (2 : ℝ) ^ m =
                (oddCountBelow P (m - 2) : ℝ) / (2 : ℝ) ^ (m - 2) / 4 := by
              rw [h2split]; ring
            linarith
          have hih := ih (m - 2) (by omega) (by omega)
          have htail := tilted_binom_tail_bound hm160
          have h2_10 : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 27 / 25 := by
            have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (27 / 25 : ℝ) ^ (10 : ℕ) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num)]
              have he : (1 : ℝ) / 10 * ((10 : ℕ) : ℝ) = 1 := by norm_num
              rw [he, Real.rpow_one, div_pow]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by norm_num) hpow
          have hrpow_shift : (2 : ℝ) ^ (-((m - 2 : ℕ) : ℝ) / 20) =
              (2 : ℝ) ^ ((1 : ℝ) / 10) * (2 : ℝ) ^ (-(m : ℝ) / 20) := by
            rw [← Real.rpow_add (by norm_num), Nat.cast_sub (by omega : 2 ≤ m)]
            congr 1; push_cast; ring
          rw [hrpow_shift] at hih
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / 20) := by positivity
          have hterm1 : (oddCountBelow P (m - 2) : ℝ) / (2 : ℝ) ^ (m - 2) / 4 ≤
              (11 / 20 : ℝ) * (27 / 25 : ℝ) / 4 * (2 : ℝ) ^ (-(m : ℝ) / 20) := by
            have h1 : (oddCountBelow P (m - 2) : ℝ) / (2 : ℝ) ^ (m - 2) ≤
                (11 / 20 : ℝ) * (27 / 25 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20) := by
              calc (oddCountBelow P (m - 2) : ℝ) / (2 : ℝ) ^ (m - 2)
                  ≤ (11 / 20 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 10) * (2 : ℝ) ^ (-(m : ℝ) / 20)) := hih
                _ ≤ (11 / 20 : ℝ) * ((27 / 25 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_10 hpos2.le) (by norm_num)
                _ = (11 / 20 : ℝ) * (27 / 25 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20) := by ring
            linarith
          linarith
  -- Step 2: Geometric tail sum for `M ≥ 160` (`≤ (33 / 2) * 2 ^ (-M / 20)`):
  have h29_30 : (2 : ℝ) ^ (-(1 : ℝ) / 20) < 29 / 30 := by
    have hpow : ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ (20 : ℕ) < (29 / 30 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 20)) 20, ← Real.rpow_mul (by norm_num)]
      have he : -(1 : ℝ) / 20 * ((20 : ℕ) : ℝ) = -1 := by norm_num
      rw [he, Real.rpow_neg_one, div_pow]
      have h30 : (30 : ℕ) ^ 20 < 2 * 29 ^ 20 := by norm_num
      have hR : (30 : ℝ) ^ 20 < 2 * (29 : ℝ) ^ 20 := by exact_mod_cast h30
      rw [inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 20
    linarith
  have htail_ge160 : ∀ M N : ℕ, 160 ≤ M →
      ∑ m ∈ Finset.Ico M N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m <
        (33 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20) := by
    intro M N hM
    by_cases hMN : M < N
    · calc ∑ m ∈ Finset.Ico M N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m
          ≤ ∑ m ∈ Finset.Ico M N, (11 / 20 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 20) := by
            refine Finset.sum_le_sum fun m hm => hbound_ge158 m (by have := (Finset.mem_Ico.mp hm).1; omega)
        _ = (11 / 20 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20) *
              ∑ i ∈ Finset.range (N - M), ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun m _ => m - M) ?_ ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
            · intro i hi; simp only [Finset.mem_range] at hi
              exact ⟨M + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm
              have hMm : M ≤ m := (Finset.mem_Ico.mp hm).1
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 20)) (m - M), ← Real.rpow_mul (by norm_num),
                  mul_assoc, ← Real.rpow_add (by norm_num), Nat.cast_sub hMm]
              congr 2; ring
        _ < (11 / 20 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20) * 30 := by
            have hq_ne : (2 : ℝ) ^ (-(1 : ℝ) / 20) ≠ 1 := ne_of_lt (h29_30.trans (by norm_num))
            rw [geom_sum_eq hq_ne]
            have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ (N - M) := by positivity
            have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ) / 20) := by linarith
            have hlt30 : (((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ (N - M) - 1) / ((2 : ℝ) ^ (-(1 : ℝ) / 20) - 1) < 30 := by
              have hrew : (((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ (N - M) - 1) / ((2 : ℝ) ^ (-(1 : ℝ) / 20) - 1) =
                  (1 - ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ (N - M)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 20)) := by
                rw [show (2 : ℝ) ^ (-(1 : ℝ) / 20) - 1 = -(1 - (2 : ℝ) ^ (-(1 : ℝ) / 20)) by ring,
                    div_neg, ← neg_div]
                congr 1; ring
              rw [hrew, div_lt_iff₀ hdenom_pos]
              linarith
            exact mul_lt_mul_of_pos_left hlt30 (by positivity)
        _ = (33 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20) := by ring
    · have hemp : Finset.Ico M N = ∅ := Finset.Ico_eq_empty hMN
      rw [hemp, Finset.sum_empty]; positivity
  refine ⟨hbound_ge158, fun M hM31 => ?_⟩
  by_cases hM160 : 160 ≤ M
  · refine ⟨(33 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20), ?_, fun N => (htail_ge160 M N hM160).le⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(M : ℝ) / 20) := by positivity
    linarith
  · have hM_le159 : M ≤ 159 := by omega
    set S_nat := 33 * 2 ^ 151 + ∑ m ∈ Finset.Icc M 159, zTableRev160.getD (159 - m) 0 * 2 ^ (160 - m)
    have hS_cert : (2 * S_nat) ^ 20 * 2 ^ M < 35 ^ 20 * 2 ^ 3200 :=
      checkScaledTails_sound zTableRev160 159 (33 * 2 ^ 151) hlen_rev checkZTableCert_parts.2.2 M hM31 hM_le159
    have hS_lt : (S_nat : ℝ) / (2 : ℝ) ^ 160 < (35 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20) := by
      have h20 : ((S_nat : ℝ) / (2 : ℝ) ^ 160) ^ (20 : ℕ) <
          ((35 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 20)) ^ (20 : ℕ) := by
        rw [div_pow, mul_pow, div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(M : ℝ) / 20)) 20,
            ← Real.rpow_mul (by norm_num)]
        have he : -(M : ℝ) / 20 * ((20 : ℕ) : ℝ) = -((M : ℕ) : ℝ) := by norm_num
        rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← pow_mul]
        have hR : ((2 : ℝ) * (S_nat : ℝ)) ^ 20 * (2 : ℝ) ^ M < (35 : ℝ) ^ 20 * (2 : ℝ) ^ 3200 := by
          exact_mod_cast hS_cert
        rw [mul_pow] at hR
        rw [div_lt_iff₀ (by positivity)]
        have hR' : (35 : ℝ) ^ 20 / (2 : ℝ) ^ 20 * ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ (160 * 20) =
            (35 : ℝ) ^ 20 * (2 : ℝ) ^ 3200 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ M) := by
          rw [show 160 * 20 = 3200 by decide, ← div_eq_mul_inv, div_div, div_mul_eq_mul_div]
        rw [hR', lt_div_iff₀ (by positivity), ← mul_assoc, mul_comm ((S_nat : ℝ) ^ 20)]
        exact hR
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by positivity) hge 20
      linarith
    refine ⟨(S_nat : ℝ) / (2 : ℝ) ^ 160, hS_lt, fun N => ?_⟩
    have hsplit : ∑ m ∈ Finset.Ico M N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m ≤
        (∑ m ∈ Finset.Icc M 159, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m) +
        (∑ m ∈ Finset.Ico 160 N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m) := by
      by_cases hN160 : N ≤ 160
      · have h1 : Finset.Ico 160 N = ∅ := Finset.Ico_eq_empty (by omega)
        rw [h1, Finset.sum_empty, add_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega
      · have hpart : Finset.Ico M N = Finset.Icc M 159 ∪ Finset.Ico 160 N := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc M 159) (Finset.Ico 160 N) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
    have htail160 : ∑ m ∈ Finset.Ico 160 N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m <
        (33 : ℝ) * (2 : ℝ) ^ 151 / (2 : ℝ) ^ 160 := by
      have h := htail_ge160 160 N le_rfl
      push_cast at h
      have hval : (33 / 2 : ℝ) * (2 : ℝ) ^ (-(160 : ℝ) / 20) = (33 : ℝ) * (2 : ℝ) ^ 151 / (2 : ℝ) ^ 160 := by
        have he : -(160 : ℝ) / 20 = -((8 : ℕ) : ℝ) := by norm_num
        rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        have h2s : (2 : ℝ) ^ 160 = (2 : ℝ) ^ 151 * (2 : ℝ) ^ 9 := by rw [← pow_add]
        rw [h2s]; norm_num
      rwa [hval] at h
    have hfin_le : ∑ m ∈ Finset.Icc M 159, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m ≤
        (∑ m ∈ Finset.Icc M 159, (zTableRev160.getD (159 - m) 0 : ℝ) * (2 : ℝ) ^ (160 - m)) / (2 : ℝ) ^ 160 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm159 : m ≤ 159 := (Finset.mem_Icc.mp hm).2
      have hAm : (oddCountBelow P m : ℝ) ≤ (zTableRev160.getD (159 - m) 0 : ℝ) := by
        exact_mod_cast hA_le_Z m (by omega)
      have h2s : (2 : ℝ) ^ 160 = (2 : ℝ) ^ m * (2 : ℝ) ^ (160 - m) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [h2s, mul_div_mul_right _ _ (by positivity)]
      exact div_le_div_of_nonneg_right hAm (by positivity)
    have hS_eq : (S_nat : ℝ) / (2 : ℝ) ^ 160 =
        (∑ m ∈ Finset.Icc M 159, (zTableRev160.getD (159 - m) 0 : ℝ) * (2 : ℝ) ^ (160 - m)) / (2 : ℝ) ^ 160 +
        (33 : ℝ) * (2 : ℝ) ^ 151 / (2 : ℝ) ^ 160 := by
      dsimp only [S_nat]; push_cast; rw [add_div]; ring
    linarith

/-- Summation-by-parts reciprocal mass bound for periodic odd sets above `3 * 2^M` (`M ≥ 30`). -/
private lemma periodic_odd_reciprocal_lt {P : Finset ℕ}
    (hP : ∀ x ∈ P, verifiedFloor < x ∧ x % 2 = 1 ∧ ¬ (3 ∣ x))
    (hbij : Set.BijOn (syrC 3) ↑P ↑P) {M : ℕ} (hM30 : 30 ≤ M)
    (hlow : ∀ x ∈ P, 3 * 2 ^ M ≤ x) :
    ∑ x ∈ P, (1 : ℝ) / (x : ℝ) < (35 / 6 : ℝ) * (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) / 20) := by
  obtain ⟨U, hU_lt, hU_bound⟩ := (periodic_odd_tail_sum_lt hP hbij).2 (M + 1) (by omega)
  set ε : ℝ := (35 / 6 : ℝ) * (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) / 20) - (1 / 3 : ℝ) * U
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨Kpad, hKpad⟩ := exists_nat_gt ((2 / 3 : ℝ) * (P.card : ℝ) / ε)
  obtain ⟨N, hN_gt, hN_bound, hN_eps⟩ : ∃ N : ℕ, M + 1 ≤ N ∧ (∀ x ∈ P, x < 3 * 2 ^ N) ∧
      (2 / 3 : ℝ) * (P.card : ℝ) / (2 : ℝ) ^ N < ε := by
    have hex_base : ∃ N0 : ℕ, ∀ x ∈ P, x < 3 * 2 ^ N0 := by
      rcases P.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun x hx => by simp at hx⟩
      · set mx := P.max' hne
        refine ⟨mx + 1, fun x hx => ?_⟩
        have hxle : x ≤ mx := Finset.le_max' P x hx
        have hlt : mx < 2 ^ (mx + 1) :=
          lt_trans (Nat.lt_pow_self (by decide : 1 < 2)) (Nat.pow_lt_pow_right (by decide) (by omega))
        omega
    rcases hex_base with ⟨N0, hN0⟩
    set N := max (max (M + 1) N0) Kpad
    refine ⟨N, le_trans (le_max_left _ _) (le_max_left _ _), fun x hx => ?_, ?_⟩
    · exact lt_of_lt_of_le (hN0 x hx)
        (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (le_trans (le_max_right _ _) (le_max_left _ _))))
    · have hKN : (Kpad : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right _ _
      have hN_lt_2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
      have h1 : (2 / 3 : ℝ) * (P.card : ℝ) / ε < (2 : ℝ) ^ N := lt_of_lt_of_le hKpad (hKN.trans hN_lt_2N.le)
      rw [div_lt_iff₀ hε_pos] at h1
      rw [div_lt_iff₀ (by positivity)]; linarith
  -- Partition `P` over dyadic shells `S_m = P.filter (fun x => 3 * 2^m ≤ x ∧ x < 3 * 2^(m+1))` for `m ∈ Ico M N`:
  have hpart : ∀ x ∈ P, ∃! m ∈ Finset.Ico M N, 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1) := by
    intro x hx
    have hxlo := hlow x hx
    have hxhi := hN_bound x hx
    have hex : ∃ m : ℕ, x < 3 * 2 ^ (m + 1) := ⟨N, lt_of_lt_of_le hxhi (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega)))⟩
    let m := Nat.find hex
    have hm_hi : x < 3 * 2 ^ (m + 1) := Nat.find_spec hex
    have hm_lo : 3 * 2 ^ m ≤ x := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have h1 : 3 * 2 ^ 0 ≤ 3 * 2 ^ M := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (Nat.zero_le M))
        rw [hm0]; omega
      · have hmin := Nat.find_min hex (show m - 1 < m by omega)
        rw [show m - 1 + 1 = m by omega] at hmin; omega
    have hm_geM : M ≤ m := by
      by_contra hlt
      have hle : 3 * 2 ^ (m + 1) ≤ 3 * 2 ^ M := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hm_ltN : m < N := by
      by_contra hge
      have hle : 3 * 2 ^ N ≤ 3 * 2 ^ m := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    refine ⟨m, ⟨Finset.mem_Ico.mpr ⟨hm_geM, hm_ltN⟩, hm_lo, hm_hi⟩, ?_⟩
    rintro m' ⟨_, hm'lo, hm'hi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 3 * 2 ^ (m' + 1) ≤ 3 * 2 ^ m := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · have : 3 * 2 ^ (m + 1) ≤ 3 * 2 ^ m' := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
      omega
  have hsum_shells : ∑ x ∈ P, (1 : ℝ) / (x : ℝ) ≤
      ∑ m ∈ Finset.Ico M N, ((oddCountBelow P (m + 1) : ℝ) - (oddCountBelow P m : ℝ)) / (3 * (2 : ℝ) ^ m) := by
    let shellOf : ℕ → ℕ := fun x =>
      if h : ∃ m ∈ Finset.Ico M N, 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1) then Classical.choose h else M
    have hmaps : ∀ x ∈ P, shellOf x ∈ Finset.Ico M N := fun x hx => by
      have hex : ∃ m ∈ Finset.Ico M N, 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1) :=
        let ⟨m, hm, _⟩ := hpart x hx; ⟨m, hm⟩
      simp only [shellOf, hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun m hm => ?_
    have hfib_eq : P.filter (fun x => shellOf x = m) = P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1)) := by
      ext x; simp only [Finset.mem_filter, and_congr_right_iff]
      intro hx
      obtain ⟨m₀, hm₀, huniq⟩ := hpart x hx
      have hex : ∃ m' ∈ Finset.Ico M N, 3 * 2 ^ m' ≤ x ∧ x < 3 * 2 ^ (m' + 1) := ⟨m₀, hm₀⟩
      have hch_eq : shellOf x = m₀ := by
        simp only [shellOf, hex, ↓reduceDIte]
        exact huniq _ (Classical.choose_spec hex)
      rw [hch_eq]
      constructor
      · rintro rfl; exact hm₀.2
      · intro hcond; exact (huniq m ⟨hm, hcond⟩).symm
    rw [hfib_eq]
    have hcard_diff : ((P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1))).card : ℝ) =
        (oddCountBelow P (m + 1) : ℝ) - (oddCountBelow P m : ℝ) := by
      have hdisj : Disjoint (P.filter (fun x => x < 3 * 2 ^ m))
          (P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1))) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hunion : P.filter (fun x => x < 3 * 2 ^ (m + 1)) =
          P.filter (fun x => x < 3 * 2 ^ m) ∪ P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union]
        have hlt : 3 * 2 ^ m < 3 * 2 ^ (m + 1) := by
          rw [pow_succ']
          have h2pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
          omega
        constructor
        · rintro ⟨hx, hlt1⟩; by_cases h0 : x < 3 * 2 ^ m
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr ⟨hx, by omega, hlt1⟩
        · rintro (⟨hx, h0⟩ | ⟨hx, _, h1⟩) <;> exact ⟨hx, by omega⟩
      have hnat : oddCountBelow P (m + 1) = oddCountBelow P m +
          (P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1))).card := by
        unfold oddCountBelow; rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hR : (oddCountBelow P (m + 1) : ℝ) = (oddCountBelow P m : ℝ) +
          ((P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1))).card : ℝ) := by exact_mod_cast hnat
      linarith
    calc ∑ x ∈ P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1)), (1 : ℝ) / (x : ℝ)
        ≤ ∑ _x ∈ P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1)), (1 : ℝ) / (3 * (2 : ℝ) ^ m) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hge : 3 * 2 ^ m ≤ x := (Finset.mem_filter.mp hx).2.1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
      _ = ((P.filter (fun x => 3 * 2 ^ m ≤ x ∧ x < 3 * 2 ^ (m + 1))).card : ℝ) / (3 * (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ = ((oddCountBelow P (m + 1) : ℝ) - (oddCountBelow P m : ℝ)) / (3 * (2 : ℝ) ^ m) := by rw [hcard_diff]
  have hAM0 : oddCountBelow P M = 0 := by
    unfold oddCountBelow; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; have := hlow x hx; omega
  have hparts : ∑ m ∈ Finset.Ico M N, ((oddCountBelow P (m + 1) : ℝ) - (oddCountBelow P m : ℝ)) / (3 * (2 : ℝ) ^ m) =
      (2 / 3 : ℝ) * (oddCountBelow P N : ℝ) / (2 : ℝ) ^ N +
      (1 / 3 : ℝ) * ∑ m ∈ Finset.Ico (M + 1) N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m := by
    have hsplit : ∑ m ∈ Finset.Ico M N, ((oddCountBelow P (m + 1) : ℝ) - (oddCountBelow P m : ℝ)) / (3 * (2 : ℝ) ^ m) =
        (∑ m ∈ Finset.Ico M N, (oddCountBelow P (m + 1) : ℝ) / (3 * (2 : ℝ) ^ m)) -
        (∑ m ∈ Finset.Ico M N, (oddCountBelow P m : ℝ) / (3 * (2 : ℝ) ^ m)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit]
    have hs1 : ∑ m ∈ Finset.Ico M N, (oddCountBelow P (m + 1) : ℝ) / (3 * (2 : ℝ) ^ m) =
        (2 / 3 : ℝ) * ∑ m ∈ Finset.Ico (M + 1) (N + 1), (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _; rw [pow_succ']; ring
    have hs2 : ∑ m ∈ Finset.Ico M N, (oddCountBelow P m : ℝ) / (3 * (2 : ℝ) ^ m) =
        (1 / 3 : ℝ) * ∑ m ∈ Finset.Ico (M + 1) N, (oddCountBelow P m : ℝ) / (2 : ℝ) ^ m := by
      have hIco : Finset.Ico M N = insert M (Finset.Ico (M + 1) N) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), hAM0, Nat.cast_zero, zero_div, zero_add,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hIcoN : Finset.Ico (M + 1) (N + 1) = insert N (Finset.Ico (M + 1) N) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hs1, hs2, hIcoN, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    ring
  have hAN_le : (oddCountBelow P N : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le P _
  have htermN : (2 / 3 : ℝ) * (oddCountBelow P N : ℝ) / (2 : ℝ) ^ N < ε :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAN_le (by norm_num)) (by positivity)) hN_eps
  have htail := hU_bound N
  dsimp only [ε] at htermN
  linarith

/-- Bridge: the odd states of `cycleUnionStates C` form a finite `syrC 3`-bijective set above `verifiedFloor`! -/
private lemma cycleUnionOdd_properties {C : Finset (ℕ × ℕ)} (hC : IsDistinctPrimitiveCycleSet C) :
    let P := (cycleUnionStates C).filter (fun x => x % 2 = 1)
    (∀ x ∈ P, verifiedFloor < x ∧ x % 2 = 1 ∧ ¬ (3 ∣ x)) ∧
    Set.BijOn (syrC 3) ↑P ↑P ∧
    (∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) =
      ∑ x ∈ P, Real.log (1 + 1 / (3 * (x : ℝ)))) := by
  dsimp only
  obtain ⟨hfl, hno3, hclosed, hinj, hsurj, hiter, hgap⟩ := periodic_union_properties hC
  set O := cycleUnionStates C
  set P := O.filter (fun x => x % 2 = 1)
  have hP_prop : ∀ x ∈ P, verifiedFloor < x ∧ x % 2 = 1 ∧ ¬ (3 ∣ x) := fun x hx => by
    have hx' := Finset.mem_filter.mp hx
    exact ⟨hfl x hx'.1, hx'.2, hno3 x hx'.1⟩
  have hmaps : ∀ x ∈ P, syrC 3 x ∈ P := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hstep := (shortIter_syrCVal_eq_syrC hx'.2).1
    rw [← hstep]
    exact Finset.mem_filter.mpr ⟨(hiter (syrCVal 3 x)).1 x hx'.1, by rw [hstep]; exact (syrC_spec' (c := 3) (x := x)).2⟩
  have hinj_syr : Set.InjOn (syrC 3) ↑P := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' := Finset.mem_filter.mp hx₁
    have hx₂' := Finset.mem_filter.mp hx₂
    have h1 := shortIter_syrCVal_eq_syrC hx₁'.2
    have h2 := shortIter_syrCVal_eq_syrC hx₂'.2
    set a₁ := syrCVal 3 x₁
    set a₂ := syrCVal 3 x₂
    have hv1 : 1 ≤ a₁ := syrCVal_pos' (by decide) hx₁'.2
    have hv2 : 1 ≤ a₂ := syrCVal_pos' (by decide) hx₂'.2
    have hval_eq : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | hEq | hgt
      · exfalso
        have hstep_eq : shortIter a₁ x₁ = shortIter a₁ (shortIter (a₂ - a₁) x₂) := by
          rw [← shortIter_add', show a₂ - a₁ + a₁ = a₂ by omega, h1.1, h2.1, heq]
        have hx1_eq : x₁ = shortIter (a₂ - a₁) x₂ :=
          (hiter a₁).2 hx₁'.1 ((hiter (a₂ - a₁)).1 x₂ hx₂'.1) hstep_eq
        have hev := h2.2 (a₂ - a₁) (by omega) (by omega)
        rw [← hx1_eq] at hev; omega
      · exact hEq
      · exfalso
        have hstep_eq : shortIter a₂ x₂ = shortIter a₂ (shortIter (a₁ - a₂) x₁) := by
          rw [← shortIter_add', show a₁ - a₂ + a₂ = a₁ by omega, h1.1, h2.1, heq]
        have hx2_eq : x₂ = shortIter (a₁ - a₂) x₁ :=
          (hiter a₂).2 hx₂'.1 ((hiter (a₁ - a₂)).1 x₁ hx₁'.1) hstep_eq
        have hev := h1.2 (a₁ - a₂) (by omega) (by omega)
        rw [← hx2_eq] at hev; omega
    have hiter_eq : shortIter a₁ x₁ = shortIter a₁ x₂ := by rw [h1.1, hval_eq, h2.1, heq]
    exact (hiter a₁).2 hx₁'.1 hx₂'.1 hiter_eq
  have hsurj_syr : Set.SurjOn (syrC 3) ↑P ↑P := by
    have himg : P.image (syrC 3) = P :=
      Finset.eq_of_subset_of_card_le
        (fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hmaps x hx)
        (by rw [Finset.card_image_of_injOn hinj_syr])
    intro y hy
    rw [Finset.mem_coe, ← himg] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  exact ⟨hP_prop, ⟨fun x hx => hmaps x hx, hinj_syr, hsurj_syr⟩, hgap⟩

/-- **Pillar 2C — Landmark Sub-Quadratic Gap Sum (`periodic_gap_sum_pow_one_twentieth`):**
For ANY finite collection `C` of distinct nontrivial primitive positive cycles of frozen
`Collatz.iter` (`IsDistinctPrimitiveCycleSet C`) and ANY `u > 0` such that EVERY `c ∈ C` obeys
`S_c log 2 - K_c log 3 ≤ u`:
`∑ c ∈ C, (S_c log 2 - K_c log 3) < (11 / 5) * u ^ (1 / 20)`. -/
theorem periodic_gap_sum_pow_one_twentieth {C : Finset (ℕ × ℕ)}
    (hC : IsDistinctPrimitiveCycleSet C) {u : ℝ} (hu : 0 < u)
    (hle : ∀ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) ≤ u) :
    ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) <
      (11 / 5 : ℝ) * u ^ (1 / 20 : ℝ) := by
  obtain ⟨hP_prop, hP_bij, hgap_eq⟩ := cycleUnionOdd_properties hC
  set P := (cycleUnionStates C).filter (fun x => x % 2 = 1)
  have hgap_le_rec : ∑ x ∈ P, Real.log (1 + 1 / (3 * (x : ℝ))) ≤ (1 / 3 : ℝ) * ∑ x ∈ P, (1 : ℝ) / (x : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxpos : (0 : ℝ) < (x : ℝ) := by
      have := (hP_prop x hx).1; unfold verifiedFloor at this; positivity
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)))
    have h2 : (1 / 3 : ℝ) * (1 / (x : ℝ)) = 1 / (3 * (x : ℝ)) := by ring
    linarith
  -- Every `x ∈ P` satisfies `1 / (3 x + 1) ≤ u`, hence `x ≥ 10000 / (30001 * u)`!
  have hx_ge_u : ∀ x ∈ P, 10000 / (30001 * u) ≤ (x : ℝ) := by
    intro x hx
    have hxO := (Finset.mem_filter.mp hx).1
    have hxodd := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_biUnion.mp hxO with ⟨c, hcC, hxc⟩
    have hsc := primitive_cycle_shortcut_spec (hC.1 c hcC)
    have hx_in_odd : x ∈ (cycleShortcutSet c.1 c.2).filter (fun y => y % 2 = 1) :=
      Finset.mem_filter.mpr ⟨hxc, hxodd⟩
    have hterm_le : Real.log (1 + 1 / (3 * (x : ℝ))) ≤
        (evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3 := by
      rw [hsc.2.2.2.2.2.2.2.2.2.2.2.2.2]
      refine Finset.single_le_sum (s := (cycleShortcutSet c.1 c.2).filter (fun y : ℕ => y % 2 = 1))
          (f := fun y : ℕ => Real.log (1 + 1 / (3 * (y : ℝ)))) ?_ hx_in_odd
      intro y hy
      have hypos : (0 : ℝ) < (y : ℝ) := by
        have := (hsc.2.2.2.2.2.2.2.2.2.2.2.1 y (Finset.mem_filter.mp hy).1).1
        unfold verifiedFloor at this; positivity
      have hdiv : 0 ≤ 1 / (3 * (y : ℝ)) := by positivity
      exact Real.log_nonneg (by linarith)
    have hlog_ge : 1 / (3 * (x : ℝ) + 1) ≤ Real.log (1 + 1 / (3 * (x : ℝ))) := by
      have hxpos : (0 : ℝ) < (x : ℝ) := by
        have := (hP_prop x hx).1; unfold verifiedFloor at this; positivity
      have hinv : Real.log (1 + 1 / (3 * (x : ℝ))) = -Real.log (3 * (x : ℝ) / (3 * (x : ℝ) + 1)) := by
        rw [← Real.log_inv, inv_div]
        congr 1; field_simp
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 * (x : ℝ) / (3 * (x : ℝ) + 1))
      have h2 : 1 - 3 * (x : ℝ) / (3 * (x : ℝ) + 1) = 1 / (3 * (x : ℝ) + 1) := by field_simp; ring
      linarith
    have hu_ge : 1 / (3 * (x : ℝ) + 1) ≤ u := hlog_ge.trans (hterm_le.trans (hle c hcC))
    have hxF : (10000 : ℝ) ≤ (x : ℝ) := by
      have := (hP_prop x hx).1; unfold verifiedFloor at this; exact_mod_cast (show 10000 ≤ x by omega)
    have h3x1 : 3 * (x : ℝ) + 1 ≤ (30001 / 10000 : ℝ) * (x : ℝ) := by linarith
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at hu_ge ⊢
    nlinarith
  have hconst_cert : 35 ^ 20 * 90003 * 5 ^ 20 < 11 ^ 20 * 18 ^ 20 * 10000 := by decide +kernel
  have hconst_R : (35 / 18 : ℝ) * ((90003 / 10000 : ℝ)) ^ (1 / 20 : ℝ) ≤ 11 / 5 := by
    have hpow : ((35 / 18 : ℝ) * ((90003 / 10000 : ℝ)) ^ (1 / 20 : ℝ)) ^ (20 : ℕ) ≤ (11 / 5 : ℝ) ^ (20 : ℕ) := by
      rw [mul_pow, div_pow, div_pow, ← Real.rpow_natCast ((90003 / 10000 : ℝ) ^ (1 / 20 : ℝ)) 20,
          ← Real.rpow_mul (by norm_num)]
      have he : (1 / 20 : ℝ) * ((20 : ℕ) : ℝ) = 1 := by norm_num
      rw [he, Real.rpow_one]
      have hR : (35 : ℝ) ^ 20 * 90003 * (5 : ℝ) ^ 20 < (11 : ℝ) ^ 20 * (18 : ℝ) ^ 20 * 10000 := by
        exact_mod_cast hconst_cert
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) hpow
  -- Choose `M ≥ 30` with `3 * 2^M ≤ x` for all `x ∈ P` AND `2^(-(M+1)) < (90003/10000) * u`!
  obtain ⟨M, hM30, hMlow, hMhi⟩ : ∃ M : ℕ, 30 ≤ M ∧ (∀ x ∈ P, 3 * 2 ^ M ≤ x) ∧
      (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ)) ≤ (90003 / 10000 : ℝ) * u := by
    by_cases hsmall : 10000 / (90003 * u) < (2 : ℝ) ^ 31
    · refine ⟨30, le_rfl, fun x hx => ?_, ?_⟩
      · have := (hP_prop x hx).1; unfold verifiedFloor at this; omega
      · rw [show (30 + 1 : ℕ) = 31 by decide, Real.rpow_neg (by norm_num), Real.rpow_natCast,
            inv_eq_one_div, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hsmall
        linarith
    · have hge31 : (2 : ℝ) ^ 31 ≤ 10000 / (90003 * u) := le_of_not_gt hsmall
      obtain ⟨N0, hN0⟩ := exists_nat_gt (10000 / (90003 * u))
      have hex : ∃ m : ℕ, 10000 / (90003 * u) < (2 : ℝ) ^ (m + 1) := by
        refine ⟨N0, hN0.trans ?_⟩
        have : N0 < 2 ^ (N0 + 1) := lt_trans (Nat.lt_pow_self (by decide : 1 < 2))
          (Nat.pow_lt_pow_right (by decide) (by omega))
        exact_mod_cast this
      let M := Nat.find hex
      have hM_spec : 10000 / (90003 * u) < (2 : ℝ) ^ (M + 1) := Nat.find_spec hex
      have hM30 : 30 ≤ M := by
        by_contra hlt
        have hle30 : M + 1 ≤ 30 := by omega
        have hpow : (2 : ℝ) ^ (M + 1) ≤ (2 : ℝ) ^ 31 := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hM_le : (2 : ℝ) ^ M ≤ 10000 / (90003 * u) := by
        have hmin := Nat.find_min hex (show M - 1 < M by omega)
        rw [show M - 1 + 1 = M by omega] at hmin
        exact le_of_not_gt hmin
      refine ⟨M, hM30, fun x hx => ?_, ?_⟩
      · have h1 := hx_ge_u x hx
        have h2 : 3 * (2 : ℝ) ^ M ≤ 10000 / (30001 * u) := by
          have : 3 * (10000 / (90003 * u)) = 10000 / (30001 * u) := by field_simp [hu.ne']; ring
          linarith
        have h3 : ((3 * 2 ^ M : ℕ) : ℝ) ≤ (x : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hM_spec
        linarith
  have hrec_lt := periodic_odd_reciprocal_lt hP_prop hP_bij hM30 hMlow
  rw [hgap_eq]
  have hrpow_le : (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) / 20) ≤ ((90003 / 10000 : ℝ) * u) ^ (1 / 20 : ℝ) := by
    have hrew : (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) / 20) = ((2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ))) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hrew]
    exact Real.rpow_le_rpow (by positivity) hMhi (by norm_num)
  calc ∑ x ∈ P, Real.log (1 + 1 / (3 * (x : ℝ)))
      ≤ (1 / 3 : ℝ) * ∑ x ∈ P, (1 : ℝ) / (x : ℝ) := hgap_le_rec
    _ < (1 / 3 : ℝ) * ((35 / 6 : ℝ) * (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) / 20)) :=
        mul_lt_mul_of_pos_left hrec_lt (by norm_num)
    _ = (35 / 18 : ℝ) * (2 : ℝ) ^ (-((M + 1 : ℕ) : ℝ) / 20) := by ring
    _ ≤ (35 / 18 : ℝ) * ((90003 / 10000 : ℝ) * u) ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
    _ = ((35 / 18 : ℝ) * (90003 / 10000 : ℝ) ^ (1 / 20 : ℝ)) * u ^ (1 / 20 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hu.le]; ring
    _ ≤ (11 / 5 : ℝ) * u ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_right hconst_R (by positivity)

/-! ### 2.3 Breaking the Quadratic Exponent (`N_0^{odd} < 145 K^{39/20}` & `N_0^{bin} < 230 K^{39/20}`) -/

private lemma binOffset_mod_two_iff' {S K : ℕ} (hS : 0 < S) (b : Fin S → Bool) :
    binOffset S K b % 2 = 1 ↔ b ⟨0, hS⟩ = true := by
  unfold binOffset
  have hsplit : Finset.univ.filter (fun t : Fin S => b t = true) =
      (Finset.univ.filter (fun t : Fin S => t.1 = 0 ∧ b t = true)) ∪
      (Finset.univ.filter (fun t : Fin S => 0 < t.1 ∧ b t = true)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro hb; rcases Nat.eq_zero_or_pos t.1 with h0 | hp
      · exact Or.inl ⟨h0, hb⟩
      · exact Or.inr ⟨hp, hb⟩
    · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
  have hdisj : Disjoint (Finset.univ.filter (fun t : Fin S => t.1 = 0 ∧ b t = true))
      (Finset.univ.filter (fun t : Fin S => 0 < t.1 ∧ b t = true)) := by
    rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h2dvd : 2 ∣ ∑ t ∈ Finset.univ.filter (fun t : Fin S => 0 < t.1 ∧ b t = true),
      3 ^ (K - 1 - onesBefore b t.1) * 2 ^ t.1 := by
    refine Finset.dvd_sum fun t ht => ?_
    have hp : 0 < t.1 := (Finset.mem_filter.mp ht).2.1
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have h2mod : (∑ t ∈ Finset.univ.filter (fun t : Fin S => 0 < t.1 ∧ b t = true),
      3 ^ (K - 1 - onesBefore b t.1) * 2 ^ t.1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
  have h3odd : ∀ m, 3 ^ m % 2 = 1 := fun m => by
    induction m with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  cases hb0 : b ⟨0, hS⟩
  · have hemp : Finset.univ.filter (fun t : Fin S => t.1 = 0 ∧ b t = true) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h0, ht⟩; have : t = ⟨0, hS⟩ := Fin.ext h0; rw [this, hb0] at ht; simp at ht
    rw [hemp, Finset.sum_empty, zero_add, h2mod]; decide
  · have hsing : Finset.univ.filter (fun t : Fin S => t.1 = 0 ∧ b t = true) = {⟨0, hS⟩} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext h.1, fun h => by subst h; exact ⟨rfl, hb0⟩⟩
    rw [hsing, Finset.sum_singleton, pow_zero, mul_one, Nat.add_mod, h3odd, h2mod]; decide

private lemma binWord_zeroResidue_orbit_step {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S) (h32 : 3 ^ K < 2 ^ S)
    {w : Fin S → Bool} (hw : w ∈ ZeroResidueBinWord S K) :
    let D := 2 ^ S - 3 ^ K
    0 < binOffset S K w / D ∧
    (∀ j : ℕ, shortIter j (binOffset S K w / D) =
      binOffset S K (rotBin ⟨j % S, Nat.mod_lt _ (by omega)⟩ w) / D) ∧
    shortIter S (binOffset S K w / D) = binOffset S K w / D := by
  dsimp only
  have hS : 0 < S := by omega
  set D := 2 ^ S - 3 ^ K
  have hD : 0 < D := by dsimp only [D]; omega
  have hw_f := Finset.mem_filter.mp hw
  have hcnt : onesCount w = K := mem_binWord_iff.mp hw_f.1
  have hD_odd : D % 2 = 1 := by
    have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have h3o : ∀ m, 3 ^ m % 2 = 1 := fun m => by
      induction m with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    dsimp only [D]; have := h3o K; omega
  have hstep1 : ∀ b : Fin S → Bool, onesCount b = K → D ∣ binOffset S K b →
      shortStep (binOffset S K b / D) = binOffset S K (rotBin ⟨1, by omega⟩ b) / D := by
    intro b hb hdvd
    have hid := binOffset_rotBin_exact_id h32 hb ⟨1, by omega⟩
    have hdvd1 : D ∣ binOffset S K (rotBin ⟨1, by omega⟩ b) :=
      (binOffset_dvd_rotBin_iff hK h32 hb ⟨1, by omega⟩).mpr hdvd
    have hmul0 := Nat.mul_div_cancel' hdvd
    have hmul1 := Nat.mul_div_cancel' hdvd1
    have hpar := binOffset_mod_two_iff' (K := K) hS b
    have hmod_eq : binOffset S K b % 2 = (binOffset S K b / D) % 2 := by
      conv_lhs => rw [← hmul0]; rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
    have hob1 : onesBefore b 1 = if b ⟨0, hS⟩ = true then 1 else 0 := by
      unfold onesBefore
      cases hb0 : b ⟨0, hS⟩
      · have hemp : Finset.univ.filter (fun t : Fin S => t.1 < 1 ∧ b t = true) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h0, ht⟩; have : t = ⟨0, hS⟩ := Fin.ext (by change t.1 = 0; omega); rw [this, hb0] at ht; simp at ht
        rw [hemp, Finset.card_empty]; rfl
      · have hsing : Finset.univ.filter (fun t : Fin S => t.1 < 1 ∧ b t = true) = {⟨0, hS⟩} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (by change t.1 = 0; omega),
            fun h => by subst h; exact ⟨Nat.zero_lt_one, hb0⟩⟩
        rw [hsing, Finset.card_singleton]; rfl
    cases hb0 : b ⟨0, hS⟩
    · have hemp : Finset.univ.filter (fun t : Fin S => t.1 < 1 ∧ b t = true) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, ht⟩; have : t = ⟨0, hS⟩ := Fin.ext (by change t.1 = 0; omega); rw [this, hb0] at ht; simp at ht
      rw [hob1, hb0, hemp, Finset.sum_empty] at hid
      simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one, one_mul, mul_zero, add_zero] at hid
      have hdiv2 : 2 * (binOffset S K (rotBin ⟨1, by omega⟩ b) / D) = binOffset S K b / D := by
        apply Nat.eq_of_mul_eq_mul_left hD
        calc D * (2 * (binOffset S K (rotBin ⟨1, by omega⟩ b) / D))
            = 2 * (D * (binOffset S K (rotBin ⟨1, by omega⟩ b) / D)) := by ring
          _ = 2 * binOffset S K (rotBin ⟨1, by omega⟩ b) := by rw [hmul1]
          _ = binOffset S K b := hid
          _ = D * (binOffset S K b / D) := hmul0.symm
      have hev : (binOffset S K b / D) % 2 = 0 := by omega
      unfold shortStep; simp only [hev, ↓reduceIte]; omega
    · have hsing : Finset.univ.filter (fun t : Fin S => t.1 < 1 ∧ b t = true) = {⟨0, hS⟩} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext (by change t.1 = 0; omega),
          fun h => by subst h; exact ⟨Nat.zero_lt_one, hb0⟩⟩
      rw [hob1, hb0, hsing, Finset.sum_singleton] at hid
      simp only [↓reduceIte, pow_one, pow_zero, mul_one] at hid
      have h0b : onesBefore b 0 = 0 := by simp [onesBefore]
      rw [h0b, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one] at hid
      have hdiv2 : 2 * (binOffset S K (rotBin ⟨1, by omega⟩ b) / D) = 3 * (binOffset S K b / D) + 1 := by
        apply Nat.eq_of_mul_eq_mul_left hD
        calc D * (2 * (binOffset S K (rotBin ⟨1, by omega⟩ b) / D))
            = 2 * (D * (binOffset S K (rotBin ⟨1, by omega⟩ b) / D)) := by ring
          _ = 2 * binOffset S K (rotBin ⟨1, by omega⟩ b) := by rw [hmul1]
          _ = 3 * binOffset S K b + D := hid
          _ = 3 * (D * (binOffset S K b / D)) + D := by rw [hmul0]
          _ = D * (3 * (binOffset S K b / D) + 1) := by ring
      have hodd : (binOffset S K b / D) % 2 = 1 := by rw [← hmod_eq]; exact hpar.mpr hb0
      have hne0 : ¬ ((binOffset S K b / D) % 2 = 0) := by omega
      unfold shortStep; simp only [hne0, ↓reduceIte]; omega
  have hall : ∀ j : ℕ, shortIter j (binOffset S K w / D) =
      binOffset S K (rotBin ⟨j % S, Nat.mod_lt _ hS⟩ w) / D := by
    intro j; induction j with
    | zero =>
      simp only [shortIter, Nat.zero_mod]
      rw [rotBin_zero hS]
    | succ j ih =>
      have hstep : shortIter (j + 1) (binOffset S K w / D) = shortStep (shortIter j (binOffset S K w / D)) := by
        rw [shortIter_add']; rfl
      rw [hstep, ih]
      set u : Fin S := ⟨j % S, Nat.mod_lt _ hS⟩
      have hcnt_u : onesCount (rotBin u w) = K := by rw [onesCount_rotBin, hcnt]
      have hdvd_u : D ∣ binOffset S K (rotBin u w) := (binOffset_dvd_rotBin_iff hK h32 hcnt u).mpr hw_f.2
      rw [hstep1 (rotBin u w) hcnt_u hdvd_u, rotBin_add]
      congr 2; congr 1; ext; dsimp only [u]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
  have hx_pos : 0 < binOffset S K w / D := by
    have hcnt' : (Finset.univ.filter (fun t : Fin S => w t = true)).card = K := hcnt
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun t : Fin S => w t = true)).card)
    have hpos : 0 < binOffset S K w := by
      unfold binOffset
      exact lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        (Finset.single_le_sum (f := fun i : Fin S => 3 ^ (K - 1 - onesBefore w i.1) * 2 ^ i.1)
          (fun _ _ => Nat.zero_le _) ht)
    have hmul := Nat.mul_div_cancel' hw_f.2
    by_contra h0
    have hz : binOffset S K w / D = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hmul; omega
  have hret : shortIter S (binOffset S K w / D) = binOffset S K w / D := by
    rw [hall S]
    have hfin : (⟨S % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext (Nat.mod_self S)
    rw [hfin, rotBin_zero hS]
  exact ⟨hx_pos, hall, hret⟩

private lemma oddCount_add_evenCount_local (L n : ℕ) : oddCount L n + evenCount L n = L := by
  unfold oddCount evenCount
  have hdisj : Disjoint ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1))
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1) ∪
      (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0) = Finset.range L := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi; rcases Nat.mod_two_eq_zero_or_one (Collatz.iter i n) with h0 | h1
      · exact Or.inr ⟨hi, h0⟩
      · exact Or.inl ⟨hi, h1⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

private lemma iter_add_local (a b z : ℕ) : Collatz.iter (a + b) z = Collatz.iter b (Collatz.iter a z) := by
  induction a generalizing z with
  | zero => simp [Collatz.iter]
  | succ a iha => rw [Nat.succ_add, Collatz.iter, iha]; rfl

private lemma oddCount_add_local (a b z : ℕ) :
    oddCount (a + b) z = oddCount a z + oddCount b (Collatz.iter a z) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ihb =>
    unfold oddCount at ihb ⊢
    rw [show a + (b + 1) = (a + b) + 1 by omega, Finset.range_add_one, Finset.filter_insert,
        Finset.range_add_one, Finset.filter_insert, iter_add_local]
    by_cases h : Collatz.iter b (Collatz.iter a z) % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_range]; omega),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_range]; omega)]
      omega
    · simp only [h, ↓reduceIte]; exact ihb

private lemma log_200_190537_le_317 :
    200 * 190537 * Real.log 3 + 200 * Real.log 2 ≤ 317 * 190537 * Real.log 2 := by
  obtain ⟨h2lo, _, _, h3hi⟩ := log_two_three_enclosure 8 15 12
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (8 : ℕ) := by positivity
  have hcert : 200 * 190537 * log3Hi 8 15 12 + 200 * log2Lo 8 15 12 ≤ 317 * 190537 * log2Lo 8 15 12 := by
    decide +kernel
  have hR : (200 : ℝ) * 190537 * (log3Hi 8 15 12 : ℝ) + 200 * (log2Lo 8 15 12 : ℝ) ≤
      317 * 190537 * (log2Lo 8 15 12 : ℝ) := by exact_mod_cast hcert
  have hmul : (10 : ℝ) ^ (8 : ℕ) * (200 * 190537 * Real.log 3 + 200 * Real.log 2) ≤
      (10 : ℝ) ^ (8 : ℕ) * (317 * 190537 * Real.log 2) := by
    have hL : (10 : ℝ) ^ (8 : ℕ) * (200 * 190537 * Real.log 3) ≤ 200 * 190537 * (log3Hi 8 15 12 : ℝ) := by
      have : (10 : ℝ) ^ (8 : ℕ) * (200 * 190537 * Real.log 3) =
          200 * 190537 * ((10 : ℝ) ^ (8 : ℕ) * Real.log 3) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h3hi (by norm_num)
    have hR2 : (317 * 190537 - 200) * (log2Lo 8 15 12 : ℝ) ≤
        (10 : ℝ) ^ (8 : ℕ) * ((317 * 190537 - 200) * Real.log 2) := by
      have : (10 : ℝ) ^ (8 : ℕ) * ((317 * 190537 - 200) * Real.log 2) =
          (317 * 190537 - 200) * ((10 : ℝ) ^ (8 : ℕ) * Real.log 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2lo (by norm_num)
    linarith
  exact le_of_mul_le_mul_left hmul h10

/-- **Pillar 2D — Breaking the Quadratic Exponent (`subquadratic_zero_fiber_cycle_count`):**
For EVERY signature `(S, K)` with `190537 ≤ K ≤ 10^{105}` and `S = ⌈K · log₂ 3⌉`
(`Λ = S log 2 - K log 3`):
1. `((ZeroResidueCompBin S K).card : ℝ) < (11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ))`
2. `((ZeroResidueCompBin S K).card : ℝ) < 145 * (K : ℝ) ^ (39 / 20 : ℝ)` (`N_0^{odd} < 145 K^{39/20}`)
3. `((ZeroResidueBinWord S K).card : ℝ) < 230 * (K : ℝ) ^ (39 / 20 : ℝ)` (`N_0^{bin} < 230 K^{39/20}`). -/
theorem subquadratic_zero_fiber_cycle_count {S K : ℕ}
    (hK_lo : 190537 ≤ K) (hK_hi : K ≤ 10 ^ 105)
    (hS_ceil : S = Nat.ceil ((K : ℝ) * (Real.log 3 / Real.log 2))) :
    let Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
    ((ZeroResidueCompBin S K).card : ℝ) < (11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ)) ∧
    ((ZeroResidueCompBin S K).card : ℝ) < 145 * (K : ℝ) ^ (39 / 20 : ℝ) ∧
    ((ZeroResidueBinWord S K).card : ℝ) < 230 * (K : ℝ) ^ (39 / 20 : ℝ) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  -- Establish `3^K < 2^S`, `K < S`, `S < 2 * K`, `200 * S < 317 * K`, and `0 < Λ`!
  have hS_ge_alpha : (K : ℝ) * (Real.log 3 / Real.log 2) ≤ (S : ℝ) := by
    rw [hS_ceil]; exact Nat.le_ceil _
  have hS_lt_alpha1 : (S : ℝ) < (K : ℝ) * (Real.log 3 / Real.log 2) + 1 := by
    rw [hS_ceil]
    have hnn : 0 ≤ (K : ℝ) * (Real.log 3 / Real.log 2) := by
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); positivity
    exact Nat.ceil_lt_add_one hnn
  have h32 : 3 ^ K < 2 ^ S := by
    have hleR : (K : ℝ) * Real.log 3 ≤ (S : ℝ) * Real.log 2 := by
      rw [mul_div_assoc', div_le_iff₀ hlog2] at hS_ge_alpha; linarith
    have hexp := Real.exp_le_exp.mpr hleR
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
        Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    have hleN : 3 ^ K ≤ 2 ^ S := by exact_mod_cast hexp
    exact lt_of_le_of_ne hleN (three_pow_ne_two_pow (by omega))
  have hKS : K < S := by
    by_contra hle
    have h1 : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hS_lt_317 : 200 * S < 317 * K := by
    have hlog := log_200_190537_le_317
    have hK190 : (190537 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_lo
    have hdiff : (0 : ℝ) < 317 * Real.log 2 - 200 * Real.log 3 := by linarith
    have hS_log : (S : ℝ) * Real.log 2 < (K : ℝ) * Real.log 3 + Real.log 2 := by
      have := (mul_lt_mul_iff_of_pos_right hlog2).mpr hS_lt_alpha1
      have hL : ((K : ℝ) * (Real.log 3 / Real.log 2) + 1) * Real.log 2 = (K : ℝ) * Real.log 3 + Real.log 2 := by
        field_simp [hlog2.ne']
      linarith
    have hKdiff : (190537 : ℝ) * (317 * Real.log 2 - 200 * Real.log 3) ≤
        (K : ℝ) * (317 * Real.log 2 - 200 * Real.log 3) :=
      mul_le_mul_of_nonneg_right hK190 hdiff.le
    have h200S : (200 : ℝ) * (S : ℝ) * Real.log 2 < (317 : ℝ) * (K : ℝ) * Real.log 2 := by linarith
    have h200S' : (200 : ℝ) * (S : ℝ) < (317 : ℝ) * (K : ℝ) := lt_of_mul_lt_mul_right h200S hlog2.le
    exact_mod_cast h200S'
  have hS_ne_2K : S ≠ 2 * K := by omega
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  have hΛ_pos : 0 < Λ := by
    have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
    have h := Real.log_lt_log (by positivity) h32R
    rw [Real.log_pow, Real.log_pow] at h; dsimp only [Λ]; linarith
  set D := 2 ^ S - 3 ^ K
  have hD : 0 < D := by dsimp only [D]; omega
  have hS_pos : 0 < S := by omega
  -- Map EVERY `w ∈ ZeroResidueBinWord S K` to its canonical primitive nontrivial frozen cycle!
  let xOf : (Fin S → Bool) → ℕ := fun w => binOffset S K w / D
  have hnt_all : ∀ w ∈ ZeroResidueBinWord S K,
      ∃ c : ℕ × ℕ, IsPrimitiveNontrivialFrozenCycle c.1 c.2 ∧
        c.1 = cycleMin c.1 c.2 ∧
        xOf w ∈ cycleShortcutSet c.1 c.2 ∧
        (w ∈ ZeroResidueCompBin S K → xOf w ∈ (cycleShortcutSet c.1 c.2).filter (fun x => x % 2 = 1)) ∧
        (evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3 =
          ((oddCount c.2 c.1 : ℝ) / (K : ℝ)) * Λ ∧
        oddCount c.2 c.1 ≤ K ∧
        evenCount c.2 c.1 * K = S * oddCount c.2 c.1 := by
    intro w hw
    have hw_f := Finset.mem_filter.mp hw
    have hcnt : onesCount w = K := mem_binWord_iff.mp hw_f.1
    -- Rotate `w` to an odd starting position `u` (where `w u = true`)!
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [show (Finset.univ.filter (fun t : Fin S => w t = true)).card = K from hcnt]; omega)
    have hwu : w u = true := (Finset.mem_filter.mp hu).2
    set v := rotBin u w
    have hv_comp : v ∈ CompBin S K := by
      rw [mem_compBin_iff hS_pos]
      refine ⟨by rw [onesCount_rotBin, hcnt], ?_⟩
      simp only [v, rotBin, Nat.add_zero, Nat.mod_eq_of_lt u.2]; exact hwu
    have hv_dvd : D ∣ binOffset S K v := (binOffset_dvd_rotBin_iff (by omega) h32 hcnt u).mpr hw_f.2
    have hv_zero : v ∈ ZeroResidueCompBin S K := Finset.mem_filter.mpr ⟨hv_comp, hv_dvd⟩
    have hv_nt : v ∈ NontrivialZeroResidueCompBin S K := by
      have heq := (sharper_zero_fiber_cycle_count.1 (by omega) hKS h32).2 hS_ne_2K
      rwa [heq]
    have hv_bin : v ∈ ZeroResidueBinWord S K :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv_comp).1, hv_dvd⟩
    obtain ⟨hx_pos, hall, hret⟩ := binWord_zeroResidue_orbit_step (by omega) hKS h32 hv_bin
    have hxv_nt : ∀ j : ℕ, Collatz.iter j (xOf v) ≠ 1 := (Finset.mem_filter.mp hv_nt).2
    -- Minimal frozen period of `xOf v`!
    set L := shortTicks S (xOf v)
    have hticks_pos : ∀ k y, 1 ≤ k → 1 ≤ shortTicks k y := by
      intro k y hk; cases k with
      | zero => omega
      | succ k => unfold shortTicks; split_ifs <;> omega
    have hL1 : 1 ≤ L := hticks_pos S (xOf v) (by omega)
    have hshort_iter_eq : ∀ k y, shortIter k y = Collatz.iter (shortTicks k y) y := by
      intro k; induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y; simp only [shortIter, shortTicks]
        rw [ih (shortStep y), shortStep_eq_iter]
        have hiadd : ∀ a b z, Collatz.iter (a + b) z = Collatz.iter b (Collatz.iter a z) := by
          intro a; induction a with
          | zero => intro b z; simp [Collatz.iter]
          | succ a iha => intro b z; rw [Nat.succ_add, Collatz.iter, iha]; rfl
        rw [← hiadd]
    have hcycL : Collatz.iter L (xOf v) = xOf v := by dsimp only [L]; rw [← hshort_iter_eq]; exact hret
    have hex_L : ∃ t : ℕ, 1 ≤ t ∧ Collatz.iter t (xOf v) = xOf v := ⟨L, hL1, hcycL⟩
    let L_min := Nat.find hex_L
    have hLmin_spec : 1 ≤ L_min ∧ Collatz.iter L_min (xOf v) = xOf v := Nat.find_spec hex_L
    have hprim_v : IsPrimitiveNontrivialFrozenCycle (xOf v) L_min :=
      ⟨⟨hLmin_spec.1, hLmin_spec.2, hx_pos, hxv_nt⟩, fun t ht0 htL hrt => Nat.find_min hex_L htL ⟨by omega, hrt⟩⟩
    -- Shift `xOf v` to `c := (cycleMin (xOf v) L_min, L_min)`!
    have hf := frozen_cycle_exact_step_ratio_and_min hprim_v.1
    obtain ⟨_, _, _, _, x_min, ⟨i₀, hi₀, hi₀_eq⟩, hx_min, _, _, _, _, _, _, _, _⟩ := hf
    have hne_orb : (frozenOrbit (xOf v) L_min).Nonempty :=
      ⟨xOf v, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hLmin_spec.1, rfl⟩⟩
    have hcmin_eq : cycleMin (xOf v) L_min = x_min := by
      unfold cycleMin; simp only [hne_orb, ↓reduceDIte]
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hi₀, hi₀_eq⟩)
      · rcases Finset.mem_image.mp (Finset.min'_mem _ hne_orb) with ⟨j, _, hj⟩
        rw [← hj]; exact hx_min j
    -- Minimal period `L_min` divides `L`, and `c` is primitive with same `frozenOrbit`!
    have hiadd : ∀ a b z, Collatz.iter (a + b) z = Collatz.iter b (Collatz.iter a z) := by
      intro a; induction a with
      | zero => intro b z; simp [Collatz.iter]
      | succ a iha => intro b z; rw [Nat.succ_add, Collatz.iter, iha]; rfl
    have hmul_min : ∀ q, Collatz.iter (q * L_min) (xOf v) = xOf v := by
      intro q; induction q with
      | zero => simp [Collatz.iter]
      | succ q ihq => rw [Nat.succ_mul, hiadd, ihq, hLmin_spec.2]
    have hdvd_L : L_min ∣ L := by
      have hmod : Collatz.iter (L % L_min) (xOf v) = xOf v := by
        have hdiv : L = (L / L_min) * L_min + L % L_min := by have := Nat.div_add_mod L L_min; linarith
        have h1 := hcycL; conv_lhs at h1 => rw [hdiv, hiadd, hmul_min]
        exact h1
      have hrem0 : L % L_min = 0 := by
        by_contra hne0
        exact hprim_v.2 (L % L_min) (Nat.pos_of_ne_zero hne0) (Nat.mod_lt L (by omega)) hmod
      exact Nat.dvd_of_mod_eq_zero hrem0
    -- Construct primitive cycle `c = (x_min, L_min)`!
    have hcyc_min : Collatz.iter L_min x_min = x_min := by
      rw [← hi₀_eq, ← hiadd, Nat.add_comm, hiadd, hLmin_spec.2]
    have hprim_c : IsPrimitiveNontrivialFrozenCycle x_min L_min := by
      refine ⟨⟨hLmin_spec.1, hcyc_min, ?_, fun k hk => ?_⟩, fun t ht0 htL hrt => ?_⟩
      · rw [← hi₀_eq]; exact lt_trans (by decide : 0 < 6174023680)
          (lt_of_lt_of_le (by decide : 6174023680 < 6174023681) ((unconditional_frozen_cycle_length_ge_492531 hprim_v.1).2.1.choose_spec.2.2.2 |> fun _ => by
            have := (unconditional_frozen_cycle_length_ge_492531 hprim_v.1).1 i₀; omega))
      · rw [← hi₀_eq, ← hiadd] at hk; exact hxv_nt (i₀ + k) hk
      · have hback : Collatz.iter (L_min - i₀) x_min = xOf v := by
          rw [← hi₀_eq, ← hiadd, show i₀ + (L_min - i₀) = L_min by omega, hLmin_spec.2]
        have hret_v : Collatz.iter t (xOf v) = xOf v := by
          calc Collatz.iter t (xOf v) = Collatz.iter t (Collatz.iter (L_min - i₀) x_min) := by rw [hback]
            _ = Collatz.iter (L_min - i₀) (Collatz.iter t x_min) := by rw [← hiadd, Nat.add_comm, hiadd]
            _ = Collatz.iter (L_min - i₀) x_min := by rw [hrt]
            _ = xOf v := hback
        exact hprim_v.2 t ht0 htL hret_v
    have horb_eq : frozenOrbit x_min L_min = frozenOrbit (xOf v) L_min := by
      ext z; simp only [frozenOrbit, Finset.mem_image, Finset.mem_range]
      have hmod_v : ∀ t, Collatz.iter t (xOf v) = Collatz.iter (t % L_min) (xOf v) := fun t => by
        have hdiv : t = (t / L_min) * L_min + t % L_min := by have := Nat.div_add_mod t L_min; linarith
        conv_lhs => rw [hdiv, hiadd, hmul_min]
      constructor
      · rintro ⟨j, _, rfl⟩
        refine ⟨(i₀ + j) % L_min, Nat.mod_lt _ (by omega), ?_⟩
        rw [← hi₀_eq, ← hiadd]; exact (hmod_v (i₀ + j)).symm
      · rintro ⟨j, hj, rfl⟩
        refine ⟨(j + L_min - i₀) % L_min, Nat.mod_lt _ (by omega), ?_⟩
        rw [← hi₀_eq, ← hiadd, hmod_v]
        have hm : (i₀ + (j + L_min - i₀) % L_min) % L_min = j := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i₀ + (j + L_min - i₀) = L_min + j by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        rw [hm]
    have hcmin_idemp : x_min = cycleMin x_min L_min := by
      have hne_m : (frozenOrbit x_min L_min).Nonempty := by rw [horb_eq]; exact hne_orb
      have h1 : cycleMin x_min L_min = (frozenOrbit x_min L_min).min' hne_m := by
        unfold cycleMin; simp only [hne_m, ↓reduceDIte]
      have h2 : cycleMin (xOf v) L_min = (frozenOrbit (xOf v) L_min).min' hne_orb := by
        unfold cycleMin; simp only [hne_orb, ↓reduceDIte]
      have hmin_eq : (frozenOrbit (xOf v) L_min).min' hne_orb = (frozenOrbit x_min L_min).min' hne_m := by
        congr 1; exact horb_eq.symm
      exact hcmin_eq.symm.trans (h2.trans (hmin_eq.trans h1.symm))
    have hsc_c := primitive_cycle_shortcut_spec hprim_c
    -- Show `xOf v ∈ cycleShortcutSet x_min L_min`, hence `xOf w = shortIter ((S - u)%S) (xOf v) ∈ cycleShortcutSet x_min L_min`!
    have hxv_odd : xOf v % 2 = 1 := by
      have hD_odd : D % 2 = 1 := by
        have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
        have h3o : ∀ m, 3 ^ m % 2 = 1 := fun m => by
          induction m with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
        dsimp only [D]; have := h3o K; omega
      have hpar := (binOffset_mod_two_iff' (K := K) hS_pos v).mpr ((mem_compBin_iff hS_pos).mp hv_comp).2
      have hmul := Nat.mul_div_cancel' hv_dvd
      have hmod : binOffset S K v % 2 = (binOffset S K v / D) % 2 := by
        conv_lhs => rw [← hmul]; rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
      change (binOffset S K v / D) % 2 = 1; omega
    have hxv_in_short : xOf v ∈ cycleShortcutSet x_min L_min := by
      have hsub := Finset.filter_subset_filter (fun x => x % 2 = 1) hsc_c.2.2.2.2.2.2.2.2.1
      have hforb_odd : ((frozenOrbit x_min L_min).filter (fun x => x % 2 = 1)).card = oddCount L_min x_min := by
        have hinj_f : Set.InjOn (fun j => Collatz.iter j x_min) ↑(Finset.range L_min) := by
          have hlt_ne : ∀ j₁ j₂, j₁ < j₂ → j₂ < L_min → Collatz.iter j₁ x_min ≠ Collatz.iter j₂ x_min := by
            intro j₁ j₂ hlt hj₂ heq
            have hstep : Collatz.iter (j₂ - j₁) (Collatz.iter j₁ x_min) = Collatz.iter j₁ x_min := by
              rw [← hiadd, show j₁ + (j₂ - j₁) = j₂ by omega, heq]
            have hret' : Collatz.iter (j₂ - j₁) x_min = x_min := by
              calc Collatz.iter (j₂ - j₁) x_min
                  = Collatz.iter (j₂ - j₁) (Collatz.iter L_min x_min) := by rw [hcyc_min]
                _ = Collatz.iter (L_min + (j₂ - j₁)) x_min := (hiadd _ _ _).symm
                _ = Collatz.iter (j₁ + (j₂ - j₁) + (L_min - j₁)) x_min := by congr 1; omega
                _ = Collatz.iter (L_min - j₁) (Collatz.iter (j₂ - j₁) (Collatz.iter j₁ x_min)) := by rw [hiadd, hiadd]
                _ = Collatz.iter (L_min - j₁) (Collatz.iter j₁ x_min) := by rw [hstep]
                _ = Collatz.iter L_min x_min := by rw [← hiadd, show j₁ + (L_min - j₁) = L_min by omega]
                _ = x_min := hcyc_min
            exact hprim_c.2 (j₂ - j₁) (by omega) (by omega) hret'
          intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd heq (hlt_ne j₁ j₂ hlt hj₂)
          · rfl
          · exact absurd heq.symm (hlt_ne j₂ j₁ hgt hj₁)
        have himg_f : (frozenOrbit x_min L_min).filter (fun x => x % 2 = 1) =
            ((Finset.range L_min).filter (fun j => Collatz.iter j x_min % 2 = 1)).image (fun j => Collatz.iter j x_min) := by
          ext x; simp only [frozenOrbit, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨j, hj, rfl⟩, ho⟩; exact ⟨j, ⟨hj, ho⟩, rfl⟩
          · rintro ⟨j, ⟨hj, ho⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, ho⟩
        rw [himg_f, Finset.card_image_of_injOn (hinj_f.mono (fun j hj => (Finset.mem_filter.mp hj).1))]
        rfl
      have heq_odd := Finset.eq_of_subset_of_card_le hsub (by rw [hforb_odd, hsc_c.2.2.2.2.2.2.2.2.2.2.1])
      have hmem_f : xOf v ∈ (frozenOrbit x_min L_min).filter (fun x => x % 2 = 1) := by
        rw [Finset.mem_filter, horb_eq]
        exact ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hLmin_spec.1, rfl⟩, hxv_odd⟩
      rw [← heq_odd] at hmem_f; exact (Finset.mem_filter.mp hmem_f).1
    have hxw_in_short : xOf w ∈ cycleShortcutSet x_min L_min := by
      have hback : rotBin ⟨(S - u.1) % S, Nat.mod_lt _ hS_pos⟩ v = w := by
        dsimp only [v]; rw [rotBin_add]
        have h0 : (u.1 + (S - u.1) % S) % S = 0 := by
          have hu2 := u.2
          by_cases hu0 : u.1 = 0
          · simp [hu0]
          · rw [Nat.mod_eq_of_lt (show S - u.1 < S by omega), show u.1 + (S - u.1) = S by omega, Nat.mod_self]
        have hfin : (⟨(u.1 + (S - u.1) % S) % S, Nat.mod_lt _ hS_pos⟩ : Fin S) = ⟨0, hS_pos⟩ := Fin.ext h0
        rw [hfin, rotBin_zero hS_pos]
      have hstep_w : shortIter ((S - u.1) % S) (xOf v) = xOf w := by
        have h1 := hall ((S - u.1) % S)
        have hfin : (⟨((S - u.1) % S) % S, Nat.mod_lt _ hS_pos⟩ : Fin S) =
            ⟨(S - u.1) % S, Nat.mod_lt _ hS_pos⟩ := Fin.ext (Nat.mod_mod _ _)
        rw [hfin, hback] at h1; exact h1
      rw [← hstep_w]
      have hclosed : ∀ k y, y ∈ cycleShortcutSet x_min L_min → shortIter k y ∈ cycleShortcutSet x_min L_min := by
        intro k; induction k with
        | zero => intro y hy; exact hy
        | succ k ihk => intro y hy; exact ihk (shortStep y) (hsc_c.2.2.2.2.2.2.2.2.2.2.2.1 y hy).2.2
      exact hclosed _ _ hxv_in_short
    have hxw_odd : w ∈ ZeroResidueCompBin S K → xOf w ∈ (cycleShortcutSet x_min L_min).filter (fun x => x % 2 = 1) := by
      intro hw_comp
      refine Finset.mem_filter.mpr ⟨hxw_in_short, ?_⟩
      have hD_odd : D % 2 = 1 := by
        have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
        have h3o : ∀ m, 3 ^ m % 2 = 1 := fun m => by
          induction m with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
        dsimp only [D]; have := h3o K; omega
      have hpar := (binOffset_mod_two_iff' (K := K) hS_pos w).mpr
        ((mem_compBin_iff hS_pos).mp (Finset.mem_filter.mp hw_comp).1).2
      have hmul := Nat.mul_div_cancel' hw_f.2
      have hmod : binOffset S K w % 2 = (binOffset S K w / D) % 2 := by
        conv_lhs => rw [← hmul]; rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
      change (binOffset S K w / D) % 2 = 1; omega
    -- Ratio scaling: `L = d * L_min` ⇒ `S = d * S_c` and `K = d * K_c`!
    rcases hdvd_L with ⟨d, hd_eq⟩
    have hES_L : evenCount L (xOf v) = S ∧ oddCount L (xOf v) = K := by
      have hcount_st : ∀ k y, evenCount (shortTicks k y) y = k ∧ oddCount (shortTicks k y) y = shortOddCount k y := by
        intro k; induction k with
        | zero => intro y; simp [shortTicks, shortOddCount, evenCount, oddCount]
        | succ k ihk =>
          intro y
          have hev_add : ∀ a b z, evenCount (a + b) z = evenCount a z + evenCount b (Collatz.iter a z) := by
            intro a b z
            have h1 := oddCount_add_evenCount_local (a + b) z
            have h2 := oddCount_add_evenCount_local a z
            have h3 := oddCount_add_evenCount_local b (Collatz.iter a z)
            have ho := oddCount_add_local a b z
            omega
          simp only [shortTicks, shortOddCount]
          obtain ⟨ihE, ihO⟩ := ihk (shortStep y)
          have hE : evenCount ((if y % 2 = 0 then 1 else 2) + shortTicks k (shortStep y)) y =
              evenCount (if y % 2 = 0 then 1 else 2) y + k := by
            rw [hev_add, ← shortStep_eq_iter, ihE]
          have hsum_all := oddCount_add_evenCount_local ((if y % 2 = 0 then 1 else 2) + shortTicks k (shortStep y)) y
          have hsum_k := oddCount_add_evenCount_local (shortTicks k (shortStep y)) (shortStep y)
          by_cases hy : y % 2 = 0
          · simp only [hy, ↓reduceIte, zero_ne_one, zero_add] at hsum_all hE ⊢
            have he1 : evenCount 1 y = 1 := by
              unfold evenCount; rw [Finset.range_one, Finset.filter_singleton]; simp [Collatz.iter, hy]
            omega
          · simp only [hy, ↓reduceIte] at hsum_all hE ⊢
            have hy1 : y % 2 = 1 := by omega
            simp only [hy1, ↓reduceIte]
            have he2 : evenCount 2 y = 1 := by
              unfold evenCount
              have hs : (Finset.range 2).filter (fun i => Collatz.iter i y % 2 = 0) = {1} := by
                ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
                constructor
                · rintro ⟨hi, hev⟩; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
                  · simp [Collatz.iter] at hev; omega
                  · rfl
                · rintro rfl; refine ⟨by omega, ?_⟩
                  have : Collatz.iter 1 y = 3 * y + 1 := by simp [Collatz.iter, Collatz.step, hy]
                  rw [this]; omega
              rw [hs, Finset.card_singleton]
            omega
      have h1 := hcount_st S (xOf v)
      refine ⟨h1.1, ?_⟩
      rw [h1.2]
      -- `shortOddCount S (xOf v) = K` because `shortParVec S (xOf v) = v`!
      have hpar_eq : ∀ k y, shortOddCount k y = ((Finset.range k).filter (fun j => shortIter j y % 2 = 1)).card := by
        intro k; induction k with
        | zero => intro y; simp [shortOddCount]
        | succ k ihk =>
          intro y; rw [shortOddCount, ihk (shortStep y)]
          have hsp : (Finset.range (k + 1)).filter (fun j => shortIter j y % 2 = 1) =
              ((Finset.range 1).filter (fun j => shortIter j y % 2 = 1)) ∪
              ((Finset.Ico 1 (k + 1)).filter (fun j => shortIter j y % 2 = 1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨hj, ho⟩; rcases Nat.eq_zero_or_pos j with rfl | hp
              · exact Or.inl ⟨by omega, ho⟩
              · exact Or.inr ⟨⟨hp, hj⟩, ho⟩
            · rintro (⟨hj, ho⟩ | ⟨⟨_, hj⟩, ho⟩) <;> exact ⟨by omega, ho⟩
          have hdisj : Disjoint ((Finset.range 1).filter (fun j => shortIter j y % 2 = 1))
              ((Finset.Ico 1 (k + 1)).filter (fun j => shortIter j y % 2 = 1)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hsp, Finset.card_union_of_disjoint hdisj]
          congr 1
          · by_cases hy : y % 2 = 1
            · simp only [hy, ↓reduceIte, Finset.range_one, Finset.filter_singleton, shortIter, Finset.card_singleton]
            · simp only [hy, ↓reduceIte, Finset.range_one, Finset.filter_singleton, shortIter, Finset.card_empty]
          · symm
            refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
              refine ⟨by omega, ?_⟩
              have : shortIter (j - 1) (shortStep y) = shortIter j y := by
                rw [show j = (j - 1) + 1 by omega]; rfl
              rw [this]; exact hj.2
            · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂; omega
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
              exact ⟨j + 1, ⟨⟨by omega, by omega⟩, by simpa [shortIter] using hj.2⟩, by omega⟩
      rw [hpar_eq]
      have hcnt_v : onesCount v = K := by rw [onesCount_rotBin, hcnt]
      rw [← hcnt_v]; unfold onesCount
      refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).1 |> Finset.mem_range.mp⟩) ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hjlt : j < S := Finset.mem_range.mp hj'.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hD_odd : D % 2 = 1 := by
          have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
          have h3o : ∀ m, 3 ^ m % 2 = 1 := fun m => by
            induction m with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
          dsimp only [D]; have := h3o K; omega
        have hstepj := hall j
        have hfin : (⟨j % S, Nat.mod_lt _ hS_pos⟩ : Fin S) = ⟨j, hjlt⟩ := Fin.ext (Nat.mod_eq_of_lt hjlt)
        rw [hfin] at hstepj
        have ho_j : (binOffset S K (rotBin ⟨j, hjlt⟩ v) / D) % 2 = 1 := by rw [← hstepj]; exact hj'.2
        have hdvd_j : D ∣ binOffset S K (rotBin ⟨j, hjlt⟩ v) := (binOffset_dvd_rotBin_iff (by omega) h32 hcnt_v _).mpr hv_dvd
        have hmul_j := Nat.mul_div_cancel' hdvd_j
        have hmod_j : binOffset S K (rotBin ⟨j, hjlt⟩ v) % 2 = 1 := by
          conv_lhs => rw [← hmul_j]; rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]; exact ho_j
        have hpar_j := (binOffset_mod_two_iff' (K := K) hS_pos (rotBin ⟨j, hjlt⟩ v)).mp hmod_j
        simpa only [rotBin, Nat.add_zero, Nat.mod_eq_of_lt hjlt] using hpar_j
      · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
      · intro i hi
        have hvi : v i = true := (Finset.mem_filter.mp hi).2
        refine ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, ?_⟩, Fin.ext rfl⟩
        have hstepi := hall i.1
        have hfin : (⟨i.1 % S, Nat.mod_lt _ hS_pos⟩ : Fin S) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
        rw [hfin] at hstepi
        change (shortIter i.1 (xOf v)) % 2 = 1
        rw [hstepi]
        have hD_odd : D % 2 = 1 := by
          have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
          have h3o : ∀ m, 3 ^ m % 2 = 1 := fun m => by
            induction m with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
          dsimp only [D]; have := h3o K; omega
        have hdvd_i : D ∣ binOffset S K (rotBin i v) := (binOffset_dvd_rotBin_iff (by omega) h32 hcnt_v i).mpr hv_dvd
        have hmul_i := Nat.mul_div_cancel' hdvd_i
        have hpar_i := (binOffset_mod_two_iff' (K := K) hS_pos (rotBin i v)).mpr (by simpa [rotBin, Nat.mod_eq_of_lt i.2] using hvi)
        have hmod_i : binOffset S K (rotBin i v) % 2 = (binOffset S K (rotBin i v) / D) % 2 := by
          conv_lhs => rw [← hmul_i]; rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
        dsimp only [D] at hmod_i; omega
    -- `oddCount L (xOf v) = d * oddCount L_min x_min` and `evenCount L (xOf v) = d * evenCount L_min x_min`!
    have hshift_counts : oddCount L_min x_min = oddCount L_min (xOf v) ∧
        evenCount L_min x_min = evenCount L_min (xOf v) := by
      have h1 := oddCount_add_local i₀ L_min (xOf v)
      have h2 := oddCount_add_local L_min i₀ (xOf v)
      rw [Nat.add_comm L_min i₀, hLmin_spec.2] at h2
      rw [hi₀_eq] at h1
      have ho_eq : oddCount L_min x_min = oddCount L_min (xOf v) := by omega
      have hs1 := oddCount_add_evenCount_local L_min x_min
      have hs2 := oddCount_add_evenCount_local L_min (xOf v)
      exact ⟨ho_eq, by omega⟩
    have hmul_counts : ∀ q, oddCount (q * L_min) (xOf v) = q * oddCount L_min (xOf v) ∧
        evenCount (q * L_min) (xOf v) = q * evenCount L_min (xOf v) := by
      intro q; induction q with
      | zero => simp [oddCount, evenCount]
      | succ q ihq =>
        have ho_eq : oddCount (q * L_min + L_min) (xOf v) =
            q * oddCount L_min (xOf v) + oddCount L_min (xOf v) := by
          rw [oddCount_add_local, hmul_min, ihq.1]
        have hs1 := oddCount_add_evenCount_local (q * L_min + L_min) (xOf v)
        have hs2 := oddCount_add_evenCount_local L_min (xOf v)
        have hmul_s : q * oddCount L_min (xOf v) + q * evenCount L_min (xOf v) = q * L_min := by
          rw [← Nat.mul_add, hs2]
        rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
        exact ⟨ho_eq, by omega⟩
    have hK_d : K = d * oddCount L_min x_min := by
      rw [← hES_L.2, hd_eq, Nat.mul_comm, (hmul_counts d).1, hshift_counts.1]
    have hS_d : S = d * evenCount L_min x_min := by
      rw [← hES_L.1, hd_eq, Nat.mul_comm, (hmul_counts d).2, hshift_counts.2]
    have hd_pos : 0 < d := by
      by_contra h0; have hd0 : d = 0 := by omega
      rw [hd0, zero_mul] at hK_d; omega
    have hgap_scale : (evenCount L_min x_min : ℝ) * Real.log 2 - (oddCount L_min x_min : ℝ) * Real.log 3 =
        ((oddCount L_min x_min : ℝ) / (K : ℝ)) * Λ := by
      have hSR : (S : ℝ) = (d : ℝ) * (evenCount L_min x_min : ℝ) := by exact_mod_cast hS_d
      have hKR : (K : ℝ) = (d : ℝ) * (oddCount L_min x_min : ℝ) := by exact_mod_cast hK_d
      dsimp only [Λ]
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hKpos.ne', hSR, hKR]; ring
    have hKc_le : oddCount L_min x_min ≤ K := by rw [hK_d]; exact Nat.le_mul_of_pos_left _ hd_pos
    have hcross : evenCount L_min x_min * K = S * oddCount L_min x_min := by
      rw [hK_d, hS_d]; ring
    exact ⟨(x_min, L_min), hprim_c, hcmin_idemp, hxw_in_short, hxw_odd, hgap_scale, hKc_le, hcross⟩
  -- Build the finite set `C` of distinct canonical primitive cycles hit by `ZeroResidueBinWord S K`!
  set Wbin := ZeroResidueBinWord S K
  set Wodd := ZeroResidueCompBin S K
  let canon : (Fin S → Bool) → ℕ × ℕ := fun w =>
    if h : w ∈ Wbin then Classical.choose (hnt_all w h) else (0, 0)
  have hcanon_spec : ∀ w ∈ Wbin,
      let c := canon w
      IsPrimitiveNontrivialFrozenCycle c.1 c.2 ∧
      c.1 = cycleMin c.1 c.2 ∧
      xOf w ∈ cycleShortcutSet c.1 c.2 ∧
      (w ∈ Wodd → xOf w ∈ (cycleShortcutSet c.1 c.2).filter (fun x => x % 2 = 1)) ∧
      (evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3 =
        ((oddCount c.2 c.1 : ℝ) / (K : ℝ)) * Λ ∧
      oddCount c.2 c.1 ≤ K ∧
      evenCount c.2 c.1 * K = S * oddCount c.2 c.1 := fun w hw => by
    simp only [canon, hw, ↓reduceDIte]
    exact Classical.choose_spec (hnt_all w hw)
  set C := Wbin.image canon
  have hC_dist : IsDistinctPrimitiveCycleSet C := by
    refine ⟨fun c hc => by rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩; exact (hcanon_spec w hw).1, ?_⟩
    intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨w₂, hw₂, rfl⟩
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (hcanon_spec w₁ hw₁).1
    have h2 := (hcanon_spec w₂ hw₂).1
    rcases Finset.mem_image.mp hz₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨j₂, _, hj₂_eq⟩
    have hiadd : ∀ a b y, Collatz.iter (a + b) y = Collatz.iter b (Collatz.iter a y) := by
      intro a; induction a with
      | zero => intro b y; simp [Collatz.iter]
      | succ a iha => intro b y; rw [Nat.succ_add, Collatz.iter, iha]; rfl
    have hper_shift : ∀ {m L_m} (hp : IsPrimitiveNontrivialFrozenCycle m L_m) (j : ℕ),
        IsPrimitiveNontrivialFrozenCycle (Collatz.iter j m) L_m ∧
        frozenOrbit (Collatz.iter j m) L_m = frozenOrbit m L_m := by
      intro m L_m hp j
      have hmul : ∀ q, Collatz.iter (q * L_m) m = m := by
        intro q; induction q with
        | zero => simp [Collatz.iter]
        | succ q ihq => rw [Nat.succ_mul, hiadd, ihq, hp.1.2.1]
      have hmod : ∀ t, Collatz.iter t m = Collatz.iter (t % L_m) m := fun t => by
        have hdiv : t = (t / L_m) * L_m + t % L_m := by have := Nat.div_add_mod t L_m; linarith
        conv_lhs => rw [hdiv, hiadd, hmul]
      have hback : Collatz.iter (L_m - j % L_m) (Collatz.iter j m) = m := by
        rw [← hiadd, hmod]
        have hm0 : (j + (L_m - j % L_m)) % L_m = 0 := by
          have h1 := Nat.div_add_mod j L_m
          have hlt := Nat.mod_lt j (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1.1)
          have h2 : j + (L_m - j % L_m) = L_m * (j / L_m + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [h2, Nat.mul_mod_right]
        rw [hm0]; rfl
      refine ⟨⟨⟨hp.1.1, by rw [← hiadd, Nat.add_comm, hiadd, hp.1.2.1], ?_, fun k hk => by rw [← hiadd] at hk; exact hp.1.2.2.2 _ hk⟩,
        fun t ht0 htL hrt => ?_⟩, ?_⟩
      · have hpos : ∀ k y, 0 < y → 0 < Collatz.iter k y := by
          intro k; induction k with
          | zero => intro y hy; exact hy
          | succ k ihk => intro y hy; exact ihk _ (by unfold Collatz.step; split_ifs <;> omega)
        exact hpos j m hp.1.2.2.1
      · have hret : Collatz.iter t m = m := by
          calc Collatz.iter t m = Collatz.iter t (Collatz.iter (L_m - j % L_m) (Collatz.iter j m)) := by rw [hback]
            _ = Collatz.iter (L_m - j % L_m) (Collatz.iter t (Collatz.iter j m)) := by rw [← hiadd, Nat.add_comm, hiadd]
            _ = Collatz.iter (L_m - j % L_m) (Collatz.iter j m) := by rw [hrt]
            _ = m := hback
        exact hp.2 t ht0 htL hret
      · ext y; simp only [frozenOrbit, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨k, _, rfl⟩
          refine ⟨(j + k) % L_m, Nat.mod_lt _ (by omega), by rw [← hiadd]; exact (hmod _).symm⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨(k + L_m - j % L_m) % L_m, Nat.mod_lt _ (by omega), ?_⟩
          rw [← hiadd, hmod]
          have hm : (j + (k + L_m - j % L_m) % L_m) % L_m = k := by
            have h1 := Nat.div_add_mod j L_m
            have hlt := Nat.mod_lt j (by omega : 0 < L_m)
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show j + (k + L_m - j % L_m) = L_m * (j / L_m + 1) + k by rw [Nat.mul_add, mul_one]; omega,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
          rw [hm]
    have hs1 := hper_shift h1 j₁
    have hs2 := hper_shift h2 j₂
    rw [hj₂_eq] at hs2
    have hL_eq : (canon w₁).2 = (canon w₂).2 := by
      rcases lt_trichotomy (canon w₁).2 (canon w₂).2 with hlt | heq | hgt
      · exact absurd hs1.1.1.2.1 (hs2.1.2 _ hs1.1.1.1 hlt)
      · exact heq
      · exact absurd hs2.1.1.2.1 (hs1.1.2 _ hs2.1.1.1 hgt)
    have horb_eq : frozenOrbit (canon w₁).1 (canon w₁).2 = frozenOrbit (canon w₂).1 (canon w₂).2 := by
      rw [← hs1.2, ← hs2.2, hL_eq]
    have hmin_eq : (canon w₁).1 = (canon w₂).1 := by
      rw [(hcanon_spec w₁ hw₁).2.1, (hcanon_spec w₂ hw₂).2.1]
      have hne2 : (frozenOrbit (canon w₂).1 (canon w₂).2).Nonempty :=
        ⟨(canon w₂).1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr h2.1.1, rfl⟩⟩
      unfold cycleMin; simp only [horb_eq, hne2, ↓reduceDIte]
    exact hne (Prod.ext hmin_eq hL_eq)
  -- Every `c ∈ C` has `Λ_c ≤ Λ`, so `periodic_gap_sum_pow_one_twentieth` gives `∑ Λ_c < (11/5) * Λ^{1/20}`!
  have hC_le_Λ : ∀ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) ≤ Λ := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
    rw [(hcanon_spec w hw).2.2.2.2.1]
    have hle1 : (oddCount (canon w).2 (canon w).1 : ℝ) / (K : ℝ) ≤ 1 :=
      (div_le_one hKpos).mpr (by exact_mod_cast (hcanon_spec w hw).2.2.2.2.2.1)
    calc ((oddCount (canon w).2 (canon w).1 : ℝ) / (K : ℝ)) * Λ
        ≤ 1 * Λ := mul_le_mul_of_nonneg_right hle1 hΛ_pos.le
      _ = Λ := one_mul _
  have hG := periodic_gap_sum_pow_one_twentieth hC_dist hΛ_pos hC_le_Λ
  -- Rewrite `∑ Λ_c = (Λ / K) * ∑ K_c`, hence `∑ K_c < (11/5) * K * Λ^{-19/20}`!
  have hsum_K_lt : ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) < (11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ)) := by
    have hsum_eq : ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) =
        (Λ / (K : ℝ)) * ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
      rw [(hcanon_spec w hw).2.2.2.2.1]; ring
    rw [hsum_eq] at hG
    have hmul := (mul_lt_mul_iff_of_pos_left (show (0 : ℝ) < (K : ℝ) / Λ by positivity)).mpr hG
    have hL : (K : ℝ) / Λ * (Λ / (K : ℝ) * ∑ c ∈ C, (oddCount c.2 c.1 : ℝ)) =
        ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) := by field_simp [hKpos.ne', hΛ_pos.ne']
    have hR : (K : ℝ) / Λ * ((11 / 5 : ℝ) * Λ ^ (1 / 20 : ℝ)) =
        (11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ)) := by
      have hdiv : Λ ^ (1 / 20 : ℝ) / Λ = Λ ^ (-(19 / 20 : ℝ)) := by
        rw [← Real.rpow_sub_one hΛ_pos.ne']; norm_num
      calc (K : ℝ) / Λ * ((11 / 5 : ℝ) * Λ ^ (1 / 20 : ℝ))
          = (11 / 5 : ℝ) * (K : ℝ) * (Λ ^ (1 / 20 : ℝ) / Λ) := by ring
        _ = (11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ)) := by rw [hdiv]
    linarith
  -- Fiber cardinality bounds: `Wodd.card ≤ ∑ K_c` and `Wbin.card ≤ ∑ S_c = (S / K) * ∑ K_c`!
  have hWodd_sub : Wodd ⊆ Wbin := fun w hw => by
    have hw' := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw'.1).1, hw'.2⟩
  have hWodd_le : Wodd.card ≤ ∑ c ∈ C, oddCount c.2 c.1 := by
    rw [Finset.card_eq_sum_card_fiberwise (fun w hw => Finset.mem_image_of_mem canon (hWodd_sub hw))]
    refine Finset.sum_le_sum fun c hc => ?_
    rcases Finset.mem_image.mp hc with ⟨w₀, hw₀, rfl⟩
    have hsc := primitive_cycle_shortcut_spec (hcanon_spec w₀ hw₀).1
    rw [← hsc.2.2.2.2.2.2.2.2.2.2.1]
    refine Finset.card_le_card_of_injOn xOf ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter] at hw
      have hsp := (hcanon_spec w (hWodd_sub hw.1)).2.2.2.1 hw.1
      rw [hw.2] at hsp; exact Finset.mem_coe.mpr hsp
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
      have hb₁ : w₁ ∈ BinWord S K := (Finset.mem_filter.mp (hWodd_sub hw₁.1)).1
      have hb₂ : w₂ ∈ BinWord S K := (Finset.mem_filter.mp (hWodd_sub hw₂.1)).1
      have hd₁ : D ∣ binOffset S K w₁ := (Finset.mem_filter.mp (hWodd_sub hw₁.1)).2
      have hd₂ : D ∣ binOffset S K w₂ := (Finset.mem_filter.mp (hWodd_sub hw₂.1)).2
      have hoff_eq : binOffset S K w₁ = binOffset S K w₂ := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂]
        exact congrArg (D * ·) heq
      exact binOffset_injective_on_binWord S K hb₁ hb₂ hoff_eq
  have hWbin_le : Wbin.card ≤ ∑ c ∈ C, evenCount c.2 c.1 := by
    rw [Finset.card_eq_sum_card_fiberwise (fun w hw => Finset.mem_image_of_mem canon hw)]
    refine Finset.sum_le_sum fun c hc => ?_
    rcases Finset.mem_image.mp hc with ⟨w₀, hw₀, rfl⟩
    have hsc := primitive_cycle_shortcut_spec (hcanon_spec w₀ hw₀).1
    rw [← hsc.2.2.2.2.2.2.2.2.2.1]
    refine Finset.card_le_card_of_injOn xOf ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter] at hw
      have hsp := (hcanon_spec w hw.1).2.2.1
      rw [hw.2] at hsp; exact Finset.mem_coe.mpr hsp
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
      have hb₁ : w₁ ∈ BinWord S K := (Finset.mem_filter.mp hw₁.1).1
      have hb₂ : w₂ ∈ BinWord S K := (Finset.mem_filter.mp hw₂.1).1
      have hd₁ : D ∣ binOffset S K w₁ := (Finset.mem_filter.mp hw₁.1).2
      have hd₂ : D ∣ binOffset S K w₂ := (Finset.mem_filter.mp hw₂.1).2
      have hoff_eq : binOffset S K w₁ = binOffset S K w₂ := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂]
        exact congrArg (D * ·) heq
      exact binOffset_injective_on_binWord S K hb₁ hb₂ hoff_eq
  have h1 : (Wodd.card : ℝ) < (11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ)) :=
    lt_of_le_of_lt (by exact_mod_cast hWodd_le) hsum_K_lt
  -- Combine with T13 `two_log_window_sharp_nat`: `Λ ≥ 1 / (82 K)` ⇒ `Λ^{-19/20} ≤ 82^{19/20} * K^{19/20}`!
  have h2log := two_log_window_sharp_nat S K (by omega) hK_hi
  rw [abs_of_pos hΛ_pos] at h2log
  have hΛ_pow_le : Λ ^ (-(19 / 20 : ℝ)) ≤ (82 : ℝ) ^ (19 / 20 : ℝ) * (K : ℝ) ^ (19 / 20 : ℝ) := by
    rw [Real.rpow_neg hΛ_pos.le, inv_eq_one_div, ← Real.mul_rpow (by norm_num) hKpos.le]
    have hinv : (82 * (K : ℝ)) ^ (19 / 20 : ℝ) = ((1 / (82 * (K : ℝ))) ^ (19 / 20 : ℝ))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), inv_inv]
    rw [hinv, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) h2log (by norm_num))
  have hK_39 : (K : ℝ) * (K : ℝ) ^ (19 / 20 : ℝ) = (K : ℝ) ^ (39 / 20 : ℝ) := by
    have h1' : (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (19 / 20 : ℝ) = (K : ℝ) ^ (39 / 20 : ℝ) := by
      rw [← Real.rpow_add hKpos]; norm_num
    rwa [Real.rpow_one] at h1'
  have hc145 : (11 / 5 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ) ≤ 145 := by
    have hpow : ((11 / 5 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ)) ^ (20 : ℕ) ≤ (145 : ℝ) ^ (20 : ℕ) := by
      rw [mul_pow, div_pow, ← Real.rpow_natCast ((82 : ℝ) ^ (19 / 20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
      have he : (19 / 20 : ℝ) * ((20 : ℕ) : ℝ) = ((19 : ℕ) : ℝ) := by norm_num
      rw [he, Real.rpow_natCast]
      have hcert : 11 ^ 20 * 82 ^ 19 < 5 ^ 20 * 145 ^ 20 := by decide +kernel
      have hR : (11 : ℝ) ^ 20 * (82 : ℝ) ^ 19 < (5 : ℝ) ^ 20 * (145 : ℝ) ^ 20 := by exact_mod_cast hcert
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by norm_num) hpow
  have hc230 : (11 / 5 : ℝ) * (317 / 200 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ) ≤ 230 := by
    have hpow : ((11 / 5 : ℝ) * (317 / 200 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ)) ^ (20 : ℕ) ≤ (230 : ℝ) ^ (20 : ℕ) := by
      rw [mul_pow, mul_pow, div_pow, div_pow, ← Real.rpow_natCast ((82 : ℝ) ^ (19 / 20 : ℝ)) 20,
          ← Real.rpow_mul (by norm_num)]
      have he : (19 / 20 : ℝ) * ((20 : ℕ) : ℝ) = ((19 : ℕ) : ℝ) := by norm_num
      rw [he, Real.rpow_natCast]
      have hcert : 11 ^ 20 * 317 ^ 20 * 82 ^ 19 < 5 ^ 20 * 200 ^ 20 * 230 ^ 20 := by decide +kernel
      have hR : (11 : ℝ) ^ 20 * (317 : ℝ) ^ 20 * (82 : ℝ) ^ 19 <
          (5 : ℝ) ^ 20 * (200 : ℝ) ^ 20 * (230 : ℝ) ^ 20 := by exact_mod_cast hcert
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by norm_num) hpow
  have h2 : (Wodd.card : ℝ) < 145 * (K : ℝ) ^ (39 / 20 : ℝ) := by
    calc (Wodd.card : ℝ) < (11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ)) := h1
      _ ≤ (11 / 5 : ℝ) * (K : ℝ) * ((82 : ℝ) ^ (19 / 20 : ℝ) * (K : ℝ) ^ (19 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hΛ_pow_le (by positivity)
      _ = ((11 / 5 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ)) * ((K : ℝ) * (K : ℝ) ^ (19 / 20 : ℝ)) := by ring
      _ = ((11 / 5 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ)) * (K : ℝ) ^ (39 / 20 : ℝ) := by rw [hK_39]
      _ ≤ 145 * (K : ℝ) ^ (39 / 20 : ℝ) := mul_le_mul_of_nonneg_right hc145 (by positivity)
  have h3 : (Wbin.card : ℝ) < 230 * (K : ℝ) ^ (39 / 20 : ℝ) := by
    have hsum_S_eq : ∑ c ∈ C, (evenCount c.2 c.1 : ℝ) = ((S : ℝ) / (K : ℝ)) * ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
      have hcr : (evenCount (canon w).2 (canon w).1 : ℝ) * (K : ℝ) =
          (S : ℝ) * (oddCount (canon w).2 (canon w).1 : ℝ) := by exact_mod_cast (hcanon_spec w hw).2.2.2.2.2.2
      rw [div_mul_eq_mul_div, eq_div_iff hKpos.ne']; exact hcr
    have hS_ratio : (S : ℝ) / (K : ℝ) ≤ 317 / 200 := by
      rw [div_le_iff₀ hKpos]
      have hR : (200 : ℝ) * (S : ℝ) < 317 * (K : ℝ) := by exact_mod_cast hS_lt_317
      linarith
    have hSpos : (0 : ℝ) < (S : ℝ) / (K : ℝ) := div_pos (by exact_mod_cast hS_pos) hKpos
    calc (Wbin.card : ℝ) ≤ ∑ c ∈ C, (evenCount c.2 c.1 : ℝ) := by exact_mod_cast hWbin_le
      _ = ((S : ℝ) / (K : ℝ)) * ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) := hsum_S_eq
      _ < ((S : ℝ) / (K : ℝ)) * ((11 / 5 : ℝ) * (K : ℝ) * Λ ^ (-(19 / 20 : ℝ))) :=
          mul_lt_mul_of_pos_left hsum_K_lt hSpos
      _ ≤ (317 / 200 : ℝ) * ((11 / 5 : ℝ) * (K : ℝ) * ((82 : ℝ) ^ (19 / 20 : ℝ) * (K : ℝ) ^ (19 / 20 : ℝ))) :=
          mul_le_mul hS_ratio (mul_le_mul_of_nonneg_left hΛ_pow_le (by positivity)) (by positivity) (by norm_num)
      _ = ((11 / 5 : ℝ) * (317 / 200 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ)) * ((K : ℝ) * (K : ℝ) ^ (19 / 20 : ℝ)) := by ring
      _ = ((11 / 5 : ℝ) * (317 / 200 : ℝ) * (82 : ℝ) ^ (19 / 20 : ℝ)) * (K : ℝ) ^ (39 / 20 : ℝ) := by rw [hK_39]
      _ ≤ 230 * (K : ℝ) ^ (39 / 20 : ℝ) := mul_le_mul_of_nonneg_right hc230 (by positivity)
  exact ⟨h1, h2, h3⟩

/-! ### 2.4 Honest Wall (`3n + 7` Low-Ratio Witness, `3n - 1` & `5n + 1` Controls) & Master Theorem -/

/-- **Honest Wall (`wave32a_honest_wall`):**
1. **Low-Ratio Rational Cycle Witness (`3n + 7`):** The primitive positive valuation word `a = [1, 3]`
   realizes the `3n + 7` cycle `{5, 11}` (`d = 7`, `K = 2`, `3*5 + 7 = 2*11`, `3*11 + 7 = 8*5`)
   with ratio `11 / 5 = 2.2 < 2.23`, showing that `d = 1` (and the large-`K` threshold) are
   genuinely essential for Theorem B's ratio exclusions (`x_max / x_min > 2.8` and `> 2.23`), and
   high-excursion concentrated-valley `3n + 1` cycles (`x_max / x_min > 2.8`) remain the open
   survivor regime.
2. **`3n - 1` & `5n + 1` Controls:** `3n - 1` admits positive cycles `{5}` and `{17}`, and `5n + 1`
   admits positive cycles `{13}` and `{17}` with `2^8 < 5^5` breaking the Syracuse tail contraction. -/
theorem wave32a_honest_wall :
    (IsPrimitivePosValWord [1, 3] ∧
      valReducedDenom [1, 3] = 7 ∧
      valOrbitState [1, 3] 0 = 5 ∧ valOrbitState [1, 3] 1 = 11 ∧
      100 * 11 < 223 * 5) ∧
    (binOffset 3 2 (valListToBin 3 [1, 2]) = (3 ^ 2 - 2 ^ 3) * 5 ∧
      binOffset 11 7 (valListToBin 11 [1, 1, 1, 2, 1, 1, 4]) = (3 ^ 7 - 2 ^ 11) * 17) ∧
    (fiveNPlusOneShort^[7] 13 = 13 ∧ fiveNPlusOneShort^[7] 17 = 17 ∧
      3 ^ 5 < 2 ^ 8 ∧ 2 ^ 8 < 5 ^ 5) := by
  refine ⟨⟨?_, by decide, by decide, by decide, by decide⟩,
    wave31a_honest_wall.1,
    ⟨wave31a_honest_wall.2.1.1, wave31a_honest_wall.2.1.2.1,
      wave31a_honest_wall.2.2.1, wave31a_honest_wall.2.2.2.1⟩⟩
  refine ⟨by decide, fun v hv => by simp at hv; rcases hv with rfl | rfl <;> decide,
    by decide, fun r hr0 hr2 => ?_⟩
  have hr1 : r = 1 := by simp at hr2; omega
  subst hr1; decide

/-- **Wave 32A Master Theorem (`wave32a_master`):**
Packages Pillar 1 (`Theorem B` — Ternary Block Separation, `x_max / x_min > 2.8` for `K ≤ 10^{3500}`,
and `x_max / x_min > 2.23` unconditionally for ALL heights on frozen `Collatz.iter`), Pillar 2
(`Theorem A` — Sub-Quadratic `∑ Λ_c < (11/5) u^{1/20}`, `N_0^{odd} < 145 K^{39/20}`, and
`N_0^{bin} < 230 K^{39/20}`), and the Honest Wall (`3n + 7`, `3n - 1`, `5n + 1`). -/
theorem wave32a_master :
    -- Pillar 1: Unconditional Bounded-Ratio Cycle Exclusions on Frozen `Collatz.iter`
    (∀ {n L : ℕ}, IsPrimitiveNontrivialFrozenCycle n L → oddCount L n ≤ 10 ^ 3500 →
      14 * cycleMin n L < 5 * cycleOddMax n L ∧ 14 * cycleMin n L < 5 * cycleMax n L) ∧
    (∀ {n L : ℕ}, IsPrimitiveNontrivialFrozenCycle n L →
      223 * cycleMin n L < 100 * cycleOddMax n L ∧ 223 * cycleMin n L < 100 * cycleMax n L) ∧
    -- Pillar 2: Sub-Quadratic Gap Sum & Distinguished-Residue Bounds
    (∀ {C : Finset (ℕ × ℕ)}, IsDistinctPrimitiveCycleSet C → ∀ {u : ℝ}, 0 < u →
      (∀ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) ≤ u) →
      ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) <
        (11 / 5 : ℝ) * u ^ (1 / 20 : ℝ)) ∧
    (∀ {S K : ℕ}, 190537 ≤ K → K ≤ 10 ^ 105 →
      S = Nat.ceil ((K : ℝ) * (Real.log 3 / Real.log 2)) →
      ((ZeroResidueCompBin S K).card : ℝ) < 145 * (K : ℝ) ^ (39 / 20 : ℝ) ∧
      ((ZeroResidueBinWord S K).card : ℝ) < 230 * (K : ℝ) ^ (39 / 20 : ℝ)) ∧
    -- Honest Wall: `3n + 7` low-ratio witness, `3n - 1` & `5n + 1` controls
    (IsPrimitivePosValWord [1, 3] ∧ valReducedDenom [1, 3] = 7 ∧
      valOrbitState [1, 3] 0 = 5 ∧ valOrbitState [1, 3] 1 = 11 ∧
      fiveNPlusOneShort^[7] 13 = 13 ∧ fiveNPlusOneShort^[7] 17 = 17) :=
  ⟨fun h hK => nontrivial_cycle_height_ratio_gt_28_below_10_3500 h hK,
   fun h => nontrivial_cycle_height_ratio_gt_223_all_height h,
   periodic_gap_sum_pow_one_twentieth,
   fun hK1 hK2 hS => let r := subquadratic_zero_fiber_cycle_count hK1 hK2 hS; ⟨r.2.1, r.2.2⟩,
   ⟨wave32a_honest_wall.1.1, wave32a_honest_wall.1.2.1, wave32a_honest_wall.1.2.2.1,
    wave32a_honest_wall.1.2.2.2.1, wave32a_honest_wall.2.2.1, wave32a_honest_wall.2.2.2.1⟩⟩

end Pillar2SubquadraticResidues

end Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles

#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.equal_factor_two_three_separation
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.factor_card_eq_period_of_small_span
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.factor_card_le_discrepancy_lifts
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.bounded_ratio_denom_lower_bound_windows
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.bounded_ratio_denom_lower_bound_all_height
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.nontrivial_cycle_height_ratio_gt_28_below_10_3500
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.nontrivial_cycle_height_ratio_gt_223_all_height
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.periodic_odd_count_recurrence
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.tilted_binom_tail_bound
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.periodic_gap_sum_pow_one_twentieth
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.subquadratic_zero_fiber_cycle_count
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.wave32a_honest_wall
#print axioms Collatz.Wave32.TernaryBlockSeparationAndSubquadraticCycles.wave32a_master
