import Collatz.Wave24.UniversalPeriodicSubwordExclusions
import Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
import Collatz.Wave23.TwoWindowAndDiscrepancyExclusions
import Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal
import Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum
import Collatz.Wave23.HammingWeightStoppingAndBranching
import Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
import Collatz.Wave17.Wave17RedTeam
import Collatz.Theory.SharpPadicBakerAndWieferich
import Collatz.Theory.SharperZeroEstimateAndFeldman

/-!
# Wave 25R — Adversarial Red-Team Audit of Waves 20B, 21–24 & Theories T18–T21

This module performs a rigorous, adversarial red-team audit of the major developments
since Wave 20C (Waves `20B`, `21A–21E`, `22A–22D`, `23A–23D`, `24A–24D`, and Theories
`T18–T21`), proving exact soundness, reach, Shannon-entropy, and control-map separation
theorems directly in Lean 4 without modifying any existing file:

1. **Section 1 (Audit #1A — Frozen `Collatz.iter` Soundness & Genuine Anchoring):**
   Verifies that `CircuitPath` genuinely bridges bi-directionally to frozen `Collatz.iter`
   (`CircuitPath.iter_eq` and `periodic_circuit_decomposition`), upgrades the
   `rintro ⟨hp, -⟩` anchoring statements of Waves 24A/24B/24D to a direct periodic-orbit
   exclusion on frozen `Collatz.iter`, and checks concrete non-vacuous witnesses.
2. **Section 2 (Audit #1B — Exact Shannon-Entropy Gap, Wave 24D Entropy Inversion &
   Typical-Word Subword-Avoidance Union Bound / Test 14):**
   - Proves the exact pure-`ℕ` binomial ratio theorem `choose_exponential_gap_master`,
     establishing that EVERY linear-density fixed-tail exclusion (`Wave 24B` unrestricted
     at `69.5%`, `Wave 24D` unrestricted `v_2 = 2, 3, 4` at `77.3%–87.2%`, and ALL `FlatWord`s
     combined) covers an **exponentially vanishing fraction** `≤ 2^{-c K}` of all
     `Nat.choose (S - 2) (K - 1)` parity words!
   - Certifies the **Wave 24D Entropy Inversion**: as `f` grows in `p = [⟨1, f⟩]^L`, the
     "unrestricted odd-step percentage" rises toward `100%` while the actual word-count
     cardinality strictly collapses!
   - Proves the exact cyclic-slice fiber bijection and finite union bound
     `union_bound_subword_avoidance` / `wave25r_typical_word_avoids_subwords`: whenever
     `K * F.card < 2 ^ (L - 1)`, strictly more than half of all `2 ^ K` binary words avoid
     `F` at every cyclic position — and proves the **asymptotic `K^2` overshoot theorem**
     (`wave25r_wave24d_asymptotic_k2_overshoot`) showing Wave 24D's `O(log K)` bounded-discrepancy
     threshold ALWAYS forces `10 * K < 2 ^ (L * K(p))` for every `K ≥ 1`!
3. **Section 3 (Audit #2A — Wave 24C `c_∞` Necessity vs Slow Sub-Harmonic Divergence):**
   Proves `slow_divergence_has_infinite_c_infty` on the explicit odd sequence `x_K = 2K + 1`
   (`x_K → ∞`, `∑ 1/x_K = ∞`, Euler product `→ ∞`), contrasting Wave 24C Pillar 2 (which
   requires `c_∞ < ∞`) with Wave 24C Pillar 3 (`divergent_syracuse_limsup_le_log2_3`, which
   is completely unconditional).
4. **Section 4 (Audit #2B — Wave 22B MSB-Carry Density Audit):**
   Certifies exact MSB-carry densities on `3n - 1`'s `5`-cycle (`1/2 = 50% < 31/53`),
   `3n - 1`'s `17`-cycle (`4/7 = 57.14% < 31/53`), `5n + 1`'s `13`- and `17`-cycles (`1/3`),
   proves exact `M = S - K` conservation on `3n - 1` cycles (showing `31 K < 53 M` separates
   `3n + 1` from `3n - 1` strictly via `3^K < 2^S` vs `2^S < 3^K`), and exhibits the coprime
   `3n + 5` cycle through `19` (`K = 3, S = 5, M = 2`, `66.67% > 31/53`, all `oddCarry ≥ 3`,
   `115 K < 53 · totalOddCarry`) satisfying every quantitative Wave 22B carry inequality.
5. **Section 5 (Audit #2C — Theory T21 `P⁺(D) ≥ 4001` & Theory T18 `1.98M n^2 H`):**
   Proves T21's `p`-adic Baker sign-symmetry on `|3^K - 2^S|`, certifies explicit prime factors
   `≥ 4001` already dividing `D(q_5)`, `D(q_7)`, `D(q_13)`, and `D(q_19)`, proves that T21's
   pure-Diophantine `P⁺(D) ≥ 4001` already holds for ALL `K ≥ 190,537` without using the cycle
   equation (eliminating zero live signatures), and packages T18's `2^35` bit-loss gap above `71`.
6. **Section 6 (Audit #2D — Formal 7-Track Pruned-Dead-Ends Certificate & Tests 14–15):**
   Seals all 7 pruned incremental tracks in `wave25r_pruned_dead_ends_sealed` and formalizes
   the two new Red-Team Acceptance Gates (`wave25r_tests_14_and_15_frontier_gate`).
-/

namespace Collatz.Wave25R

open Collatz
open Collatz.Theory
open Collatz.Wave3.TwoSidedCycles
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.SharpPadicBakerAndWieferich
open Collatz.Theory.SharperZeroEstimateAndFeldman
open Collatz.Wave14A
open Collatz.Wave15D
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave17F
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave20.SyracusePushforwardAndSpectralGap
open Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
open Collatz.Wave22.KrasikovThirteenAndComparativeLP
open Collatz.Wave23.TwoWindowAndDiscrepancyExclusions
open Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal
open Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum
open Collatz.Wave23.HammingWeightStoppingAndBranching
open Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions
open Collatz.Wave24.NonFlatSBDescentAndGeneralCycles
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave24.UniversalPeriodicSubwordExclusions
open Filter Topology

/-! ## Section 1: Audit #1A — Frozen `Collatz.iter` Soundness & Genuine Anchoring -/

section Audit1AFrozenIter

/-- Concrete single-circuit fit: `⟨1, 1⟩` maps `1` to `1` in `3` Collatz steps. -/
private lemma circuitFits_one_one_one : Circuit.Fits ⟨1, 1⟩ 1 1 :=
  ⟨1, by decide, by decide, by decide, by decide, by decide⟩

private lemma circuitPath_one_one_one : CircuitPath 1 [⟨1, 1⟩] 1 :=
  CircuitPath.cons circuitFits_one_one_one (CircuitPath.nil 1)

private lemma circuitPath_wordPow_one_one (r : ℕ) :
    CircuitPath 1 (wordPow [⟨1, 1⟩] r) 1 := by
  induction r with
  | zero => exact CircuitPath.nil 1
  | succ k ih => exact CircuitPath.cons circuitFits_one_one_one ih

private lemma circuitTicks_wordPow_one_one (r : ℕ) :
    circuitTicks (wordPow [⟨1, 1⟩] r) = 3 * r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    change circuitTicks (⟨1, 1⟩ :: wordPow [⟨1, 1⟩] k) = 3 * (k + 1)
    simp only [circuitTicks, ih]
    omega

/-- **Audit #1A.1 — Genuine Bi-Directional `CircuitPath ↔ Collatz.iter` Bridge + Non-Vacuous Witness:**
Confirms that `CircuitPath` is genuinely coupled in BOTH directions to frozen `Collatz.iter`:
1. Forward: every `CircuitPath x w x` satisfies `Collatz.iter (circuitTicks w) x = x`;
2. Backward: every positive periodic orbit `Collatz.iter p n = n` (`0 < n, 0 < p`) admits a
   minimal-valley `CircuitPath v (c :: cs) v` with `circuitTicks (c :: cs) = p` and `v = iter i n`;
3. Concrete frozen-`iter` witness: for every `r ≥ 1`, `wordPow [⟨1, 1⟩] r` satisfies BOTH
   `CircuitPath 1 (wordPow [⟨1, 1⟩] r) 1` and `Collatz.iter (3 * r) 1 = 1`. -/
theorem circuitPath_iff_frozen_iter_bridge :
    (∀ (x : ℕ) (w : List Circuit), CircuitPath x w x →
      Collatz.iter (circuitTicks w) x = x) ∧
    (∀ (n p : ℕ), 0 < n → 0 < p → Collatz.iter p n = n →
      ∃ i v c cs, i < p ∧ v = Collatz.iter i n ∧ (∀ j, v ≤ Collatz.iter j n) ∧
        CircuitPath v (c :: cs) v ∧ circuitTicks (c :: cs) = p) ∧
    (∀ r : ℕ, 1 ≤ r →
      CircuitPath 1 (wordPow [⟨1, 1⟩] r) 1 ∧
      circuitTicks (wordPow [⟨1, 1⟩] r) = 3 * r ∧
      Collatz.iter (3 * r) 1 = 1) := by
  refine ⟨fun x w hp => hp.iter_eq, ?_, ?_⟩
  · intro n p hn hp hret
    obtain ⟨i, v, c, cs, hi, hv, hmin, _, hpath, hticks⟩ :=
      periodic_circuit_decomposition hn hp hret
    exact ⟨i, v, c, cs, hi, hv, hmin, hpath, hticks⟩
  · intro r _
    have hp := circuitPath_wordPow_one_one r
    have ht := circuitTicks_wordPow_one_one r
    have hit := hp.iter_eq
    rw [ht] at hit
    exact ⟨hp, ht, hit⟩

/-- **Audit #1A.2 — Strengthened Frozen-`Collatz.iter` Anchoring Across All 9 Wave 24A/24B/24D Classes:**
Red-Team observation: `wave24a_classes_anchored_to_frozen_iter`, `wave24b_classes_anchored_to_frozen_iter`,
and `wave24d_classes_anchored_to_frozen_iter` prove `¬ (CircuitPath x w' x ∧ Collatz.iter ... = x)`
by discarding the `Collatz.iter` conjunct (`rintro ⟨hp, -⟩`). This theorem verifies that their
exclusions are nevertheless 100% **sound and genuinely anchored to frozen `Collatz.iter`**:
for ANY word `w` in any of the 9 Wave 24A/24B/24D classes, ANY cyclic rotation `w = a' ++ b'`,
and ANY power `r ≥ 1`, NO periodic orbit of frozen `Collatz.iter` can realize `wordPow (b' ++ a') r`
(even dropping the redundant `Collatz.iter` conjunct, and conversely `CircuitPath` implies `Collatz.iter`). -/
theorem wave24a_24b_24d_genuine_frozen_iter_exclusion {r x : ℕ} {w a' b' : List Circuit}
    (hcl :
      (DescentB1Class w ∨ DescentFlatClass w ∨ CompositeMultipleClass w) ∨
      (T13FlatB1Class w ∨ NonFlatBoundedDiscClass w ∨ NonFlatUnrestrictedClass w) ∨
      (UniversalUnrestrictedPeriodicClass w ∨ UniversalUnrestrictedRisingRunClass w ∨
        UniversalBoundedDiscPeriodicClass w))
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x ∧
    ¬ (CircuitPath x (wordPow (b' ++ a') r) x ∧
        Collatz.iter (circuitTicks (wordPow (b' ++ a') r)) x = x) := by
  have hno_conj : ¬ (CircuitPath x (wordPow (b' ++ a') r) x ∧
      Collatz.iter (circuitTicks (wordPow (b' ++ a') r)) x = x) := by
    rcases hcl with h24a | h24b | h24d
    · exact wave24a_classes_anchored_to_frozen_iter h24a hrot hr
    · exact wave24b_classes_anchored_to_frozen_iter h24b hrot hr
    · exact wave24d_classes_anchored_to_frozen_iter h24d hrot hr
  have hno_path : ¬ CircuitPath x (wordPow (b' ++ a') r) x := fun hp =>
    hno_conj ⟨hp, hp.iter_eq⟩
  exact ⟨hno_path, hno_conj⟩

/-- **Audit #1A.3 — Concrete Non-Vacuity & Zero-Floor Separation Witnesses on Frozen `Collatz.iter`:**
1. The trivial cycle `[⟨1, 1⟩]` executes `Collatz.iter 3 1 = 1` and `CircuitPath 1 [⟨1, 1⟩] 1`,
   confirming why Wave 24D's contracting `v_2 = 2` branch requires `x ≠ 1` (or a non-`⟨1, 1⟩` circuit);
2. Wave 24D's expanding block `block23 = [⟨2, 1⟩]` has `cutDenZ = -1 < 0 < 5 = circuitOffset`
   (refuting `CircuitPath` with ZERO `x_min` floor) while `3n - 1` genuinely cycles on `5`
   (`iterMinus 5 5 = 5`);
3. Wave 24D's strictly contracting `v_2 = 3` block `[⟨1, 2⟩]` has `circuitOffset = 1 < 5 = cutDenZ`
   (refuting `CircuitPath` with ZERO `x_min` floor, excluding even `x = 1`). -/
theorem wave24_concrete_frozen_iter_witnesses :
    (Collatz.iter 3 1 = 1 ∧ CircuitPath 1 [⟨1, 1⟩] 1) ∧
    (cutDenZ block23 = -1 ∧ circuitOffset block23 = 5 ∧
      Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 5 5 = 5) ∧
    (cutDenZ [⟨1, 2⟩] = 5 ∧ circuitOffset [⟨1, 2⟩] = 1 ∧
      (circuitOffset [⟨1, 2⟩] : ℤ) < cutDenZ [⟨1, 2⟩]) := by
  refine ⟨⟨by decide, circuitPath_one_one_one⟩, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide⟩

end Audit1AFrozenIter

/-! ## Section 2: Audit #1B — Exact Shannon-Entropy Gap, Entropy Inversion & Subword-Avoidance Union Bound (Test 14!) -/

section Audit1BEntropyAndUnionBound

/-! ### 2.1 Pure-`ℕ` Exact Binomial Exponential-Gap Engine (Zero Stirling, All `K`!) -/

private lemma choose_succ_left_mul_sub (m k : ℕ) (hk : k ≤ m) :
    (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
  have hsym1 : Nat.choose (m + 1) k = Nat.choose (m + 1) (m + 1 - k) :=
    (Nat.choose_symm (by omega)).symm
  have hsym2 : Nat.choose m k = Nat.choose m (m - k) :=
    (Nat.choose_symm hk).symm
  have hsub : m + 1 - k = (m - k) + 1 := by omega
  rw [hsym1, hsym2, hsub]
  have hrec := Nat.add_one_mul_choose_eq m (m - k)
  linarith

private lemma choose_add_left_ratio_bound (n k d : ℕ) (hk : k ≤ n) (hn1 : 1 ≤ n) :
    (n + d) ^ d * Nat.choose n k ≤ (n + d - k) ^ d * Nat.choose (n + d) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd_pos : 0 < (n + d) ^ d := Nat.pow_pos (by omega)
    have hcross : (n + d - k) * (n + d + 1) ≤ (n + d + 1 - k) * (n + d) := by
      have h1 : n + d + 1 - k = (n + d - k) + 1 := by omega
      have hle : n + d - k ≤ n + d := Nat.sub_le _ _
      rw [h1]
      nlinarith
    have hpow : (n + d - k) ^ d * (n + d + 1) ^ d ≤ (n + d + 1 - k) ^ d * (n + d) ^ d := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hcross d
    have hstep1 : (n + d) ^ d * ((n + d + 1) ^ d * Nat.choose n k) ≤
        (n + d) ^ d * ((n + d + 1 - k) ^ d * Nat.choose (n + d) k) := by
      calc (n + d) ^ d * ((n + d + 1) ^ d * Nat.choose n k)
          = (n + d + 1) ^ d * ((n + d) ^ d * Nat.choose n k) := by ring
        _ ≤ (n + d + 1) ^ d * ((n + d - k) ^ d * Nat.choose (n + d) k) :=
            Nat.mul_le_mul_left _ ih
        _ = ((n + d - k) ^ d * (n + d + 1) ^ d) * Nat.choose (n + d) k := by ring
        _ ≤ ((n + d + 1 - k) ^ d * (n + d) ^ d) * Nat.choose (n + d) k :=
            Nat.mul_le_mul_right _ hpow
        _ = (n + d) ^ d * ((n + d + 1 - k) ^ d * Nat.choose (n + d) k) := by ring
    have hmid : (n + d + 1) ^ d * Nat.choose n k ≤
        (n + d + 1 - k) ^ d * Nat.choose (n + d) k :=
      Nat.le_of_mul_le_mul_left hstep1 hnd_pos
    have hmul := Nat.mul_le_mul_left (n + d + 1) hmid
    have hrec := choose_succ_left_mul_sub (n + d) k (by omega)
    have hLHS : (n + (d + 1)) ^ (d + 1) * Nat.choose n k =
        (n + d + 1) * ((n + d + 1) ^ d * Nat.choose n k) := by
      rw [show n + (d + 1) = n + d + 1 by omega, pow_succ]; ring
    have hRHS : (n + (d + 1) - k) ^ (d + 1) * Nat.choose (n + (d + 1)) k =
        (n + d + 1) * ((n + d + 1 - k) ^ d * Nat.choose (n + d) k) := by
      rw [show n + (d + 1) = n + d + 1 by omega, pow_succ]
      calc (n + d + 1 - k) ^ d * (n + d + 1 - k) * Nat.choose (n + d + 1) k
          = (n + d + 1 - k) ^ d * ((n + d + 1 - k) * Nat.choose (n + d + 1) k) := by ring
        _ = (n + d + 1 - k) ^ d * ((n + d + 1) * Nat.choose (n + d) k) := by rw [hrec]
        _ = (n + d + 1) * ((n + d + 1 - k) ^ d * Nat.choose (n + d) k) := by ring
    rw [hLHS, hRHS]
    exact hmul

private lemma choose_add_both_ratio_bound (n k d : ℕ) (hk : k ≤ n) (hn1 : 1 ≤ n) :
    (n + d) ^ d * Nat.choose n k ≤ (k + d) ^ d * Nat.choose (n + d) (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd_pos : 0 < (n + d) ^ d := Nat.pow_pos (by omega)
    have hcross : (k + d) * (n + d + 1) ≤ (k + d + 1) * (n + d) := by nlinarith
    have hpow : (k + d) ^ d * (n + d + 1) ^ d ≤ (k + d + 1) ^ d * (n + d) ^ d := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hcross d
    have hstep1 : (n + d) ^ d * ((n + d + 1) ^ d * Nat.choose n k) ≤
        (n + d) ^ d * ((k + d + 1) ^ d * Nat.choose (n + d) (k + d)) := by
      calc (n + d) ^ d * ((n + d + 1) ^ d * Nat.choose n k)
          = (n + d + 1) ^ d * ((n + d) ^ d * Nat.choose n k) := by ring
        _ ≤ (n + d + 1) ^ d * ((k + d) ^ d * Nat.choose (n + d) (k + d)) :=
            Nat.mul_le_mul_left _ ih
        _ = ((k + d) ^ d * (n + d + 1) ^ d) * Nat.choose (n + d) (k + d) := by ring
        _ ≤ ((k + d + 1) ^ d * (n + d) ^ d) * Nat.choose (n + d) (k + d) :=
            Nat.mul_le_mul_right _ hpow
        _ = (n + d) ^ d * ((k + d + 1) ^ d * Nat.choose (n + d) (k + d)) := by ring
    have hmid : (n + d + 1) ^ d * Nat.choose n k ≤
        (k + d + 1) ^ d * Nat.choose (n + d) (k + d) :=
      Nat.le_of_mul_le_mul_left hstep1 hnd_pos
    have hmul := Nat.mul_le_mul_left (n + d + 1) hmid
    have hrec := Nat.add_one_mul_choose_eq (n + d) (k + d)
    have hLHS : (n + (d + 1)) ^ (d + 1) * Nat.choose n k =
        (n + d + 1) * ((n + d + 1) ^ d * Nat.choose n k) := by
      rw [show n + (d + 1) = n + d + 1 by omega, pow_succ]; ring
    have hRHS : (k + (d + 1)) ^ (d + 1) * Nat.choose (n + (d + 1)) (k + (d + 1)) =
        (n + d + 1) * ((k + d + 1) ^ d * Nat.choose (n + d) (k + d)) := by
      rw [show n + (d + 1) = n + d + 1 by omega, show k + (d + 1) = k + d + 1 by omega, pow_succ]
      calc (k + d + 1) ^ d * (k + d + 1) * Nat.choose (n + d + 1) (k + d + 1)
          = (k + d + 1) ^ d * (Nat.choose (n + d + 1) (k + d + 1) * (k + d + 1)) := by ring
        _ = (k + d + 1) ^ d * ((n + d + 1) * Nat.choose (n + d) (k + d)) := by rw [← hrec]
        _ = (n + d + 1) * ((k + d + 1) ^ d * Nat.choose (n + d) (k + d)) := by ring
    rw [hLHS, hRHS]
    exact hmul

/-- **Exact Pure-`ℕ` Binomial Exponential-Gap Master Theorem (`choose_exponential_gap_master`):**
For EVERY `N, K, dn, dk : ℕ` with `dk ≤ dn`, `dn < N`, `dk ≤ K`, and `K - dk ≤ N - dn`
(zero Stirling approximation, zero floating point, exact for ALL `N, K`):
`((N - dk) ^ (dn - dk)) * (N ^ dk) * Nat.choose (N - dn) (K - dk) ≤
  ((N - K) ^ (dn - dk)) * (K ^ dk) * Nat.choose N K`.
When `N ≈ 1.585 K`, every fixed subword removing `(dk, dn)` shrinks the word space by at least
`(N / K)^dk · ((N - dk) / (N - K))^(dn - dk)` — an exponentially vanishing fraction `≤ 2^(-c K)`
whenever `dk` or `dn` is linear in `K`. -/
theorem choose_exponential_gap_master (N K dn dk : ℕ)
    (hdk_dn : dk ≤ dn) (hdn_N : dn < N) (hdk_K : dk ≤ K) (hsub : K - dk ≤ N - dn) :
    (N - dk) ^ (dn - dk) * N ^ dk * Nat.choose (N - dn) (K - dk) ≤
      (N - K) ^ (dn - dk) * K ^ dk * Nat.choose N K := by
  set n := N - dn
  set k := K - dk
  set d₀ := dn - dk
  have hn1 : 1 ≤ n := by omega
  have hnd0 : n + d₀ = N - dk := by omega
  have hnd0_sub : n + d₀ - k = N - K := by omega
  have hN_eq : (n + d₀) + dk = N := by omega
  have hK_eq : k + dk = K := by omega
  have h1 := choose_add_left_ratio_bound n k d₀ hsub hn1
  have h2 := choose_add_both_ratio_bound (n + d₀) k dk (by omega) (by omega)
  rw [hnd0_sub, hnd0] at h1
  rw [hN_eq, hK_eq] at h2
  have hmul1 := Nat.mul_le_mul_right (N ^ dk) h1
  have hmul2 := Nat.mul_le_mul_left ((N - K) ^ d₀) h2
  calc (N - dk) ^ d₀ * N ^ dk * Nat.choose n k
      = (N - dk) ^ d₀ * Nat.choose n k * N ^ dk := by ring
    _ ≤ (N - K) ^ d₀ * Nat.choose (N - dk) k * N ^ dk := hmul1
    _ = (N - K) ^ d₀ * (N ^ dk * Nat.choose (n + d₀) k) := by rw [hnd0]; ring
    _ ≤ (N - K) ^ d₀ * (K ^ dk * Nat.choose N K) := hmul2
    _ = (N - K) ^ d₀ * K ^ dk * Nat.choose N K := by ring

/-- **Audit #1B.1 (`wave25r_subword_entropy_gap`) — Exponential Sparsity of Wave 24A/24B/24D
Fixed-Tail & Flat-Word Classes Across ALL Corridor Signatures `(K, S)`:**
For EVERY Collatz corridor signature `(K, S)` with `1000 ≤ K`, `158 * K ≤ 100 * S`, and
`100 * S ≤ 159 * K` (which holds unconditionally for every nontrivial cycle `K ≥ 190,537`):
1. **Wave 24B unrestricted (`30%` fixed Christoffel tail, `dk ≤ 35*K/100`, `dn ≤ K/2`):**
   `Nat.choose (S - 2 - dn) (K - 1 - dk)` is exponentially smaller than the full parity-word space
   `Nat.choose (S - 2) (K - 1)` by at least **`(3/2)^{dk} · 2^{dn - dk}`**;
2. **Wave 24D unrestricted `v_2 = 2` (`L` copies of `[⟨1, 1⟩]`, `L ≤ 23*K/100`):**
   `Nat.choose (S - 2 - 2*L) (K - 1 - L)` is exponentially smaller than `Nat.choose (S - 2) (K - 1)`
   by at least **`3 ^ L`** (so for `L ≥ 226*K/1000`, ratio `≤ 3^{-0.226 K} < 2^{-0.358 K} → 0`!);
3. **Exact Finite Certificate & Wave 24D Entropy Inversion at `(K, S) = (100, 159)`:**
   - **Entropy Inversion:** `C(v_2 = 4) < C(v_2 = 3) < C(v_2 = 2) < C(24B 70%)` even though
     their nominal "free odd-step percentages" go in the EXACT OPPOSITE order `87% > 83% > 77% > 70%`!
   - Even after multiplying by all `K = 100` cyclic positions, Wave 24B (`70%` free) is `< 2^{-37}`,
     Wave 24D `v_2 = 2` (`77%` free) is `< 2^{-42}`, `v_2 = 3` (`83%` free) is `< 2^{-60}`,
     `v_2 = 4` (`87%` free) is `< 2^{-70}`, and ALL `FlatWord`s combined are `< 2^{-96}` of
     `Nat.choose 157 99`! -/
theorem wave25r_subword_entropy_gap :
    (∀ K S dn dk : ℕ, 1000 ≤ K → 158 * K ≤ 100 * S → 100 * S ≤ 159 * K →
      dk ≤ dn → dn ≤ K / 2 → dk ≤ 35 * K / 100 → K - 1 - dk ≤ S - 2 - dn →
      3 ^ dk * 2 ^ (dn - dk) * Nat.choose (S - 2 - dn) (K - 1 - dk) ≤
        2 ^ dk * Nat.choose (S - 2) (K - 1)) ∧
    (∀ K S L : ℕ, 1000 ≤ K → 158 * K ≤ 100 * S → 100 * S ≤ 159 * K →
      L ≤ 23 * K / 100 →
      3 ^ L * Nat.choose (S - 2 - 2 * L) (K - 1 - L) ≤ Nat.choose (S - 2) (K - 1)) ∧
    (100 * Nat.choose 105 86 < 100 * Nat.choose 106 82 ∧
      100 * Nat.choose 106 82 < 100 * Nat.choose 111 76 ∧
      100 * Nat.choose 111 76 < 100 * Nat.choose 110 69 ∧
      100 * Nat.choose 110 69 * 2 ^ 37 < Nat.choose 157 99 ∧
      100 * Nat.choose 111 76 * 2 ^ 42 < Nat.choose 157 99 ∧
      100 * Nat.choose 106 82 * 2 ^ 60 < Nat.choose 157 99 ∧
      100 * Nat.choose 105 86 * 2 ^ 70 < Nat.choose 157 99 ∧
      Nat.choose 59 18 * 2 ^ 96 < Nat.choose 157 99) := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · intro K S dn dk hK hlo hhi hdk_dn hdn_half hdk_cap hsub
    have hm := choose_exponential_gap_master (S - 2) (K - 1) dn dk hdk_dn (by omega) (by omega) hsub
    have h1 : 3 * (K - 1) ≤ 2 * (S - 2) := by omega
    have h2 : 2 * (S - 2 - (K - 1)) ≤ S - 2 - dk := by omega
    have hp1 : 3 ^ dk * (K - 1) ^ dk ≤ 2 ^ dk * (S - 2) ^ dk := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left h1 dk
    have hp2 : 2 ^ (dn - dk) * (S - 2 - (K - 1)) ^ (dn - dk) ≤ (S - 2 - dk) ^ (dn - dk) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h2 (dn - dk)
    have hpos : 0 < (S - 2 - (K - 1)) ^ (dn - dk) * (K - 1) ^ dk :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hbig : ((S - 2 - (K - 1)) ^ (dn - dk) * (K - 1) ^ dk) *
        (3 ^ dk * 2 ^ (dn - dk) * Nat.choose (S - 2 - dn) (K - 1 - dk)) ≤
        ((S - 2 - (K - 1)) ^ (dn - dk) * (K - 1) ^ dk) *
        (2 ^ dk * Nat.choose (S - 2) (K - 1)) := by
      calc ((S - 2 - (K - 1)) ^ (dn - dk) * (K - 1) ^ dk) *
            (3 ^ dk * 2 ^ (dn - dk) * Nat.choose (S - 2 - dn) (K - 1 - dk))
          = (2 ^ (dn - dk) * (S - 2 - (K - 1)) ^ (dn - dk)) *
              (3 ^ dk * (K - 1) ^ dk) * Nat.choose (S - 2 - dn) (K - 1 - dk) := by ring
        _ ≤ (S - 2 - dk) ^ (dn - dk) * (2 ^ dk * (S - 2) ^ dk) *
              Nat.choose (S - 2 - dn) (K - 1 - dk) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul hp2 hp1
        _ = 2 ^ dk * ((S - 2 - dk) ^ (dn - dk) * (S - 2) ^ dk *
              Nat.choose (S - 2 - dn) (K - 1 - dk)) := by ring
        _ ≤ 2 ^ dk * ((S - 2 - (K - 1)) ^ (dn - dk) * (K - 1) ^ dk *
              Nat.choose (S - 2) (K - 1)) := Nat.mul_le_mul_left _ hm
        _ = ((S - 2 - (K - 1)) ^ (dn - dk) * (K - 1) ^ dk) *
              (2 ^ dk * Nat.choose (S - 2) (K - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hbig hpos
  · intro K S L hK hlo hhi hL
    have hm := choose_exponential_gap_master (S - 2) (K - 1) (2 * L) L (by omega) (by omega)
      (by omega) (by omega)
    rw [show 2 * L - L = L by omega] at hm
    have hprod : 3 * ((S - 2 - (K - 1)) * (K - 1)) ≤ (S - 2 - L) * (S - 2) := by
      have h1 : 158 * K ≤ 100 * (S - 2) + 200 := by omega
      have h2 : 135 * K ≤ 100 * (S - 2 - L) + 200 := by omega
      have h3 : 100 * (S - 2 - (K - 1)) ≤ 59 * K := by omega
      have h4 : 100 * (K - 1) ≤ 100 * K := by omega
      nlinarith
    have hp : 3 ^ L * ((S - 2 - (K - 1)) ^ L * (K - 1) ^ L) ≤
        (S - 2 - L) ^ L * (S - 2) ^ L := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hprod L
    have hpos : 0 < (S - 2 - (K - 1)) ^ L * (K - 1) ^ L :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hbig : ((S - 2 - (K - 1)) ^ L * (K - 1) ^ L) *
        (3 ^ L * Nat.choose (S - 2 - 2 * L) (K - 1 - L)) ≤
        ((S - 2 - (K - 1)) ^ L * (K - 1) ^ L) * Nat.choose (S - 2) (K - 1) := by
      calc ((S - 2 - (K - 1)) ^ L * (K - 1) ^ L) *
            (3 ^ L * Nat.choose (S - 2 - 2 * L) (K - 1 - L))
          = (3 ^ L * ((S - 2 - (K - 1)) ^ L * (K - 1) ^ L)) *
              Nat.choose (S - 2 - 2 * L) (K - 1 - L) := by ring
        _ ≤ ((S - 2 - L) ^ L * (S - 2) ^ L) * Nat.choose (S - 2 - 2 * L) (K - 1 - L) :=
            Nat.mul_le_mul_right _ hp
        _ ≤ (S - 2 - (K - 1)) ^ L * (K - 1) ^ L * Nat.choose (S - 2) (K - 1) := hm
    exact Nat.le_of_mul_le_mul_left hbig hpos

/-! ### 2.2 Exact Cyclic-Slice Union Bound (`union_bound_subword_avoidance` — Test 14!) -/

/-- Cyclic length-`L` subword of `w : Fin K → Bool` starting at position `i : Fin K`. -/
def cyclicSlice (K L : ℕ) (hK : 0 < K) (w : Fin K → Bool) (i : Fin K) : Fin L → Bool :=
  fun j => w ⟨(i.1 + j.1) % K, Nat.mod_lt _ hK⟩

/-- Set of all binary words `w : Fin K → Bool` containing at least one forbidden subword
from `F` at some cyclic position `i : Fin K`. -/
def hitsSubwordFamily (K L : ℕ) (hK : 0 < K) (F : Finset (Fin L → Bool)) :
    Finset (Fin K → Bool) :=
  Finset.univ.filter (fun w => ∃ i : Fin K, cyclicSlice K L hK w i ∈ F)

/-- Set of all binary words `w : Fin K → Bool` avoiding EVERY forbidden subword in `F`
at EVERY cyclic position `i : Fin K`. -/
def avoidsSubwordFamily (K L : ℕ) (hK : 0 < K) (F : Finset (Fin L → Bool)) :
    Finset (Fin K → Bool) :=
  Finset.univ.filter (fun w => ∀ i : Fin K, cyclicSlice K L hK w i ∉ F)

private def cyclicShiftEquiv (K : ℕ) (hK : 0 < K) (i : Fin K) : Fin K ≃ Fin K where
  toFun j := ⟨(i.1 + j.1) % K, Nat.mod_lt _ hK⟩
  invFun k := ⟨(k.1 + K - i.1) % K, Nat.mod_lt _ hK⟩
  left_inv j := by
    ext
    dsimp only
    have hi : i.1 < K := i.2
    have hj : j.1 < K := j.2
    by_cases h : i.1 + j.1 < K
    · rw [Nat.mod_eq_of_lt h, show i.1 + j.1 + K - i.1 = j.1 + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hsub : (i.1 + j.1) % K = i.1 + j.1 - K := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub, show i.1 + j.1 - K + K - i.1 = j.1 by omega, Nat.mod_eq_of_lt hj]
  right_inv k := by
    ext
    dsimp only
    have hi : i.1 < K := i.2
    have hk : k.1 < K := k.2
    by_cases h : i.1 ≤ k.1
    · have hsub : (k.1 + K - i.1) % K = k.1 - i.1 := by
        rw [show k.1 + K - i.1 = (k.1 - i.1) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show i.1 + (k.1 - i.1) = k.1 by omega, Nat.mod_eq_of_lt hk]
    · have hlt : k.1 + K - i.1 < K := by omega
      rw [Nat.mod_eq_of_lt hlt, show i.1 + (k.1 + K - i.1) = k.1 + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private def splitWordEquiv (K L : ℕ) (hLK : L ≤ K) :
    (Fin K → Bool) ≃ (Fin L → Bool) × (Fin (K - L) → Bool) where
  toFun w := (fun j => w ⟨j.1, by omega⟩, fun j => w ⟨L + j.1, by omega⟩)
  invFun pq k := if h : k.1 < L then pq.1 ⟨k.1, h⟩ else pq.2 ⟨k.1 - L, by omega⟩
  left_inv w := by
    funext k
    by_cases h : k.1 < L
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    ext j
    · simp [j.2]
    · have hnot : ¬ (L + j.1 < L) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

/-- Exact fiber cardinality: for every cyclic position `i : Fin K` and every length-`L` pattern
`p : Fin L → Bool` (`L ≤ K`), exactly `2 ^ (K - L)` words in `Fin K → Bool` match `p` at `i`. -/
theorem cyclicSlice_fiber_card (K L : ℕ) (hK : 0 < K) (hLK : L ≤ K)
    (i : Fin K) (p : Fin L → Bool) :
    (Finset.univ.filter (fun w : Fin K → Bool => cyclicSlice K L hK w i = p)).card =
      2 ^ (K - L) := by
  let eShift : (Fin K → Bool) ≃ (Fin K → Bool) :=
    Equiv.arrowCongr (cyclicShiftEquiv K hK i).symm (Equiv.refl Bool)
  let e : (Fin K → Bool) ≃ (Fin L → Bool) × (Fin (K - L) → Bool) :=
    eShift.trans (splitWordEquiv K L hLK)
  have he1 : ∀ w : Fin K → Bool, (e w).1 = cyclicSlice K L hK w i := by
    intro w; funext j; rfl
  let S_tgt : Finset ((Fin L → Bool) × (Fin (K - L) → Bool)) :=
    Finset.univ.filter (fun pq => pq.1 = p)
  have hcard_eq : (Finset.univ.filter (fun w : Fin K → Bool => cyclicSlice K L hK w i = p)).card =
      S_tgt.card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [S_tgt, Finset.mem_filter, Finset.mem_univ, true_and, he1, hw]
    · intro w1 _ w2 _ h; exact e.injective h
    · intro pq hpq
      simp only [S_tgt, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      refine ⟨e.symm pq, ?_, e.apply_symm_apply pq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← he1, e.apply_symm_apply, hpq]
  rw [hcard_eq]
  have hS_eq : S_tgt = ({p} : Finset (Fin L → Bool)) ×ˢ (Finset.univ : Finset (Fin (K - L) → Bool)) := by
    ext ⟨p', q'⟩
    simp [S_tgt, eq_comm]
  rw [hS_eq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]

/-- **Flagship Test 14 Union Bound (`union_bound_subword_avoidance`):**
For ANY word length `K`, subword length `1 ≤ L ≤ K`, and forbidden subword family
`F : Finset (Fin L → Bool)`:
1. `(hitsSubwordFamily K L hK F).card ≤ K * F.card * 2 ^ (K - L)`;
2. `(hitsSubwordFamily K L hK F).card + (avoidsSubwordFamily K L hK F).card = 2 ^ K`;
3. **Half-space avoidance threshold:** whenever `K * F.card < 2 ^ (L - 1)`, strictly more than
   half of all `2 ^ K` binary words avoid `F` at every cyclic position:
   `2 ^ (K - 1) < (avoidsSubwordFamily K L hK F).card`;
4. **High-probability avoidance (`1 - 1/M`):** for every `M ≥ 1` with `M * K * F.card ≤ 2 ^ L`,
   `(M - 1) * 2 ^ K ≤ M * (avoidsSubwordFamily K L hK F).card`. -/
theorem union_bound_subword_avoidance (K L : ℕ) (hK : 0 < K) (hL : 1 ≤ L) (hLK : L ≤ K)
    (F : Finset (Fin L → Bool)) :
    (hitsSubwordFamily K L hK F).card ≤ K * F.card * 2 ^ (K - L) ∧
    (hitsSubwordFamily K L hK F).card + (avoidsSubwordFamily K L hK F).card = 2 ^ K ∧
    (K * F.card < 2 ^ (L - 1) → 2 ^ (K - 1) < (avoidsSubwordFamily K L hK F).card) ∧
    (∀ M : ℕ, 1 ≤ M → M * K * F.card ≤ 2 ^ L →
      (M - 1) * 2 ^ K ≤ M * (avoidsSubwordFamily K L hK F).card) := by
  have hsub : hitsSubwordFamily K L hK F ⊆
      (Finset.univ : Finset (Fin K)).biUnion (fun i =>
        F.biUnion (fun p => Finset.univ.filter (fun w : Fin K → Bool => cyclicSlice K L hK w i = p))) := by
    intro w hw
    simp only [hitsSubwordFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨i, hi⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨i, cyclicSlice K L hK w i, hi, rfl⟩
  have hhit_le : (hitsSubwordFamily K L hK F).card ≤ K * F.card * 2 ^ (K - L) := by
    calc (hitsSubwordFamily K L hK F).card
        ≤ ((Finset.univ : Finset (Fin K)).biUnion (fun i =>
            F.biUnion (fun p => Finset.univ.filter (fun w : Fin K → Bool => cyclicSlice K L hK w i = p)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin K, (F.biUnion (fun p =>
            Finset.univ.filter (fun w : Fin K → Bool => cyclicSlice K L hK w i = p))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : Fin K, ∑ p ∈ F,
            (Finset.univ.filter (fun w : Fin K → Bool => cyclicSlice K L hK w i = p)).card :=
          Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
      _ = ∑ _i : Fin K, ∑ _p ∈ F, 2 ^ (K - L) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
          exact cyclicSlice_fiber_card K L hK hLK i p
      _ = K * F.card * 2 ^ (K - L) := by
          simp [Finset.sum_const, Fintype.card_fin, Nat.mul_assoc]
  have htot : (hitsSubwordFamily K L hK F).card + (avoidsSubwordFamily K L hK F).card = 2 ^ K := by
    have hdisj : Disjoint (hitsSubwordFamily K L hK F) (avoidsSubwordFamily K L hK F) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [hitsSubwordFamily, avoidsSubwordFamily, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw1 hw2
      rcases hw1 with ⟨i, hi⟩
      exact hw2 i hi
    have hunion : hitsSubwordFamily K L hK F ∪ avoidsSubwordFamily K L hK F = Finset.univ := by
      ext w
      simp only [Finset.mem_union, hitsSubwordFamily, avoidsSubwordFamily, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases h : ∃ i : Fin K, cyclicSlice K L hK w i ∈ F
      · exact Or.inl h
      · exact Or.inr (fun i hi => h ⟨i, hi⟩)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  have hpow_split : 2 ^ L * 2 ^ (K - L) = 2 ^ K := by
    rw [← pow_add, Nat.add_sub_of_le hLK]
  have hhalf : K * F.card < 2 ^ (L - 1) → 2 ^ (K - 1) < (avoidsSubwordFamily K L hK F).card := by
    intro hlt
    have h2 : 2 * (K * F.card) < 2 ^ L := by
      calc 2 * (K * F.card) < 2 * 2 ^ (L - 1) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
        _ = 2 ^ (L - 1 + 1) := by rw [pow_succ]; ring
        _ = 2 ^ L := by rw [Nat.sub_add_cancel hL]
    have hhits_lt : 2 * (hitsSubwordFamily K L hK F).card < 2 ^ K := by
      calc 2 * (hitsSubwordFamily K L hK F).card
          ≤ 2 * (K * F.card * 2 ^ (K - L)) := Nat.mul_le_mul_left 2 hhit_le
        _ = (2 * (K * F.card)) * 2 ^ (K - L) := by ring
        _ < 2 ^ L * 2 ^ (K - L) := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
        _ = 2 ^ K := hpow_split
    have h2K : 2 * 2 ^ (K - 1) = 2 ^ K := by
      calc 2 * 2 ^ (K - 1) = 2 ^ (K - 1 + 1) := by rw [pow_succ]; ring
        _ = 2 ^ K := by rw [Nat.sub_add_cancel hK]
    omega
  have hM : ∀ M : ℕ, 1 ≤ M → M * K * F.card ≤ 2 ^ L →
      (M - 1) * 2 ^ K ≤ M * (avoidsSubwordFamily K L hK F).card := by
    intro M hM1 hMF
    have hMh : M * (hitsSubwordFamily K L hK F).card ≤ 2 ^ K := by
      calc M * (hitsSubwordFamily K L hK F).card
          ≤ M * (K * F.card * 2 ^ (K - L)) := Nat.mul_le_mul_left M hhit_le
        _ = (M * K * F.card) * 2 ^ (K - L) := by ring
        _ ≤ 2 ^ L * 2 ^ (K - L) := Nat.mul_le_mul_right _ hMF
        _ = 2 ^ K := hpow_split
    have hsumM : M * (hitsSubwordFamily K L hK F).card + M * (avoidsSubwordFamily K L hK F).card =
        M * 2 ^ K := by rw [← Nat.mul_add, htot]
    have hsubM : (M - 1) * 2 ^ K + 2 ^ K = M * 2 ^ K := by
      calc (M - 1) * 2 ^ K + 2 ^ K = ((M - 1) + 1) * 2 ^ K := by ring
        _ = M * 2 ^ K := by rw [Nat.sub_add_cancel hM1]
    omega
  exact ⟨hhit_le, htot, hhalf, hM⟩

/-- **Audit #1B.2 (`wave25r_typical_word_avoids_subwords`) — Exact Quantitative Evaluation on
Waves 24B & 24D Flagship `O(log K)` Targets:**
Directly instantiates `union_bound_subword_avoidance` at Wave 24B and Wave 24D's flagship targets,
certifying that strictly more than `99.98%` to `1 - 10^{-180}` of all binary parity words of
length `K` completely avoid the banned subwords at EVERY cyclic position:
1. `q_13` (`K = 190,537`), Wave 24D `block23^15` (`L = 30, |F| = 1`): `≥ 4999 / 5000 = 99.98%` avoid `F`;
2. `q_13` (`K = 190,537`), Wave 24B `Mw` (`L = 143, |F| = 1`): `10^{37} · K < 2^{143}`;
3. `q_23` (`K = 137,528,045,312`), Wave 24D `block23^28` (`L = 56, |F| = 1`): `≥ 499,999 / 500,000 = 99.9998%` avoid `F`;
4. `q_23` (`K = 137,528,045,312`), ALL 8 Wave 24D blocks (`L = 56, |F| = 8`): `≥ 59,999 / 60,000 = 99.9983%` avoid all 8;
5. `q_23` (`K = 137,528,045,312`), Wave 24B `Mw` (`L = 640, |F| = 1`): `10^{180} · K < 2^{640}`. -/
theorem wave25r_typical_word_avoids_subwords :
    (∀ F : Finset (Fin 30 → Bool), F.card = 1 →
      4999 * 2 ^ 190537 ≤ 5000 * (avoidsSubwordFamily 190537 30 (by decide) F).card) ∧
    (10 ^ 37 * 190537 < 2 ^ 143) ∧
    (∀ F : Finset (Fin 56 → Bool), F.card = 1 →
      499999 * 2 ^ 137528045312 ≤
        500000 * (avoidsSubwordFamily 137528045312 56 (by decide) F).card) ∧
    (∀ F : Finset (Fin 56 → Bool), F.card = 8 →
      59999 * 2 ^ 137528045312 ≤
        60000 * (avoidsSubwordFamily 137528045312 56 (by decide) F).card) ∧
    (10 ^ 180 * 137528045312 < 2 ^ 640) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    have h := (union_bound_subword_avoidance 190537 30 (by decide) (by decide) (by decide) F).2.2.2
      5000 (by decide) (by rw [hF]; decide)
    rw [show 5000 - 1 = 4999 by rfl] at h
    exact h
  · calc 10 ^ 37 * 190537
        = (10 ^ 3) ^ 12 * (10 * 190537) := by ring
      _ < (2 ^ 10) ^ 12 * 2 ^ 23 :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) 12) (by decide) (by decide)
      _ = 2 ^ 143 := by rw [← pow_mul, ← pow_add]
  · intro F hF
    have h := (union_bound_subword_avoidance 137528045312 56 (by decide) (by decide) (by decide) F).2.2.2
      500000 (by decide) (by rw [hF]; decide)
    rw [show 500000 - 1 = 499999 by rfl] at h
    exact h
  · intro F hF
    have h := (union_bound_subword_avoidance 137528045312 56 (by decide) (by decide) (by decide) F).2.2.2
      60000 (by decide) (by rw [hF]; decide)
    rw [show 60000 - 1 = 59999 by rfl] at h
    exact h
  · calc 10 ^ 180 * 137528045312
        = (10 ^ 3) ^ 60 * 137528045312 := by ring
      _ < (2 ^ 10) ^ 60 * 2 ^ 40 :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) 60) (by decide) (by decide)
      _ = 2 ^ 640 := by rw [← pow_mul, ← pow_add]

/-- **Audit #1B.3 (`wave25r_wave24d_asymptotic_k2_overshoot`) — Why Wave 24D's `O(log K)` Bans
Asymptotically Miss Typical Words for EVERY `K ≥ 1`:**
In Wave 24D's `UniversalBoundedDiscPeriodicClass`, the T13 criterion
`(82 * K + 1) * (|D(p)| * K + C(p)) * 2 ^ (B + 1) < 3 ^ L` (with `|D(p)| ≥ 1, B ≥ 1`, so
`328 * K ^ 2 < 3 ^ L`) ALWAYS forces **`10 * K < 2 ^ L`** (hence `K < 2 ^ (L - 1)`, failing
Test 14 with `> 90%` avoidance for ALL `K ≥ 1` and `> 99.7%` avoidance for ALL `K ≥ 190,537`!).
Proved in 5 lines of pure `ℕ` arithmetic via `3^3 = 27 < 32 = 2^5` (`(2^L)^5 > (3^L)^3 > (328 K^2)^3`). -/
theorem wave25r_wave24d_asymptotic_k2_overshoot (K L : ℕ) (hK : 1 ≤ K)
    (hth : 328 * K ^ 2 < 3 ^ L) :
    10 * K < 2 ^ L ∧ (190537 ≤ K → 350 * K < 2 ^ L) ∧
    (L ≤ K → ∀ F : Finset (Fin L → Bool), F.card = 1 →
      9 * 2 ^ K ≤ 10 * (avoidsSubwordFamily K L (by omega) F).card) := by
  have hpow5 : (328 * K ^ 2) ^ 3 < (2 ^ L) ^ 5 := by
    calc (328 * K ^ 2) ^ 3 < (3 ^ L) ^ 3 := Nat.pow_lt_pow_left hth (by decide)
      _ = (3 ^ 3) ^ L := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 ^ 5) ^ L := Nat.pow_le_pow_left (by decide) L
      _ = (2 ^ L) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]
  have h10 : 10 * K < 2 ^ L := by
    by_contra hle
    push Not at hle
    have h1 : (2 ^ L) ^ 5 ≤ (10 * K) ^ 5 := Nat.pow_le_pow_left hle 5
    have h2 : (10 * K) ^ 5 ≤ (328 * K ^ 2) ^ 3 := by
      have hK5 : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right hK (by decide)
      calc (10 * K) ^ 5 = 100000 * K ^ 5 := by ring
        _ ≤ 35287552 * K ^ 6 := Nat.mul_le_mul (by decide) hK5
        _ = (328 * K ^ 2) ^ 3 := by ring
    omega
  have h350 : 190537 ≤ K → 350 * K < 2 ^ L := by
    intro hKbig
    by_contra hle
    push Not at hle
    have h1 : (2 ^ L) ^ 5 ≤ (350 * K) ^ 5 := Nat.pow_le_pow_left hle 5
    have h2 : (350 * K) ^ 5 ≤ (328 * K ^ 2) ^ 3 := by
      have hcoeff : 350 ^ 5 ≤ 328 ^ 3 * 190537 := by decide
      have hK6 : 350 ^ 5 * K ^ 5 ≤ 328 ^ 3 * K * K ^ 5 :=
        Nat.mul_le_mul_right _ (le_trans hcoeff (Nat.mul_le_mul_left _ hKbig))
      calc (350 * K) ^ 5 = 350 ^ 5 * K ^ 5 := by ring
        _ ≤ 328 ^ 3 * K * K ^ 5 := hK6
        _ = (328 * K ^ 2) ^ 3 := by ring
    omega
  have havoid : L ≤ K → ∀ F : Finset (Fin L → Bool), F.card = 1 →
      9 * 2 ^ K ≤ 10 * (avoidsSubwordFamily K L (by omega) F).card := by
    intro hLK F hF
    have hL1 : 1 ≤ L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      subst hL0
      simp at hth
      nlinarith
    exact (union_bound_subword_avoidance K L (by omega) hL1 hLK F).2.2.2
      10 (by decide) (by rw [hF]; omega)
  exact ⟨h10, h350, havoid⟩

end Audit1BEntropyAndUnionBound

/-! ## Section 3: Audit #2A — Wave 24C `c_∞` Necessity vs Slow Sub-Harmonic Divergence -/

section Audit2AWave24CSlowDivergence

private lemma prod_one_add_ge_one_add_sum (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, (1 + f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hfn : 0 ≤ f n := hf n
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, f j :=
      Finset.sum_nonneg (fun j _ => hf j)
    calc 1 + (∑ j ∈ Finset.range n, f j + f n)
        ≤ (1 + ∑ j ∈ Finset.range n, f j) * (1 + f n) := by nlinarith
      _ ≤ (∏ j ∈ Finset.range n, (1 + f j)) * (1 + f n) :=
          mul_le_mul_of_nonneg_right ih (by linarith)

private lemma odd_harmonic_dyadic_lower (m : ℕ) :
    (m : ℝ) / 4 ≤ ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * (k : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ k ∈ Finset.range (2 ^ (m + 1)), (1 : ℝ) / (2 * (k : ℝ) + 1) =
        ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * (k : ℝ) + 1) +
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (2 * (k : ℝ) + 1) := by
      rw [← Finset.sum_range_add_sum_Ico (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1))
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))]
    rw [hsplit]
    have hblock : (1 : ℝ) / 4 ≤
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (2 * (k : ℝ) + 1) := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
          (1 : ℝ) / (4 * (2 : ℝ) ^ m) ≤ (1 : ℝ) / (2 * (k : ℝ) + 1) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hlt : k + 1 ≤ 2 ^ (m + 1) := hk.2
        have h2k : 2 * (k : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ m := by
          have hnat : 2 * k + 1 ≤ 4 * 2 ^ m := by
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
            omega
          exact_mod_cast hnat
        exact one_div_le_one_div_of_le (by positivity) h2k
      calc (1 : ℝ) / 4
          = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / (4 * (2 : ℝ) ^ m)) := by
            push_cast
            have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hpos]
        _ = ∑ _k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (4 * (2 : ℝ) ^ m) := by
            rw [Finset.sum_const, Nat.card_Ico]
            have hcard : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
            rw [hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (2 * (k : ℝ) + 1) :=
            Finset.sum_le_sum hterm
    push_cast
    linarith

/-- **Audit #2A (`slow_divergence_has_infinite_c_infty`) — Wave 24C `c_∞` Is NOT Necessary for
Abstract Divergence, Contrasted with Pillar 3's Unconditional Ceiling:**
1. The explicit odd sequence `x_K := 2 * K + 1` diverges (`Tendsto x atTop atTop`), yet
   `¬ Summable (fun K => (1 : ℝ) / (2 * K + 1))` and its abstract Euler product
   `P K := ∏ j ∈ Finset.range K, (1 + 1 / (3 * (2 * j + 1)))` is unbounded above
   (`¬ BddAbove (Set.range P)` and `¬ ∃ L, Tendsto P atTop (nhds L)`), i.e., `c_∞ = ∞`;
2. Therefore Wave 24C Pillar 2 (the Mahler-`3/2` shadow `T_K`, which assumes `Summable (syrTerm x₀)`)
   covers only fast divergent orbits (`∑ 1/x_K < ∞`), NOT hypothetical slow sub-harmonic divergence;
3. By contrast, Wave 24C Pillar 3 (`divergent_syracuse_limsup_le_log2_3`) holds unconditionally
   for EVERY divergent orbit on frozen `Collatz.iter` WITHOUT assuming `c_∞ < ∞`. -/
theorem slow_divergence_has_infinite_c_infty :
    (∀ K : ℕ, (2 * K + 1) % 2 = 1) ∧
    Tendsto (fun K : ℕ => 2 * K + 1) atTop atTop ∧
    ¬ Summable (fun K : ℕ => (1 : ℝ) / (2 * (K : ℝ) + 1)) ∧
    ¬ BddAbove (Set.range (fun K : ℕ =>
      ∏ j ∈ Finset.range K, (1 + (1 : ℝ) / (3 * (2 * (j : ℝ) + 1))))) ∧
    ¬ (∃ L : ℝ, Tendsto (fun K : ℕ =>
      ∏ j ∈ Finset.range K, (1 + (1 : ℝ) / (3 * (2 * (j : ℝ) + 1)))) atTop (nhds L)) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      ∀ p q : ℕ, 0 < q → 3 ^ q < 2 ^ p →
        ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → q * syrValSum x₀ K < p * K) := by
  have hodd : ∀ K : ℕ, (2 * K + 1) % 2 = 1 := fun K => by omega
  have htend : Tendsto (fun K : ℕ => 2 * K + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    exact ⟨B, fun k hk => by omega⟩
  have hnot_sum : ¬ Summable (fun K : ℕ => (1 : ℝ) / (2 * (K : ℝ) + 1)) := by
    intro hsum
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n, ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ M :=
      ⟨∑' (k : ℕ), (1 : ℝ) / (2 * (k : ℝ) + 1),
        fun n => hsum.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (4 * M)
    have h1 := odd_harmonic_dyadic_lower m
    have h2 := hM (2 ^ m)
    linarith
  have hnot_bdd : ¬ BddAbove (Set.range (fun K : ℕ =>
      ∏ j ∈ Finset.range K, (1 + (1 : ℝ) / (3 * (2 * (j : ℝ) + 1))))) := by
    rintro ⟨M, hM⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (12 * M)
    have hprod_ge : 1 + ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (3 * (2 * (j : ℝ) + 1)) ≤
        ∏ j ∈ Finset.range (2 ^ m), (1 + (1 : ℝ) / (3 * (2 * (j : ℝ) + 1))) :=
      prod_one_add_ge_one_add_sum (fun j => (1 : ℝ) / (3 * (2 * (j : ℝ) + 1)))
        (fun _ => by positivity) (2 ^ m)
    have hsum_eq : ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (3 * (2 * (j : ℝ) + 1)) =
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * (j : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpos : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    have hdy := odd_harmonic_dyadic_lower m
    have hle := hM ⟨2 ^ m, rfl⟩
    linarith
  have hnot_lim : ¬ (∃ L : ℝ, Tendsto (fun K : ℕ =>
      ∏ j ∈ Finset.range K, (1 + (1 : ℝ) / (3 * (2 * (j : ℝ) + 1)))) atTop (nhds L)) := by
    rintro ⟨L, hL⟩
    exact hnot_bdd hL.bddAbove_range
  have hp3 : ∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      ∀ p q : ℕ, 0 < q → 3 ^ q < 2 ^ p →
        ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → q * syrValSum x₀ K < p * K :=
    fun _ hx₀ hdiv => (divergent_syracuse_limsup_le_log2_3 hx₀ hdiv).1
  exact ⟨hodd, htend, hnot_sum, hnot_bdd, hnot_lim, hp3⟩

end Audit2AWave24CSlowDivergence

/-! ## Section 4: Audit #2B — Wave 22B MSB-Carry Density Audit (`3n + 1` vs `3n - 1` vs `5n + 1` vs `3n + 5`) -/

section Audit2BMsbCarry

/-- Exact `3n + 5` step and iterate for the positive-sign coprime cycle control map. -/
def step3n5 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 5

def iter3n5 : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iter3n5 k (step3n5 n)

/-- Generic odd/even/MSB-carry counters for any trajectory `it : ℕ → ℕ → ℕ` and multiplier shift `sh`. -/
def trajOddCount (it : ℕ → ℕ → ℕ) (T n : ℕ) : ℕ :=
  (Finset.range T).sum (fun t => if it t n % 2 = 1 then 1 else 0)

def trajEvenCount (it : ℕ → ℕ → ℕ) (T n : ℕ) : ℕ :=
  (Finset.range T).sum (fun t => if it t n % 2 = 0 then 1 else 0)

def trajMsbCarryCount (it : ℕ → ℕ → ℕ) (sh : ℕ) (T n : ℕ) : ℕ :=
  (Finset.range T).sum (fun t =>
    let x := it t n
    if x % 2 = 1 ∧ 2 ^ (Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen x + sh) ≤ it (t + 1) n
    then 1 else 0)

def trajTotalOddCarry (it : ℕ → ℕ → ℕ) (T n : ℕ) : ℕ :=
  (Finset.range T).sum (fun t =>
    let x := it t n
    if x % 2 = 1 then oddCarry x else 0)

private lemma bitLen_stepMinus_even {x : ℕ} (hpos : 0 < x) (hev : x % 2 = 0) :
    Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen
        (Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus x) + 1 =
      Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen x := by
  have hstep : Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus x = x / 2 := by
    simp [Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus, hev]
  rw [hstep]
  have hcol : Collatz.step x = x / 2 := by simp [Collatz.step, hev]
  simpa [hcol] using bitLen_collatz_step_even (by omega) hev

private lemma bitLen_stepMinus_odd {x : ℕ} (hx3 : 3 ≤ x) (hodd : x % 2 = 1) :
    Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen
        (Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus x) =
      Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen x + 1 +
        (if 2 ^ (Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen x + 1) ≤ 3 * x - 1
         then 1 else 0) := by
  have hstep : Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus x = 3 * x - 1 := by
    simp [Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus, hodd]
  rw [hstep]
  set d := Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen x
  have hd_lo : 2 ^ (d - 1) ≤ x := by
    have hlog : Nat.log 2 x = d - 1 := by
      unfold d Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen
      have hx0 : x ≠ 0 := by omega
      simp [hx0]
    rw [← hlog]
    exact Nat.pow_log_le_self 2 (by omega)
  have hd_hi : x < 2 ^ d := by
    have hlog : Nat.log 2 x + 1 = d := by
      unfold d Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen
      have hx0 : x ≠ 0 := by omega
      simp [hx0]
    rw [← hlog]
    exact Nat.lt_pow_succ_log_self (by decide) x
  have hd2 : 2 ≤ d := by
    unfold d Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen
    have hx0 : x ≠ 0 := by omega
    simp only [hx0, ↓reduceIte]
    have : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have hpow_lo : 2 ^ d ≤ 3 * x - 1 := by
    have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    have h2pos : 1 ≤ 2 ^ (d - 1) := Nat.pow_pos (by decide)
    omega
  have hpow_hi : 3 * x - 1 < 2 ^ (d + 2) := by
    have h4 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_succ, pow_succ]; ring
    omega
  have h3x_ne : 3 * x - 1 ≠ 0 := by omega
  unfold Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen
  simp only [h3x_ne, ↓reduceIte]
  split_ifs with hmsb
  · have hlog_eq : Nat.log 2 (3 * x - 1) = d + 1 := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow h3x_ne hpow_hi)
      · exact Nat.le_log_of_pow_le (by decide) hmsb
    omega
  · push Not at hmsb
    have hlog_eq : Nat.log 2 (3 * x - 1) = d := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow h3x_ne hmsb)
      · exact Nat.le_log_of_pow_le (by decide) hpow_lo
    omega

private lemma iterMinus_succ_right (t n : ℕ) :
    Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus (t + 1) n =
      Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus
        (Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus t n) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => exact ih (Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus n)

/-- **Audit #2B.1 (`iterMinus_cycle_msb_carry_eq_sub`) — Exact `M = S - K` Conservation on
`3n - 1` Cycles:**
For EVERY `3n - 1` cycle (`T ≥ 1`, all elements `≥ 2`, so every odd element `≥ 3`),
`oddCount + msbCarryCount = evenCount` identically! Thus Wave 22B's `31 * K < 53 * M`
(`M / K > 58.49%`) separates `3n + 1` from `3n - 1` *solely* through the classical cycle-sign
inequality `3^K < 2^S` vs `2^S < 3^K`. -/
theorem iterMinus_cycle_msb_carry_eq_sub {n T : ℕ}
    (hge2 : ∀ t, 2 ≤ Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus t n)
    (hcyc : Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus T n = n) :
    trajOddCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus T n +
      trajMsbCarryCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 1 T n =
      trajEvenCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus T n := by
  have hcons : ∀ k : ℕ,
      Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen
        (Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus k n) +
        trajEvenCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus k n =
      Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen n +
        trajOddCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus k n +
        trajMsbCarryCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 1 k n := by
    intro k
    induction k with
    | zero =>
      simp [trajEvenCount, trajOddCount, trajMsbCarryCount,
        Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus]
    | succ k ih =>
      simp only [trajEvenCount, trajOddCount, trajMsbCarryCount] at ih
      simp only [trajEvenCount, trajOddCount, trajMsbCarryCount, Finset.sum_range_succ]
      set x := Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus k n
      have hx2 : 2 ≤ x := hge2 k
      have hnext : Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus (k + 1) n =
          Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus x := iterMinus_succ_right k n
      rw [hnext]
      by_cases hev : x % 2 = 0
      · have hb := bitLen_stepMinus_even (by omega) hev
        have hzero : ¬ (0 = 1) := by decide
        simp only [hev, ↓reduceIte, hzero, false_and]
        omega
      · have hodd : x % 2 = 1 := by omega
        have hx3 : 3 ≤ x := by omega
        have hb := bitLen_stepMinus_odd hx3 hodd
        have hst : Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus x = 3 * x - 1 := by
          simp [Collatz.Wave23.HammingWeightStoppingAndBranching.stepMinus, hodd]
        rw [hst] at hb ⊢
        have hone : ¬ (1 = 0) := by decide
        simp only [hodd, hone, ↓reduceIte, true_and]
        by_cases hmsb :
            2 ^ (Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier.bitLen x + 1) ≤ 3 * x - 1
        · simp only [hmsb, ↓reduceIte] at hb ⊢
          omega
        · simp only [hmsb, ↓reduceIte] at hb ⊢
          omega
  have hT := hcons T
  rw [hcyc] at hT
  omega

/-- **Audit #2B.2 (`msb_carry_density_control_map_comparison`) — Exact MSB-Carry Audit Across
`3n + 1`, `3n - 1`, `5n + 1`, and `3n + 5`:**
1. **`3n - 1` `5`-cycle (`iterMinus 5 5 = 5`):** `K = 2, S = 3, M = 1`, `M / K = 1/2 = 50% < 31/53`;
2. **`3n - 1` `17`-cycle (`iterMinus 18 17 = 17`):** `K = 7, S = 11, M = 4`, `M / K = 4/7 = 57.14% < 31/53`;
3. **`5n + 1` `13`- and `17`-cycles (`iterFive 10 13 = 13`, `iterFive 10 17 = 17`):** `K = 3, S = 7, M_5 = 1`, `2*K + M_5 = S`;
4. **`3n + 5` coprime cycle countermodel (`iter3n5 8 19 = 19`):** `Nat.Coprime 19 5`, `K = 3, S = 5, M = 2`,
   **`31 * K < 53 * M`** (`66.67% > 58.49%`), every odd element (`19, 31, 49`) has `oddCarry ≥ 3`,
   and **`115 * K < 53 * totalOddCarry`** — proving Wave 22B's quantitative carry inequalities do
   NOT obstruct nontrivial positive-sign `3n + d` cycles! -/
theorem msb_carry_density_control_map_comparison :
    (Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 5 5 = 5 ∧
      trajOddCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 5 5 = 2 ∧
      trajEvenCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 5 5 = 3 ∧
      trajMsbCarryCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 1 5 5 = 1 ∧
      53 * 1 < 31 * 2) ∧
    (Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 18 17 = 17 ∧
      trajOddCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 18 17 = 7 ∧
      trajEvenCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 18 17 = 11 ∧
      trajMsbCarryCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterMinus 1 18 17 = 4 ∧
      53 * 4 < 31 * 7) ∧
    (Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 10 13 = 13 ∧
      trajOddCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 10 13 = 3 ∧
      trajEvenCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 10 13 = 7 ∧
      trajMsbCarryCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 2 10 13 = 1 ∧
      Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 10 17 = 17 ∧
      trajOddCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 10 17 = 3 ∧
      trajEvenCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 10 17 = 7 ∧
      trajMsbCarryCount Collatz.Wave23.HammingWeightStoppingAndBranching.iterFive 2 10 17 = 1) ∧
    (iter3n5 8 19 = 19 ∧ Nat.Coprime 19 5 ∧
      trajOddCount iter3n5 8 19 = 3 ∧
      trajEvenCount iter3n5 8 19 = 5 ∧
      trajMsbCarryCount iter3n5 1 8 19 = 2 ∧
      31 * trajOddCount iter3n5 8 19 < 53 * trajMsbCarryCount iter3n5 1 8 19 ∧
      3 ≤ oddCarry 19 ∧ 3 ≤ oddCarry 31 ∧ 3 ≤ oddCarry 49 ∧
      115 * trajOddCount iter3n5 8 19 < 53 * trajTotalOddCarry iter3n5 8 19) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end Audit2BMsbCarry

/-! ## Section 5: Audit #2C — Theory T21 `P⁺(D) ≥ 4001` & Theory T18 `1.98M n^2 H` Reach Audit -/

section Audit2CT21AndT18

/-- Structurally recursive binary modular exponentiation (`fuel` bits) for instant kernel `decide`. -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, base, e, m =>
      if e = 0 then 1 % m
      else
        let half := powModFuel fuel ((base * base) % m) (e / 2) m
        if e % 2 = 1 then (half * (base % m)) % m else half

private lemma powModFuel_eq : ∀ (fuel base e m : ℕ), e < 2 ^ fuel →
    powModFuel fuel base e m = base ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base e m he
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    intro base e m he
    unfold powModFuel
    by_cases he0 : e = 0
    · simp [he0]
    · simp only [he0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
        omega
      rw [ih ((base * base) % m) (e / 2) m hdiv]
      have hbase_sq : ((base * base) % m) ^ (e / 2) % m = (base ^ 2) ^ (e / 2) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, sq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hk : e = 2 * (e / 2) + 1 := by omega
        calc (((base * base % m) ^ (e / 2) % m) * (base % m)) % m
            = (((base ^ 2) ^ (e / 2) % m) * (base % m)) % m := by rw [hbase_sq]
          _ = ((base ^ 2) ^ (e / 2) * base) % m := by rw [← Nat.mul_mod]
          _ = base ^ (2 * (e / 2) + 1) % m := by rw [← pow_mul, ← pow_succ]
          _ = base ^ e % m := by rw [← hk]
      · simp only [hodd, ↓reduceIte]
        have hk : e = 2 * (e / 2) := by omega
        rw [hbase_sq, ← pow_mul, ← hk]

private lemma dvd_two_pow_sub_three_pow_iff_mod_eq {q S K : ℕ}
    (hlt : 3 ^ K ≤ 2 ^ S) (hq : 0 < q) :
    q ∣ (2 ^ S - 3 ^ K) ↔ 2 ^ S % q = 3 ^ K % q := by
  constructor
  · intro hdvd
    have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hlt
    have h0 : (2 ^ S - 3 ^ K) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    calc 2 ^ S % q = ((2 ^ S - 3 ^ K) + 3 ^ K) % q := by rw [hadd]
      _ = ((2 ^ S - 3 ^ K) % q + 3 ^ K % q) % q := Nat.add_mod _ _ _
      _ = (3 ^ K % q) % q := by rw [h0, zero_add]
      _ = 3 ^ K % q := Nat.mod_mod _ _
  · intro hmod
    have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hlt
    have h1 : ((2 ^ S - 3 ^ K) % q + 3 ^ K % q) % q = 3 ^ K % q := by
      rw [← Nat.add_mod, hadd, hmod]
    have hlt1 : (2 ^ S - 3 ^ K) % q < q := Nat.mod_lt _ hq
    have hlt2 : 3 ^ K % q < q := Nat.mod_lt _ hq
    have h0 : (2 ^ S - 3 ^ K) % q = 0 := by
      by_cases hsum : (2 ^ S - 3 ^ K) % q + 3 ^ K % q < q
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have hsub : ((2 ^ S - 3 ^ K) % q + 3 ^ K % q) % q =
            (2 ^ S - 3 ^ K) % q + 3 ^ K % q - q := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsub] at h1; omega
    exact Nat.dvd_of_mod_eq_zero h0

/-- **Audit #2C (`t21_sign_symmetry_and_convergent_already_above_4001`):**
1. **Zero-signature elimination in the live range `K ≥ 190,537`:** Directly from T21's
   pure-Diophantine `diophantine_largest_prime_ge_4001_of_K_ge_32000`, EVERY pair `(K, S)`
   with `K ≥ 190,537` and `3^K < 2^S` ALREADY satisfies `P⁺(2^S - 3^K) ≥ 4001` — using
   ZERO cycle-equation information (so pushing `P⁺(D)` past `4001` eliminates zero live
   Collatz signatures!);
2. **Sign-symmetry on `|3^K - 2^S|`:** T21's linear-in-`p` `p`-adic Baker bound holds
   identically for `padicValInt p (3^K - 2^S)` (`3n - 1` sign);
3. **Explicit prime factors `≥ 4001` already present on convergents `q_5, q_7, q_13, q_19`:**
   - `17021 ∣ (2^65 - 3^41)` (`q_5`, prime `17021 ≥ 4001`),
   - `q_7 = (306, 485)`: `929 ∣ (2^485 - 3^306)`, `929^2 ∤ (2^485 - 3^306)`, no other prime
     `< 4001` divides `2^485 - 3^306`, and `929 < 2^485 - 3^306`, proving
     `∃ q, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2^485 - 3^306)`,
   - `15661 ∣ (2^301994 - 3^190537)` (`q_13`, prime `15661 ≥ 4001`, via `2^301994 ≡ 3^190537 (mod 15661)`),
   - `5233 ∣ (2^630138897 - 3^397573379)` (`q_19`, prime `5233 ≥ 4001`, via `2^630138897 ≡ 3^397573379 (mod 5233)`);
4. **T18 bit-loss ceiling:** T18's `1,980,000 n^2 H` still satisfies `E₁₈(76, 4) = 45,745,920,000 > 2^35`
   (`> 644,308,732 × 71`), failing to reach the `2^71` floor. -/
theorem t21_sign_symmetry_and_convergent_already_above_4001 :
    (∀ S K : ℕ, 190537 ≤ K → 3 ^ K < 2 ^ S →
      ∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K)) ∧
    (∀ p S K : ℕ, Collatz.Theory.IsPrime p → 5 ≤ p → 1 ≤ S → 1 ≤ K →
      Collatz.Theory.padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) =
        Collatz.Theory.padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∧
      Collatz.Theory.padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) ≤
        sharpPadicCoeff p * (max (Nat.log p (max S K) + 2) 24) ^ 2) ∧
    (Nat.Prime 17021 ∧ 4001 ≤ 17021 ∧ 17021 ∣ (2 ^ 65 - 3 ^ 41)) ∧
    (∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ 485 - 3 ^ 306)) ∧
    (Nat.Prime 15661 ∧ 4001 ≤ 15661 ∧ 2 ^ 301994 % 15661 = 3 ^ 190537 % 15661) ∧
    (Nat.Prime 5233 ∧ 4001 ≤ 5233 ∧ 2 ^ 630138897 % 5233 = 3 ^ 397573379 % 5233) ∧
    (sharpExponentT18 76 4 = 45745920000 ∧ 644308732 * 71 < sharpExponentT18 76 4) := by
  refine ⟨fun S K hK hlt => diophantine_largest_prime_ge_4001_of_K_ge_32000 S K (by omega) hlt,
    t21_sign_breaking_and_3n_minus_1_comparison.2.2,
    ⟨by norm_num, by decide, by decide⟩,
    ?_,
    ⟨by norm_num, by decide, ?_⟩,
    ⟨by norm_num, by decide, ?_⟩,
    ⟨by unfold sharpExponentT18; norm_num, by unfold sharpExponentT18; norm_num⟩⟩
  · -- `q_7 = (306, 485)`: `D7 = 2^485 - 3^306 > 929`, `929 ∣ D7`, `929^2 ∤ D7`, no other prime `< 4001` divides `D7`!
    have hD7_gt : 3 ^ 306 + 929 < 2 ^ 485 := by
      rw [show (485 : ℕ) = 4 * 121 + 1 by decide, show (306 : ℕ) = 4 * 76 + 2 by decide,
          pow_add, pow_add, pow_mul, pow_mul]
      norm_num
    have hD7_le : 3 ^ 306 ≤ 2 ^ 485 := by omega
    have h929_mod : 2 ^ 485 % 929 = 3 ^ 306 % 929 := by
      rw [← powModFuel_eq 10 2 485 929 (by decide), ← powModFuel_eq 10 3 306 929 (by decide)]
      decide
    have h929_dvd : 929 ∣ (2 ^ 485 - 3 ^ 306) :=
      (dvd_two_pow_sub_three_pow_iff_mod_eq hD7_le (by decide)).mpr h929_mod
    have h929_sq_mod : 2 ^ 485 % (929 * 929) ≠ 3 ^ 306 % (929 * 929) := by
      rw [← powModFuel_eq 10 2 485 (929 * 929) (by decide),
          ← powModFuel_eq 10 3 306 (929 * 929) (by decide)]
      decide
    have h929_sq_ndvd : ¬ (929 * 929 ∣ (2 ^ 485 - 3 ^ 306)) := by
      rw [dvd_two_pow_sub_three_pow_iff_mod_eq hD7_le (by decide)]
      exact h929_sq_mod
    set c7 := (2 ^ 485 - 3 ^ 306) / 929
    have hc7_mul : 929 * c7 = 2 ^ 485 - 3 ^ 306 := Nat.mul_div_cancel' h929_dvd
    have hc7_gt1 : 1 < c7 := by omega
    have hc7_ndvd929 : ¬ (929 ∣ c7) := by
      intro hd
      apply h929_sq_ndvd
      rcases hd with ⟨t, ht⟩
      exact ⟨t, by rw [← hc7_mul, ht]; ring⟩
    have hno_other : (List.range 64).all (fun a => (List.range 64).all (fun b =>
        let d := 64 * a + b + 2
        decide (d % 929 = 0) ||
          decide (powModFuel 10 2 485 d ≠ powModFuel 10 3 306 d))) = true := by
      decide
    have hmin_ge : 4001 ≤ c7.minFac := by
      by_contra hlt
      push Not at hlt
      have hp_prime : Nat.Prime c7.minFac := Nat.minFac_prime (by omega)
      have hp_ge2 : 2 ≤ c7.minFac := hp_prime.two_le
      have hp_dvd_c7 : c7.minFac ∣ c7 := Nat.minFac_dvd c7
      have hp_dvd_D7 : c7.minFac ∣ (2 ^ 485 - 3 ^ 306) :=
        dvd_trans hp_dvd_c7 ⟨929, by rw [mul_comm, hc7_mul]⟩
      have hp_mod : 2 ^ 485 % c7.minFac = 3 ^ 306 % c7.minFac :=
        (dvd_two_pow_sub_three_pow_iff_mod_eq hD7_le (by omega)).mp hp_dvd_D7
      rw [List.all_eq_true] at hno_other
      let a := (c7.minFac - 2) / 64
      let b := (c7.minFac - 2) % 64
      have ha_mem : a ∈ List.range 64 := by rw [List.mem_range]; dsimp [a]; omega
      have hb_mem : b ∈ List.range 64 := by rw [List.mem_range]; dsimp [b]; omega
      have hchk1 := hno_other a ha_mem
      rw [List.all_eq_true] at hchk1
      have hchk := hchk1 b hb_mem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
      have hd_eq : 64 * a + b + 2 = c7.minFac := by dsimp [a, b]; omega
      rw [hd_eq] at hchk
      rcases hchk with h929_eq | hne
      · have hdvd929 : 929 ∣ c7.minFac := Nat.dvd_of_mod_eq_zero h929_eq
        have heq929 : c7.minFac = 929 := by
          rcases (Nat.dvd_prime hp_prime).mp hdvd929 with h1 | h2
          · omega
          · exact h2.symm
        rw [heq929] at hp_dvd_c7
        exact hc7_ndvd929 hp_dvd_c7
      · rw [powModFuel_eq 10 2 485 c7.minFac (by decide),
            powModFuel_eq 10 3 306 c7.minFac (by decide)] at hne
        exact hne hp_mod
    exact ⟨c7.minFac, Nat.minFac_prime (by omega), hmin_ge,
      dvd_trans (Nat.minFac_dvd c7) ⟨929, by rw [mul_comm, hc7_mul]⟩⟩
  · -- `q_13`: `2^301994 % 15661 = 3^190537 % 15661`
    rw [← powModFuel_eq 20 2 301994 15661 (by decide),
        ← powModFuel_eq 20 3 190537 15661 (by decide)]
    decide
  · -- `q_19`: `2^630138897 % 5233 = 3^397573379 % 5233`
    rw [← powModFuel_eq 30 2 630138897 5233 (by decide),
        ← powModFuel_eq 30 3 397573379 5233 (by decide)]
    decide

end Audit2CT21AndT18

/-! ## Section 6: Audit #2D — Formal 7-Track Pruned-Dead-Ends Certificate & Tests 14–15 -/

section Audit2DPrunedDeadEndsAndTests14to15

/-- **Audit #2D.1 (`wave25r_pruned_dead_ends_sealed`) — Formal Certificate Sealing All 7 Pruned
Incremental Tracks:**
Assembles in one kernel-checked theorem the verified sealing of all 7 pruned tracks post-Wave-24:
1. **`m ≥ 74` corridor sharding:** Wave 17F `corridor_shard_scaling_wall` (`q_21` enters at `m = 74/75`,
   cost jumps `×5.6` to `229` CPU-h at `m = 76`);
2. **`k ≥ 14` KL sharding:** Wave 23C `alphaStar_explicit_gap_and_frontier_synthesis` (`alphaStar k ≤ 1 - 1/(32·7^{k-2}) < 1`
   for EVERY `k ≥ 2`) + Wave 22A `krasikov_lagarias_minus_basin5_86` & `krasikov_lagarias_minus_basin17_86`
   (`α = 0.86` already holds on both nontrivial cycle basins of `3n - 1`!);
3. **`P⁺(D) > 4001` smooth-denominator pushing:** T21 `diophantine_largest_prime_ge_4001_of_K_ge_32000`
   already holds for ALL `K ≥ 190,537` without using the cycle equation (eliminating zero live signatures),
   and T21 `sharp_padic_baker_linear_in_p` is sign-symmetric on `|3^K - 2^S|`;
4. **Pure `3`-adic Fourier decay (`O_A(m^{-A})`):** Wave 23B `tao_fourier_minus_identical_modulus_and_calibration`
   proves `3n - 1` has identical `3`-adic Fourier moduli and identical `O_A(m^{-A})` decay;
5. **Finite `popcount` brute-force trees (`w ≥ 7`):** Wave 23D `wave23d_honest_walls` proves
   `∀ w` is equivalent to `Collatz.Conjecture`, stopping-time drops eject `popcount = 5` to `38`,
   and Mersenne `2^m - 1` has unbounded stopping time `> 2m`;
6. **3-log Baker constant shaving:** T18 `t18_bit_loss_wall` & `t18_gap_to_floor` prove every
   admissible T18 instance satisfies `E₁₈(n, H) > 2^35 ≫ 71` (`> 6.44 × 10^8 ×` above `2^71`);
7. **Single `u`-form `< K(v)` windows:** Wave 23A `wave23a_residue_bound_wall` proves
   `K(X) + K(Y) ≥ K(v)` forces `D < redTwo` even at zero perturbation. -/
theorem wave25r_pruned_dead_ends_sealed :
    -- (1) m >= 74 corridor sharding wall (Wave 17F)
    ((2 : ℝ) ^ 42 * logGap 10439860591 6586818670 < 74 ∧
      (73 : ℝ) < 2 ^ 40 * logGap 630138897 397573379) ∧
    -- (2) k >= 14 KL sharding ceiling + 3n-1 0.86 mirror basins (Wave 22A + 23C)
    ((∀ k : ℕ, 2 ≤ k → alphaStar k ≤ 1 - 1 / (32 * (7 : ℝ) ^ (k - 2))) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 5 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusTargetCount 5 N : ℝ)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 17 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusTargetCount 17 N : ℝ))) ∧
    -- (3) P+(D) > 4001 zero live signature elimination (T21)
    (∀ S K : ℕ, 190537 ≤ K → 3 ^ K < 2 ^ S →
      ∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K)) ∧
    -- (4) Pure 3-adic Fourier decay identical on 3n - 1 (Wave 23B)
    ((∀ m ξ : ℕ, ‖fourierMuMinus m ξ‖ = ‖fourierMu m ξ‖) ∧
      (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
        ‖fourierMuMinus m ξ‖ ≤ C / (m : ℝ) ^ A)) ∧
    -- (5) Finite popcount trees non-invariant + equivalent to full Conjecture (Wave 23D)
    ((Collatz.Conjecture ↔
        ∀ w : ℕ, ∀ n : ℕ, 1 < n → popcount n = w → HasFiniteStoppingTime n) ∧
      (∀ a ≥ 64, popcount (2 ^ a + 27) = 5 ∧
        Collatz.iter 96 (2 ^ a + 27) < 2 ^ a + 27 ∧
        popcount (Collatz.iter 96 (2 ^ a + 27)) = 38)) ∧
    -- (6) 3-log Baker bit-loss wall far above 2^71 (T18)
    (∀ n H F m : ℕ, 76 ≤ n → 4 ≤ H → F ≤ 2 ^ 35 → 1 ≤ m →
      (1 / 2 : ℝ) ^ sharpExponentT18 n H < (m : ℝ) / 2 ^ F) ∧
    -- (7) Single u-form < K(v) residue ceiling (Wave 23A)
    (∀ {u v X M Y : List Circuit}, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v → u ++ v = X ++ M ++ Y →
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) →
      2 ^ circuitSteps v < 3 ^ circuitOdds v → 4 ≤ circuitOdds (u ++ v) →
      circuitOdds v ≤ circuitOdds X + circuitOdds Y →
      cutDenZ (u ++ v) < redTwo u X X Y Y) := by
  refine ⟨corridor_shard_scaling_wall.2.2.1,
    ⟨alphaStar_explicit_gap_and_frontier_synthesis.1,
      krasikov_lagarias_minus_basin5_86.2.1,
      krasikov_lagarias_minus_basin17_86.2.1⟩,
    t21_sign_symmetry_and_convergent_already_above_4001.1,
    ⟨fun m ξ => (tao_fourier_minus_identical_modulus_and_calibration.2.1 m ξ).2,
      tao_fourier_minus_identical_modulus_and_calibration.2.2.1⟩,
    ⟨wave23d_honest_walls.1, wave23d_honest_walls.2.2.1⟩,
    fun n H F m hn hH hF hm => t18_gap_to_floor hn hH hF hm,
    fun huv heq hltw hltv hK4 hwin => wave23a_residue_bound_wall.1 huv heq hltw hltv hK4 hwin⟩

/-- **Audit #2D.2 (`wave25r_tests_14_and_15_frontier_gate`) — Formal Statement of Wave 26+
Red-Team Acceptance Tests 14 & 15:**
1. **Test 14 (Typical-Word Entropy Gate):** Any cycle-exclusion subword family `F` of length `L`
   satisfying `K * F.card < 2 ^ (L - 1)` misses strictly more than half of all `2 ^ K` binary words
   (and Wave 24D's `328 * K^2 < 3^L` criterion ALWAYS satisfies `10 * K < 2 ^ L` for every `K ≥ 1`,
   while linear-density fixed-tail exclusions vanish exponentially like `≤ 3^{-L}`);
   crossing into typical words requires beating **`K * F.card ≥ 2 ^ (L - 1)`** (i.e., `log₂ |F| ≥ L - log₂ K`);
2. **Test 15 (Aperiodic Integrality Gate):** Any divergence obstruction must simultaneously
   (a) rule out Wave 24C's aperiodic Mahler-`3/2` shadow `aperSeq` (which satisfies strict aperiodicity,
   uniform sub-`log₂ 3` drift, `1 < aperTail K ≤ 20`, exact `2^{aperSeq K} * aperTail (K + 1) = 3 * aperTail K - 1`,
   and unique finite-horizon `2`-adic realizability at every `K`) by coupling global integrality across
   scales, AND (b) account for slow sub-harmonic divergence (`∑ 1/x_K = ∞`, where `c_∞ = ∞`). -/
theorem wave25r_tests_14_and_15_frontier_gate :
    -- Test 14: Typical-word avoidance & K^2 overshoot gate
    ((∀ K L : ℕ, (hK : 0 < K) → 1 ≤ L → L ≤ K → ∀ F : Finset (Fin L → Bool),
        K * F.card < 2 ^ (L - 1) → 2 ^ (K - 1) < (avoidsSubwordFamily K L hK F).card) ∧
      (∀ K L : ℕ, 1 ≤ K → 328 * K ^ 2 < 3 ^ L → 10 * K < 2 ^ L)) ∧
    -- Test 15: Aperiodic Mahler shadow + slow sub-harmonic divergence gate
    ((¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ k : ℕ, K₀ ≤ k → aperSeq (k + P) = aperSeq k) ∧
      (∀ K : ℕ, 1 < aperTail K ∧ aperTail K ≤ 20 ∧
        (2 : ℝ) ^ (aperSeq K) * aperTail (K + 1) = 3 * aperTail K - 1) ∧
      (∀ K : ℕ,
        let pat : List ℕ := List.ofFn (fun i : Fin K => aperSeq i.1)
        ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
          ∀ n : ℕ, n % 2 = 1 →
            (syrValVec n K = pat ↔ n % 2 ^ (pat.sum + 1) = r)) ∧
      (Tendsto (fun K : ℕ => 2 * K + 1) atTop atTop ∧
        ¬ Summable (fun K : ℕ => (1 : ℝ) / (2 * (K : ℝ) + 1)))) := by
  exact ⟨⟨fun K L hK hL hLK F hlt => (union_bound_subword_avoidance K L hK hL hLK F).2.2.1 hlt,
          fun K L hK hth => (wave25r_wave24d_asymptotic_k2_overshoot K L hK hth).1⟩,
        ⟨wave24c_honest_wall.2.1,
         wave24c_honest_wall.2.2.2.1,
         wave24c_honest_wall.2.2.2.2,
         ⟨slow_divergence_has_infinite_c_infty.2.1,
          slow_divergence_has_infinite_c_infty.2.2.1⟩⟩⟩

end Audit2DPrunedDeadEndsAndTests14to15

end Collatz.Wave25R

/-! ## Complete Public-Theorem Axiom Audit -/

#print axioms Collatz.Wave25R.circuitPath_iff_frozen_iter_bridge
#print axioms Collatz.Wave25R.wave24a_24b_24d_genuine_frozen_iter_exclusion
#print axioms Collatz.Wave25R.wave24_concrete_frozen_iter_witnesses
#print axioms Collatz.Wave25R.choose_exponential_gap_master
#print axioms Collatz.Wave25R.wave25r_subword_entropy_gap
#print axioms Collatz.Wave25R.cyclicSlice_fiber_card
#print axioms Collatz.Wave25R.union_bound_subword_avoidance
#print axioms Collatz.Wave25R.wave25r_typical_word_avoids_subwords
#print axioms Collatz.Wave25R.wave25r_wave24d_asymptotic_k2_overshoot
#print axioms Collatz.Wave25R.slow_divergence_has_infinite_c_infty
#print axioms Collatz.Wave25R.iterMinus_cycle_msb_carry_eq_sub
#print axioms Collatz.Wave25R.msb_carry_density_control_map_comparison
#print axioms Collatz.Wave25R.t21_sign_symmetry_and_convergent_already_above_4001
#print axioms Collatz.Wave25R.wave25r_pruned_dead_ends_sealed
#print axioms Collatz.Wave25R.wave25r_tests_14_and_15_frontier_gate

