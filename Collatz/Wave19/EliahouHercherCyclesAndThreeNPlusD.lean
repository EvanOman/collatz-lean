import Collatz.Wave17.OddFloor190537AndSeventyThree
import Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi

/-!
# Wave 19G — Full Eliahou (1993) / Hercher (2023) Frozen-`Collatz.iter` Cycle-Length & Convergent-Decomposition Theorems + Universal Böhm–Sontacchi `3n + d` Realization Atlas

This module delivers two completely orthogonal, 100% kernel-verified pillars directly on frozen
`Collatz.Statement` (`Collatz.iter`) with zero flatness or circuit-count hypotheses, zero external
axioms, zero `sorry`/`admit`/`native_decide`, and strictly targeted imports:

## Pillar 1 — Full Eliahou (1993) & Hercher (2023) General Cycle-Length & Convergent-Decomposition Theorems on Frozen `Collatz.iter`

1. **`rawFloor_iff_descentFloor` & `nontrivial_frozen_cycle_of_odd_gt_one`:**
   Equivalence between `RawFloor B` (`∀ z, 0 < z → z < 2^B → ∃ t, Collatz.iter t z = 1`) and
   Bařina's descent predicate `DescentFloor B` (`∀ m, 2 ≤ m → m < 2^B → ∃ k, Collatz.iter k m < m`),
   and exact characterization of nontrivial frozen `Collatz.iter` cycles (`IsNontrivialFrozenCycle n L`
   iff `1 ≤ L ∧ Collatz.iter L n = n ∧ n ∉ {0, 1, 2, 4}`, automatically satisfied by every odd `n > 1`).

2. **`frozen_cycle_exact_step_ratio_and_min`:**
   For EVERY nontrivial frozen `Collatz.iter` cycle (`IsNontrivialFrozenCycle n L`, arbitrary period
   `L ≥ 1`, zero flatness or circuit-count assumptions):
   - Exact odd/even partition `oddCount L n + evenCount L n = L`, `1 ≤ K`, `3^K < 2^S`,
   - Exact natural-number cycle product identity `2^S · ∏_{i ∈ odds} x_i = ∏_{i ∈ odds} (3 x_i + 1)`,
   - Unique orbit minimum `x_min` satisfying `x_min % 2 = 1`, `3 ≤ x_min`, `6174023681 ≤ x_min`,
   - Strict integer Eliahou inequality `2^S · x_min^K < (3 · x_min + 1)^K`,
   - Strict logarithmic Eliahou window `0 < S · log 2 - K · log 3 < K / (3 · x_min)`,
   - Exact zero-loss bridge to `CircuitPath x_min cs x_min` with `circuitOdds cs = K`,
     `circuitSteps cs = S`, `circuitTicks cs = L`.

3. **`unconditional_frozen_cycle_length_ge_492531` (100% Unconditional):**
   Every nontrivial frozen `Collatz.iter` cycle satisfies:
   - Minimum element `x_min ≥ 6,174,023,681 > 6,174,023,680`,
   - Odd-step count `K ≥ 190,537`,
   - Even-halving count `S ≥ 301,994`,
   - Total frozen-`Collatz.iter` period `L = K + S ≥ 492,531`,
   - Maximum orbit element `x_max ≥ 6,174,404,753` (from `≥ 190,537` pairwise-distinct odd orbit
     elements `≥ 6,174,023,681`).

4. **`eliahou_hercher_barina_cycle_length_ge_186_billion` (Eliahou 1993 / Hercher 2023 Landmark under `RawFloor 71`):**
   Assuming only `RawFloor 71` (equivalently `DescentFloor 71`), every nontrivial frozen
   `Collatz.iter` cycle satisfies:
   - Minimum element `x_min ≥ 2^71 + 1 > 2^71`,
   - Odd-step count `K ≥ 72,057,431,991` (`= q_21 + q_22`),
   - Even-halving count `S ≥ 114,208,327,604` (`= p_21 + p_22`),
   - Total frozen-`Collatz.iter` period `L = K + S ≥ 186,265,759,595` (`> 186.26 billion`),
   - Maximum orbit element `x_max ≥ 2^71 + 144,114,863,981 > 2^71 + 144,114,863,980`.

5. **`eliahou_convergent_decomposition_below_q23` & `unconditional_convergent_decomposition_below_q15`:**
   - Under `RawFloor 71`, EVERY nontrivial frozen `Collatz.iter` cycle with `K < 137,528,045,312`
     (`= q_23`) has UNIQUELY `(K, S) = (72,057,431,991, 114,208,327,604)` (`(a, b) = (1, 1)` in the
     unimodular convergent basis `(q_21, p_21), (q_22, p_22)`).
   - 100% unconditionally, EVERY nontrivial frozen `Collatz.iter` cycle with `K < 10,781,274`
     (`= q_15`) satisfies `(K, S) = a · (190537, 301994) + b · (111202, 176251)` with
     `1 ≤ a ≤ 135`, `-a ≤ b ≤ 0` (and `a + b = 0 → 3 ≤ a`).

## Pillar 2 — Universal Böhm–Sontacchi `3n + d` Realization & Primitive Multi-Cycle Atlas

6. **`TD_dilation_invariance`, `TD_iter_eq_collatzD_iter`, `TD_cycle_bohm_sontacchi_identity`:**
   Exact odd-modulus dilation invariance `TD_iter (c · d) k (c · n) = c · TD_iter d k n` (for odd
   `c, d`), compressed-to-uncompressed bridge `TD_iter d K n = collatzD_iter d (K + TD_onesCount d K n) n`,
   and exact Böhm–Sontacchi identity `(2^L - 3^k) · x = d · wordBohmNum w` recovering
   `reducedBohmMod w = d` and `reducedBohmStart w = x` on every primitive `3n + d` cycle.

7. **`every_bohm_word_realizes_3n_plus_d_cycle` (Universal Realization Theorem):**
   For EVERY nonempty binary word `w : List Bool` with `k = w.count true ≥ 1` and `3^k < 2^w.length`,
   `d := 2^w.length - 3^k` and `x := wordBohmNum w` form an exact `3n + d` cycle with exact parity
   word `w`, and dividing by `g := Nat.gcd x d` yields a PRIMITIVE (`Nat.gcd x' d' = 1`) cycle of
   `3n + d'` with the exact same parity word `w`.

8. **`collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one` & `collatz_no_nontrivial_odd_cycle_iff_reduced_bohm_modulus_gt_one`:**
   Frozen `Collatz.iter` has no nontrivial cycle if and only if every non-trivial positive binary
   word has reduced Böhm–Sontacchi modulus `reducedBohmMod w > 1`.

9. **`three_n_plus_d_primitive_cycle_atlas` & `phase_transition_d1_vs_d5`:**
   Full kernel-verified atlas of **25 primitive (`Nat.gcd x d = 1`) cycles** across
   `d ∈ {5, 7, 11, 13, 17, 19, 23, 25}` (5 pairwise-disjoint primitive cycles at `d = 5`, 1 at
   `d = 7`, 2 at `d = 11`, 9 at `d = 13`, 2 at `d = 17`, 1 at `d = 19`, 3 at `d = 23`, 2 at
   `d = 25`), with exact minimal periods, exact orbit minima, exact Böhm–Sontacchi words, and
   verified pairwise orbit disjointness — contrasting sharply with `d = 1`.
-/

namespace Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD

open Collatz
open Collatz.Theory
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15D
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi

/-! ## Section 1: Core Definitions for Frozen `Collatz.iter` Cycles & Generalized `3n + d` Maps -/

/-- A nontrivial periodic orbit of frozen `Collatz.iter`: positive period `L ≥ 1`, positive start
`n > 0`, `Collatz.iter L n = n`, and the orbit never visits `1` (ruling out `{1, 4, 2}`). -/
def IsNontrivialFrozenCycle (n L : ℕ) : Prop :=
  1 ≤ L ∧ Collatz.iter L n = n ∧ 0 < n ∧ ∀ k : ℕ, Collatz.iter k n ≠ 1

/-- Number of odd steps among `i ∈ {0, ..., L - 1}` along the frozen `Collatz.iter` orbit of `n`. -/
def oddCount (L n : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1)).card

/-- Number of even (halving) steps among `i ∈ {0, ..., L - 1}` along the frozen `Collatz.iter` orbit of `n`. -/
def evenCount (L n : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0)).card

/-- Bařina-style descent floor predicate: every integer `2 ≤ m < 2^B` eventually drops below `m`. -/
def DescentFloor (B : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m < 2 ^ B → ∃ k : ℕ, Collatz.iter k m < m

/-- Uncompressed generalized `3n + d` Collatz map on `ℕ`. -/
def collatzD (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + d

/-- `k`-fold iteration of the uncompressed `3n + d` map. -/
def collatzD_iter (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => collatzD_iter d k (collatzD d n)

/-- Compressed generalized `3n + d` map `TD d` on `ℕ` (halves immediately after `3n + d`). -/
def TD (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- `k`-fold iteration of the compressed `3n + d` map `TD d`. -/
def TD_iter (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => TD_iter d k (TD d n)

/-- Number of odd compressed steps in `K` iterations of `TD d` starting from `n`. -/
def TD_onesCount (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K + 1, n => (if TD_iter d K n % 2 = 1 then 1 else 0) + TD_onesCount d K n

/-- Length-`K` binary parity word of `n` under `TD d`. -/
def TD_parityWord (d K n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin K => decide (TD_iter d i.val n % 2 = 1))

/-- Exact reduced primitive modulus `(2^L - 3^k) / gcd(wordBohmNum w, 2^L - 3^k)` of a binary word `w`. -/
def reducedBohmMod (w : List Bool) : ℕ :=
  let den := 2 ^ w.length - 3 ^ (w.count true)
  den / Nat.gcd (wordBohmNum w) den

/-- Exact reduced primitive starting state `wordBohmNum w / gcd(wordBohmNum w, 2^L - 3^k)`. -/
def reducedBohmStart (w : List Bool) : ℕ :=
  let den := 2 ^ w.length - 3 ^ (w.count true)
  wordBohmNum w / Nat.gcd (wordBohmNum w) den

/-! ## Section 2: Elementary Frozen-`Collatz.iter` Helpers & 26-Digit Log Enclosure -/

section Helpers

private lemma iter_add (a b n : ℕ) : Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (Collatz.step n)

private lemma iter_succ_right (k n : ℕ) :
    Collatz.iter (k + 1) n = Collatz.step (Collatz.iter k n) := by
  rw [iter_add]
  rfl

private lemma iter_pos_of_pos (k n : ℕ) (hn : 0 < n) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    simp only [Collatz.step]
    split <;> omega

private lemma iter_mul_period {L n : ℕ} (hcyc : Collatz.iter L n = n) (m : ℕ) :
    Collatz.iter (m * L) n = n := by
  induction m with
  | zero => simp [Collatz.iter]
  | succ m ih =>
    rw [Nat.succ_mul, iter_add, ih, hcyc]

private lemma iter_mod_period {L n : ℕ} (hcyc : Collatz.iter L n = n) (t : ℕ) :
    Collatz.iter t n = Collatz.iter (t % L) n := by
  have hdiv : L * (t / L) + t % L = t := Nat.div_add_mod t L
  conv_lhs => rw [← hdiv, Nat.mul_comm, iter_add, iter_mul_period hcyc]

private lemma iter_one_mem_trivial (k : ℕ) :
    Collatz.iter k 1 = 1 ∨ Collatz.iter k 1 = 4 ∨ Collatz.iter k 1 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [iter_succ_right]
    rcases ih with h | h | h <;> rw [h] <;> simp [Collatz.step]

private lemma oddCount_add_evenCount (L n : ℕ) : oddCount L n + evenCount L n = L := by
  unfold oddCount evenCount
  have hdisj : Disjoint
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1))
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h0
    omega
  have hunion :
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1)) ∪
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0)) = Finset.range L := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      by_cases h : Collatz.iter i n % 2 = 0
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl ⟨hi, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

private lemma oddCount_succ (L n : ℕ) :
    oddCount (L + 1) n = oddCount L n + (if Collatz.iter L n % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

private lemma evenCount_succ (L n : ℕ) :
    evenCount (L + 1) n = evenCount L n + (if Collatz.iter L n % 2 = 0 then 1 else 0) := by
  unfold evenCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

private lemma oddCount_add (a b n : ℕ) :
    oddCount (a + b) n = oddCount a n + oddCount b (Collatz.iter a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount_succ, oddCount_succ, ih, iter_add]
    omega

private lemma evenCount_add (a b n : ℕ) :
    evenCount (a + b) n = evenCount a n + evenCount b (Collatz.iter a n) := by
  induction b with
  | zero => simp [evenCount]
  | succ b ih =>
    rw [← Nat.add_assoc, evenCount_succ, evenCount_succ, ih, iter_add]
    omega

private lemma oddCount_shift_one {L n : ℕ} (hcyc : Collatz.iter L n = n) :
    oddCount L (Collatz.step n) = oddCount L n := by
  have h1 : oddCount (1 + L) n = oddCount 1 n + oddCount L (Collatz.iter 1 n) :=
    oddCount_add 1 L n
  have h2 : oddCount (L + 1) n = oddCount L n + (if Collatz.iter L n % 2 = 1 then 1 else 0) :=
    oddCount_succ L n
  have h1eq : oddCount 1 n = if n % 2 = 1 then 1 else 0 := by
    have := oddCount_succ 0 n
    simp [oddCount, Collatz.iter] at this ⊢
    exact this
  rw [Nat.add_comm 1 L] at h1
  rw [hcyc] at h2
  have hiter1 : Collatz.iter 1 n = Collatz.step n := rfl
  rw [hiter1, h1eq] at h1
  omega

private lemma oddCount_shift {L n : ℕ} (hcyc : Collatz.iter L n = n) (i : ℕ) :
    oddCount L (Collatz.iter i n) = oddCount L n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    have hcyc' : Collatz.iter L (Collatz.step n) = Collatz.step n := by
      have : Collatz.iter (L + 1) n = Collatz.step n := by
        rw [iter_succ_right, hcyc]
      rw [Nat.add_comm, iter_add] at this
      exact this
    change oddCount L (Collatz.iter i (Collatz.step n)) = oddCount L n
    rw [ih hcyc', oddCount_shift_one hcyc]

private lemma evenCount_shift {L n : ℕ} (hcyc : Collatz.iter L n = n) (i : ℕ) :
    evenCount L (Collatz.iter i n) = evenCount L n := by
  have h1 := oddCount_add_evenCount L (Collatz.iter i n)
  have h2 := oddCount_add_evenCount L n
  have h3 := oddCount_shift hcyc i
  omega

/-- Exact count of odd steps along a rise chain `x + 1 = 2^k * a`. -/
private lemma oddCount_rise_chain (k : ℕ) :
    ∀ x a : ℕ, 0 < a → x + 1 = 2 ^ k * a →
      oddCount (2 * k) x = k ∧ Collatz.iter (2 * k) x + 1 = 3 ^ k * a := by
  induction k with
  | zero =>
    intro x a _ hx
    simp only [Nat.mul_zero, pow_zero, one_mul, oddCount, Finset.range_zero,
      Finset.filter_empty, Finset.card_empty, Collatz.iter] at hx ⊢
    exact ⟨trivial, hx⟩
  | succ k ih =>
    intro x a ha hx
    have h2a : x + 1 = 2 * (2 ^ k * a) := by
      rw [pow_succ', Nat.mul_assoc] at hx
      exact hx
    have hxodd : x % 2 = 1 := by omega
    have hstep1 : Collatz.step x = 3 * x + 1 := by simp [Collatz.step, hxodd]
    have hstep2 : Collatz.iter 2 x = (3 * x + 1) / 2 := by
      change Collatz.step (Collatz.step x) = (3 * x + 1) / 2
      rw [hstep1]
      have hev : (3 * x + 1) % 2 = 0 := by omega
      simp [Collatz.step, hev]
    have hx2 : Collatz.iter 2 x + 1 = 2 ^ k * (3 * a) := by
      rw [hstep2]
      have hring : 2 ^ k * (3 * a) = 3 * (2 ^ k * a) := by ring
      omega
    have h2 : oddCount 2 x = 1 := by
      rw [oddCount_succ, oddCount_succ]
      have h0 : oddCount 0 x = 0 := by simp [oddCount]
      have hev1 : Collatz.iter 1 x % 2 = 0 := by
        change Collatz.step x % 2 = 0
        rw [hstep1]; omega
      have h0odd : Collatz.iter 0 x % 2 = 1 := hxodd
      have hnot1 : ¬ Collatz.iter 1 x % 2 = 1 := by omega
      simp only [h0, h0odd, hnot1, ↓reduceIte]
    obtain ⟨ih_odd, ih_val⟩ := ih (Collatz.iter 2 x) (3 * a) (by omega) hx2
    have hsplit : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hsplit, oddCount_add, h2, ih_odd, iter_add]
    refine ⟨by omega, ?_⟩
    rw [ih_val, pow_succ']
    ring

/-- Exact count of odd steps along a pure halving chain `2^l * y`. -/
private lemma oddCount_fall_chain (l : ℕ) :
    ∀ y : ℕ, oddCount l (2 ^ l * y) = 0 ∧ Collatz.iter l (2 ^ l * y) = y := by
  induction l with
  | zero =>
    intro y
    simp [oddCount, Collatz.iter]
  | succ l ih =>
    intro y
    have hmul2 : 2 ^ (l + 1) * y = 2 * (2 ^ l * y) := by
      rw [pow_succ', Nat.mul_assoc]
    have hev : (2 ^ (l + 1) * y) % 2 = 0 := by omega
    have hstep : Collatz.step (2 ^ (l + 1) * y) = 2 ^ l * y := by
      simp only [Collatz.step, hev, ↓reduceIte]
      rw [hmul2]
      exact Nat.mul_div_cancel_left (2 ^ l * y) (by decide : 0 < 2)
    have h1 : oddCount 1 (2 ^ (l + 1) * y) = 0 := by
      rw [oddCount_succ]
      have h0 : oddCount 0 (2 ^ (l + 1) * y) = 0 := by simp [oddCount]
      have hnot1 : ¬ (2 ^ (l + 1) * y) % 2 = 1 := by omega
      change oddCount 0 (2 ^ (l + 1) * y) + (if (2 ^ (l + 1) * y) % 2 = 1 then 1 else 0) = 0
      simp only [h0, hnot1, ↓reduceIte]
    obtain ⟨ih_odd, ih_val⟩ := ih y
    have hadd_odd : oddCount (1 + l) (2 ^ (l + 1) * y) =
        oddCount 1 (2 ^ (l + 1) * y) + oddCount l (Collatz.iter 1 (2 ^ (l + 1) * y)) :=
      oddCount_add 1 l (2 ^ (l + 1) * y)
    have hadd_iter : Collatz.iter (1 + l) (2 ^ (l + 1) * y) =
        Collatz.iter l (Collatz.iter 1 (2 ^ (l + 1) * y)) :=
      iter_add 1 l (2 ^ (l + 1) * y)
    have hiter1 : Collatz.iter 1 (2 ^ (l + 1) * y) = 2 ^ l * y := hstep
    rw [h1, hiter1, ih_odd] at hadd_odd
    rw [hiter1, ih_val] at hadd_iter
    rw [Nat.add_comm 1 l] at hadd_odd hadd_iter
    exact ⟨hadd_odd, hadd_iter⟩

/-- Exact odd/even counts on a single `Circuit.Fits`. -/
private lemma oddCount_circuit_fits {c : Circuit} {x y : ℕ} (hf : c.Fits x y) :
    oddCount (2 * c.rise + c.fall) x = c.rise ∧
    evenCount (2 * c.rise + c.fall) x = c.rise + c.fall := by
  obtain ⟨a, hrise, hfall, hx, hy, _⟩ := hf
  have ha : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, Nat.mul_zero] at hx
    omega
  obtain ⟨hodd_rise, hval_rise⟩ := oddCount_rise_chain c.rise x a ha hx
  have hpeak : Collatz.iter (2 * c.rise) x = 2 ^ c.fall * y := by omega
  obtain ⟨hodd_fall, _⟩ := oddCount_fall_chain c.fall y
  have htot_odd : oddCount (2 * c.rise + c.fall) x = c.rise := by
    rw [oddCount_add, hodd_rise, hpeak, hodd_fall, Nat.add_zero]
  have hsum := oddCount_add_evenCount (2 * c.rise + c.fall) x
  exact ⟨htot_odd, by omega⟩

/-- Exact odd/even counts along an arbitrary `CircuitPath`. -/
private lemma oddCount_circuitPath {x y : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y) :
    oddCount (circuitTicks cs) x = circuitOdds cs ∧
    evenCount (circuitTicks cs) x = circuitSteps cs := by
  induction hp with
  | nil _ =>
    simp [circuitTicks, circuitOdds, circuitSteps, oddCount, evenCount]
  | @cons x y z c cs hf hrest ih =>
    have h1 := oddCount_circuit_fits hf
    have hiter : Collatz.iter (2 * c.rise + c.fall) x = y := hf.iter_eq
    have hticks : circuitTicks (c :: cs) = (2 * c.rise + c.fall) + circuitTicks cs := rfl
    rw [hticks, oddCount_add, evenCount_add, hiter, h1.1, h1.2, ih.1, ih.2]
    simp [circuitOdds, circuitSteps]

/-- Exact cycle product identity directly on frozen `Collatz.iter` (pure `ℕ` algebra). -/
private lemma iter_step_product_aux (t n : ℕ) :
    2 ^ evenCount t n * (∏ i ∈ Finset.range t, Collatz.iter (i + 1) n) =
    (∏ i ∈ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 0), Collatz.iter i n) *
    (∏ i ∈ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 1), (3 * Collatz.iter i n + 1)) := by
  induction t with
  | zero => simp [evenCount]
  | succ t ih =>
    rw [evenCount_succ, Finset.prod_range_succ]
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hnot_ev : t ∉ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 0) := by simp
    have hnot_od : t ∉ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 1) := by simp
    by_cases hev : Collatz.iter t n % 2 = 0
    · have h01 : (0 : ℕ) ≠ 1 := by decide
      simp only [hev, h01, ↓reduceIte, Finset.prod_insert hnot_ev]
      have hnext : 2 * Collatz.iter (t + 1) n = Collatz.iter t n := by
        rw [iter_succ_right]
        simp only [Collatz.step, hev, ↓reduceIte]
        omega
      calc
        2 ^ (evenCount t n + 1) *
            ((∏ i ∈ Finset.range t, Collatz.iter (i + 1) n) * Collatz.iter (t + 1) n)
          = (2 * Collatz.iter (t + 1) n) *
              (2 ^ evenCount t n * ∏ i ∈ Finset.range t, Collatz.iter (i + 1) n) := by
              rw [pow_succ]; ring
        _ = Collatz.iter t n *
              ((∏ i ∈ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 0), Collatz.iter i n) *
               (∏ i ∈ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 1),
                 (3 * Collatz.iter i n + 1))) := by rw [hnext, ih]
        _ = _ := by ring
    · have hodd : Collatz.iter t n % 2 = 1 := by omega
      have h10 : (1 : ℕ) ≠ 0 := by decide
      simp only [hodd, h10, ↓reduceIte, Finset.prod_insert hnot_od]
      have hnext : Collatz.iter (t + 1) n = 3 * Collatz.iter t n + 1 := by
        rw [iter_succ_right]
        simp [Collatz.step, hev]
      calc
        2 ^ (evenCount t n + 0) *
            ((∏ i ∈ Finset.range t, Collatz.iter (i + 1) n) * Collatz.iter (t + 1) n)
          = (2 ^ evenCount t n * ∏ i ∈ Finset.range t, Collatz.iter (i + 1) n) *
              (3 * Collatz.iter t n + 1) := by rw [Nat.add_zero, hnext]; ring
        _ = ((∏ i ∈ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 0), Collatz.iter i n) *
             (∏ i ∈ (Finset.range t).filter (fun i => Collatz.iter i n % 2 = 1),
               (3 * Collatz.iter i n + 1))) * (3 * Collatz.iter t n + 1) := by rw [ih]
        _ = _ := by ring

private lemma prod_shift_cycle {L n : ℕ} (hcyc : Collatz.iter L n = n) :
    (∏ i ∈ Finset.range L, Collatz.iter (i + 1) n) =
    (∏ i ∈ Finset.range L, Collatz.iter i n) := by
  have h1 : ∏ i ∈ Finset.range (L + 1), Collatz.iter i n =
      (∏ i ∈ Finset.range L, Collatz.iter i n) * Collatz.iter L n :=
    Finset.prod_range_succ _ L
  have h2 : ∏ i ∈ Finset.range (L + 1), Collatz.iter i n =
      (∏ i ∈ Finset.range L, Collatz.iter (i + 1) n) * Collatz.iter 0 n :=
    Finset.prod_range_succ' _ L
  rw [hcyc] at h1
  change ∏ i ∈ Finset.range (L + 1), Collatz.iter i n =
    (∏ i ∈ Finset.range L, Collatz.iter (i + 1) n) * n at h2
  by_cases hn0 : n = 0
  · subst hn0
    cases L with
    | zero => simp
    | succ L =>
      have h00 : Collatz.iter 0 0 = 0 := rfl
      have h10 : Collatz.iter 1 0 = 0 := rfl
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp [h00, h10]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hmul : n * (∏ i ∈ Finset.range L, Collatz.iter (i + 1) n) =
        n * (∏ i ∈ Finset.range L, Collatz.iter i n) := by
      have : (∏ i ∈ Finset.range L, Collatz.iter (i + 1) n) * n =
          (∏ i ∈ Finset.range L, Collatz.iter i n) * n := h2.symm.trans h1
      linarith
    exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Exact natural-number cycle product identity for any positive periodic orbit of `Collatz.iter`. -/
private lemma frozen_cycle_exact_odd_product {L n : ℕ} (hn : 0 < n) (hcyc : Collatz.iter L n = n) :
    2 ^ evenCount L n *
      (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1), Collatz.iter i n) =
    ∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1),
      (3 * Collatz.iter i n + 1) := by
  have haux := iter_step_product_aux L n
  rw [prod_shift_cycle hcyc] at haux
  have hsplit : ∏ i ∈ Finset.range L, Collatz.iter i n =
      (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0), Collatz.iter i n) *
      (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1), Collatz.iter i n) := by
    have hdisj : Disjoint
        ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0))
        ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1)) := by
      rw [Finset.disjoint_filter]
      intro i _ h0 h1; omega
    have hunion :
        ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0)) ∪
        ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1)) = Finset.range L := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        by_cases h : Collatz.iter i n % 2 = 0
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, by omega⟩
    rw [← Finset.prod_union hdisj, hunion]
  rw [hsplit] at haux
  have hev_pos : 0 < ∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0),
      Collatz.iter i n :=
    Finset.prod_pos (fun i _ => iter_pos_of_pos i n hn)
  have heq : (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0), Collatz.iter i n) *
      (2 ^ evenCount L n *
        ∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1), Collatz.iter i n) =
      (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0), Collatz.iter i n) *
      (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1),
        (3 * Collatz.iter i n + 1)) := by
    calc
      _ = 2 ^ evenCount L n *
            ((∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0), Collatz.iter i n) *
             (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1), Collatz.iter i n)) := by
            ring
      _ = _ := haux
  exact Nat.eq_of_mul_eq_mul_left hev_pos heq

/-- Certified 26-digit rational enclosure of `Real.log 2` and `Real.log 3`,
derived directly from `log_two_three_enclosure 29 34 25`. -/
private theorem log23_enclosure_26 :
    (69314718055994530941723212 : ℝ) ≤ (10 : ℝ) ^ 26 * Real.log 2 ∧
    (10 : ℝ) ^ 26 * Real.log 2 ≤ (69314718055994530941723213 : ℝ) ∧
    (109861228866810969139524523 : ℝ) ≤ (10 : ℝ) ^ 26 * Real.log 3 ∧
    (10 : ℝ) ^ 26 * Real.log 3 ≤ (109861228866810969139524524 : ℝ) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log_two_three_enclosure 29 34 25
  have c1 : 69314718055994530941723212000 ≤ log2Lo 29 34 25 := by decide +kernel
  have c2 : log2Hi 29 34 25 ≤ 69314718055994530941723213000 := by decide +kernel
  have c3 : 109861228866810969139524523000 ≤ log3Lo 29 34 25 := by decide +kernel
  have c4 : log3Hi 29 34 25 ≤ 109861228866810969139524524000 := by decide +kernel
  have r1 : (69314718055994530941723212000 : ℝ) ≤ log2Lo 29 34 25 := by exact_mod_cast c1
  have r2 : (log2Hi 29 34 25 : ℝ) ≤ 69314718055994530941723213000 := by exact_mod_cast c2
  have r3 : (109861228866810969139524523000 : ℝ) ≤ log3Lo 29 34 25 := by exact_mod_cast c3
  have r4 : (log3Hi 29 34 25 : ℝ) ≤ 109861228866810969139524524000 := by exact_mod_cast c4
  have h10 : (10 : ℝ) ^ 29 = 1000 * (10 : ℝ) ^ 26 := by norm_num
  rw [h10] at h2lo h2hi h3lo h3hi
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Extract the minimal positive period of a nontrivial frozen cycle, together with pairwise
distinctness of all `L_min` orbit elements. -/
private lemma minimal_period_exists {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ L_min : ℕ,
      IsNontrivialFrozenCycle n L_min ∧
      L_min ≤ L ∧
      (∀ i < L_min, ∀ j < L_min, Collatz.iter i n = Collatz.iter j n → i = j) := by
  classical
  obtain ⟨hL, hcyc, hn, hne1⟩ := h
  have hex : ∃ t : ℕ, 1 ≤ t ∧ Collatz.iter t n = n := ⟨L, hL, hcyc⟩
  let L_min := Nat.find hex
  have hspec : 1 ≤ L_min ∧ Collatz.iter L_min n = n := Nat.find_spec hex
  have hle : L_min ≤ L := Nat.find_min' hex ⟨hL, hcyc⟩
  refine ⟨L_min, ⟨hspec.1, hspec.2, hn, hne1⟩, hle, ?_⟩
  intro i hi j hj hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
  -- Show iter (j - i) n = n with 1 ≤ j - i < L_min
  have hshift : Collatz.iter (j - i) (Collatz.iter i n) = Collatz.iter i n := by
    rw [← iter_add, Nat.add_sub_of_le (le_of_lt hlt), hij]
  have hret : Collatz.iter (j - i) n = n := by
    have h1 : Collatz.iter (i + (j - i) + (L_min - i)) n = Collatz.iter (i + (L_min - i)) n := by
      rw [iter_add, iter_add, iter_add, hshift]
    have hsub1 : i + (L_min - i) = L_min := by omega
    have hsub2 : i + (j - i) + (L_min - i) = L_min + (j - i) := by omega
    rw [hsub1, hsub2, iter_add, hspec.2] at h1
    exact h1
  have hmin := Nat.find_min hex (show j - i < L_min by omega)
  exact hmin ⟨by omega, hret⟩

/-- Pigeonhole lower bound on the maximum odd element among `K` pairwise-distinct odd integers
all at least `X_odd` (an odd lower bound). -/
private lemma exists_large_odd_in_minimal_orbit {n L_min X_odd : ℕ}
    (hXodd : X_odd % 2 = 1)
    (hfloor : ∀ j : ℕ, X_odd ≤ Collatz.iter j n)
    (hinj : ∀ i < L_min, ∀ j < L_min, Collatz.iter i n = Collatz.iter j n → i = j)
    (hKpos : 1 ≤ oddCount L_min n) :
    ∃ i < L_min, X_odd + 2 * (oddCount L_min n - 1) ≤ Collatz.iter i n := by
  let S_idx := (Finset.range L_min).filter (fun i => Collatz.iter i n % 2 = 1)
  have hcard : S_idx.card = oddCount L_min n := rfl
  by_contra hall
  push Not at hall
  let f : ℕ → ℕ := fun i => (Collatz.iter i n - X_odd) / 2
  have hf_maps : ∀ i ∈ S_idx, f i ∈ Finset.range (oddCount L_min n - 1) := by
    intro i hi
    have hi_lt : i < L_min := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hi_odd : Collatz.iter i n % 2 = 1 := (Finset.mem_filter.mp hi).2
    have hlt_i : Collatz.iter i n < X_odd + 2 * (oddCount L_min n - 1) := hall i hi_lt
    have hge_i : X_odd ≤ Collatz.iter i n := hfloor i
    rw [Finset.mem_range]
    dsimp [f]
    omega
  have hf_inj : Set.InjOn f S_idx := by
    intro i hi j hj hfij
    have hi_lt : i < L_min := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hj_lt : j < L_min := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hi_odd : Collatz.iter i n % 2 = 1 := (Finset.mem_filter.mp hi).2
    have hj_odd : Collatz.iter j n % 2 = 1 := (Finset.mem_filter.mp hj).2
    have hge_i : X_odd ≤ Collatz.iter i n := hfloor i
    have hge_j : X_odd ≤ Collatz.iter j n := hfloor j
    dsimp [f] at hfij
    have heq_val : Collatz.iter i n = Collatz.iter j n := by omega
    exact hinj i hi_lt j hj_lt heq_val
  have hle_card : S_idx.card ≤ (Finset.range (oddCount L_min n - 1)).card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  rw [hcard, Finset.card_range] at hle_card
  omega

/-- Generic floor consequence: if every `0 < z < F` reaches `1`, then every element of any
nontrivial frozen cycle is at least `F`. -/
private lemma frozen_orbit_ge_of_raw {n L F : ℕ}
    (h : IsNontrivialFrozenCycle n L)
    (hraw : ∀ {z : ℕ}, 0 < z → z < F → ∃ t, Collatz.iter t z = 1) :
    ∀ j : ℕ, F ≤ Collatz.iter j n := by
  obtain ⟨_, _, hn, hne1⟩ := h
  intro j
  by_contra hlt
  push Not at hlt
  have hpos : 0 < Collatz.iter j n := iter_pos_of_pos j n hn
  obtain ⟨t, ht⟩ := hraw hpos hlt
  rw [← iter_add] at ht
  exact hne1 (j + t) ht

end Helpers

/-! ## Section 3: Pillar 1 — Eliahou (1993) & Hercher (2023) Cycle-Length & Convergent-Decomposition Theorems Directly on Frozen `Collatz.iter` -/

section Pillar1

/-- **Pillar 1.0 (`rawFloor_iff_descentFloor`):**
Exact equivalence between `RawFloor B` (every `0 < z < 2^B` reaches `1`) and Bařina's descent
predicate `DescentFloor B` (every `2 ≤ m < 2^B` eventually drops below `m`). -/
theorem rawFloor_iff_descentFloor (B : ℕ) :
    RawFloor B ↔ DescentFloor B := by
  constructor
  · intro hraw m hm hlt
    obtain ⟨t, ht⟩ := hraw (by omega) hlt
    exact ⟨t, by omega⟩
  · intro hdesc z hz hlt
    induction z using Nat.strong_induction_on with
    | ind z ih =>
      by_cases hz1 : z = 1
      · exact ⟨0, by simp [hz1, Collatz.iter]⟩
      · have hz2 : 2 ≤ z := by omega
        obtain ⟨k, hk⟩ := hdesc z hz2 hlt
        have hk_pos : 0 < Collatz.iter k z := iter_pos_of_pos k z hz
        obtain ⟨t, ht⟩ := ih (Collatz.iter k z) hk hk_pos (hk.trans hlt)
        exact ⟨k + t, by rw [iter_add]; exact ht⟩

/-- **Pillar 1.1 (`nontrivial_frozen_cycle_of_odd_gt_one`):**
Exact characterization of nontrivial frozen `Collatz.iter` cycles (`n ∉ {0, 1, 2, 4}`), and
automatic nontriviality of every odd periodic point `n > 1`. -/
theorem nontrivial_frozen_cycle_of_odd_gt_one :
    (∀ n L : ℕ, IsNontrivialFrozenCycle n L ↔
      1 ≤ L ∧ Collatz.iter L n = n ∧ n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) ∧
    (∀ n L : ℕ, 1 < n → n % 2 = 1 → 1 ≤ L → Collatz.iter L n = n →
      IsNontrivialFrozenCycle n L) := by
  have hiff : ∀ n L : ℕ, IsNontrivialFrozenCycle n L ↔
      1 ≤ L ∧ Collatz.iter L n = n ∧ n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 := by
    intro n L
    constructor
    · rintro ⟨hL, hcyc, hn, hne1⟩
      refine ⟨hL, hcyc, by omega, ?_, ?_, ?_⟩
      · intro h1; subst h1; exact hne1 0 rfl
      · intro h2; subst h2; exact hne1 1 (by decide)
      · intro h4; subst h4; exact hne1 2 (by decide)
    · rintro ⟨hL, hcyc, hn0, hn1, hn2, hn4⟩
      refine ⟨hL, hcyc, by omega, ?_⟩
      intro k hk
      let m := k / L + 1
      have hkm : k ≤ m * L := by
        have hlt := Nat.lt_mul_div_succ k (show 0 < L by omega)
        have hmul : m * L = L * (k / L + 1) := by dsimp [m]; ring
        omega
      have hn_eq : n = Collatz.iter (m * L - k) 1 := by
        rw [← hk, ← iter_add, Nat.add_sub_of_le hkm, iter_mul_period hcyc m]
      rcases iter_one_mem_trivial (m * L - k) with h | h | h <;> rw [h] at hn_eq <;> omega
  refine ⟨hiff, ?_⟩
  intro n L hn hodd hL hcyc
  exact (hiff n L).mpr ⟨hL, hcyc, by omega, by omega, by omega, by omega⟩

/-- **Pillar 1.2 (`frozen_cycle_exact_step_ratio_and_min`):**
For EVERY nontrivial periodic orbit of frozen `Collatz.iter` (`IsNontrivialFrozenCycle n L`,
arbitrary positive period `L`, zero flatness or circuit-count hypotheses):
- `K := oddCount L n`, `S := evenCount L n` satisfy `K + S = L`, `1 ≤ K`, `3^K < 2^S`,
- Exact natural-number cycle product identity
  `2^S · ∏_{i ∈ odds} x_i = ∏_{i ∈ odds} (3 x_i + 1)`,
- Unique orbit minimum `x_min` satisfying `x_min % 2 = 1`, `3 ≤ x_min`, `6174023681 ≤ x_min`,
- Strict integer Eliahou inequality `2^S · x_min^K < (3 · x_min + 1)^K`,
- Strict logarithmic Eliahou window `0 < S · log 2 - K · log 3 < K / (3 · x_min)`,
- Exact zero-loss `CircuitPath x_min cs x_min` bridge with `circuitOdds cs = K`,
  `circuitSteps cs = S`, `circuitTicks cs = L`. -/
theorem frozen_cycle_exact_step_ratio_and_min {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    let K := oddCount L n
    let S := evenCount L n
    K + S = L ∧
    1 ≤ K ∧
    3 ^ K < 2 ^ S ∧
    2 ^ S * (∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1), Collatz.iter i n) =
      ∏ i ∈ (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1),
        (3 * Collatz.iter i n + 1) ∧
    ∃ x_min : ℕ,
      (∃ i < L, Collatz.iter i n = x_min) ∧
      (∀ j : ℕ, x_min ≤ Collatz.iter j n) ∧
      x_min % 2 = 1 ∧
      3 ≤ x_min ∧
      6174023680 ≤ x_min ∧
      6174023681 ≤ x_min ∧
      2 ^ S * x_min ^ K < (3 * x_min + 1) ^ K ∧
      0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ∧
      (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (K : ℝ) / (3 * (x_min : ℝ)) ∧
      ∃ cs : List Circuit, cs ≠ [] ∧ CircuitPath x_min cs x_min ∧
        circuitOdds cs = K ∧ circuitSteps cs = S ∧ circuitTicks cs = L := by
  obtain ⟨hL, hcyc, hn, hne1⟩ := h
  set K := oddCount L n
  set S := evenCount L n
  have hsum : K + S = L := oddCount_add_evenCount L n
  have hprod := frozen_cycle_exact_odd_product hn hcyc
  -- Bridge via periodic_circuit_decomposition
  obtain ⟨i₀, v, c, cs_tail, hi₀, hv_eq, hmin, hval, hpath, hticks⟩ :=
    periodic_circuit_decomposition hn (by omega) hcyc
  have hodd_cs : circuitOdds (c :: cs_tail) = K := by
    have h1 := (oddCount_circuitPath hpath).1
    rw [hticks, hv_eq, oddCount_shift hcyc i₀] at h1
    exact h1.symm
  have hev_cs : circuitSteps (c :: cs_tail) = S := by
    have h1 := (oddCount_circuitPath hpath).2
    rw [hticks, hv_eq, evenCount_shift hcyc i₀] at h1
    exact h1.symm
  have hKpos : 1 ≤ K := by
    rw [← hodd_cs]
    have hc : 1 ≤ (c :: cs_tail).length := by simp
    exact hc.trans hpath.count_bounds.1
  have hv_odd : v % 2 = 1 := hval.2.2
  have hv_floor : 6174023680 ≤ v := by
    have hall := frozen_orbit_ge_of_raw ⟨hL, hcyc, hn, hne1⟩ raw_floor_6174023680
    rw [hv_eq]
    exact hall i₀
  have hv_floor_odd : 6174023681 ≤ v := by omega
  have hv_ge3 : 3 ≤ v := by omega
  have hv_pos : 0 < v := by omega
  -- 3^K < 2^S from exact product
  let odds := (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1)
  have hodds_card : odds.card = K := rfl
  have hP_pos : 0 < ∏ i ∈ odds, Collatz.iter i n :=
    Finset.prod_pos (fun i _ => iter_pos_of_pos i n hn)
  have h3_lt_2 : 3 ^ K < 2 ^ S := by
    have hodds_ne : odds.Nonempty := Finset.card_pos.mp (by rw [hodds_card]; omega)
    have hstrict_aux : ∀ s : Finset ℕ, s.Nonempty →
        (∏ i ∈ s, (3 * Collatz.iter i n)) < ∏ i ∈ s, (3 * Collatz.iter i n + 1) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp
      | cons a s ha hs' ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have hlt_a : 3 * Collatz.iter a n < 3 * Collatz.iter a n + 1 := Nat.lt_succ_self _
        exact Nat.mul_lt_mul_of_lt_of_lt hlt_a ih
    have hstrict := hstrict_aux odds hodds_ne
    have h3pull : ∏ i ∈ odds, (3 * Collatz.iter i n) =
        3 ^ K * ∏ i ∈ odds, Collatz.iter i n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hodds_card]
    rw [h3pull, ← hprod] at hstrict
    exact Nat.lt_of_mul_lt_mul_right hstrict
  -- Strict integer Eliahou bound: 2^S * v^K < (3 * v + 1)^K
  have heliahou_le : 2 ^ S * v ^ K ≤ (3 * v + 1) ^ K := by
    have hstep_le : ∀ i ∈ odds, v * (3 * Collatz.iter i n + 1) ≤ (3 * v + 1) * Collatz.iter i n := by
      intro i _
      have hvi : v ≤ Collatz.iter i n := hmin i
      nlinarith
    have hprod_le : (∏ i ∈ odds, (v * (3 * Collatz.iter i n + 1))) ≤
        ∏ i ∈ odds, ((3 * v + 1) * Collatz.iter i n) :=
      Finset.prod_le_prod hstep_le
    rw [Finset.prod_mul_distrib, Finset.prod_const, hodds_card,
        Finset.prod_mul_distrib, Finset.prod_const, hodds_card, ← hprod] at hprod_le
    have hrearr : (2 ^ S * v ^ K) * (∏ i ∈ odds, Collatz.iter i n) ≤
        ((3 * v + 1) ^ K) * (∏ i ∈ odds, Collatz.iter i n) := by
      calc
        _ = v ^ K * (2 ^ S * ∏ i ∈ odds, Collatz.iter i n) := by ring
        _ ≤ (3 * v + 1) ^ K * ∏ i ∈ odds, Collatz.iter i n := hprod_le
    exact Nat.le_of_mul_le_mul_right hrearr hP_pos
  have heliahou_lt : 2 ^ S * v ^ K < (3 * v + 1) ^ K := by
    apply lt_of_le_of_ne heliahou_le
    intro heq
    have hcop1 : Nat.Coprime v (3 * v + 1) := by
      apply Nat.coprime_of_dvd'
      intro p hp hpv hp3
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpv 3)).mp hp3
      exact hp.not_dvd_one h1 |>.elim
    have hcopK : Nat.Coprime (v ^ K) ((3 * v + 1) ^ K) := hcop1.pow K K
    have hdvd : v ^ K ∣ (3 * v + 1) ^ K := ⟨2 ^ S, by rw [← heq, Nat.mul_comm]⟩
    have hvK1 : v ^ K = 1 := Nat.eq_one_of_dvd_one (hcopK.dvd_of_dvd_mul_left (by simpa using hdvd))
    have hge3K : 3 ≤ v ^ K := by
      calc 3 ≤ v := hv_ge3
        _ = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ K := Nat.pow_le_pow_right hv_pos hKpos
    omega
  -- Logarithmic Eliahou window: 0 < S * log 2 - K * log 3 < K / (3 * v)
  have hlog_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hcast : ((3 : ℝ) ^ K) < (2 : ℝ) ^ S := by exact_mod_cast h3_lt_2
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hlog_ub : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (K : ℝ) / (3 * (v : ℝ)) := by
    have hcast : (2 : ℝ) ^ S * (v : ℝ) ^ K < (3 * (v : ℝ) + 1) ^ K := by exact_mod_cast heliahou_lt
    have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    -- Real.log (3 * v + 1) - Real.log (3 * v) = Real.log (1 + 1/(3*v)) < 1/(3*v)
    have hdiv_eq : (3 * (v : ℝ) + 1) / (3 * (v : ℝ)) = 1 + 1 / (3 * (v : ℝ)) := by field_simp
    have hlog_step : Real.log (3 * (v : ℝ) + 1) - Real.log (3 * (v : ℝ)) < 1 / (3 * (v : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity), hdiv_eq]
      have hne1 : 1 + 1 / (3 * (v : ℝ)) ≠ 1 := by
        have : (0 : ℝ) < 1 / (3 * (v : ℝ)) := by positivity
        linarith
      have hlt1 := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (v : ℝ))) hne1
      linarith
    have hlog3v : Real.log (3 * (v : ℝ)) = Real.log 3 + Real.log (v : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hvR)
    have hmul := mul_lt_mul_of_pos_left hlog_step hKR
    have hmul_exp : (K : ℝ) * (Real.log (3 * (v : ℝ) + 1) - Real.log (3 * (v : ℝ))) =
        (K : ℝ) * Real.log (3 * (v : ℝ) + 1) - (K : ℝ) * Real.log 3 - (K : ℝ) * Real.log (v : ℝ) := by
      rw [hlog3v]; ring
    have hring : (K : ℝ) * (1 / (3 * (v : ℝ))) = (K : ℝ) / (3 * (v : ℝ)) := by ring
    linarith only [hlog, hmul, hmul_exp, hring]
  exact ⟨hsum, hKpos, h3_lt_2, hprod, v, ⟨i₀, hi₀, hv_eq.symm⟩, hmin, hv_odd, hv_ge3,
    hv_floor, hv_floor_odd, heliahou_lt, hlog_pos, hlog_ub,
    c :: cs_tail, List.cons_ne_nil c cs_tail, hpath, hodd_cs, hev_cs, hticks⟩

/-- **Pillar 1.3 (`unconditional_frozen_cycle_length_ge_492531`, 100% Unconditional):**
For EVERY nontrivial periodic orbit of frozen `Collatz.iter` (`IsNontrivialFrozenCycle n L`,
minimal period or any positive period, zero external axioms):
- Every orbit element is `≥ 6,174,023,680` and its minimum element `x_min` is odd `≥ 6,174,023,681`,
- Odd-step count `K ≥ 190,537`,
- Even-halving count `S ≥ 301,994`,
- Total frozen `Collatz.iter` period `L = K + S ≥ 492,531`,
- Maximum orbit element `≥ 6,174,404,753` (from `≥ 190,537` pairwise-distinct odd integers
  `≥ 6,174,023,681`). -/
theorem unconditional_frozen_cycle_length_ge_492531 {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    (∀ j : ℕ, 6174023680 ≤ Collatz.iter j n) ∧
    (∃ x_min : ℕ, (∃ i < L, Collatz.iter i n = x_min) ∧
      (∀ j : ℕ, x_min ≤ Collatz.iter j n) ∧ x_min % 2 = 1 ∧ 6174023681 ≤ x_min) ∧
    190537 ≤ oddCount L n ∧
    301994 ≤ evenCount L n ∧
    492531 ≤ L ∧
    (∃ i < L, 6174404753 ≤ Collatz.iter i n) := by
  have hall := frozen_orbit_ge_of_raw h raw_floor_6174023680
  obtain ⟨hsum, _, _, _, x_min, hxmin_mem, hxmin_min, hxmin_odd, _, _, hxmin_ge,
    _, hlog_pos, _, cs, hcs_ne, hpath, hodd_cs, hev_cs, _⟩ :=
    frozen_cycle_exact_step_ratio_and_min h
  have hxmin_ne1 : x_min ≠ 1 := by omega
  have hK : 190537 ≤ oddCount L n := by
    rw [← hodd_cs]
    exact unconditional_min_odds_ge_190537 hpath hcs_ne hxmin_ne1
  -- Deduce S ≥ 301,994 from K ≥ 190,537 and S * log 2 > K * log 3
  have hS : 301994 ≤ evenCount L n := by
    by_contra hltS
    push Not at hltS
    have hSle : (evenCount L n : ℝ) ≤ 301993 := by exact_mod_cast (show evenCount L n ≤ 301993 by omega)
    have hKge : (190537 : ℝ) ≤ oddCount L n := by exact_mod_cast hK
    obtain ⟨_, h2hi, h3lo, _⟩ := log23_enclosure_26
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
    have hcmp10 : (301993 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 2) <
        (190537 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
    have hcmp : (301993 : ℝ) * Real.log 2 < (190537 : ℝ) * Real.log 3 := by nlinarith
    have h1 : (evenCount L n : ℝ) * Real.log 2 ≤ 301993 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hSle hl2.le
    have h2 : (190537 : ℝ) * Real.log 3 ≤ (oddCount L n : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hKge hl3.le
    linarith
  have hL_ge : 492531 ≤ L := by omega
  -- Maximum element ≥ 6,174,404,753 via minimal period + distinct odd orbit elements
  obtain ⟨L_min, hmin_cyc, hLmin_le, hinj⟩ := minimal_period_exists h
  obtain ⟨_, _, _, _, x_min', _, _, _, _, _, hxmin'_ge, _, _, _, cs', hcs'_ne, hpath', hodd_cs', _, _⟩ :=
    frozen_cycle_exact_step_ratio_and_min hmin_cyc
  have hK_min : 190537 ≤ oddCount L_min n := by
    rw [← hodd_cs']
    exact unconditional_min_odds_ge_190537 hpath' hcs'_ne (by omega)
  have hfloor_odd : ∀ j : ℕ, 6174023681 ≤ Collatz.iter j n := by
    intro j
    have h1 : x_min ≤ Collatz.iter j n := hxmin_min j
    omega
  obtain ⟨i_max, hi_max_lt, hval_max⟩ :=
    exists_large_odd_in_minimal_orbit (by decide : 6174023681 % 2 = 1)
      hfloor_odd hinj (by omega)
  have hmax_ge : 6174404753 ≤ Collatz.iter i_max n := by omega
  exact ⟨hall, ⟨x_min, hxmin_mem, hxmin_min, hxmin_odd, hxmin_ge⟩,
    hK, hS, hL_ge, ⟨i_max, lt_of_lt_of_le hi_max_lt hLmin_le, hmax_ge⟩⟩

/-- Shared convergent-lattice engine for Bařina `2^71`:
from `0 < S * log 2 - K * log 3 < K / (3 * 2^71)`, derives BOTH:
- `72057431991 ≤ K`, `114208327604 ≤ S`, and
- if `K < 137528045312`, then UNIQUELY `(a, b) = (1, 1)` in the unimodular `(q_21, p_21), (q_22, p_22)`
  basis, hence `(K, S) = (72057431991, 114208327604)`. -/
private lemma barina_convergent_lattice_core {K S : ℕ} (hKpos : 1 ≤ K)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)
    (hub : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (K : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) :
    72057431991 ≤ K ∧
    114208327604 ≤ S ∧
    (K < 137528045312 →
      K = 72057431991 ∧ S = 114208327604 ∧
      (S : ℤ) * 65470613321 - (K : ℤ) * 103768467013 = 1 ∧
      (K : ℤ) * 10439860591 - (S : ℤ) * 6586818670 = 1) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_26
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  -- Convergent gaps g21 = p21 * log 2 - q21 * log 3 > 0 and g22 = q22 * log 3 - p22 * log 2 > 0
  set g21 : ℝ := (10439860591 : ℝ) * Real.log 2 - (6586818670 : ℝ) * Real.log 3
  set g22 : ℝ := (65470613321 : ℝ) * Real.log 3 - (103768467013 : ℝ) * Real.log 2
  have hg21_lo : (101230 : ℝ) / (10 : ℝ) ^ 16 < g21 := by
    have hscaled : (101230 : ℝ) * (10 : ℝ) ^ 10 <
        10439860591 * ((10 : ℝ) ^ 26 * Real.log 2) - 6586818670 * ((10 : ℝ) ^ 26 * Real.log 3) := by
      linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 10 * (10 : ℝ) ^ 16 := by norm_num
    have : (101230 : ℝ) * (10 : ℝ) ^ 10 < (10 : ℝ) ^ 26 * g21 := by
      dsimp [g21]; linarith
    have h16 : (0 : ℝ) < (10 : ℝ) ^ 16 := by positivity
    rw [div_lt_iff₀ h16]
    nlinarith
  have hg22_lo : (46108 : ℝ) / (10 : ℝ) ^ 16 < g22 := by
    have hscaled : (46108 : ℝ) * (10 : ℝ) ^ 10 <
        65470613321 * ((10 : ℝ) ^ 26 * Real.log 3) - 103768467013 * ((10 : ℝ) ^ 26 * Real.log 2) := by
      linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 10 * (10 : ℝ) ^ 16 := by norm_num
    have : (46108 : ℝ) * (10 : ℝ) ^ 10 < (10 : ℝ) ^ 26 * g22 := by
      dsimp [g22]; linarith
    have h16 : (0 : ℝ) < (10 : ℝ) ^ 16 := by positivity
    rw [div_lt_iff₀ h16]
    nlinarith
  have hg22_hi : g22 < (46126 : ℝ) / (10 : ℝ) ^ 16 := by
    have hscaled : 65470613321 * ((10 : ℝ) ^ 26 * Real.log 3) -
        103768467013 * ((10 : ℝ) ^ 26 * Real.log 2) < (46126 : ℝ) * (10 : ℝ) ^ 10 := by
      linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 10 * (10 : ℝ) ^ 16 := by norm_num
    have : (10 : ℝ) ^ 26 * g22 < (46126 : ℝ) * (10 : ℝ) ^ 10 := by
      dsimp [g22]; linarith
    have h16 : (0 : ℝ) < (10 : ℝ) ^ 16 := by positivity
    rw [lt_div_iff₀ h16]
    nlinarith
  have hg21_pos : 0 < g21 := lt_trans (by positivity) hg21_lo
  have hg22_pos : 0 < g22 := lt_trans (by positivity) hg22_lo
  -- Unimodular lattice coordinates: det(p21, q21; p22, q22) = 1
  let a : ℤ := (S : ℤ) * 65470613321 - (K : ℤ) * 103768467013
  let b : ℤ := (K : ℤ) * 10439860591 - (S : ℤ) * 6586818670
  have hK_eq : (K : ℤ) = a * 6586818670 + b * 65470613321 := by dsimp [a, b]; ring
  have hS_eq : (S : ℤ) = a * 10439860591 + b * 103768467013 := by dsimp [a, b]; ring
  have hK_R : (K : ℝ) = (a : ℝ) * 6586818670 + (b : ℝ) * 65470613321 := by exact_mod_cast hK_eq
  have hS_R : (S : ℝ) = (a : ℝ) * 10439860591 + (b : ℝ) * 103768467013 := by exact_mod_cast hS_eq
  have hgap_eq : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      (a : ℝ) * g21 - (b : ℝ) * g22 := by
    rw [hS_R, hK_R]
    dsimp [g21, g22]
    ring
  have h3X_pos : (0 : ℝ) < 3 * ((2 ^ 71 : ℕ) : ℝ) := by positivity
  have h3X_val : (3 * ((2 ^ 71 : ℕ) : ℝ)) = 7083549724304467820544 := by push_cast; norm_num
  -- Slope comparison: q21 / (3 * 2^71) < 101230 / 10^16
  have hslope : (6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) < (101230 : ℝ) / (10 : ℝ) ^ 16 := by
    rw [h3X_val]
    norm_num
  -- Step 1: Rule out b ≤ 0
  have hb_ge1 : (1 : ℤ) ≤ b := by
    by_contra hb_le
    have hb0 : b ≤ 0 := Int.le_of_lt_add_one (not_le.mp hb_le)
    have hb0R : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
    have hKposZ : (0 : ℤ) < K := by exact_mod_cast hKpos
    have ha1 : (1 : ℤ) ≤ a := by
      have ha_pos : (0 : ℤ) < a := by linarith only [hK_eq, hKposZ, hb0]
      exact Int.add_one_le_of_lt ha_pos
    have ha1R : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hK_le : (K : ℝ) ≤ (a : ℝ) * 6586818670 := by linarith only [hK_R, hb0R]
    have hgap_ge : (a : ℝ) * ((101230 : ℝ) / (10 : ℝ) ^ 16) <
        (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      rw [hgap_eq]
      have t1 : (a : ℝ) * ((101230 : ℝ) / (10 : ℝ) ^ 16) < (a : ℝ) * g21 :=
        mul_lt_mul_of_pos_left hg21_lo (by linarith only [ha1R])
      have t2 : 0 ≤ -(b : ℝ) * g22 := mul_nonneg (by linarith only [hb0R]) hg22_pos.le
      linarith only [t1, t2]
    have hub_a : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
        (a : ℝ) * ((6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) := by
      have : (K : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) ≤
          ((a : ℝ) * 6586818670) / (3 * ((2 ^ 71 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hK_le h3X_pos.le
      have hring : ((a : ℝ) * 6586818670) / (3 * ((2 ^ 71 : ℕ) : ℝ)) =
          (a : ℝ) * ((6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) := by ring
      linarith only [hub, this, hring]
    have hcontra : (a : ℝ) * ((6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) <
        (a : ℝ) * ((101230 : ℝ) / (10 : ℝ) ^ 16) :=
      mul_lt_mul_of_pos_left hslope (by linarith only [ha1R])
    linarith only [hgap_ge, hub_a, hcontra]
  -- Step 2: Rule out a ≤ 0 (since b ≥ 1 and gap = a * g21 - b * g22 > 0)
  have ha_ge1 : (1 : ℤ) ≤ a := by
    by_contra ha_le
    have ha0 : a ≤ 0 := Int.le_of_lt_add_one (not_le.mp ha_le)
    have ha0R : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
    have hb1R : (1 : ℝ) ≤ b := by exact_mod_cast hb_ge1
    rw [hgap_eq] at hpos
    have t1 : (a : ℝ) * g21 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0R hg21_pos.le
    have t2 : g22 ≤ (b : ℝ) * g22 := by nlinarith only [hb1R, hg22_pos]
    linarith only [hpos, t1, t2, hg22_pos]
  -- Step 3: K ≥ q21 + q22 = 72057431991 and S ≥ p21 + p22 = 114208327604
  have hK_ge : 72057431991 ≤ K := by
    have : (72057431991 : ℤ) ≤ K := by linarith only [hK_eq, ha_ge1, hb_ge1]
    exact_mod_cast this
  have hS_ge : 114208327604 ≤ S := by
    have : (114208327604 : ℤ) ≤ S := by linarith only [hS_eq, ha_ge1, hb_ge1]
    exact_mod_cast this
  refine ⟨hK_ge, hS_ge, ?_⟩
  -- Step 4: If K < q23 = 137528045312, force b = 1 and a = 1 uniquely!
  intro hK_lt
  have hK_ltZ : (K : ℤ) < 137528045312 := by exact_mod_cast hK_lt
  have hb_eq1 : b = 1 := by
    by_contra hb_ne
    have hb_ge2 : (2 : ℤ) ≤ b := Int.add_one_le_of_lt (lt_of_le_of_ne hb_ge1 (Ne.symm hb_ne))
    linarith only [hK_eq, ha_ge1, hb_ge2, hK_ltZ]
  have ha_eq1 : a = 1 := by
    by_contra ha_ne
    have ha_ge2 : (2 : ℤ) ≤ a := Int.add_one_le_of_lt (lt_of_le_of_ne ha_ge1 (Ne.symm ha_ne))
    have ha_ge2R : (2 : ℝ) ≤ a := by exact_mod_cast ha_ge2
    have hb1R : (b : ℝ) = 1 := by exact_mod_cast hb_eq1
    have hgap_lb : (a : ℝ) * ((101230 : ℝ) / (10 : ℝ) ^ 16) - (46126 : ℝ) / (10 : ℝ) ^ 16 <
        (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      rw [hgap_eq, hb1R, one_mul]
      have t1 : (a : ℝ) * ((101230 : ℝ) / (10 : ℝ) ^ 16) < (a : ℝ) * g21 :=
        mul_lt_mul_of_pos_left hg21_lo (by linarith only [ha_ge2R])
      linarith only [t1, hg22_hi]
    have hub_1 : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
        ((a : ℝ) * 6586818670 + 65470613321) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := by
      have hKR1 : (K : ℝ) = (a : ℝ) * 6586818670 + 65470613321 := by rw [hK_R, hb1R, one_mul]
      calc
        (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (K : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := hub
        _ = ((a : ℝ) * 6586818670 + 65470613321) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := by rw [hKR1]
    have hcoef : (0 : ℝ) < (101230 : ℝ) / (10 : ℝ) ^ 16 -
        (6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := by linarith only [hslope]
    have hat2 : (0 : ℝ) <
        ((101230 : ℝ) / (10 : ℝ) ^ 16 - (6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) * 2 -
        ((46126 : ℝ) / (10 : ℝ) ^ 16 + (65470613321 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) := by
      rw [h3X_val]
      norm_num
    have hmul_a :
        ((101230 : ℝ) / (10 : ℝ) ^ 16 - (6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) * 2 ≤
        ((101230 : ℝ) / (10 : ℝ) ^ 16 - (6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ))) * (a : ℝ) :=
      mul_le_mul_of_nonneg_left ha_ge2R hcoef.le
    have hring : ((a : ℝ) * 6586818670 + 65470613321) / (3 * ((2 ^ 71 : ℕ) : ℝ)) =
        (6586818670 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) * (a : ℝ) +
        (65470613321 : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := by ring
    linarith only [hgap_lb, hub_1, hat2, hmul_a, hring]
  have hK_val : K = 72057431991 := by
    have : (K : ℤ) = 72057431991 := by rw [hK_eq, ha_eq1, hb_eq1]; norm_num
    exact_mod_cast this
  have hS_val : S = 114208327604 := by
    have : (S : ℤ) = 114208327604 := by rw [hS_eq, ha_eq1, hb_eq1]; norm_num
    exact_mod_cast this
  exact ⟨hK_val, hS_val, ha_eq1, hb_eq1⟩

/-- **Pillar 1.4 (`eliahou_hercher_barina_cycle_length_ge_186_billion`, Eliahou 1993 / Hercher 2023 Landmark):**
Assuming ONLY Bařina's `2^71` floor (`RawFloor 71`, equivalently `DescentFloor 71`), EVERY
nontrivial periodic orbit of frozen `Collatz.iter` (arbitrary circuit count, arbitrary structure)
satisfies:
- Minimum orbit element `x_min ≥ 2^71 + 1 > 2^71`,
- Odd-step count `K ≥ 72,057,431,991` (`= q_21 + q_22`),
- Even-halving count `S ≥ 114,208,327,604` (`= p_21 + p_22`),
- Total frozen `Collatz.iter` period `L = K + S ≥ 186,265,759,595` (`> 186.26 billion`),
- Maximum orbit element `x_max ≥ 2^71 + 144,114,863,981 > 2^71 + 144,114,863,980`. -/
theorem eliahou_hercher_barina_cycle_length_ge_186_billion (h71 : RawFloor 71)
    {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    (∀ j : ℕ, 2 ^ 71 ≤ Collatz.iter j n) ∧
    (∃ x_min : ℕ, (∃ i < L, Collatz.iter i n = x_min) ∧
      (∀ j : ℕ, x_min ≤ Collatz.iter j n) ∧ x_min % 2 = 1 ∧ 2 ^ 71 + 1 ≤ x_min) ∧
    72057431991 ≤ oddCount L n ∧
    114208327604 ≤ evenCount L n ∧
    186265759595 ≤ L ∧
    (∃ i < L, 2 ^ 71 + 144114863980 ≤ Collatz.iter i n) := by
  have hall := frozen_orbit_ge_of_raw h h71
  obtain ⟨hsum, hKpos, _, _, x_min, hxmin_mem, hxmin_min, hxmin_odd, _, _, _,
    _, hlog_pos, hlog_ub, _⟩ := frozen_cycle_exact_step_ratio_and_min h
  have hxmin_ge : 2 ^ 71 ≤ x_min := by
    obtain ⟨i, _, hi⟩ := hxmin_mem
    rw [← hi]
    exact hall i
  have hxmin_ge_odd : 2 ^ 71 + 1 ≤ x_min := by
    have hev71 : 2 ^ 71 % 2 = 0 := by decide
    omega
  have hub71 : (evenCount L n : ℝ) * Real.log 2 - (oddCount L n : ℝ) * Real.log 3 <
      (oddCount L n : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := by
    have hle : (3 * ((2 ^ 71 : ℕ) : ℝ)) ≤ 3 * (x_min : ℝ) := by
      have : ((2 ^ 71 : ℕ) : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin_ge
      linarith
    have hdiv : (oddCount L n : ℝ) / (3 * (x_min : ℝ)) ≤
        (oddCount L n : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    exact lt_of_lt_of_le hlog_ub hdiv
  obtain ⟨hK, hS, _⟩ := barina_convergent_lattice_core hKpos hlog_pos hub71
  have hL_ge : 186265759595 ≤ L := by omega
  -- Maximum element ≥ 2^71 + 144,114,863,981 > 2^71 + 144,114,863,980 via minimal period
  obtain ⟨L_min, hmin_cyc, hLmin_le, hinj⟩ := minimal_period_exists h
  obtain ⟨_, hKmin_pos, _, _, x_min', hxmin'_mem, _, _, _, _, _, _, hlog_pos', hlog_ub', _⟩ :=
    frozen_cycle_exact_step_ratio_and_min hmin_cyc
  have hxmin'_ge : 2 ^ 71 ≤ x_min' := by
    obtain ⟨i, _, hi⟩ := hxmin'_mem
    rw [← hi]
    exact hall i
  have hub71' : (evenCount L_min n : ℝ) * Real.log 2 - (oddCount L_min n : ℝ) * Real.log 3 <
      (oddCount L_min n : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := by
    have hle : (3 * ((2 ^ 71 : ℕ) : ℝ)) ≤ 3 * (x_min' : ℝ) := by
      have : ((2 ^ 71 : ℕ) : ℝ) ≤ (x_min' : ℝ) := by exact_mod_cast hxmin'_ge
      linarith
    have hdiv : (oddCount L_min n : ℝ) / (3 * (x_min' : ℝ)) ≤
        (oddCount L_min n : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    exact lt_of_lt_of_le hlog_ub' hdiv
  obtain ⟨hK_min, _, _⟩ := barina_convergent_lattice_core hKmin_pos hlog_pos' hub71'
  have hfloor_odd : ∀ j : ℕ, 2 ^ 71 + 1 ≤ Collatz.iter j n := by
    intro j
    have h1 : x_min ≤ Collatz.iter j n := hxmin_min j
    omega
  obtain ⟨i_max, hi_max_lt, hval_max⟩ :=
    exists_large_odd_in_minimal_orbit (by decide : (2 ^ 71 + 1) % 2 = 1)
      hfloor_odd hinj (by omega)
  have hmax_ge : 2 ^ 71 + 144114863980 ≤ Collatz.iter i_max n := by omega
  exact ⟨hall, ⟨x_min, hxmin_mem, hxmin_min, hxmin_odd, hxmin_ge_odd⟩,
    hK, hS, hL_ge, ⟨i_max, lt_of_lt_of_le hi_max_lt hLmin_le, hmax_ge⟩⟩

/-- **Pillar 1.5 (`eliahou_convergent_decomposition_below_q23`, Eliahou 1993 Exact Lattice Decomposition):**
Under `RawFloor 71`, EVERY nontrivial frozen `Collatz.iter` cycle with `K < 137,528,045,312`
(`= q_23`) has UNIQUELY `(a, b) = (1, 1)` in the unimodular convergent basis
`(q_21, p_21) = (6586818670, 10439860591)`, `(q_22, p_22) = (65470613321, 103768467013)`,
hence UNIQUELY `(K, S) = (72,057,431,991, 114,208,327,604)` and `L = 186,265,759,595`. -/
theorem eliahou_convergent_decomposition_below_q23 (h71 : RawFloor 71)
    {n L : ℕ} (h : IsNontrivialFrozenCycle n L) (hlt : oddCount L n < 137528045312) :
    let a : ℤ := (evenCount L n : ℤ) * 65470613321 - (oddCount L n : ℤ) * 103768467013
    let b : ℤ := (oddCount L n : ℤ) * 10439860591 - (evenCount L n : ℤ) * 6586818670
    (oddCount L n : ℤ) = a * 6586818670 + b * 65470613321 ∧
    (evenCount L n : ℤ) = a * 10439860591 + b * 103768467013 ∧
    a = 1 ∧ b = 1 ∧
    oddCount L n = 72057431991 ∧
    evenCount L n = 114208327604 ∧
    L = 186265759595 := by
  have hall := frozen_orbit_ge_of_raw h h71
  obtain ⟨hsum, hKpos, _, _, x_min, hxmin_mem, _, _, _, _, _, _, hlog_pos, hlog_ub, _⟩ :=
    frozen_cycle_exact_step_ratio_and_min h
  have hxmin_ge : 2 ^ 71 ≤ x_min := by
    obtain ⟨i, _, hi⟩ := hxmin_mem
    rw [← hi]
    exact hall i
  have hub71 : (evenCount L n : ℝ) * Real.log 2 - (oddCount L n : ℝ) * Real.log 3 <
      (oddCount L n : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) := by
    have hle : (3 * ((2 ^ 71 : ℕ) : ℝ)) ≤ 3 * (x_min : ℝ) := by
      have : ((2 ^ 71 : ℕ) : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin_ge
      linarith
    have hdiv : (oddCount L n : ℝ) / (3 * (x_min : ℝ)) ≤
        (oddCount L n : ℝ) / (3 * ((2 ^ 71 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    exact lt_of_lt_of_le hlog_ub hdiv
  obtain ⟨_, _, huniq⟩ := barina_convergent_lattice_core hKpos hlog_pos hub71
  obtain ⟨hK_val, hS_val, ha1, hb1⟩ := huniq hlt
  refine ⟨by ring, by ring, ha1, hb1, hK_val, hS_val, by omega⟩

/-- **Pillar 1.6 (`unconditional_convergent_decomposition_below_q15`, 100% Unconditional):**
For EVERY nontrivial frozen `Collatz.iter` cycle with `K < 10,781,274` (`= q_15`), letting
`(a, b)` be the unique unimodular convergent coordinates in the basis
`(q_13, p_13) = (190537, 301994)` and `(q_12, p_12) = (111202, 176251)`:
- `(K, S) = a · (190537, 301994) + b · (111202, 176251)`,
- `1 ≤ a ≤ 135`, `-a ≤ b ≤ 0`, and `a + b = 0 → 3 ≤ a`,
- Equivalently, with `u := (a + b).toNat` and `v := (-b).toNat`,
  `K = u · 190537 + v · 79335`, `S = u · 301994 + v · 125743`, and `u + v ≤ 135`. -/
theorem unconditional_convergent_decomposition_below_q15 {n L : ℕ}
    (h : IsNontrivialFrozenCycle n L) (hlt : oddCount L n < 10781274) :
    let a : ℤ := (evenCount L n : ℤ) * 111202 - (oddCount L n : ℤ) * 176251
    let b : ℤ := (oddCount L n : ℤ) * 301994 - (evenCount L n : ℤ) * 190537
    (oddCount L n : ℤ) = a * 190537 + b * 111202 ∧
    (evenCount L n : ℤ) = a * 301994 + b * 176251 ∧
    1 ≤ a ∧ a ≤ 135 ∧ -a ≤ b ∧ b ≤ 0 ∧ (a + b = 0 → 3 ≤ a) ∧
    oddCount L n = (a + b).toNat * 190537 + (-b).toNat * 79335 ∧
    evenCount L n = (a + b).toNat * 301994 + (-b).toNat * 125743 ∧
    (a + b).toNat + (-b).toNat ≤ 135 := by
  obtain ⟨_, _, hK_190537, _, _, _⟩ := unconditional_frozen_cycle_length_ge_492531 h
  obtain ⟨_, _, _, _, x_min, _, _, _, _, _, _, _, hlog_pos, _, cs, hcs_ne, hpath, hodd_cs, hev_cs, _⟩ :=
    frozen_cycle_exact_step_ratio_and_min h
  have hval_floor : ∀ v ∈ circuitValleys x_min cs, 6174023680 ≤ v :=
    universal_min_valley_ge_6174023680 hpath hcs_ne (by omega)
  have h27 := universal_logGap_two_sevenths_bound (X := 6174023680) (by decide) hpath hcs_ne hval_floor
  rw [hodd_cs, hev_cs] at h27
  -- Unfold logGap in h27
  have hgap_ub : (evenCount L n : ℝ) * Real.log 2 - (oddCount L n : ℝ) * Real.log 3 <
      2 * (oddCount L n : ℝ) / (7 * (6174023680 : ℝ) - 1) := by
    simpa [Collatz.Wave3.TwoSidedCycles.logGap] using h27
  set K := oddCount L n
  set S := evenCount L n
  let a : ℤ := (S : ℤ) * 111202 - (K : ℤ) * 176251
  let b : ℤ := (K : ℤ) * 301994 - (S : ℤ) * 190537
  have hK_eq : (K : ℤ) = a * 190537 + b * 111202 := by dsimp [a, b]; ring
  have hS_eq : (S : ℤ) = a * 301994 + b * 176251 := by dsimp [a, b]; ring
  have hK_R : (K : ℝ) = (a : ℝ) * 190537 + (b : ℝ) * 111202 := by exact_mod_cast hK_eq
  have hS_R : (S : ℝ) = (a : ℝ) * 301994 + (b : ℝ) * 176251 := by exact_mod_cast hS_eq
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_26
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  set g13 : ℝ := (301994 : ℝ) * Real.log 2 - (190537 : ℝ) * Real.log 3
  set g12 : ℝ := (111202 : ℝ) * Real.log 3 - (176251 : ℝ) * Real.log 2
  have hg13_lo : (6450750 : ℝ) / (10 : ℝ) ^ 14 < g13 := by
    have hscaled : (6450750 : ℝ) * (10 : ℝ) ^ 12 <
        301994 * ((10 : ℝ) ^ 26 * Real.log 2) - 190537 * ((10 : ℝ) ^ 26 * Real.log 3) := by
      linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 12 * (10 : ℝ) ^ 14 := by norm_num
    have h14 : (0 : ℝ) < (10 : ℝ) ^ 14 := by positivity
    rw [div_lt_iff₀ h14]
    have : (6450750 : ℝ) * (10 : ℝ) ^ 12 < (10 : ℝ) ^ 26 * g13 := by dsimp [g13]; linarith
    nlinarith
  have hg13_hi : g13 < (6450751 : ℝ) / (10 : ℝ) ^ 14 := by
    have hscaled : 301994 * ((10 : ℝ) ^ 26 * Real.log 2) -
        190537 * ((10 : ℝ) ^ 26 * Real.log 3) < (6450751 : ℝ) * (10 : ℝ) ^ 12 := by
      linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 12 * (10 : ℝ) ^ 14 := by norm_num
    have h14 : (0 : ℝ) < (10 : ℝ) ^ 14 := by positivity
    rw [lt_div_iff₀ h14]
    have : (10 : ℝ) ^ 26 * g13 < (6450751 : ℝ) * (10 : ℝ) ^ 12 := by dsimp [g13]; linarith
    nlinarith
  have hg12_lo : (3600213 : ℝ) / (10 : ℝ) ^ 12 < g12 := by
    have hscaled : (3600213 : ℝ) * (10 : ℝ) ^ 14 <
        111202 * ((10 : ℝ) ^ 26 * Real.log 3) - 176251 * ((10 : ℝ) ^ 26 * Real.log 2) := by
      linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 14 * (10 : ℝ) ^ 12 := by norm_num
    have h12 : (0 : ℝ) < (10 : ℝ) ^ 12 := by positivity
    rw [div_lt_iff₀ h12]
    have : (3600213 : ℝ) * (10 : ℝ) ^ 14 < (10 : ℝ) ^ 26 * g12 := by dsimp [g12]; linarith
    nlinarith
  have hgap_eq : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      (a : ℝ) * g13 - (b : ℝ) * g12 := by
    rw [hS_R, hK_R]; dsimp [g13, g12]; ring
  have hK_ltZ : (K : ℤ) < 10781274 := by exact_mod_cast hlt
  -- Step 1: Rule out b ≥ 1 (forces a ≥ 56 and K ≥ q_15 = 10,781,274)
  have hb_le0 : b ≤ 0 := by
    by_contra hb_pos
    have hb1 : (1 : ℤ) ≤ b := Int.add_one_le_of_lt (not_le.mp hb_pos)
    have hb1R : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have h55 : 55 * g13 < g12 := by linarith only [hg13_hi, hg12_lo]
    rw [hgap_eq] at hlog_pos
    have ha_gt55 : (55 : ℝ) * (b : ℝ) < (a : ℝ) := by
      have hg13_pos : 0 < g13 := lt_trans (by positivity) hg13_lo
      nlinarith only [h55, hlog_pos, hb1R, hg13_pos]
    have ha_gt55Z : 55 * b < a := by exact_mod_cast ha_gt55
    have ha56 : 56 ≤ a := by
      have h1 : 55 * b + 1 ≤ a := Int.add_one_le_of_lt ha_gt55Z
      linarith only [h1, hb1]
    linarith only [hK_eq, ha56, hb1, hK_ltZ]
  -- Step 2: With c = -b ≥ 0, deduce a ≥ 1 and 1000 * c < 1001 * a
  let c : ℤ := -b
  have hc0 : 0 ≤ c := by dsimp [c]; linarith only [hb_le0]
  have hK_ac : (K : ℤ) = a * 190537 - c * 111202 := by dsimp [c]; linarith only [hK_eq]
  have hK_posZ : (0 : ℤ) < K := by exact_mod_cast (show 0 < K by omega)
  have ha1 : 1 ≤ a := by
    have ha_pos : (0 : ℤ) < a := by linarith only [hK_ac, hK_posZ, hc0]
    exact Int.add_one_le_of_lt ha_pos
  have hc0R : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have ha1R : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have h1000 : 1000 * c < 1001 * a := by
    have hbR : (b : ℝ) = -(c : ℝ) := by
      have : (c : ℝ) = -(b : ℝ) := by exact_mod_cast rfl
      linarith only [this]
    have hgap_ac : (a : ℝ) * g13 + (c : ℝ) * g12 <
        2 * ((a : ℝ) * 190537 - (c : ℝ) * 111202) / (7 * (6174023680 : ℝ) - 1) := by
      rw [hgap_eq, hK_R, hbR] at hgap_ub
      have hlhs : (a : ℝ) * g13 - -(c : ℝ) * g12 = (a : ℝ) * g13 + (c : ℝ) * g12 := by ring
      have hrhs : 2 * ((a : ℝ) * 190537 + -(c : ℝ) * 111202) / (7 * (6174023680 : ℝ) - 1) =
          2 * ((a : ℝ) * 190537 - (c : ℝ) * 111202) / (7 * (6174023680 : ℝ) - 1) := by ring
      linarith only [hgap_ub, hlhs, hrhs]
    have hlin : (c : ℝ) * ((3600213 : ℝ) / (10 : ℝ) ^ 12 +
          2 * 111202 / (7 * (6174023680 : ℝ) - 1)) <
        (a : ℝ) * (2 * 190537 / (7 * (6174023680 : ℝ) - 1) - (6450750 : ℝ) / (10 : ℝ) ^ 14) := by
      have t1 : (a : ℝ) * ((6450750 : ℝ) / (10 : ℝ) ^ 14) < (a : ℝ) * g13 :=
        mul_lt_mul_of_pos_left hg13_lo (by linarith only [ha1R])
      have t2 : (c : ℝ) * ((3600213 : ℝ) / (10 : ℝ) ^ 12) ≤ (c : ℝ) * g12 :=
        mul_le_mul_of_nonneg_left hg12_lo.le hc0R
      have hdiv_split : 2 * ((a : ℝ) * 190537 - (c : ℝ) * 111202) / (7 * (6174023680 : ℝ) - 1) =
          (a : ℝ) * (2 * 190537 / (7 * (6174023680 : ℝ) - 1)) -
          (c : ℝ) * (2 * 111202 / (7 * (6174023680 : ℝ) - 1)) := by ring
      linarith only [hgap_ac, t1, t2, hdiv_split]
    have hratio : 1000 * (2 * 190537 / (7 * (6174023680 : ℝ) - 1) - (6450750 : ℝ) / (10 : ℝ) ^ 14) <
        1001 * ((3600213 : ℝ) / (10 : ℝ) ^ 12 + 2 * 111202 / (7 * (6174023680 : ℝ) - 1)) := by
      norm_num
    have hden_pos : (0 : ℝ) < (3600213 : ℝ) / (10 : ℝ) ^ 12 +
        2 * 111202 / (7 * (6174023680 : ℝ) - 1) := by positivity
    have hR : (1000 : ℝ) * (c : ℝ) < 1001 * (a : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hratio (by linarith only [ha1R])
      nlinarith only [hlin, h1, hden_pos]
    exact_mod_cast hR
  -- Step 3: Deduce a ≤ 136, hence c ≤ a, hence a ≤ 135!
  have ha_le136 : a ≤ 136 := by
    have hmul : a * 79223798 < 1000 * (K : ℤ) := by linarith only [hK_ac, h1000]
    by_contra hgt
    have ha137 : 137 ≤ a := Int.add_one_le_of_lt (not_le.mp hgt)
    linarith only [hmul, ha137, hK_ltZ]
  have hc_le_a : c ≤ a := by
    by_contra hgt
    have hc_ge : a + 1 ≤ c := Int.add_one_le_of_lt (not_le.mp hgt)
    linarith only [h1000, hc_ge, ha_le136]
  have ha_le135 : a ≤ 135 := by
    have hmul : a * 79335 ≤ (K : ℤ) := by linarith only [hK_ac, hc_le_a]
    by_contra hgt
    have ha136 : 136 ≤ a := Int.add_one_le_of_lt (not_le.mp hgt)
    linarith only [hmul, ha136, hK_ltZ]
  have hb_ge_neg_a : -a ≤ b := by dsimp [c] at hc_le_a; linarith only [hc_le_a]
  have hab_zero : a + b = 0 → 3 ≤ a := by
    intro h0
    have hK_190537Z : (190537 : ℤ) ≤ K := by exact_mod_cast hK_190537
    have hmul : (K : ℤ) = a * 79335 := by linarith only [hK_eq, h0]
    by_contra hlt3
    have ha2 : a ≤ 2 := Int.le_of_lt_add_one (not_le.mp hlt3)
    linarith only [hK_190537Z, hmul, ha2]
  -- Natural-number representation
  have hab_nonneg : 0 ≤ a + b := by linarith only [hb_ge_neg_a]
  have hnb_nonneg : 0 ≤ -b := by linarith only [hb_le0]
  have hu_cast : ((a + b).toNat : ℤ) = a + b := Int.toNat_of_nonneg hab_nonneg
  have hv_cast : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg hnb_nonneg
  have hK_nat : K = (a + b).toNat * 190537 + (-b).toNat * 79335 := by
    have : (K : ℤ) = ((a + b).toNat * 190537 + (-b).toNat * 79335 : ℕ) := by
      push_cast
      rw [hu_cast, hv_cast]
      linarith only [hK_eq]
    exact_mod_cast this
  have hS_nat : S = (a + b).toNat * 301994 + (-b).toNat * 125743 := by
    have : (S : ℤ) = ((a + b).toNat * 301994 + (-b).toNat * 125743 : ℕ) := by
      push_cast
      rw [hu_cast, hv_cast]
      linarith only [hS_eq]
    exact_mod_cast this
  have huv_le : (a + b).toNat + (-b).toNat ≤ 135 := by
    have : (((a + b).toNat + (-b).toNat : ℕ) : ℤ) ≤ 135 := by
      push_cast
      rw [hu_cast, hv_cast]
      linarith only [ha_le135]
    exact_mod_cast this
  exact ⟨hK_eq, hS_eq, ha1, ha_le135, hb_ge_neg_a, hb_le0, hab_zero, hK_nat, hS_nat, huv_le⟩

end Pillar1

/-! ## Section 4: Pillar 2 — Universal Böhm–Sontacchi `3n + d` Realization & Primitive Multi-Cycle Atlas -/

section Pillar2

private lemma collatzD_iter_add (d a b n : ℕ) :
    collatzD_iter d (a + b) n = collatzD_iter d b (collatzD_iter d a n) := by
  induction a generalizing n with
  | zero => simp [collatzD_iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (collatzD d n)

private lemma TD_iter_add (d a b n : ℕ) :
    TD_iter d (a + b) n = TD_iter d b (TD_iter d a n) := by
  induction a generalizing n with
  | zero => simp [TD_iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (TD d n)

private lemma TD_iter_succ_right (d k n : ℕ) :
    TD_iter d (k + 1) n = TD d (TD_iter d k n) := by
  rw [TD_iter_add]
  rfl

private lemma TD_iter_mul_period {d L x : ℕ} (hcyc : TD_iter d L x = x) (m : ℕ) :
    TD_iter d (m * L) x = x := by
  induction m with
  | zero => simp [TD_iter]
  | succ m ih =>
    rw [Nat.succ_mul, TD_iter_add, ih, hcyc]

private lemma TD_iter_mod_period {d L x : ℕ} (hcyc : TD_iter d L x = x) (t : ℕ) :
    TD_iter d t x = TD_iter d (t % L) x := by
  have hdiv : L * (t / L) + t % L = t := Nat.div_add_mod t L
  conv_lhs => rw [← hdiv, Nat.mul_comm, TD_iter_add, TD_iter_mul_period hcyc]

private lemma wordBohmNum_append_false_aux (w : List Bool) :
    wordBohmNum (w ++ [false]) = wordBohmNum w := by
  induction w with
  | nil => simp [wordBohmNum]
  | cons b w ih =>
    cases b <;> simp [wordBohmNum, ih, List.count_append]

private lemma wordBohmNum_append_true_aux (w : List Bool) :
    wordBohmNum (w ++ [true]) = 3 * wordBohmNum w + 2 ^ w.length := by
  induction w with
  | nil => simp [wordBohmNum]
  | cons b w ih =>
    cases b
    · simp only [List.cons_append, wordBohmNum, List.length_cons, ih]
      rw [pow_succ']
      ring
    · simp only [List.cons_append, wordBohmNum, List.length_cons, List.count_append,
        List.count_cons_self, List.count_nil, Nat.zero_add, ih]
      rw [pow_succ', pow_succ']
      ring

private lemma wordBohmNum_pos_of_count_pos {w : List Bool} (hk : 1 ≤ w.count true) :
    1 ≤ wordBohmNum w := by
  induction w with
  | nil => simp at hk
  | cons b w ih =>
    cases b
    · simp only [List.count_cons_of_ne (by decide : false ≠ true)] at hk
      have := ih hk
      simp only [wordBohmNum]
      omega
    · simp only [wordBohmNum]
      have h3 : 1 ≤ 3 ^ w.count true := Nat.one_le_pow _ _ (by decide)
      omega

private lemma pow_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

private lemma pow_two_even {L : ℕ} (hL : 1 ≤ L) : 2 ^ L % 2 = 0 := by
  have h : L = (L - 1) + 1 := by omega
  rw [h, pow_succ]
  omega

/-- **Pillar 2.1 (`TD_dilation_invariance`):**
Exact odd-factor dilation invariance for both uncompressed `collatzD` and compressed `TD`
(and all their iterates): multiplying both `d` and `n` by any odd factor `c` commutes with
`collatzD_iter` and (for odd `d`) `TD_iter` while preserving all parity bits. -/
theorem TD_dilation_invariance (c d n : ℕ) (hc : c % 2 = 1) :
    collatzD (c * d) (c * n) = c * collatzD d n ∧
    (∀ k : ℕ, collatzD_iter (c * d) k (c * n) = c * collatzD_iter d k n) ∧
    (d % 2 = 1 →
      TD (c * d) (c * n) = c * TD d n ∧
      (∀ k : ℕ, TD_iter (c * d) k (c * n) = c * TD_iter d k n) ∧
      (∀ K : ℕ, TD_parityWord (c * d) K (c * n) = TD_parityWord d K n)) := by
  have hstep_col : ∀ m : ℕ, collatzD (c * d) (c * m) = c * collatzD d m := by
    intro m
    unfold collatzD
    by_cases hm : m % 2 = 0
    · have hcm : (c * m) % 2 = 0 := by
        rw [Nat.mul_mod, hm, Nat.mul_zero, Nat.zero_mod]
      simp only [hm, hcm, ↓reduceIte]
      have hm2 : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm2]
      have : c * (2 * (m / 2)) = 2 * (c * (m / 2)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · have hcm : (c * m) % 2 ≠ 0 := by
        rw [Nat.mul_mod, hc]
        omega
      simp only [hm, hcm, ↓reduceIte]
      ring
  have hiter_col : ∀ k m : ℕ, collatzD_iter (c * d) k (c * m) = c * collatzD_iter d k m := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      change collatzD_iter (c * d) k (collatzD (c * d) (c * m)) = c * collatzD_iter d k (collatzD d m)
      rw [hstep_col m, ih (collatzD d m)]
  refine ⟨hstep_col n, fun k => hiter_col k n, ?_⟩
  intro hd
  have hstep_TD : ∀ m : ℕ, TD (c * d) (c * m) = c * TD d m := by
    intro m
    unfold TD
    by_cases hm : m % 2 = 0
    · have hcm : (c * m) % 2 = 0 := by
        rw [Nat.mul_mod, hm, Nat.mul_zero, Nat.zero_mod]
      simp only [hm, hcm, ↓reduceIte]
      have hm2 : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm2]
      have : c * (2 * (m / 2)) = 2 * (c * (m / 2)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · have hcm : (c * m) % 2 ≠ 0 := by
        rw [Nat.mul_mod, hc]
        omega
      simp only [hm, hcm, ↓reduceIte]
      have hev : (3 * m + d) % 2 = 0 := by omega
      set q := (3 * m + d) / 2
      have hdiv2 : 3 * m + d = 2 * q := by omega
      have hfac : 3 * (c * m) + c * d = 2 * (c * q) := by
        calc
          3 * (c * m) + c * d = c * (3 * m + d) := by ring
          _ = c * (2 * q) := by rw [hdiv2]
          _ = 2 * (c * q) := by ring
      rw [hfac, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hiter_TD : ∀ k m : ℕ, TD_iter (c * d) k (c * m) = c * TD_iter d k m := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      change TD_iter (c * d) k (TD (c * d) (c * m)) = c * TD_iter d k (TD d m)
      rw [hstep_TD m, ih (TD d m)]
  refine ⟨hstep_TD n, fun k => hiter_TD k n, ?_⟩
  intro K
  unfold TD_parityWord
  congr 1
  funext i
  rw [hiter_TD i.val n]
  apply decide_eq_decide.mpr
  rw [Nat.mul_mod, hc]
  omega

/-- **Pillar 2.2 (`TD_iter_eq_collatzD_iter`):**
Exact bridge between compressed `TD_iter d` and uncompressed `collatzD_iter d` for every odd `d`,
plus exact specialization at `d = 1` to frozen `Collatz.step`/`Collatz.iter` and Wave 19C's `T`/`T_iter`. -/
theorem TD_iter_eq_collatzD_iter (d : ℕ) (hd : d % 2 = 1) (K n : ℕ) :
    TD_iter d K n = collatzD_iter d (K + TD_onesCount d K n) n ∧
    (TD_parityWord d K n).count true = TD_onesCount d K n ∧
    (∀ m : ℕ, collatzD 1 m = Collatz.step m ∧ TD 1 m = T m) ∧
    (∀ k m : ℕ, collatzD_iter 1 k m = Collatz.iter k m ∧ TD_iter 1 k m = T_iter k m) := by
  have hbridge : ∀ k m : ℕ, TD_iter d k m = collatzD_iter d (k + TD_onesCount d k m) m := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [TD_iter_succ_right, ih m]
      have hcnt : TD_onesCount d (k + 1) m =
          (if TD_iter d k m % 2 = 1 then 1 else 0) + TD_onesCount d k m := rfl
      rw [hcnt, ih m]
      set y := collatzD_iter d (k + TD_onesCount d k m) m
      by_cases hy : y % 2 = 0
      · have hnot1 : ¬ y % 2 = 1 := by omega
        simp only [hnot1, ↓reduceIte, Nat.zero_add]
        have hidx : k + 1 + TD_onesCount d k m = (k + TD_onesCount d k m) + 1 := by omega
        rw [hidx, collatzD_iter_add]
        change TD d y = collatzD d y
        simp [TD, collatzD, hy]
      · have hy1 : y % 2 = 1 := by omega
        simp only [hy1, ↓reduceIte]
        have hidx : k + 1 + (1 + TD_onesCount d k m) = (k + TD_onesCount d k m) + 2 := by omega
        rw [hidx, collatzD_iter_add]
        change TD d y = collatzD d (collatzD d y)
        have hev3 : (3 * y + d) % 2 = 0 := by omega
        simp [TD, collatzD, hy, hev3]
  have hpw_cnt : ∀ k : ℕ, (TD_parityWord d k n).count true = TD_onesCount d k n := by
    intro k
    induction k with
    | zero => simp [TD_parityWord, TD_onesCount]
    | succ k ih =>
      have hpw : TD_parityWord d (k + 1) n =
          TD_parityWord d k n ++ [decide (TD_iter d k n % 2 = 1)] := by
        unfold TD_parityWord
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hpw, List.count_append, ih, TD_onesCount]
      by_cases h1 : TD_iter d k n % 2 = 1
      · simp [h1, Nat.add_comm]
      · simp [h1]
  have h1step : ∀ m : ℕ, collatzD 1 m = Collatz.step m ∧ TD 1 m = T m := by
    intro m; exact ⟨rfl, rfl⟩
  have h1iter : ∀ k m : ℕ, collatzD_iter 1 k m = Collatz.iter k m ∧ TD_iter 1 k m = T_iter k m := by
    intro k
    induction k with
    | zero => intro m; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro m
      exact ⟨ih (Collatz.step m) |>.1, ih (T m) |>.2⟩
  exact ⟨hbridge K n, hpw_cnt K, h1step, h1iter⟩

/-- Exact affine identity for `TD_iter d` with odd `d`. -/
private lemma TD_iter_affine_identity {d : ℕ} (hd : d % 2 = 1) (K n : ℕ) :
    2 ^ K * TD_iter d K n =
    3 ^ (TD_onesCount d K n) * n + d * wordBohmNum (TD_parityWord d K n) := by
  induction K with
  | zero => simp [TD_iter, TD_onesCount, TD_parityWord, wordBohmNum]
  | succ K ih =>
    have hpw : TD_parityWord d (K + 1) n =
        TD_parityWord d K n ++ [decide (TD_iter d K n % 2 = 1)] := by
      unfold TD_parityWord
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hlen : (TD_parityWord d K n).length = K := by simp [TD_parityWord]
    rw [TD_iter_succ_right, hpw, TD_onesCount]
    by_cases hev : TD_iter d K n % 2 = 0
    · have hnot1 : ¬ TD_iter d K n % 2 = 1 := by omega
      have hdec : decide (TD_iter d K n % 2 = 1) = false := by simp [hnot1]
      rw [hdec, wordBohmNum_append_false_aux]
      simp only [hnot1, ↓reduceIte, Nat.zero_add]
      have hTD : 2 * TD d (TD_iter d K n) = TD_iter d K n := by
        simp only [TD, hev, ↓reduceIte]; omega
      calc
        2 ^ (K + 1) * TD d (TD_iter d K n) = 2 ^ K * (2 * TD d (TD_iter d K n)) := by
          rw [pow_succ]; ring
        _ = 2 ^ K * TD_iter d K n := by rw [hTD]
        _ = _ := ih
    · have hodd : TD_iter d K n % 2 = 1 := by omega
      have hdec : decide (TD_iter d K n % 2 = 1) = true := by simp [hodd]
      rw [hdec, wordBohmNum_append_true_aux, hlen]
      simp only [hodd, ↓reduceIte]
      have hTD : 2 * TD d (TD_iter d K n) = 3 * TD_iter d K n + d := by
        simp only [TD, hev, ↓reduceIte]; omega
      calc
        2 ^ (K + 1) * TD d (TD_iter d K n) = 2 ^ K * (2 * TD d (TD_iter d K n)) := by
          rw [pow_succ]; ring
        _ = 3 * (2 ^ K * TD_iter d K n) + d * 2 ^ K := by rw [hTD]; ring
        _ = 3 * (3 ^ TD_onesCount d K n * n + d * wordBohmNum (TD_parityWord d K n)) + d * 2 ^ K := by
          rw [ih]
        _ = 3 ^ (1 + TD_onesCount d K n) * n +
              d * (3 * wordBohmNum (TD_parityWord d K n) + 2 ^ K) := by
          rw [Nat.add_comm 1, pow_succ]; ring

/-- **Pillar 2.3 (`TD_cycle_bohm_sontacchi_identity`):**
For EVERY odd `d ≥ 1` and every positive `TD_iter d` cycle (`TD_iter d L x = x`, `1 ≤ x`,
`1 ≤ TD_onesCount d L x`), letting `w := TD_parityWord d L x` and `k := w.count true`:
- `3^k < 2^L` and `(2^L - 3^k) · x = d · wordBohmNum w`,
- If the cycle is PRIMITIVE (`Nat.gcd x d = 1`), then UNIQUELY
  `reducedBohmMod w = d` and `reducedBohmStart w = x`! -/
theorem TD_cycle_bohm_sontacchi_identity {d L x : ℕ} (hd : d % 2 = 1) (hx : 1 ≤ x)
    (hcyc : TD_iter d L x = x) (hk : 1 ≤ TD_onesCount d L x) :
    let w := TD_parityWord d L x
    w.length = L ∧
    w.count true = TD_onesCount d L x ∧
    3 ^ w.count true < 2 ^ w.length ∧
    (2 ^ w.length - 3 ^ w.count true) * x = d * wordBohmNum w ∧
    (Nat.gcd x d = 1 → reducedBohmMod w = d ∧ reducedBohmStart w = x) := by
  set w := TD_parityWord d L x
  have hlen : w.length = L := by simp [w, TD_parityWord]
  have hcnt : w.count true = TD_onesCount d L x := (TD_iter_eq_collatzD_iter d hd L x).2.1
  have haff := TD_iter_affine_identity hd L x
  rw [hcyc] at haff
  have haff_w : 2 ^ L * x = 3 ^ TD_onesCount d L x * x + d * wordBohmNum w := haff
  have hd_pos : 1 ≤ d := by omega
  have hx_pos : 0 < x := by omega
  have hnum_pos : 1 ≤ wordBohmNum w := wordBohmNum_pos_of_count_pos (by omega)
  have hdw_pos : 1 ≤ d * wordBohmNum w := Nat.mul_pos hd_pos hnum_pos
  have hpow : 3 ^ w.count true < 2 ^ w.length := by
    rw [hlen, hcnt]
    by_contra hge
    have hle : 2 ^ L ≤ 3 ^ TD_onesCount d L x := by omega
    have hmul : 2 ^ L * x ≤ 3 ^ TD_onesCount d L x * x := Nat.mul_le_mul_right x hle
    omega
  have hdioph : (2 ^ w.length - 3 ^ w.count true) * x = d * wordBohmNum w := by
    rw [hlen, hcnt, Nat.sub_mul]
    have := hx_pos
    omega
  refine ⟨hlen, hcnt, hpow, hdioph, ?_⟩
  intro hgcd
  set den := 2 ^ w.length - 3 ^ w.count true
  set g := Nat.gcd (wordBohmNum w) den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left den hnum_pos
  have hcop_red : Nat.Coprime (wordBohmNum w / g) (den / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hcross : (den / g) * x = d * (wordBohmNum w / g) := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    have h1 : g * (den / g) = den := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : g * (wordBohmNum w / g) = wordBohmNum w := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    calc
      g * ((den / g) * x) = (g * (den / g)) * x := by ring
      _ = den * x := by rw [h1]
      _ = d * wordBohmNum w := hdioph
      _ = d * (g * (wordBohmNum w / g)) := by rw [h2]
      _ = g * (d * (wordBohmNum w / g)) := by ring
  have hcop_xd : Nat.Coprime x d := hgcd
  have hd_dvd_den' : d ∣ den / g := by
    have h1 : d ∣ (den / g) * x := ⟨wordBohmNum w / g, hcross⟩
    exact hcop_xd.symm.dvd_of_dvd_mul_right h1
  have hden'_dvd_d : den / g ∣ d := by
    have h1 : den / g ∣ d * (wordBohmNum w / g) := ⟨x, hcross.symm⟩
    exact hcop_red.symm.dvd_of_dvd_mul_right h1
  have hmod : den / g = d := Nat.dvd_antisymm hden'_dvd_d hd_dvd_den'
  have hstart : wordBohmNum w / g = x := by
    rw [hmod] at hcross
    exact (Nat.eq_of_mul_eq_mul_left hd_pos hcross).symm
  exact ⟨hmod, hstart⟩

/-- One-step cyclic rotation law for `wordBohmNum` under `TD d` (`d = 2^L - 3^k`). -/
private lemma TD_wordBohmNum_cons (b : Bool) (w : List Bool)
    (hpow : 3 ^ ((b :: w).count true) < 2 ^ (b :: w).length) :
    let d := 2 ^ (b :: w).length - 3 ^ ((b :: w).count true)
    decide (wordBohmNum (b :: w) % 2 = 1) = b ∧
    TD d (wordBohmNum (b :: w)) = wordBohmNum (w ++ [b]) := by
  intro d
  cases b
  · have hev : wordBohmNum (false :: w) % 2 = 0 := by simp [wordBohmNum]
    refine ⟨by simp [hev], ?_⟩
    simp [TD, wordBohmNum, wordBohmNum_append_false_aux]
  · have h3odd : 3 ^ (w.count true) % 2 = 1 := pow_three_odd (w.count true)
    have hodd : wordBohmNum (true :: w) % 2 = 1 := by
      simp only [wordBohmNum]; omega
    have hnot0 : ¬ (3 ^ (w.count true) + 2 * wordBohmNum w) % 2 = 0 := by omega
    refine ⟨by simp [hodd], ?_⟩
    simp only [TD, wordBohmNum, wordBohmNum_append_true_aux, hnot0, ↓reduceIte]
    have hd_def : d = 2 ^ (w.length + 1) - 3 ^ (w.count true + 1) := by
      simp [d]
    have hpow' : 3 ^ (w.count true + 1) < 2 ^ (w.length + 1) := by simpa using hpow
    rw [hd_def]
    have hsum : 3 * (3 ^ w.count true + 2 * wordBohmNum w) +
        (2 ^ (w.length + 1) - 3 ^ (w.count true + 1)) =
        2 * (3 * wordBohmNum w + 2 ^ w.length) := by
      have h3s : 3 * 3 ^ w.count true = 3 ^ (w.count true + 1) := by rw [pow_succ']
      have h2s : 2 * 2 ^ w.length = 2 ^ (w.length + 1) := by rw [pow_succ']
      omega
    rw [hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- **Pillar 2.4 (`every_bohm_word_realizes_3n_plus_d_cycle`, Universal Realization Theorem):**
For EVERY nonempty binary word `w : List Bool` with `k = w.count true ≥ 1` and `3^k < 2^w.length`:
- Letting `d := 2^w.length - 3^k` and `x := wordBohmNum w`:
  - `d` is odd and `≥ 1`, `x ≥ 1`,
  - `∀ t, TD_iter d t x = wordBohmNum (w.rotate t)`,
  - `TD_iter d w.length x = x`, `collatzD_iter d (w.length + k) x = x`, and `TD_parityWord d w.length x = w`!
- Letting `g := Nat.gcd x d`, `d' := reducedBohmMod w = d / g`, `x' := reducedBohmStart w = x / g`:
  - `g` and `d'` are odd, `1 ≤ d'`, `1 ≤ x'`, `Nat.gcd x' d' = 1` (PRIMITIVE!),
  - `TD_iter d' w.length x' = x'`, `collatzD_iter d' (w.length + k) x' = x'`, and
    `TD_parityWord d' w.length x' = w`! -/
theorem every_bohm_word_realizes_3n_plus_d_cycle (w : List Bool)
    (hk : 1 ≤ w.count true) (hpow : 3 ^ (w.count true) < 2 ^ w.length) :
    let d := 2 ^ w.length - 3 ^ (w.count true)
    let x := wordBohmNum w
    let g := Nat.gcd x d
    let d' := reducedBohmMod w
    let x' := reducedBohmStart w
    d % 2 = 1 ∧ 1 ≤ d ∧ 1 ≤ x ∧
    (∀ t : ℕ, TD_iter d t x = wordBohmNum (w.rotate t)) ∧
    TD_iter d w.length x = x ∧
    collatzD_iter d (w.length + w.count true) x = x ∧
    TD_parityWord d w.length x = w ∧
    g % 2 = 1 ∧ d' % 2 = 1 ∧ 1 ≤ d' ∧ 1 ≤ x' ∧ Nat.gcd x' d' = 1 ∧
    TD_iter d' w.length x' = x' ∧
    collatzD_iter d' (w.length + w.count true) x' = x' ∧
    TD_parityWord d' w.length x' = w := by
  have hw_len : 1 ≤ w.length := by
    cases w with
    | nil => simp at hk
    | cons _ _ => simp
  set d := 2 ^ w.length - 3 ^ (w.count true)
  set x := wordBohmNum w
  have hd_odd : d % 2 = 1 := by
    have h2 := pow_two_even hw_len
    have h3 := pow_three_odd (w.count true)
    omega
  have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt hpow
  have hx_pos : 1 ≤ x := wordBohmNum_pos_of_count_pos hk
  -- Rotation invariance of TD d
  have hrot_step : ∀ u : List Bool, (hulen : u.length = w.length) → u.count true = w.count true →
      decide (wordBohmNum u % 2 = 1) = u[0]'(by rw [hulen]; exact hw_len) ∧
      TD d (wordBohmNum u) = wordBohmNum (u.rotate 1) := by
    intro u hulen hucnt
    cases u with
    | nil => simp at hulen; omega
    | cons b u' =>
      have hpow_u : 3 ^ ((b :: u').count true) < 2 ^ (b :: u').length := by
        rw [hulen, hucnt]; exact hpow
      have hstep := TD_wordBohmNum_cons b u' hpow_u
      have hd_eq : 2 ^ (b :: u').length - 3 ^ ((b :: u').count true) = d := by
        rw [hulen, hucnt]
      rw [hd_eq] at hstep
      have hrot1 : (b :: u').rotate 1 = u' ++ [b] := by simp [List.rotate_cons_succ]
      rw [← hrot1] at hstep
      exact ⟨hstep.1, hstep.2⟩
  have hrot_iter : ∀ t : ℕ, TD_iter d t x = wordBohmNum (w.rotate t) := by
    intro t
    induction t with
    | zero => simp [TD_iter, x]
    | succ t ih =>
      rw [TD_iter_succ_right, ih]
      have hstep := hrot_step (w.rotate t) (by simp) ((List.rotate_perm w t).count_eq true)
      rw [hstep.2, List.rotate_rotate]
  have hcyc : TD_iter d w.length x = x := by
    rw [hrot_iter w.length, List.rotate_length]
  have hpw : TD_parityWord d w.length x = w := by
    apply List.ext_getElem
    · simp [TD_parityWord]
    · intro i hi1 hi2
      simp only [TD_parityWord, List.getElem_ofFn]
      rw [hrot_iter i]
      have hstep := hrot_step (w.rotate i) (by simp) ((List.rotate_perm w i).count_eq true)
      rw [hstep.1, List.getElem_rotate]
      simp [Nat.mod_eq_of_lt hi2]
  have hcol_cyc : collatzD_iter d (w.length + w.count true) x = x := by
    obtain ⟨hbr, hcnt, _, _⟩ := TD_iter_eq_collatzD_iter d hd_odd w.length x
    rw [hpw] at hcnt
    rw [hcnt, ← hbr, hcyc]
  -- Primitive reduction by g = gcd(x, d)
  set g := Nat.gcd x d
  set d' := reducedBohmMod w
  set x' := reducedBohmStart w
  have hg_dvd_x : g ∣ x := Nat.gcd_dvd_left x d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right x d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hx_pos
  have hx_fac : g * x' = x := Nat.mul_div_cancel' hg_dvd_x
  have hd_fac : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hg_odd : g % 2 = 1 := by
    obtain ⟨q, hq⟩ := hg_dvd_d
    by_contra hne
    have : g % 2 = 0 := by omega
    have : d % 2 = 0 := by rw [hq, Nat.mul_mod, this]; simp
    omega
  have hd'_odd : d' % 2 = 1 := by
    by_contra hne
    have : d' % 2 = 0 := by omega
    have : d % 2 = 0 := by rw [← hd_fac, Nat.mul_mod, this]; simp
    omega
  have hd'_pos : 1 ≤ d' := by omega
  have hx'_pos : 1 ≤ x' := by
    by_contra h0
    have : x' = 0 := by omega
    rw [this, Nat.mul_zero] at hx_fac
    omega
  have hgcd' : Nat.gcd x' d' = 1 := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdil := (TD_dilation_invariance g d' x' hg_odd).2.2 hd'_odd
  have hcyc' : TD_iter d' w.length x' = x' := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [← hdil.2.1 w.length, hd_fac, hx_fac, hcyc]
  have hpw' : TD_parityWord d' w.length x' = w := by
    rw [← hdil.2.2 w.length, hd_fac, hx_fac, hpw]
  have hcol_cyc' : collatzD_iter d' (w.length + w.count true) x' = x' := by
    obtain ⟨hbr, hcnt, _, _⟩ := TD_iter_eq_collatzD_iter d' hd'_odd w.length x'
    rw [hpw'] at hcnt
    rw [hcnt, ← hbr, hcyc']
  exact ⟨hd_odd, hd_pos, hx_pos, hrot_iter, hcyc, hcol_cyc, hpw,
    hg_odd, hd'_odd, hd'_pos, hx'_pos, hgcd', hcyc', hcol_cyc', hpw'⟩

/-- Helper: if `T_iter` is periodic on `x ≥ 1` and `x ∈ {1, 2}`, its parity word is
`[true, false]^r` (for `x = 1`) or `[false, true]^r` (for `x = 2`). -/
private lemma parityWord_trivial_T_cycle {L x : ℕ} (hL : 1 ≤ L) (hcyc : T_iter L x = x)
    (hx : x = 1 ∨ x = 2) :
    ∃ r : ℕ, 1 ≤ r ∧
      (parityWord L x = (List.replicate r [true, false]).flatten ∨
       parityWord L x = (List.replicate r [false, true]).flatten) := by
  have hT1 : ∀ t : ℕ, T_iter t 1 = if t % 2 = 0 then 1 else 2 := by
    intro t
    induction t with
    | zero => simp [T_iter]
    | succ t ih =>
      have hsr : T_iter (t + 1) 1 = T (T_iter t 1) := by
        have h1 : TD_iter 1 (t + 1) 1 = TD 1 (TD_iter 1 t 1) := TD_iter_succ_right 1 t 1
        have h2 := (TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.2
        have h3 := (TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.1
        rw [(h2 (t + 1) 1).2, (h2 t 1).2, (h3 _).2] at h1
        exact h1
      rw [hsr, ih]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
      · omega
  have hT2 : ∀ t : ℕ, T_iter t 2 = if t % 2 = 0 then 2 else 1 := by
    intro t
    have : T_iter t 2 = T_iter (t + 1) 1 := rfl
    rw [this, hT1 (t + 1)]
    split_ifs <;> omega
  have hpw1 : ∀ r : ℕ, parityWord (2 * r) 1 = (List.replicate r [true, false]).flatten := by
    intro r
    induction r with
    | zero => simp [parityWord]
    | succ r ih =>
      have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
      have hstep : parityWord (2 * r + 2) 1 =
          parityWord (2 * r) 1 ++
            [decide (T_iter (2 * r) 1 % 2 = 1), decide (T_iter (2 * r + 1) 1 % 2 = 1)] := by
        have h1 : parityWord (2 * r + 2) 1 =
            parityWord (2 * r + 1) 1 ++ [decide (T_iter (2 * r + 1) 1 % 2 = 1)] := by
          unfold parityWord; rw [List.ofFn_succ', List.concat_eq_append]; rfl
        have h0 : parityWord (2 * r + 1) 1 =
            parityWord (2 * r) 1 ++ [decide (T_iter (2 * r) 1 % 2 = 1)] := by
          unfold parityWord; rw [List.ofFn_succ', List.concat_eq_append]; rfl
        rw [h1, h0, List.append_assoc]; rfl
      rw [h2, hstep, ih, hT1 (2 * r), hT1 (2 * r + 1)]
      have hev : (2 * r) % 2 = 0 := by omega
      have hod : ¬ (2 * r + 1) % 2 = 0 := by omega
      simp only [hev, hod, ↓reduceIte]
      rw [List.replicate_succ', List.flatten_append]
      simp
  have hpw2 : ∀ r : ℕ, parityWord (2 * r) 2 = (List.replicate r [false, true]).flatten := by
    intro r
    induction r with
    | zero => simp [parityWord]
    | succ r ih =>
      have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
      have hstep : parityWord (2 * r + 2) 2 =
          parityWord (2 * r) 2 ++
            [decide (T_iter (2 * r) 2 % 2 = 1), decide (T_iter (2 * r + 1) 2 % 2 = 1)] := by
        have h1 : parityWord (2 * r + 2) 2 =
            parityWord (2 * r + 1) 2 ++ [decide (T_iter (2 * r + 1) 2 % 2 = 1)] := by
          unfold parityWord; rw [List.ofFn_succ', List.concat_eq_append]; rfl
        have h0 : parityWord (2 * r + 1) 2 =
            parityWord (2 * r) 2 ++ [decide (T_iter (2 * r) 2 % 2 = 1)] := by
          unfold parityWord; rw [List.ofFn_succ', List.concat_eq_append]; rfl
        rw [h1, h0, List.append_assoc]; rfl
      rw [h2, hstep, ih, hT2 (2 * r), hT2 (2 * r + 1)]
      have hev : (2 * r) % 2 = 0 := by omega
      have hod : ¬ (2 * r + 1) % 2 = 0 := by omega
      simp only [hev, hod, ↓reduceIte]
      rw [List.replicate_succ', List.flatten_append]
      simp
  rcases hx with rfl | rfl
  · have hevL : L % 2 = 0 := by
      rw [hT1 L] at hcyc
      by_contra hne
      simp [hne] at hcyc
    refine ⟨L / 2, by omega, Or.inl ?_⟩
    have hL2 : L = 2 * (L / 2) := by omega
    conv_lhs => rw [hL2]
    exact hpw1 (L / 2)
  · have hevL : L % 2 = 0 := by
      rw [hT2 L] at hcyc
      by_contra hne
      simp [hne] at hcyc
    refine ⟨L / 2, by omega, Or.inr ?_⟩
    have hL2 : L = 2 * (L / 2) := by omega
    conv_lhs => rw [hL2]
    exact hpw2 (L / 2)

/-- Helper: `TD_parityWord 1 = parityWord`. -/
private lemma TD_parityWord_one (K n : ℕ) : TD_parityWord 1 K n = parityWord K n := by
  unfold TD_parityWord parityWord
  congr 1
  funext i
  rw [((TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.2 i.val n).2]

/-- **Pillar 2.5 (`collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one`):**
Frozen `Collatz.iter` has NO nontrivial periodic orbit if and only if EVERY non-trivial positive
binary word `w` (`1 ≤ w.count true`, `3^(w.count true) < 2^w.length`, `w ∉ {[true, false]^r,
[false, true]^r}`) has reduced primitive Böhm–Sontacchi modulus `1 < reducedBohmMod w`. -/
theorem collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one :
    (∀ n L : ℕ, ¬ IsNontrivialFrozenCycle n L) ↔
    (∀ w : List Bool,
      1 ≤ w.count true →
      3 ^ (w.count true) < 2 ^ w.length →
      (∀ r : ℕ, w ≠ (List.replicate r [true, false]).flatten ∧
                w ≠ (List.replicate r [false, true]).flatten) →
      1 < reducedBohmMod w) := by
  constructor
  · intro hno w hk hpow hnt
    have hreal := every_bohm_word_realizes_3n_plus_d_cycle w hk hpow
    set d' := reducedBohmMod w
    set x' := reducedBohmStart w
    have hd'_ge1 : 1 ≤ d' := hreal.2.2.2.2.2.2.2.2.2.1
    by_contra hle1
    have hd'_eq1 : d' = 1 := by omega
    have hcyc_TD : TD_iter 1 w.length x' = x' := by rw [← hd'_eq1]; exact hreal.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcyc_col : collatzD_iter 1 (w.length + w.count true) x' = x' := by
      rw [← hd'_eq1]; exact hreal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpw_TD : TD_parityWord 1 w.length x' = w := by
      rw [← hd'_eq1]; exact hreal.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h1 := (TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.2
    have hcyc_iter : Collatz.iter (w.length + w.count true) x' = x' := by
      rw [← (h1 (w.length + w.count true) x').1]; exact hcyc_col
    have hcyc_T : T_iter w.length x' = x' := by
      rw [← (h1 w.length x').2]; exact hcyc_TD
    have hpw_eq : parityWord w.length x' = w := by
      rw [← TD_parityWord_one]; exact hpw_TD
    have hx'_pos : 1 ≤ x' := hreal.2.2.2.2.2.2.2.2.2.2.1
    have hlen_pos : 1 ≤ w.length := by
      cases w with
      | nil => simp at hk
      | cons _ _ => simp
    -- Since no nontrivial cycle exists, x' must be in {1, 2, 4}; in fact T_iter periodic rules out 4!
    have htriv : x' = 1 ∨ x' = 2 ∨ x' = 4 := by
      by_contra hnot
      have hnt_cyc : IsNontrivialFrozenCycle x' (w.length + w.count true) :=
        (nontrivial_frozen_cycle_of_odd_gt_one.1 x' (w.length + w.count true)).mpr
          ⟨by omega, hcyc_iter, by omega, by tauto, by tauto, by tauto⟩
      exact hno x' (w.length + w.count true) hnt_cyc
    have hx12 : x' = 1 ∨ x' = 2 := by
      rcases htriv with h1 | h2 | h4
      · exact Or.inl h1
      · exact Or.inr h2
      · -- T_iter L 4 can never equal 4 for L ≥ 1 because T 4 = 2 and T_iter _ 2 ∈ {1, 2}
        exfalso
        rw [h4] at hcyc_T
        have hL1 : w.length = (w.length - 1) + 1 := by omega
        rw [hL1] at hcyc_T
        have hstep4 : T_iter ((w.length - 1) + 1) 4 = T_iter (w.length - 1) 2 := rfl
        rw [hstep4] at hcyc_T
        have hmem2 : ∀ t : ℕ, T_iter t 2 = 1 ∨ T_iter t 2 = 2 := by
          intro t
          induction t with
          | zero => exact Or.inr rfl
          | succ t ih =>
            have hsr : T_iter (t + 1) 2 = T (T_iter t 2) := by
              have ha := TD_iter_succ_right 1 t 2
              rw [(h1 (t + 1) 2).2, (h1 t 2).2, ((TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.1 _).2] at ha
              exact ha
            rw [hsr]
            rcases ih with h | h <;> rw [h] <;> [exact Or.inr rfl; exact Or.inl rfl]
        rcases hmem2 (w.length - 1) with h | h <;> omega
    obtain ⟨r, _, hwr⟩ := parityWord_trivial_T_cycle hlen_pos hcyc_T hx12
    rw [hpw_eq] at hwr
    rcases hwr with htf | hft
    · exact (hnt r).1 htf
    · exact (hnt r).2 hft
  · intro hall n L hcyc_nt
    -- Take the odd minimum element x_min ≥ 3 of the cycle
    obtain ⟨_, _, _, _, x_min, hxmin_mem, _, hxmin_odd, hxmin_ge3, _, _, _, _, _, _⟩ :=
      frozen_cycle_exact_step_ratio_and_min hcyc_nt
    obtain ⟨i, _, hi⟩ := hxmin_mem
    have hcyc_x : Collatz.iter L x_min = x_min := by
      rw [← hi, ← iter_add, Nat.add_comm i L, iter_add, hcyc_nt.2.1]
    have hT_cyc : ∃ L' : ℕ, 1 ≤ L' ∧ T_iter L' x_min = x_min := by
      have hcol_to_T : ∀ t m : ℕ, Collatz.iter t m % 2 = 1 →
          ∃ s : ℕ, s + onesCount s m = t ∧ T_iter s m = Collatz.iter t m := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro m hm_odd
          cases t with
          | zero => exact ⟨0, rfl, rfl⟩
          | succ t =>
            by_cases hm0 : m % 2 = 0
            · have hstep : Collatz.iter (t + 1) m = Collatz.iter t (m / 2) := by
                change Collatz.iter t (Collatz.step m) = _
                simp [Collatz.step, hm0]
              rw [hstep] at hm_odd ⊢
              obtain ⟨s, hs_eq, hs_val⟩ := ih t (by omega) (m / 2) hm_odd
              have hT_step : T m = m / 2 := by simp [T, hm0]
              refine ⟨s + 1, ?_, ?_⟩
              · have hoc : onesCount (s + 1) m = onesCount s (T m) := by
                  have hbridge := (terras_compressed_bridge (s + 1) m).1
                  -- Direct count via TD_onesCount
                  have h1 : ∀ u y : ℕ, onesCount u y = TD_onesCount 1 u y := by
                    intro u y
                    have hcnt := (TD_iter_eq_collatzD_iter 1 rfl u y).2.1
                    rw [TD_parityWord_one] at hcnt
                    -- count_true_parityWord: (parityWord u y).count true = onesCount u y
                    clear hcnt
                    induction u with
                    | zero => rfl
                    | succ u ihu =>
                      have hpw1 : TD_onesCount 1 (u + 1) y =
                          (if TD_iter 1 u y % 2 = 1 then 1 else 0) + TD_onesCount 1 u y := rfl
                      have hoc1 : onesCount (u + 1) y =
                          onesCount u y + T_iter u y % 2 := by
                        unfold onesCount
                        rw [Finset.sum_range_succ]
                      rw [hpw1, hoc1, ← ihu, ((TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.2 u y).2]
                      split_ifs <;> omega
                  rw [h1, h1]
                  have hcnt1 := (TD_iter_eq_collatzD_iter 1 rfl (s + 1) m).2.1
                  have hcnt2 := (TD_iter_eq_collatzD_iter 1 rfl s (T m)).2.1
                  rw [← hcnt1, ← hcnt2]
                  have hpw_cons : TD_parityWord 1 (s + 1) m =
                      decide (m % 2 = 1) :: TD_parityWord 1 s (T m) := by
                    apply List.ext_getElem
                    · simp [TD_parityWord]
                    · intro j hj1 hj2
                      cases j with
                      | zero => simp [TD_parityWord, TD_iter]
                      | succ j =>
                        simp only [TD_parityWord, List.getElem_ofFn, List.getElem_cons_succ]
                        have hT1 : TD 1 m = T m := rfl
                        simp [TD_iter, hT1]
                  rw [hpw_cons]
                  have hdec : decide (m % 2 = 1) = false := by simp [hm0]
                  rw [hdec, List.count_cons_of_ne (by decide)]
                rw [hoc, hT_step]; omega
              · change T_iter s (T m) = _
                rw [hT_step, hs_val]
            · have hm1 : m % 2 = 1 := by omega
              cases t with
              | zero =>
                -- Collatz.iter 1 m = 3*m + 1 is even, contradicting hm_odd
                change (Collatz.step m) % 2 = 1 at hm_odd
                simp [Collatz.step, hm0] at hm_odd
                omega
              | succ t =>
                have hstep2 : Collatz.iter (t + 2) m = Collatz.iter t ((3 * m + 1) / 2) := by
                  change Collatz.iter t (Collatz.step (Collatz.step m)) = _
                  have hev3 : (3 * m + 1) % 2 = 0 := by omega
                  simp [Collatz.step, hm0, hev3]
                rw [hstep2] at hm_odd ⊢
                obtain ⟨s, hs_eq, hs_val⟩ := ih t (by omega) ((3 * m + 1) / 2) hm_odd
                have hT_step : T m = (3 * m + 1) / 2 := by simp [T, hm0]
                refine ⟨s + 1, ?_, ?_⟩
                · have h1 : ∀ u y : ℕ, onesCount u y = TD_onesCount 1 u y := by
                    intro u y
                    induction u with
                    | zero => rfl
                    | succ u ihu =>
                      have hpw1 : TD_onesCount 1 (u + 1) y =
                          (if TD_iter 1 u y % 2 = 1 then 1 else 0) + TD_onesCount 1 u y := rfl
                      have hoc1 : onesCount (u + 1) y =
                          onesCount u y + T_iter u y % 2 := by
                        unfold onesCount; rw [Finset.sum_range_succ]
                      rw [hpw1, hoc1, ← ihu, ((TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.2 u y).2]
                      split_ifs <;> omega
                  have hoc : onesCount (s + 1) m = onesCount s (T m) + 1 := by
                    rw [h1, h1]
                    have hcnt1 := (TD_iter_eq_collatzD_iter 1 rfl (s + 1) m).2.1
                    have hcnt2 := (TD_iter_eq_collatzD_iter 1 rfl s (T m)).2.1
                    rw [← hcnt1, ← hcnt2]
                    have hpw_cons : TD_parityWord 1 (s + 1) m =
                        decide (m % 2 = 1) :: TD_parityWord 1 s (T m) := by
                      apply List.ext_getElem
                      · simp [TD_parityWord]
                      · intro j hj1 hj2
                        cases j with
                        | zero => simp [TD_parityWord, TD_iter]
                        | succ j =>
                          simp only [TD_parityWord, List.getElem_ofFn, List.getElem_cons_succ]
                          have hT1 : TD 1 m = T m := rfl
                          simp [TD_iter, hT1]
                    rw [hpw_cons]
                    have hdec : decide (m % 2 = 1) = true := by simp [hm1]
                    rw [hdec, List.count_cons_self]
                  rw [hoc, hT_step]; omega
                · change T_iter s (T m) = _
                  rw [hT_step, hs_val]
      obtain ⟨s, hs_eq, hs_val⟩ := hcol_to_T L x_min (by rw [hcyc_x]; exact hxmin_odd)
      rw [hcyc_x] at hs_val
      have hs_pos : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        subst hs0
        simp [onesCount] at hs_eq
        omega
      exact ⟨s, hs_pos, hs_val⟩
    obtain ⟨L', hL'_pos, hT_cyc'⟩ := hT_cyc
    have hTD1 : TD_iter 1 L' x_min = x_min := by
      rw [((TD_iter_eq_collatzD_iter 1 rfl 0 0).2.2.2 L' x_min).2]; exact hT_cyc'
    have hk_TD : 1 ≤ TD_onesCount 1 L' x_min := by
      have hcnt := (TD_iter_eq_collatzD_iter 1 rfl L' x_min).2.1
      rw [← hcnt]
      have h0 : (TD_parityWord 1 L' x_min)[0]'(by simp [TD_parityWord]; omega) = true := by
        simp [TD_parityWord, TD_iter, hxmin_odd]
      have hmem : true ∈ TD_parityWord 1 L' x_min := by
        rw [← h0]; exact List.getElem_mem _
      exact List.count_pos_iff.mpr hmem
    have hbohm := TD_cycle_bohm_sontacchi_identity (d := 1) rfl (by omega) hTD1 hk_TD
    set w := TD_parityWord 1 L' x_min
    have hmod1 : reducedBohmMod w = 1 := (hbohm.2.2.2.2 (Nat.gcd_one_right x_min)).1
    have hnt_w : ∀ r : ℕ, w ≠ (List.replicate r [true, false]).flatten ∧
        w ≠ (List.replicate r [false, true]).flatten := by
      intro r
      constructor
      · intro htf
        have hlen_w : w.length = L' := hbohm.1
        have hpw_w : w = parityWord L' x_min := TD_parityWord_one L' x_min
        have hbern : bernsteinRat w = (x_min : ℚ) := by
          unfold bernsteinRat wordDen
          have hpow := hbohm.2.2.1
          have hdioph := hbohm.2.2.2.1
          simp only [one_mul] at hdioph
          have hden_eq : ((wordDen w : ℚ)) =
              ((2 ^ w.length - 3 ^ w.count true : ℕ) : ℚ) := by
            unfold wordDen
            rw [Nat.cast_sub (le_of_lt hpow)]; push_cast; rfl
          change (wordBohmNum w : ℚ) / (wordDen w : ℚ) = (x_min : ℚ)
          rw [hden_eq, div_eq_iff (by
            have : 0 < 2 ^ w.length - 3 ^ w.count true := by omega
            exact_mod_cast (show 2 ^ w.length - 3 ^ w.count true ≠ 0 by omega)), mul_comm]
          exact_mod_cast hdioph.symm
        have hcorr := bohm_sontacchi_nontrivial_correspondence x_min hxmin_odd w (by omega) hbern
        exact (hcorr.2.2.2.mp (by omega)) r htf
      · intro hft
        cases r with
        | zero =>
          simp only [List.replicate_zero, List.flatten_nil] at hft
          have hlen_w : w.length = L' := hbohm.1
          rw [hft] at hlen_w
          simp at hlen_w; omega
        | succ r =>
          have h0 : w[0]? = some true := by
            have hlt0 : 0 < w.length := by rw [hbohm.1]; omega
            rw [List.getElem?_eq_getElem hlt0]
            simp [w, TD_parityWord, TD_iter, hxmin_odd]
          rw [hft] at h0
          simp [List.replicate_succ] at h0
    have hgt1 := hall w (by rw [hbohm.2.1]; exact hk_TD) hbohm.2.2.1 hnt_w
    omega

/-- **Pillar 2.6 (`collatz_no_nontrivial_odd_cycle_iff_reduced_bohm_modulus_gt_one`):**
Clean odd-start specialization: frozen `Collatz.iter` has no odd cycle with `n > 1` if and only if
every positive binary word starting with `true` and not of the form `[true, false]^r` has
`1 < reducedBohmMod w`. -/
theorem collatz_no_nontrivial_odd_cycle_iff_reduced_bohm_modulus_gt_one :
    (∀ n L : ℕ, 1 < n → n % 2 = 1 → 1 ≤ L → Collatz.iter L n ≠ n) ↔
    (∀ w : List Bool,
      w.head? = some true →
      3 ^ (w.count true) < 2 ^ w.length →
      (∀ r : ℕ, w ≠ (List.replicate r [true, false]).flatten) →
      1 < reducedBohmMod w) := by
  have heq_odd : (∀ n L : ℕ, 1 < n → n % 2 = 1 → 1 ≤ L → Collatz.iter L n ≠ n) ↔
      (∀ n L : ℕ, ¬ IsNontrivialFrozenCycle n L) := by
    constructor
    · intro hodd n L hnt
      obtain ⟨_, _, _, _, x_min, hxmin_mem, _, hxmin_odd, hxmin_ge3, _, _, _, _, _, _⟩ :=
        frozen_cycle_exact_step_ratio_and_min hnt
      obtain ⟨i, _, hi⟩ := hxmin_mem
      have hcyc_x : Collatz.iter L x_min = x_min := by
        rw [← hi, ← iter_add, Nat.add_comm i L, iter_add, hnt.2.1]
      exact hodd x_min L (by omega) hxmin_odd hnt.1 hcyc_x
    · intro hno n L hn hodd hL hcyc
      exact hno n L (nontrivial_frozen_cycle_of_odd_gt_one.2 n L hn hodd hL hcyc)
  rw [heq_odd, collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one]
  constructor
  · intro hall w hhead hpow hnt
    cases w with
    | nil => simp at hhead
    | cons b w' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      apply hall (true :: w') (by simp) hpow
      intro r
      refine ⟨hnt r, ?_⟩
      cases r with
      | zero => simp
      | succ r => simp [List.replicate_succ]
  · intro hall_odd w hk hpow hnt
    -- Rotate w to start with true (preserving length, count true, reducedBohmMod, and nontriviality)
    have hex_true : ∃ (i : ℕ) (hi : i < w.length), w[i]'hi = true := by
      have hmem : true ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨i, hi, hget⟩
    obtain ⟨i, hi, hgeti⟩ := hex_true
    let u := w.rotate i
    have hu_len : u.length = w.length := by simp [u]
    have hu_cnt : u.count true = w.count true := (List.rotate_perm w i).count_eq true
    have hu_head : u.head? = some true := by
      have hpos : 0 < u.length := by rw [hu_len]; omega
      rw [List.head?_eq_getElem?]
      simp only [List.getElem?_eq_getElem hpos, Option.some.injEq]
      simp only [u, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hi, hgeti]
    have hu_pow : 3 ^ u.count true < 2 ^ u.length := by rw [hu_len, hu_cnt]; exact hpow
    have hu_nt : ∀ r : ℕ, u ≠ (List.replicate r [true, false]).flatten := by
      intro r htf
      -- Rotating `[true, false]^r` by any `s` yields `[true, false]^r` or `[false, true]^r`
      have hget_tf : ∀ (m j : ℕ) (hj : j < ((List.replicate m [true, false]).flatten).length),
          ((List.replicate m [true, false]).flatten)[j]'hj = decide (j % 2 = 0) := by
        intro m
        induction m with
        | zero => intro j hj; simp at hj
        | succ m ihm =>
          intro j hj
          cases j with
          | zero => simp [List.replicate_succ]
          | succ j =>
            cases j with
            | zero => simp [List.replicate_succ]
            | succ j =>
              simp only [List.replicate_succ, List.flatten_cons, List.cons_append,
                List.nil_append, List.getElem_cons_succ]
              rw [ihm j (by simp at hj ⊢; omega)]
              apply decide_eq_decide.mpr; omega
      have hget_ft : ∀ (m j : ℕ) (hj : j < ((List.replicate m [false, true]).flatten).length),
          ((List.replicate m [false, true]).flatten)[j]'hj = decide (j % 2 = 1) := by
        intro m
        induction m with
        | zero => intro j hj; simp at hj
        | succ m ihm =>
          intro j hj
          cases j with
          | zero => simp [List.replicate_succ]
          | succ j =>
            cases j with
            | zero => simp [List.replicate_succ]
            | succ j =>
              simp only [List.replicate_succ, List.flatten_cons, List.cons_append,
                List.nil_append, List.getElem_cons_succ]
              rw [ihm j (by simp at hj ⊢; omega)]
              apply decide_eq_decide.mpr; omega
      have hrot_tf : ∀ s : ℕ, ((List.replicate r [true, false]).flatten).rotate s =
          (List.replicate r [true, false]).flatten ∨
          ((List.replicate r [true, false]).flatten).rotate s =
          (List.replicate r [false, true]).flatten := by
        intro s
        have hlen_tf : ((List.replicate r [true, false]).flatten).length = 2 * r := by
          simp [Nat.mul_comm]
        have hlen_ft : ((List.replicate r [false, true]).flatten).length = 2 * r := by
          simp [Nat.mul_comm]
        by_cases hs : s % 2 = 0
        · left
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            rw [List.getElem_rotate, hget_tf r _ _, hget_tf r _ _]
            apply decide_eq_decide.mpr
            rw [hlen_tf]
            have hmod : (j + s) % (2 * r) % 2 = (j + s) % 2 := Nat.mod_mul_right_mod (j + s) 2 r
            omega
        · right
          apply List.ext_getElem
          · rw [List.length_rotate, hlen_tf, hlen_ft]
          · intro j hj1 hj2
            rw [List.getElem_rotate, hget_tf r _ _, hget_ft r _ _]
            apply decide_eq_decide.mpr
            rw [hlen_tf]
            have hmod : (j + s) % (2 * r) % 2 = (j + s) % 2 := Nat.mod_mul_right_mod (j + s) 2 r
            omega
      have hw_back : w = u.rotate (w.length - i) := by
        simp only [u, List.rotate_rotate]
        have : i + (w.length - i) = w.length := by omega
        rw [this, List.rotate_length]
      rcases hrot_tf (w.length - i) with h1 | h2
      · exact (hnt r).1 (by rw [hw_back, htf, h1])
      · exact (hnt r).2 (by rw [hw_back, htf, h2])
    -- Moreover reducedBohmMod u = reducedBohmMod w!
    have hmod_eq : reducedBohmMod u = reducedBohmMod w := by
      have hreal_w := every_bohm_word_realizes_3n_plus_d_cycle w hk hpow
      set d' := reducedBohmMod w
      set x' := reducedBohmStart w
      have hd'_odd : d' % 2 = 1 := hreal_w.2.2.2.2.2.2.2.2.1
      have hcyc' : TD_iter d' w.length x' = x' := hreal_w.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hpw' : TD_parityWord d' w.length x' = w := hreal_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hgcd' : Nat.gcd x' d' = 1 := hreal_w.2.2.2.2.2.2.2.2.2.2.2.1
      have hcop_step : ∀ m : ℕ, Nat.gcd m d' = 1 → Nat.gcd (TD d' m) d' = 1 := by
        intro m hgm
        have hgm' : Nat.Coprime m d' := hgm
        have h2mul : 2 * TD d' m = if m % 2 = 0 then m else 3 * m + d' := by
          unfold TD; split_ifs <;> omega
        have hcop_2TD : Nat.Coprime (2 * TD d' m) d' := by
          rw [h2mul]
          split_ifs
          · exact hgm'
          · have h3cop : Nat.Coprime 3 d' := by
              have hd_not3 : ¬ 3 ∣ (2 ^ w.length - 3 ^ w.count true) := by
                have h3dvd : 3 ∣ 3 ^ w.count true := dvd_pow_self 3 (by omega)
                have h2not : ¬ 3 ∣ 2 ^ w.length := by
                  intro h32
                  have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h32
                  omega
                intro hsub
                have : 3 ∣ (2 ^ w.length - 3 ^ w.count true) + 3 ^ w.count true :=
                  Nat.dvd_add hsub h3dvd
                rw [Nat.sub_add_cancel (le_of_lt hpow)] at this
                exact h2not this
              have hd'_not3 : ¬ 3 ∣ d' := by
                intro h3d'
                exact hd_not3 (dvd_trans h3d' (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
              exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hd'_not3
            have h3m : Nat.Coprime (3 * m) d' := h3cop.mul_left hgm'
            apply Nat.coprime_of_dvd'
            intro p hp hp1 hp2
            have hp3m : p ∣ 3 * m := (Nat.dvd_add_left hp2).mp hp1
            have hp_gcd : p ∣ Nat.gcd (3 * m) d' := Nat.dvd_gcd hp3m hp2
            rw [h3m] at hp_gcd
            exact (hp.not_dvd_one hp_gcd).elim
        apply Nat.coprime_of_dvd'
        intro p hp hp1 hp2
        have hp_2TD : p ∣ 2 * TD d' m := dvd_mul_of_dvd_right hp1 2
        have hp_gcd : p ∣ Nat.gcd (2 * TD d' m) d' := Nat.dvd_gcd hp_2TD hp2
        rw [hcop_2TD] at hp_gcd
        exact (hp.not_dvd_one hp_gcd).elim
      have hcop_iter : ∀ t : ℕ, Nat.gcd (TD_iter d' t x') d' = 1 := by
        intro t
        induction t with
        | zero => exact hgcd'
        | succ t iht => rw [TD_iter_succ_right]; exact hcop_step _ iht
      set y' := TD_iter d' i x'
      have hy'_cyc : TD_iter d' w.length y' = y' := by
        dsimp [y']
        rw [← TD_iter_add, Nat.add_comm i w.length, TD_iter_add, hcyc']
      have hy'_pw : TD_parityWord d' w.length y' = u := by
        apply List.ext_getElem
        · rw [hu_len]; simp [TD_parityWord]
        · intro j hj1 hj2
          simp only [TD_parityWord, List.getElem_ofFn, u, List.getElem_rotate]
          dsimp [y']
          rw [← TD_iter_add]
          have hmod := TD_iter_mod_period hcyc' (i + j)
          rw [hmod]
          have hidx_lt : (i + j) % w.length < w.length := Nat.mod_lt _ (by omega)
          have hget_w : w[(i + j) % w.length]'hidx_lt =
              (TD_parityWord d' w.length x')[(i + j) % w.length]'(by simp [TD_parityWord]; exact hidx_lt) := by
            congr 1; exact hpw'.symm
          have hcomm : (j + i) % w.length = (i + j) % w.length := by rw [Nat.add_comm]
          simp only [hcomm]
          rw [hget_w]
          simp [TD_parityWord]
      have hy'_pos : 1 ≤ y' := by
        by_contra h0
        have hy0 : y' = 0 := by omega
        have h0cyc : TD_iter d' (w.length - i) y' = x' := by
          dsimp [y']
          rw [← TD_iter_add]
          have : i + (w.length - i) = w.length := by omega
          rw [this, hcyc']
        have hzero_stay : ∀ t : ℕ, TD_iter d' t 0 = 0 := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht => change TD_iter d' t (TD d' 0) = 0; simp [TD, iht]
        rw [hy0, hzero_stay] at h0cyc
        have hx'_pos : 1 ≤ x' := hreal_w.2.2.2.2.2.2.2.2.2.2.1
        omega
      have hy'_cnt : 1 ≤ TD_onesCount d' w.length y' := by
        have hcnt := (TD_iter_eq_collatzD_iter d' hd'_odd w.length y').2.1
        rw [← hcnt, hy'_pw, hu_cnt]; exact hk
      have hbohm_y := TD_cycle_bohm_sontacchi_identity hd'_odd hy'_pos hy'_cyc hy'_cnt
      rw [hy'_pw] at hbohm_y
      exact (hbohm_y.2.2.2.2 (hcop_iter i)).1
    rw [← hmod_eq]
    exact hall_odd u hu_head hu_pow hu_nt

/-! ### Verified Primitive `3n + d` Multi-Cycle Atlas -/

/-- Exact pure-Bool kernel checker for a single primitive `3n + d` cycle entry:
verifies odd `d`, `gcd(x, d) = 1`, exact word length/count, exact `TD_iter d L x = x`,
exact minimal period `L`, exact parity word `w`, and exact orbit minimum `x`. -/
private def checkPrimitiveCycle (d x L k : ℕ) (w : List Bool) : Bool :=
  decide (d % 2 = 1) &&
  decide (1 ≤ d) &&
  decide (1 ≤ x) &&
  decide (1 ≤ L) &&
  decide (1 ≤ k) &&
  decide (Nat.gcd x d = 1) &&
  decide (w.length = L) &&
  decide (w.count true = k) &&
  decide (TD_iter d L x = x) &&
  (List.range L).all (fun t =>
    decide (t = 0 ∨ TD_iter d t x ≠ x) &&
    decide (x ≤ TD_iter d t x) &&
    decide (decide (TD_iter d t x % 2 = 1) = w.getD t false))

/-- Exact pure-Bool kernel checker for pairwise disjointness of two periodic `TD d` orbits. -/
private def checkOrbitsDisjoint (d x₁ L₁ x₂ L₂ : ℕ) : Bool :=
  (List.range L₁).all (fun i =>
    (List.range L₂).all (fun j =>
      decide (TD_iter d i x₁ ≠ TD_iter d j x₂)))

/-- Compact predicate bundling all verified properties of a primitive `3n + d` cycle. -/
def IsVerifiedPrimitiveCycle (d x L k : ℕ) (w : List Bool) : Prop :=
  d % 2 = 1 ∧ 1 ≤ x ∧ Nat.gcd x d = 1 ∧
  w.length = L ∧ w.count true = k ∧
  TD_iter d L x = x ∧
  collatzD_iter d (L + k) x = x ∧
  TD_parityWord d L x = w ∧
  reducedBohmMod w = d ∧
  reducedBohmStart w = x ∧
  (∀ t : ℕ, 1 ≤ t → t < L → TD_iter d t x ≠ x) ∧
  (∀ t : ℕ, x ≤ TD_iter d t x)

private lemma checkPrimitiveCycle_sound {d x L k : ℕ} {w : List Bool}
    (h : checkPrimitiveCycle d x L k w = true) :
    IsVerifiedPrimitiveCycle d x L k w := by
  unfold checkPrimitiveCycle at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd_odd, hd_pos⟩, hx_pos⟩, hL_pos⟩, hk_pos⟩, hgcd⟩, hw_len⟩, hw_cnt⟩, hcyc⟩, hall⟩ := h
  have hpw : TD_parityWord d L x = w := by
    apply List.ext_getElem
    · simp [TD_parityWord, hw_len]
    · intro i hi1 hi2
      simp only [TD_parityWord, List.getElem_ofFn]
      have hi := (hall i (by simp [TD_parityWord] at hi1; exact hi1)).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at hi
      simpa using hi
  have hcnt : TD_onesCount d L x = k := by
    have h1 := (TD_iter_eq_collatzD_iter d hd_odd L x).2.1
    rw [hpw, hw_cnt] at h1
    exact h1.symm
  have hcol : collatzD_iter d (L + k) x = x := by
    have hbr := (TD_iter_eq_collatzD_iter d hd_odd L x).1
    rw [hcnt] at hbr
    rw [← hbr, hcyc]
  have hbohm := TD_cycle_bohm_sontacchi_identity hd_odd hx_pos hcyc (by omega)
  rw [hpw] at hbohm
  obtain ⟨hmod, hstart⟩ := hbohm.2.2.2.2 hgcd
  refine ⟨hd_odd, hx_pos, hgcd, hw_len, hw_cnt, hcyc, hcol, hpw, hmod, hstart, ?_, ?_⟩
  · intro t ht1 htl
    have h1 := (hall t htl).1.1
    rcases h1 with h0 | hne
    · omega
    · exact hne
  · intro t
    rw [TD_iter_mod_period hcyc t]
    exact (hall (t % L) (Nat.mod_lt t (by omega))).1.2

private lemma checkOrbitsDisjoint_sound {d x₁ L₁ x₂ L₂ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hcyc₁ : TD_iter d L₁ x₁ = x₁) (hcyc₂ : TD_iter d L₂ x₂ = x₂)
    (h : checkOrbitsDisjoint d x₁ L₁ x₂ L₂ = true) :
    ∀ t₁ t₂ : ℕ, TD_iter d t₁ x₁ ≠ TD_iter d t₂ x₂ := by
  unfold checkOrbitsDisjoint at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro t₁ t₂
  rw [TD_iter_mod_period hcyc₁ t₁, TD_iter_mod_period hcyc₂ t₂]
  exact h (t₁ % L₁) (Nat.mod_lt t₁ (by omega)) (t₂ % L₂) (Nat.mod_lt t₂ (by omega))

/-- Compact helper to decode a `"10..."` string into a `List Bool`. -/
def bitsOfString (s : String) : List Bool :=
  s.toList.map (· == '1')

/-- **Pillar 2.7 (`three_n_plus_d_primitive_cycle_atlas`):**
Explicit kernel-verified atlas of **25 primitive (`Nat.gcd x d = 1`) cycles of `3n + d`** across
all 8 moduli `d ∈ {5, 7, 11, 13, 17, 19, 23, 25}`, with exact compressed and uncompressed periods,
exact minimal periods, exact orbit minima, exact Böhm–Sontacchi words (`reducedBohmMod w = d`,
`reducedBohmStart w = x`), and full pairwise orbit disjointness at every multi-cycle modulus:
- `d = 5`: **5** pairwise-disjoint primitive cycles (`x_min ∈ {1, 19, 23, 187, 347}`),
- `d = 7`: **1** primitive cycle (`x_min = 5`),
- `d = 11`: **2** pairwise-disjoint primitive cycles (`x_min ∈ {1, 13}`),
- `d = 13`: **9** pairwise-disjoint primitive cycles (`x_min ∈ {1, 131, 211, 227, 251, 259, 283, 287, 319}` —
  including ALL 7 length-8 necklaces of `2^8 - 3^5 = 13`!),
- `d = 17`: **2** pairwise-disjoint primitive cycles (`x_min ∈ {1, 23}`),
- `d = 19`: **1** primitive cycle (`x_min = 5`),
- `d = 23`: **3** pairwise-disjoint primitive cycles (`x_min ∈ {5, 7, 41}`),
- `d = 25`: **2** pairwise-disjoint primitive cycles (`x_min ∈ {7, 17}`). -/
theorem three_n_plus_d_primitive_cycle_atlas :
    -- d = 5: 5 pairwise-disjoint primitive cycles
    (IsVerifiedPrimitiveCycle 5 1 3 1 (bitsOfString "100") ∧
     IsVerifiedPrimitiveCycle 5 19 5 3 (bitsOfString "11100") ∧
     IsVerifiedPrimitiveCycle 5 23 5 3 (bitsOfString "11010") ∧
     IsVerifiedPrimitiveCycle 5 187 27 17 (bitsOfString "111111011101101001011110000") ∧
     IsVerifiedPrimitiveCycle 5 347 27 17 (bitsOfString "111110011111010100011011010") ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 1 ≠ TD_iter 5 t₂ 19) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 1 ≠ TD_iter 5 t₂ 23) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 1 ≠ TD_iter 5 t₂ 187) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 1 ≠ TD_iter 5 t₂ 347) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 19 ≠ TD_iter 5 t₂ 23) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 19 ≠ TD_iter 5 t₂ 187) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 19 ≠ TD_iter 5 t₂ 347) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 23 ≠ TD_iter 5 t₂ 187) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 23 ≠ TD_iter 5 t₂ 347) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 187 ≠ TD_iter 5 t₂ 347)) ∧
    -- d = 7: 1 primitive cycle
    IsVerifiedPrimitiveCycle 7 5 4 2 (bitsOfString "1100") ∧
    -- d = 11: 2 pairwise-disjoint primitive cycles
    (IsVerifiedPrimitiveCycle 11 1 6 2 (bitsOfString "110000") ∧
     IsVerifiedPrimitiveCycle 11 13 14 8 (bitsOfString "11101011100100") ∧
     (∀ t₁ t₂, TD_iter 11 t₁ 1 ≠ TD_iter 11 t₂ 13)) ∧
    -- d = 13: 9 pairwise-disjoint primitive cycles (incl. all 7 length-8 necklaces of 2^8 - 3^5 = 13)
    (IsVerifiedPrimitiveCycle 13 1 4 1 (bitsOfString "1000") ∧
     IsVerifiedPrimitiveCycle 13 131 24 15 (bitsOfString "111100111111011011010000") ∧
     IsVerifiedPrimitiveCycle 13 211 8 5 (bitsOfString "11111000") ∧
     IsVerifiedPrimitiveCycle 13 227 8 5 (bitsOfString "11110100") ∧
     IsVerifiedPrimitiveCycle 13 251 8 5 (bitsOfString "11101100") ∧
     IsVerifiedPrimitiveCycle 13 259 8 5 (bitsOfString "11110010") ∧
     IsVerifiedPrimitiveCycle 13 283 8 5 (bitsOfString "11101010") ∧
     IsVerifiedPrimitiveCycle 13 287 8 5 (bitsOfString "11011100") ∧
     IsVerifiedPrimitiveCycle 13 319 8 5 (bitsOfString "11011010") ∧
     (∀ p ∈ [(1, 4), (131, 24), (211, 8), (227, 8), (251, 8), (259, 8), (283, 8), (287, 8), (319, 8)],
      ∀ q ∈ [(1, 4), (131, 24), (211, 8), (227, 8), (251, 8), (259, 8), (283, 8), (287, 8), (319, 8)],
      p.1 ≠ q.1 → ∀ t₁ t₂, TD_iter 13 t₁ p.1 ≠ TD_iter 13 t₂ q.1)) ∧
    -- d = 17: 2 pairwise-disjoint primitive cycles
    (IsVerifiedPrimitiveCycle 17 1 7 2 (bitsOfString "1010000") ∧
     IsVerifiedPrimitiveCycle 17 23 31 18 (bitsOfString "1110110100111101010111000110010") ∧
     (∀ t₁ t₂, TD_iter 17 t₁ 1 ≠ TD_iter 17 t₂ 23)) ∧
    -- d = 19: 1 primitive cycle
    IsVerifiedPrimitiveCycle 19 5 11 5 (bitsOfString "11101000100") ∧
    -- d = 23: 3 pairwise-disjoint primitive cycles
    (IsVerifiedPrimitiveCycle 23 5 5 2 (bitsOfString "11000") ∧
     IsVerifiedPrimitiveCycle 23 7 5 2 (bitsOfString "10100") ∧
     IsVerifiedPrimitiveCycle 23 41 43 26 (bitsOfString "1111110111010111100010101111010000111001010") ∧
     (∀ t₁ t₂, TD_iter 23 t₁ 5 ≠ TD_iter 23 t₂ 7) ∧
     (∀ t₁ t₂, TD_iter 23 t₁ 5 ≠ TD_iter 23 t₂ 41) ∧
     (∀ t₁ t₂, TD_iter 23 t₁ 7 ≠ TD_iter 23 t₂ 41)) ∧
    -- d = 25: 2 pairwise-disjoint primitive cycles
    (IsVerifiedPrimitiveCycle 25 7 16 8 (bitsOfString "1111101000011000") ∧
     IsVerifiedPrimitiveCycle 25 17 8 4 (bitsOfString "10110100") ∧
     (∀ t₁ t₂, TD_iter 25 t₁ 7 ≠ TD_iter 25 t₂ 17)) := by
  have c5_1 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 5 1 3 1 (bitsOfString "100") = true)
  have c5_19 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 5 19 5 3 (bitsOfString "11100") = true)
  have c5_23 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 5 23 5 3 (bitsOfString "11010") = true)
  have c5_187 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 5 187 27 17 (bitsOfString "111111011101101001011110000") = true)
  have c5_347 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 5 347 27 17 (bitsOfString "111110011111010100011011010") = true)
  have c7_5 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 7 5 4 2 (bitsOfString "1100") = true)
  have c11_1 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 11 1 6 2 (bitsOfString "110000") = true)
  have c11_13 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 11 13 14 8 (bitsOfString "11101011100100") = true)
  have c13_1 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 1 4 1 (bitsOfString "1000") = true)
  have c13_131 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 131 24 15 (bitsOfString "111100111111011011010000") = true)
  have c13_211 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 211 8 5 (bitsOfString "11111000") = true)
  have c13_227 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 227 8 5 (bitsOfString "11110100") = true)
  have c13_251 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 251 8 5 (bitsOfString "11101100") = true)
  have c13_259 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 259 8 5 (bitsOfString "11110010") = true)
  have c13_283 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 283 8 5 (bitsOfString "11101010") = true)
  have c13_287 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 287 8 5 (bitsOfString "11011100") = true)
  have c13_319 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 13 319 8 5 (bitsOfString "11011010") = true)
  have c17_1 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 17 1 7 2 (bitsOfString "1010000") = true)
  have c17_23 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 17 23 31 18 (bitsOfString "1110110100111101010111000110010") = true)
  have c19_5 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 19 5 11 5 (bitsOfString "11101000100") = true)
  have c23_5 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 23 5 5 2 (bitsOfString "11000") = true)
  have c23_7 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 23 7 5 2 (bitsOfString "10100") = true)
  have c23_41 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 23 41 43 26 (bitsOfString "1111110111010111100010101111010000111001010") = true)
  have c25_7 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 25 7 16 8 (bitsOfString "1111101000011000") = true)
  have c25_17 := checkPrimitiveCycle_sound (by decide : checkPrimitiveCycle 25 17 8 4 (bitsOfString "10110100") = true)
  -- Batch disjointness for all 9 cycles at d = 13 via one single Bool check!
  have hdisj13_bool :
      ([(1, 4), (131, 24), (211, 8), (227, 8), (251, 8), (259, 8), (283, 8), (287, 8), (319, 8)] :
        List (ℕ × ℕ)).all (fun p =>
          ([(1, 4), (131, 24), (211, 8), (227, 8), (251, 8), (259, 8), (283, 8), (287, 8), (319, 8)] :
            List (ℕ × ℕ)).all (fun q =>
              decide (p.1 = q.1) || checkOrbitsDisjoint 13 p.1 p.2 q.1 q.2)) = true := by
    decide
  have hcyc13_mem : ∀ p ∈ ([(1, 4), (131, 24), (211, 8), (227, 8), (251, 8), (259, 8), (283, 8), (287, 8), (319, 8)] : List (ℕ × ℕ)),
      1 ≤ p.2 ∧ TD_iter 13 p.2 p.1 = p.1 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, c13_1.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_131.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_211.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_227.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_251.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_259.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_283.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_287.2.2.2.2.2.1⟩
    · exact ⟨by decide, c13_319.2.2.2.2.2.1⟩
  have hdisj13 : ∀ p ∈ [(1, 4), (131, 24), (211, 8), (227, 8), (251, 8), (259, 8), (283, 8), (287, 8), (319, 8)],
      ∀ q ∈ [(1, 4), (131, 24), (211, 8), (227, 8), (251, 8), (259, 8), (283, 8), (287, 8), (319, 8)],
      p.1 ≠ q.1 → ∀ t₁ t₂, TD_iter 13 t₁ p.1 ≠ TD_iter 13 t₂ q.1 := by
    intro p hp q hq hne
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdisj13_bool
    have hchk := (hdisj13_bool p hp q hq).resolve_left hne
    obtain ⟨hpL, hpC⟩ := hcyc13_mem p hp
    obtain ⟨hqL, hqC⟩ := hcyc13_mem q hq
    exact checkOrbitsDisjoint_sound hpL hqL hpC hqC hchk
  refine ⟨⟨c5_1, c5_19, c5_23, c5_187, c5_347,
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_1.2.2.2.2.2.1 c5_19.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_1.2.2.2.2.2.1 c5_23.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_1.2.2.2.2.2.1 c5_187.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_1.2.2.2.2.2.1 c5_347.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_19.2.2.2.2.2.1 c5_23.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_19.2.2.2.2.2.1 c5_187.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_19.2.2.2.2.2.1 c5_347.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_23.2.2.2.2.2.1 c5_187.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_23.2.2.2.2.2.1 c5_347.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c5_187.2.2.2.2.2.1 c5_347.2.2.2.2.2.1 (by decide)⟩,
    c7_5,
    ⟨c11_1, c11_13,
      checkOrbitsDisjoint_sound (by decide) (by decide) c11_1.2.2.2.2.2.1 c11_13.2.2.2.2.2.1 (by decide)⟩,
    ⟨c13_1, c13_131, c13_211, c13_227, c13_251, c13_259, c13_283, c13_287, c13_319, hdisj13⟩,
    ⟨c17_1, c17_23,
      checkOrbitsDisjoint_sound (by decide) (by decide) c17_1.2.2.2.2.2.1 c17_23.2.2.2.2.2.1 (by decide)⟩,
    c19_5,
    ⟨c23_5, c23_7, c23_41,
      checkOrbitsDisjoint_sound (by decide) (by decide) c23_5.2.2.2.2.2.1 c23_7.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c23_5.2.2.2.2.2.1 c23_41.2.2.2.2.2.1 (by decide),
      checkOrbitsDisjoint_sound (by decide) (by decide) c23_7.2.2.2.2.2.1 c23_41.2.2.2.2.2.1 (by decide)⟩,
    ⟨c25_7, c25_17,
      checkOrbitsDisjoint_sound (by decide) (by decide) c25_7.2.2.2.2.2.1 c25_17.2.2.2.2.2.1 (by decide)⟩⟩

/-- **Pillar 2.8 (`phase_transition_d1_vs_d5`):**
Direct side-by-side phase-transition theorem contrasting `d = 1` (`3n + 1`: every nontrivial cycle
has uncompressed length `≥ 492,531` unconditionally and `≥ 186,265,759,595` under `RawFloor 71`)
against `d = 5` (`3n + 5`: ALREADY admits three short pairwise-disjoint primitive cycles starting at
`1, 19, 23` of uncompressed lengths `4, 8, 8`, plus two more at `187, 347` of length `44`). -/
theorem phase_transition_d1_vs_d5 :
    (∀ n L : ℕ, IsNontrivialFrozenCycle n L → 492531 ≤ L) ∧
    (RawFloor 71 → ∀ n L : ℕ, IsNontrivialFrozenCycle n L → 186265759595 ≤ L) ∧
    (collatzD_iter 5 4 1 = 1 ∧ Nat.gcd 1 5 = 1 ∧
     collatzD_iter 5 8 19 = 19 ∧ Nat.gcd 19 5 = 1 ∧
     collatzD_iter 5 8 23 = 23 ∧ Nat.gcd 23 5 = 1 ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 1 ≠ TD_iter 5 t₂ 19) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 1 ≠ TD_iter 5 t₂ 23) ∧
     (∀ t₁ t₂, TD_iter 5 t₁ 19 ≠ TD_iter 5 t₂ 23)) := by
  have hatlas := three_n_plus_d_primitive_cycle_atlas.1
  refine ⟨fun n L h => (unconditional_frozen_cycle_length_ge_492531 h).2.2.2.2.1,
    fun h71 n L h => (eliahou_hercher_barina_cycle_length_ge_186_billion h71 h).2.2.2.2.1,
    hatlas.1.2.2.2.2.2.2.1, hatlas.1.2.2.1,
    hatlas.2.1.2.2.2.2.2.2.1, hatlas.2.1.2.2.1,
    hatlas.2.2.1.2.2.2.2.2.1, hatlas.2.2.1.2.2.1,
    hatlas.2.2.2.2.2.1,
    hatlas.2.2.2.2.2.2.1,
    hatlas.2.2.2.2.2.2.2.2.2.1⟩

end Pillar2

/-! ## Section 5: Complete Axiom Audit (All Public Theorems) -/

#print axioms rawFloor_iff_descentFloor
#print axioms nontrivial_frozen_cycle_of_odd_gt_one
#print axioms frozen_cycle_exact_step_ratio_and_min
#print axioms unconditional_frozen_cycle_length_ge_492531
#print axioms eliahou_hercher_barina_cycle_length_ge_186_billion
#print axioms eliahou_convergent_decomposition_below_q23
#print axioms unconditional_convergent_decomposition_below_q15
#print axioms TD_dilation_invariance
#print axioms TD_iter_eq_collatzD_iter
#print axioms TD_cycle_bohm_sontacchi_identity
#print axioms every_bohm_word_realizes_3n_plus_d_cycle
#print axioms collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one
#print axioms collatz_no_nontrivial_odd_cycle_iff_reduced_bohm_modulus_gt_one
#print axioms three_n_plus_d_primitive_cycle_atlas
#print axioms phase_transition_d1_vs_d5

end Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
