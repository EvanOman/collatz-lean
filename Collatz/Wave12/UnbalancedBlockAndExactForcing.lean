import Collatz.Statement
import Collatz.Wave1.AdversarialBarriers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Wave 12E: unbalanced multi-weight block forcing

Notation: a parity word `w : List Bool` (`true` = odd step of the shortcut map
`T_q x = x / 2` or `(3 x + q) / 2`), `S = w.length`, `K = w.count true`,
`C(w) = ghostSum w`.  Along `w` one has `2 ^ S * y = 3 ^ K * x + q * C(w)`, so a cycle of
`3n + q` with word `w` is `x * (2 ^ S - 3 ^ K) = q * C(w)`.

* **Unbalanced block identity.**  `ghostSum_unbalanced_blocks`: for blocks of arbitrary
  weights `(k_r, s_r)`,
  `C(b_0 ++ … ++ b_{g-1}) = ∑ r, 2 ^ (s_0 + … + s_{r-1}) * 3 ^ (k_{r+1} + … + k_{g-1}) * C(b_r)`;
  `unbalanced_reduces_to_balanced` recovers Wave 11E's `P_g(2^s, 3^k; C)` when all weights
  agree.  `dvd_ghostSum_rotate` (divisibility is a necklace invariant) and
  `exists_balanced_rotation_two` (for two blocks every word has a balanced rotation) say what
  "genuinely unbalanced" has to mean: no rotation is balanced, which needs `g ≥ 3`.
* **What unbalanced weights break.**  `phi4_unbalanced_break_2_4`, `phi4_unbalanced_break_3_5`:
  at `g = 4` on Wave 11E's two wall signatures a genuinely unbalanced primitive word cancels
  `Φ_4(2^s, 3^k)` (`337`, resp. `1753`), which no non-periodic balanced word does
  (`phi4_balanced_wall_2_4`, `phi4_balanced_wall_3_5`).  `full_cancellation_unbalanced_5_8`,
  `full_cancellation_unbalanced_4_7`: at `(5,8)`, `g = 3` and `(4,7)`, `g = 4` an unbalanced
  primitive word cancels all of `Q_g`.
* **What they do not break.**  `valley_product_bound` and `cycle_mem_of_valley`: a cycle of
  slope `s / k` passes through an odd state `n` with `n ^ k * 2 ^ s ≤ (3 n + q) ^ k`.  Hence
  `full_Q_wall_2_4_all_words`, `full_Q_wall_3_5_all_words`: for **every** word of signature
  `(2g, 4g)`, resp. `(3g, 5g)`, with no balance assumption and every `g`, `Q_g ∣ C(w)` forces
  `w = b ^ g`.  `no_cycle_of_slope` closes `3n + 1` on the slopes `8/5`, `27/17`, `46/29`,
  `65/41` for every multiple of the signature at once.
* **Drift and switching.**  `block_drift_lower`, `block_drift_upper`, `ceiling_product_bound`,
  `block_excursion_window`, `barina_floor_signature_constraint`: how far a climbing or falling
  block can move a state between a floor and a ceiling.  `ghostSum_commutator`,
  `climb_fall_swap_lt`, `switching_rigidity`: exchanging adjacent climbing and falling blocks
  changes the numerator by a fixed nonzero amount, so two cycle words of one signature cannot
  differ by one such exchange unless `2 ^ S - 3 ^ K` is at most that amount.
* **Kernel-checked modular numerators of straight-line words.**  `runTri_sound` evaluates
  `(S, K, 2 ^ S, 3 ^ K, C(w))` modulo `M` for a word given by a straight-line program without
  expanding it; `barina_n27_knapsack_witness`, `barina_n23_g4_knapsack_witness` and
  `barina_n27_g4_knapsack_witness` use it on words of `1.8 * 10^13`, `8.7 * 10^11` and
  `7.3 * 10^13` letters.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Collatz.Wave12E

open Collatz.Wave1.AdversarialBarriers

/-! ## 1. Concatenation and the unbalanced block identity -/

private theorem count_false_cons (t : List Bool) : (false :: t).count true = t.count true := by
  simp

private theorem count_true_cons (t : List Bool) :
    (true :: t).count true = t.count true + 1 := by
  simp

theorem ghostMul_append (u v : List Bool) : ghostMul (u ++ v) = ghostMul u * ghostMul v := by
  rw [ghostMul_eq, ghostMul_eq, ghostMul_eq, List.count_append, pow_add]

/-- Two blocks of arbitrary weights: `C(u ++ v) = 3 ^ k_v * C(u) + 2 ^ s_u * C(v)`. -/
theorem ghostSum_append (u v : List Bool) :
    ghostSum (u ++ v) = 3 ^ v.count true * ghostSum u + 2 ^ u.length * ghostSum v := by
  rw [← ghostMul_eq]
  induction u with
  | nil => simp [ghostSum]
  | cons b u ih =>
    cases b with
    | false =>
      simp only [List.cons_append, ghostSum, List.length_cons, pow_succ, ih]
      ring
    | true =>
      simp only [List.cons_append, ghostSum, List.length_cons, pow_succ, ih, ghostMul_append]
      ring

/-- **Unbalanced `g`-block cycle numerator identity.**  The blocks may have arbitrary lengths
`s_r` and odd counts `k_r`; block `r` is weighted by `2` to the total length before it and `3`
to the total odd count after it. -/
theorem ghostSum_unbalanced_blocks (bs : List (List Bool)) :
    ghostSum bs.flatten =
      ∑ r ∈ Finset.range bs.length,
        2 ^ (bs.take r).flatten.length * 3 ^ (bs.drop (r + 1)).flatten.count true *
          ghostSum (bs.getD r []) := by
  induction bs with
  | nil => simp [ghostSum]
  | cons b bs ih =>
    rw [List.flatten_cons, ghostSum_append, ih, List.length_cons, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.drop_succ_cons,
      List.getD_cons_succ, List.take_zero, List.flatten_nil, List.length_nil, pow_zero, one_mul,
      List.getD_cons_zero, pow_add, List.drop_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring

theorem flatten_length_of_uniform (s : ℕ) (bs : List (List Bool))
    (h : ∀ b ∈ bs, b.length = s) : bs.flatten.length = bs.length * s := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons, List.length_append, h b (by simp),
      ih (fun x hx => h x (by simp [hx])), List.length_cons]
    ring

theorem flatten_count_of_uniform (k : ℕ) (bs : List (List Bool))
    (h : ∀ b ∈ bs, b.count true = k) : bs.flatten.count true = bs.length * k := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons, List.count_append, h b (by simp),
      ih (fun x hx => h x (by simp [hx])), List.length_cons]
    ring

/-- With equal weights the unbalanced identity is Wave 11E's twisted block polynomial
`P_g(2^s, 3^k; C) = ∑ r, (2^s)^r * (3^k)^(g-1-r) * C_r`. -/
theorem unbalanced_reduces_to_balanced (k s : ℕ) (bs : List (List Bool))
    (hlen : ∀ b ∈ bs, b.length = s) (hcnt : ∀ b ∈ bs, b.count true = k) :
    ghostSum bs.flatten =
      ∑ r ∈ Finset.range bs.length,
        (2 ^ s) ^ r * (3 ^ k) ^ (bs.length - 1 - r) * ghostSum (bs.getD r []) := by
  rw [ghostSum_unbalanced_blocks]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r < bs.length := Finset.mem_range.mp hr
  rw [flatten_length_of_uniform s _ (fun b hb => hlen b (List.mem_of_mem_take hb)),
    flatten_count_of_uniform k _ (fun b hb => hcnt b (List.mem_of_mem_drop hb)),
    List.length_take, List.length_drop, Nat.min_eq_left hr'.le, ← pow_mul, ← pow_mul,
    Nat.mul_comm s r, Nat.mul_comm k, show bs.length - (r + 1) = bs.length - 1 - r by omega]

/-! ## 2. Traces: the affine relation, splitting, determinism -/

theorem ghostTrace_append (q : ℕ) (u v : List Bool) (x y : ℕ) :
    ghostTrace q (u ++ v) x y ↔ ∃ z, ghostTrace q u x z ∧ ghostTrace q v z y := by
  induction u generalizing x with
  | nil => simp [ghostTrace]
  | cons b u ih =>
    simp only [List.cons_append, ghostTrace, ih]
    constructor
    · rintro ⟨hb, z, h1, h2⟩
      exact ⟨z, ⟨hb, h1⟩, h2⟩
    · rintro ⟨z, ⟨hb, h1⟩, h2⟩
      exact ⟨hb, z, h1, h2⟩

private theorem step_even {q x : ℕ} (hx : x % 2 = 0) : 2 * ghostStep q x = x := by
  unfold ghostStep
  split <;> omega

private theorem step_odd {q x : ℕ} (hq : q % 2 = 1) (hx : x % 2 = 1) :
    2 * ghostStep q x = 3 * x + q := by
  unfold ghostStep
  split <;> omega

/-- The block relation: reading `w` from `x` to `y` under `T_q` gives
`2 ^ S * y = 3 ^ K * x + q * C(w)`. -/
theorem ghostTrace_equation (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (h : ghostTrace q w x y) :
    2 ^ w.length * y = 3 ^ w.count true * x + ghostSum w * q := by
  rw [← ghostMul_eq]
  induction w generalizing x with
  | nil =>
    have hxy : x = y := h
    simp [ghostMul, ghostSum, hxy]
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := h
    have hrec := ih _ ht
    cases b with
    | false =>
      have hx : x % 2 = 0 := by simpa using hb
      have h2 := step_even (q := q) hx
      simp only [List.length_cons, pow_succ, ghostMul, ghostSum]
      calc 2 ^ t.length * 2 * y = 2 * (2 ^ t.length * y) := by ring
        _ = 2 * (ghostMul t * ghostStep q x + ghostSum t * q) := by rw [hrec]
        _ = ghostMul t * (2 * ghostStep q x) + 2 * ghostSum t * q := by ring
        _ = ghostMul t * x + 2 * ghostSum t * q := by rw [h2]
    | true =>
      have hx : x % 2 = 1 := by simpa using hb
      have h2 := step_odd hq hx
      simp only [List.length_cons, pow_succ, ghostMul, ghostSum]
      calc 2 ^ t.length * 2 * y = 2 * (2 ^ t.length * y) := by ring
        _ = 2 * (ghostMul t * ghostStep q x + ghostSum t * q) := by rw [hrec]
        _ = ghostMul t * (2 * ghostStep q x) + 2 * ghostSum t * q := by ring
        _ = ghostMul t * (3 * x + q) + 2 * ghostSum t * q := by rw [h2]
        _ = 3 * ghostMul t * x + (ghostMul t + 2 * ghostSum t) * q := by ring

/-- Converse of `ghostTrace_equation` in count form. -/
theorem ghostTrace_of_count_equation (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (h : 2 ^ w.length * y = 3 ^ w.count true * x + ghostSum w * q) : ghostTrace q w x y :=
  ghostTrace_of_equation w q x y hq (by rw [ghostMul_eq]; exact h)

theorem ghostTrace_iterate (q : ℕ) (w : List Bool) (x y : ℕ) (h : ghostTrace q w x y) :
    (ghostStep q)^[w.length] x = y := by
  induction w generalizing x with
  | nil => exact h
  | cons b t ih => exact ih _ h.2

/-- The word is determined by the starting state and the length. -/
theorem ghostTrace_word_unique (q : ℕ) (w w' : List Bool) (x y y' : ℕ)
    (h : ghostTrace q w x y) (h' : ghostTrace q w' x y') (hl : w.length = w'.length) :
    w = w' := by
  induction w generalizing x w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons b t ih =>
    cases w' with
    | nil => simp at hl
    | cons b' t' =>
      obtain ⟨hb, ht⟩ := h
      obtain ⟨hb', ht'⟩ := h'
      have hbb : b = b' := by
        cases b <;> cases b' <;> simp_all
      have htt : t = t' := ih _ _ ht ht' (by simpa using hl)
      rw [hbb, htt]

theorem ghostTrace_replicate (q : ℕ) (b : List Bool) (x : ℕ) (h : ghostTrace q b x x)
    (g : ℕ) : ghostTrace q (List.replicate g b).flatten x x := by
  induction g with
  | zero => simp [ghostTrace]
  | succ g ih =>
    rw [List.replicate_succ, List.flatten_cons, ghostTrace_append]
    exact ⟨x, h, ih⟩

/-- A cycle word through a state of a block cycle is a power of that block. -/
theorem word_eq_replicate_of_trace (q : ℕ) (b w : List Bool) (x : ℕ) (g : ℕ)
    (hb : ghostTrace q b x x) (hw : ghostTrace q w x x) (hl : w.length = g * b.length) :
    w = (List.replicate g b).flatten := by
  apply ghostTrace_word_unique q w _ x x x hw (ghostTrace_replicate q b x hb g)
  rw [hl, flatten_length_of_uniform b.length _ (fun c hc => by rw [List.eq_of_mem_replicate hc]),
    List.length_replicate]

/-! ## 3. Exact drift window of a block -/

/-- Sharp lower bound `3 ^ K - 2 ^ K ≤ C(w)`, in additive form. -/
theorem ghostSum_lower (w : List Bool) : 3 ^ w.count true ≤ ghostSum w + 2 ^ w.count true := by
  induction w with
  | nil => simp [ghostSum]
  | cons b t ih =>
    cases b with
    | false =>
      simp only [ghostSum, count_false_cons]
      omega
    | true =>
      simp only [ghostSum, count_true_cons, pow_succ, ghostMul_eq]
      omega

/-- Sharp upper bound `C(w) ≤ 2 ^ (S - K) * (3 ^ K - 2 ^ K)`, in additive form. -/
theorem ghostSum_upper (w : List Bool) :
    ghostSum w * 2 ^ w.count true + 2 ^ (w.length + w.count true) ≤
      2 ^ w.length * 3 ^ w.count true := by
  induction w with
  | nil => simp [ghostSum]
  | cons b t ih =>
    cases b with
    | false =>
      simp only [ghostSum, count_false_cons, List.length_cons]
      have e1 : 2 ^ (t.length + 1 + t.count true) = 2 * 2 ^ (t.length + t.count true) := by
        rw [show t.length + 1 + t.count true = t.length + t.count true + 1 by omega, pow_succ]
        ring
      rw [e1, pow_succ]
      nlinarith [ih]
    | true =>
      simp only [ghostSum, count_true_cons, List.length_cons, ghostMul_eq]
      have hle : 2 ^ t.count true ≤ 2 ^ t.length :=
        Nat.pow_le_pow_right (by decide) List.count_le_length
      have e1 : 2 ^ (t.length + 1 + (t.count true + 1)) = 4 * 2 ^ (t.length + t.count true) := by
        rw [show t.length + 1 + (t.count true + 1) = t.length + t.count true + 2 by omega,
          pow_add]
        ring
      have h3 : 0 < 3 ^ t.count true := Nat.pos_of_ne_zero (by positivity)
      have hmul : 3 ^ t.count true * 2 ^ t.count true ≤ 3 ^ t.count true * 2 ^ t.length :=
        Nat.mul_le_mul_left _ hle
      rw [e1, pow_succ, pow_succ, pow_succ]
      nlinarith [ih, hmul]

/-- **Exact lower drift bound.**  A block of weight `(K, S)` taking `x` to `y` satisfies
`3 ^ K * (x + q) ≤ 2 ^ S * y + q * 2 ^ K`; equality holds for the word `1^K 0^(S-K)`. -/
theorem block_drift_lower (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (h : ghostTrace q w x y) :
    3 ^ w.count true * (x + q) ≤ 2 ^ w.length * y + q * 2 ^ w.count true := by
  have heq := ghostTrace_equation q hq w x y h
  have hlow := ghostSum_lower w
  nlinarith [Nat.mul_le_mul_right q hlow]

/-- **Exact upper drift bound.**  `2 ^ S * y ≤ 3 ^ K * x + q * 2 ^ (S - K) * (3 ^ K - 2 ^ K)`,
multiplied through by `2 ^ K`; equality holds for the word `0^(S-K) 1^K`. -/
theorem block_drift_upper (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (h : ghostTrace q w x y) :
    2 ^ w.count true * (2 ^ w.length * y) + q * 2 ^ (w.length + w.count true) ≤
      2 ^ w.count true * (3 ^ w.count true * x) + q * (2 ^ w.length * 3 ^ w.count true) := by
  have heq := ghostTrace_equation q hq w x y h
  have hup := ghostSum_upper w
  rw [heq]
  nlinarith [Nat.mul_le_mul_left q hup]

/-- **A climbing block raises the ceiling.**  `3 ^ K * (x + q) ≤ 2 ^ S * (y + q)`: the shifted
state `x + q` grows by at least the block's drift factor `3 ^ K / 2 ^ S`. -/
theorem block_climb_ceiling (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (h : ghostTrace q w x y) : 3 ^ w.count true * (x + q) ≤ 2 ^ w.length * (y + q) := by
  have h1 := block_drift_lower q hq w x y h
  have h2 : 2 ^ w.count true ≤ 2 ^ w.length :=
    Nat.pow_le_pow_right (by decide) List.count_le_length
  nlinarith [Nat.mul_le_mul_left q h2]

/-! ## 4. Valley floor and ceiling product bounds -/

/-- Every odd state met while reading `w` from `x` is at least `m`. -/
def OddFloor (q m : ℕ) : List Bool → ℕ → Prop
  | [], _ => True
  | b :: t, x => (b = true → m ≤ x) ∧ OddFloor q m t (ghostStep q x)

/-- Every odd state met while reading `w` from `x` is at most `M`. -/
def OddCeil (q M : ℕ) : List Bool → ℕ → Prop
  | [], _ => True
  | b :: t, x => (b = true → x ≤ M) ∧ OddCeil q M t (ghostStep q x)

/-- **Valley-positivity bound.**  If every odd state of a block is at least `m`, then
`m ^ K * 2 ^ S * y ≤ (3 m + q) ^ K * x`: a block cannot fall by more than
`(3 + q / m) ^ K / 2 ^ S`. -/
theorem valley_product_bound (q m : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (htr : ghostTrace q w x y) (hfl : OddFloor q m w x) :
    m ^ w.count true * 2 ^ w.length * y ≤ (3 * m + q) ^ w.count true * x := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := htr
    simp [hxy]
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := htr
    obtain ⟨hm, hft⟩ := hfl
    have hrec := ih _ ht hft
    cases b with
    | false =>
      have hx : x % 2 = 0 := by simpa using hb
      have h2 := step_even (q := q) hx
      simp only [count_false_cons, List.length_cons, pow_succ]
      calc m ^ t.count true * (2 ^ t.length * 2) * y
          = 2 * (m ^ t.count true * 2 ^ t.length * y) := by ring
        _ ≤ 2 * ((3 * m + q) ^ t.count true * ghostStep q x) := Nat.mul_le_mul_left _ hrec
        _ = (3 * m + q) ^ t.count true * (2 * ghostStep q x) := by ring
        _ = (3 * m + q) ^ t.count true * x := by rw [h2]
    | true =>
      have hx : x % 2 = 1 := by simpa using hb
      have h2 := step_odd hq hx
      have hmx : m ≤ x := hm rfl
      have hkey : m * (3 * x + q) ≤ (3 * m + q) * x := by nlinarith [Nat.mul_le_mul_left q hmx]
      simp only [count_true_cons, List.length_cons, pow_succ]
      calc m ^ t.count true * m * (2 ^ t.length * 2) * y
          = m * 2 * (m ^ t.count true * 2 ^ t.length * y) := by ring
        _ ≤ m * 2 * ((3 * m + q) ^ t.count true * ghostStep q x) := Nat.mul_le_mul_left _ hrec
        _ = (3 * m + q) ^ t.count true * (m * (2 * ghostStep q x)) := by ring
        _ = (3 * m + q) ^ t.count true * (m * (3 * x + q)) := by rw [h2]
        _ ≤ (3 * m + q) ^ t.count true * ((3 * m + q) * x) := Nat.mul_le_mul_left _ hkey
        _ = (3 * m + q) ^ t.count true * (3 * m + q) * x := by ring

/-- **Ceiling bound.**  If every odd state of a block is at most `M`, then
`(3 M + q) ^ K * x ≤ M ^ K * 2 ^ S * y`: a block cannot climb by more than `2 ^ S / (3 + q / M) ^ K`
allows. -/
theorem ceiling_product_bound (q M : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (htr : ghostTrace q w x y) (hce : OddCeil q M w x) :
    (3 * M + q) ^ w.count true * x ≤ M ^ w.count true * 2 ^ w.length * y := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := htr
    simp [hxy]
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := htr
    obtain ⟨hm, hct⟩ := hce
    have hrec := ih _ ht hct
    cases b with
    | false =>
      have hx : x % 2 = 0 := by simpa using hb
      have h2 := step_even (q := q) hx
      simp only [count_false_cons, List.length_cons, pow_succ]
      calc (3 * M + q) ^ t.count true * x
          = (3 * M + q) ^ t.count true * (2 * ghostStep q x) := by rw [h2]
        _ = 2 * ((3 * M + q) ^ t.count true * ghostStep q x) := by ring
        _ ≤ 2 * (M ^ t.count true * 2 ^ t.length * y) := Nat.mul_le_mul_left _ hrec
        _ = M ^ t.count true * (2 ^ t.length * 2) * y := by ring
    | true =>
      have hx : x % 2 = 1 := by simpa using hb
      have h2 := step_odd hq hx
      have hxM : x ≤ M := hm rfl
      have hkey : (3 * M + q) * x ≤ M * (3 * x + q) := by nlinarith [Nat.mul_le_mul_left q hxM]
      simp only [count_true_cons, List.length_cons, pow_succ]
      calc (3 * M + q) ^ t.count true * (3 * M + q) * x
          = (3 * M + q) ^ t.count true * ((3 * M + q) * x) := by ring
        _ ≤ (3 * M + q) ^ t.count true * (M * (3 * x + q)) := Nat.mul_le_mul_left _ hkey
        _ = (3 * M + q) ^ t.count true * (M * (2 * ghostStep q x)) := by rw [h2]
        _ = M * 2 * ((3 * M + q) ^ t.count true * ghostStep q x) := by ring
        _ ≤ M * 2 * (M ^ t.count true * 2 ^ t.length * y) := Nat.mul_le_mul_left _ hrec
        _ = M ^ t.count true * M * (2 ^ t.length * 2) * y := by ring

/-- **Drift-excursion window.**  A block of weight `(K, S)` whose odd states stay in `[m, M]`
and whose endpoints stay in `[m, M]` satisfies both
`m ^ (K + 1) * 2 ^ S ≤ (3 m + q) ^ K * M` (how far it may fall) and
`(3 M + q) ^ K * m ≤ M ^ (K + 1) * 2 ^ S` (how far it may climb). -/
theorem block_excursion_window (q m M : ℕ) (hq : q % 2 = 1) (w : List Bool) (x y : ℕ)
    (htr : ghostTrace q w x y) (hfl : OddFloor q m w x) (hce : OddCeil q M w x)
    (hx : m ≤ x) (hxM : x ≤ M) (hy : m ≤ y) (hyM : y ≤ M) :
    m ^ (w.count true + 1) * 2 ^ w.length ≤ (3 * m + q) ^ w.count true * M ∧
      (3 * M + q) ^ w.count true * m ≤ M ^ (w.count true + 1) * 2 ^ w.length := by
  have h1 := valley_product_bound q m hq w x y htr hfl
  have h2 := ceiling_product_bound q M hq w x y htr hce
  constructor
  · calc m ^ (w.count true + 1) * 2 ^ w.length
        = m ^ w.count true * 2 ^ w.length * m := by rw [pow_succ]; ring
      _ ≤ m ^ w.count true * 2 ^ w.length * y := Nat.mul_le_mul_left _ hy
      _ ≤ (3 * m + q) ^ w.count true * x := h1
      _ ≤ (3 * m + q) ^ w.count true * M := Nat.mul_le_mul_left _ hxM
  · calc (3 * M + q) ^ w.count true * m
        ≤ (3 * M + q) ^ w.count true * x := Nat.mul_le_mul_left _ hx
      _ ≤ M ^ w.count true * 2 ^ w.length * y := h2
      _ ≤ M ^ w.count true * 2 ^ w.length * M := Nat.mul_le_mul_left _ hyM
      _ = M ^ (w.count true + 1) * 2 ^ w.length := by rw [pow_succ]; ring

/-- A closed orbit cannot keep all its odd states at or above `m` once
`(3 m + q) ^ K < m ^ K * 2 ^ S`. -/
theorem cycle_floor_obstruction (q m : ℕ) (hq : q % 2 = 1) (w : List Bool) (x : ℕ)
    (hx : 0 < x) (htr : ghostTrace q w x x)
    (hgap : (3 * m + q) ^ w.count true < m ^ w.count true * 2 ^ w.length) :
    ¬ OddFloor q m w x := by
  intro hfl
  have h := valley_product_bound q m hq w x x htr hfl
  have := Nat.le_of_mul_le_mul_right h hx
  omega

/-- **Bařina floor constraint.**  A `3n + 1` cycle all of whose odd states are at least
`2 ^ 71` has `(2 ^ 71) ^ K * 2 ^ S ≤ (3 * 2 ^ 71 + 1) ^ K`. -/
theorem barina_floor_signature_constraint (w : List Bool) (x : ℕ) (hx : 0 < x)
    (htr : ghostTrace 1 w x x) (hfl : OddFloor 1 (2 ^ 71) w x) :
    (2 ^ 71) ^ w.count true * 2 ^ w.length ≤ (3 * 2 ^ 71 + 1) ^ w.count true := by
  by_contra hlt
  exact cycle_floor_obstruction 1 (2 ^ 71) (by decide) w x hx htr (not_le.mp hlt) hfl

/-- **Bařina drift-excursion window.**  Inside a `3n + 1` orbit, a block of weight `(K, S)`
whose odd states and endpoints lie in `[2 ^ 71, M]` satisfies
`(2^71)^(K+1) * 2^S ≤ (3 * 2^71 + 1)^K * M` and `(3 M + 1)^K * 2^71 ≤ M^(K+1) * 2^S`: its drift
`S - K log₂ 3` is confined to `(-log₂(M / 2^71), log₂(M / 2^71) + K log₂(1 + 2^-71 / 3)]`. -/
theorem barina_block_excursion (M : ℕ) (w : List Bool) (x y : ℕ) (htr : ghostTrace 1 w x y)
    (hfl : OddFloor 1 (2 ^ 71) w x) (hce : OddCeil 1 M w x)
    (hx : 2 ^ 71 ≤ x) (hxM : x ≤ M) (hy : 2 ^ 71 ≤ y) (hyM : y ≤ M) :
    (2 ^ 71) ^ (w.count true + 1) * 2 ^ w.length ≤ (3 * 2 ^ 71 + 1) ^ w.count true * M ∧
      (3 * M + 1) ^ w.count true * 2 ^ 71 ≤ M ^ (w.count true + 1) * 2 ^ w.length :=
  block_excursion_window 1 (2 ^ 71) M (by decide) w x y htr hfl hce hx hxM hy hyM

theorem exists_low_odd_state (q m : ℕ) (w : List Bool) (x y : ℕ) (htr : ghostTrace q w x y)
    (hfl : ¬ OddFloor q m w x) :
    ∃ j < w.length, (ghostStep q)^[j] x % 2 = 1 ∧ (ghostStep q)^[j] x < m := by
  induction w generalizing x with
  | nil => exact absurd trivial hfl
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := htr
    by_cases hm : b = true → m ≤ x
    · have hft : ¬ OddFloor q m t (ghostStep q x) := fun h => hfl ⟨hm, h⟩
      obtain ⟨j, hj, h1, h2⟩ := ih _ ht hft
      exact ⟨j + 1, by simpa using hj, h1, h2⟩
    · have hbt : b = true := by
        by_contra hne
        exact hm (fun h => absurd h hne)
      have hlt : x < m := by
        by_contra hge
        exact hm (fun _ => not_lt.mp hge)
      refine ⟨0, by simp, ?_, hlt⟩
      rw [hbt] at hb
      simpa using hb

theorem oddCeil_of_closed (q M : ℕ) (L : List ℕ) (hcl : ∀ c ∈ L, ghostStep q c ∈ L)
    (hM : ∀ c ∈ L, c % 2 = 1 → c ≤ M) (w : List Bool) (x y : ℕ) (htr : ghostTrace q w x y)
    (hx : x ∈ L) : OddCeil q M w x := by
  induction w generalizing x with
  | nil => trivial
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := htr
    refine ⟨fun hbt => hM x hx ?_, ih _ ht (hcl x hx)⟩
    rw [hbt] at hb
    simpa using hb

/-! ## 5. Periodic points and absorbing sets -/

theorem iterate_period_mul (f : ℕ → ℕ) (S n : ℕ) (h : f^[S] n = n) (t : ℕ) :
    f^[S * t] n = n := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

theorem iterate_mem_of_closed (f : ℕ → ℕ) (L : List ℕ) (hcl : ∀ c ∈ L, f c ∈ L) (t : ℕ)
    (c : ℕ) (hc : c ∈ L) : f^[t] c ∈ L := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih => exact ih _ (hcl c hc)

theorem periodic_mem_of_reaches (f : ℕ → ℕ) (L : List ℕ) (hcl : ∀ c ∈ L, f c ∈ L)
    (S n t : ℕ) (hS : 0 < S) (hper : f^[S] n = n) (hreach : f^[t] n ∈ L) : n ∈ L := by
  have h1 := iterate_period_mul f S n hper t
  have hle : t ≤ S * t := Nat.le_mul_of_pos_left t hS
  have h2 : f^[S * t - t + t] n = n := by rw [Nat.sub_add_cancel hle]; exact h1
  rw [Function.iterate_add_apply] at h2
  rw [← h2]
  exact iterate_mem_of_closed f L hcl _ _ hreach

/-- **Valley forcing.**  Let `L` be closed under `T_q` and absorb every odd `n < m` within `T`
steps.  Then every cycle whose signature has `(3 m + q) ^ K < m ^ K * 2 ^ S` lies in `L`. -/
theorem cycle_mem_of_valley (q : ℕ) (hq : q % 2 = 1) (m T : ℕ) (L : List ℕ)
    (hcl : ∀ c ∈ L, ghostStep q c ∈ L)
    (hreach : ∀ n < m, n % 2 = 1 → (ghostStep q)^[T] n ∈ L)
    (w : List Bool) (x : ℕ) (hx : 0 < x) (htr : ghostTrace q w x x)
    (hgap : (3 * m + q) ^ w.count true < m ^ w.count true * 2 ^ w.length) :
    x ∈ L := by
  have hnf := cycle_floor_obstruction q m hq w x hx htr hgap
  obtain ⟨j, hj, hodd, hlt⟩ := exists_low_odd_state q m w x x htr hnf
  have hper : (ghostStep q)^[w.length] x = x := ghostTrace_iterate q w x x htr
  have hS : 0 < w.length := by omega
  have hnper : (ghostStep q)^[w.length] ((ghostStep q)^[j] x) = (ghostStep q)^[j] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hn : (ghostStep q)^[j] x ∈ L :=
    periodic_mem_of_reaches _ L hcl w.length _ T hS hnper (hreach _ hlt hodd)
  have hback : (ghostStep q)^[w.length - j] ((ghostStep q)^[j] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, hper]
  rw [← hback]
  exact iterate_mem_of_closed _ L hcl _ _ hn

/-- A strict inequality `a ^ k < b ^ k * 2 ^ s` at the base signature persists on every
signature of the same slope. -/
theorem slope_lt (a b k s K S : ℕ) (hK : 0 < K) (hsl : k * S = s * K)
    (h : a ^ k < b ^ k * 2 ^ s) : a ^ K < b ^ K * 2 ^ S := by
  by_contra hle
  have h1 : (b ^ K * 2 ^ S) ^ k ≤ (a ^ K) ^ k := Nat.pow_le_pow_left (not_lt.mp hle) k
  have h2 : (a ^ k) ^ K < (b ^ k * 2 ^ s) ^ K := Nat.pow_lt_pow_left h (by omega)
  have e1 : (b ^ K * 2 ^ S) ^ k = (b ^ k * 2 ^ s) ^ K := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm K k,
      Nat.mul_comm S k, hsl]
  have e2 : (a ^ K) ^ k = (a ^ k) ^ K := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm K k]
  rw [e1, e2] at h1
  omega

theorem slope_gt (a b k s K S : ℕ) (hK : 0 < K) (hsl : k * S = s * K)
    (h : b ^ k * 2 ^ s < a ^ k) : b ^ K * 2 ^ S < a ^ K := by
  by_contra hle
  have h1 : (a ^ K) ^ k ≤ (b ^ K * 2 ^ S) ^ k := Nat.pow_le_pow_left (not_lt.mp hle) k
  have h2 : (b ^ k * 2 ^ s) ^ K < (a ^ k) ^ K := Nat.pow_lt_pow_left h (by omega)
  have e1 : (b ^ K * 2 ^ S) ^ k = (b ^ k * 2 ^ s) ^ K := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm K k,
      Nat.mul_comm S k, hsl]
  have e2 : (a ^ K) ^ k = (a ^ k) ^ K := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm K k]
  rw [e1, e2] at h1
  omega

/-- A cycle cannot live inside a closed set whose odd elements are at most `M` once
`M ^ K * 2 ^ S < (3 M + q) ^ K`. -/
theorem not_mem_closed_of_ceiling (q M : ℕ) (hq : q % 2 = 1) (L : List ℕ)
    (hcl : ∀ c ∈ L, ghostStep q c ∈ L) (hM : ∀ c ∈ L, c % 2 = 1 → c ≤ M)
    (w : List Bool) (x : ℕ) (hx : 0 < x) (htr : ghostTrace q w x x)
    (hbad : M ^ w.count true * 2 ^ w.length < (3 * M + q) ^ w.count true) : x ∉ L := by
  intro hmem
  have hce := oddCeil_of_closed q M L hcl hM w x x htr hmem
  have h := ceiling_product_bound q M hq w x x htr hce
  have := Nat.le_of_mul_le_mul_right h hx
  omega

/-! ## 6. The full `Q_g` wall holds for every word -/

/-- Every cycle of `3n + 7` with `S = 2 K` lies on `5 → 11 → 20 → 10` or on `7 → 14`. -/
theorem valley_wall_q7_slope_two (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : w.length = 2 * w.count true) (htr : ghostTrace 7 w x x) :
    x ∈ [5, 11, 20, 10, 7, 14] := by
  have hS : 0 < w.length := List.length_pos_iff.mpr hw
  have hK : 0 < w.count true := by omega
  exact cycle_mem_of_valley 7 (by decide) 8 5 [5, 11, 20, 10, 7, 14] (by decide) (by decide)
    w x hx htr (slope_lt (3 * 8 + 7) 8 1 2 _ _ hK (by omega) (by decide))

/-- **Full `Q_g` wall at `(2, 4)` for all words and all `g`.**  Let `w` be *any* word of
length `4 g` with `2 g` odd steps (no block balance is assumed).  If
`Q_g(2^4, 3^2) = (2^(4g) - 3^(2g)) / 7` divides `C(w)`, equivalently
`2^(4g) - 3^(2g) ∣ 7 * C(w)`, then `w = b ^ g` for a single 4-letter block `b`. -/
theorem full_Q_wall_2_4_all_words (w : List Bool) (g : ℕ) (hg : 0 < g)
    (hlen : w.length = 4 * g) (hcnt : w.count true = 2 * g)
    (hdvd : ((2 : ℤ) ^ (4 * g) - 3 ^ (2 * g)) ∣ 7 * (ghostSum w : ℤ)) :
    ∃ b ∈ [[true, true, false, false], [true, false, false, true], [false, false, true, true],
        [false, true, true, false], [true, false, true, false], [false, true, false, true]],
      w = (List.replicate g b).flatten := by
  obtain ⟨z, hz⟩ := hdvd
  have hD : (0 : ℤ) < 2 ^ (4 * g) - 3 ^ (2 * g) := by
    have h : (3 : ℕ) ^ (2 * g) < 2 ^ (4 * g) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have : ((3 : ℕ) ^ (2 * g) : ℤ) < ((2 : ℕ) ^ (4 * g) : ℤ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hC : 0 < ghostSum w := by
    have h1 := ghostSum_lower w
    have h2 : 2 ^ w.count true < 3 ^ w.count true :=
      Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  have hz0 : 0 < z := by
    have hpos : (0 : ℤ) < 7 * (ghostSum w : ℤ) := by positivity
    rw [hz] at hpos
    by_contra h
    nlinarith [not_lt.mp h]
  obtain ⟨x, hxz⟩ : ∃ x : ℕ, (x : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg hz0.le⟩
  have hx : 0 < x := by
    have : (0 : ℤ) < (x : ℤ) := by rw [hxz]; exact hz0
    exact_mod_cast this
  have heqZ : ((2 : ℤ) ^ w.length * x) = 3 ^ w.count true * x + ghostSum w * 7 := by
    rw [hlen, hcnt, hxz]
    linarith
  have heq : 2 ^ w.length * x = 3 ^ w.count true * x + ghostSum w * 7 := by exact_mod_cast heqZ
  have htr := ghostTrace_of_count_equation 7 (by decide) w x x heq
  have hw : w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hmem := valley_wall_q7_slope_two w x hx hw (by omega) htr
  have hfin : ∀ (b : List Bool), b.length = 4 → ghostTrace 7 b x x →
      w = (List.replicate g b).flatten := fun b hb4 hb =>
    word_eq_replicate_of_trace 7 b w x g hb htr (by rw [hlen, hb4, Nat.mul_comm])
  have tr : ∀ (b : List Bool) (y : ℕ),
      2 ^ b.length * y = 3 ^ b.count true * y + ghostSum b * 7 → ghostTrace 7 b y y :=
    fun b y h => ghostTrace_of_count_equation 7 (by decide) b y y h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by simp, hfin [true, true, false, false] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [true, false, false, true] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [false, false, true, true] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [false, true, true, false] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [true, false, true, false] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [false, true, false, true] rfl (tr _ _ (by decide))⟩

/-- Every cycle of `3n + 5` with `3 S = 5 K` lies on `19 → 31 → 49 → 76 → 38` or on
`23 → 37 → 58 → 29 → 46`.  The cycles through `1` and `5` have the wrong slope and are removed
by the ceiling bound. -/
theorem valley_wall_q5_slope_five_thirds (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : 3 * w.length = 5 * w.count true) (htr : ghostTrace 5 w x x) :
    x ∈ [19, 31, 49, 76, 38, 23, 37, 58, 29, 46] := by
  have hS : 0 < w.length := List.length_pos_iff.mpr hw
  have hK : 0 < w.count true := by omega
  have hall : x ∈ [1, 4, 2] ++ ([5, 10] ++ [19, 31, 49, 76, 38, 23, 37, 58, 29, 46]) :=
    cycle_mem_of_valley 5 (by decide) 29 17 _ (by decide) (by decide) w x hx htr
      (slope_lt (3 * 29 + 5) 29 3 5 _ _ hK hsl (by decide))
  rcases List.mem_append.mp hall with h1 | h2
  · exact absurd h1 (not_mem_closed_of_ceiling 5 1 (by decide) [1, 4, 2] (by decide) (by decide)
      w x hx htr (slope_gt (3 * 1 + 5) 1 3 5 _ _ hK hsl (by decide)))
  · rcases List.mem_append.mp h2 with h3 | h4
    · exact absurd h3 (not_mem_closed_of_ceiling 5 5 (by decide) [5, 10] (by decide) (by decide)
        w x hx htr (slope_gt (3 * 5 + 5) 5 3 5 _ _ hK hsl (by decide)))
    · exact h4

/-- **Full `Q_g` wall at `(3, 5)` for all words and all `g`.**  For *any* word `w` of length
`5 g` with `3 g` odd steps, `Q_g(2^5, 3^3) ∣ C(w)`, equivalently
`2^(5g) - 3^(3g) ∣ 5 * C(w)`, forces `w = b ^ g` for a single 5-letter block `b`. -/
theorem full_Q_wall_3_5_all_words (w : List Bool) (g : ℕ) (hg : 0 < g)
    (hlen : w.length = 5 * g) (hcnt : w.count true = 3 * g)
    (hdvd : ((2 : ℤ) ^ (5 * g) - 3 ^ (3 * g)) ∣ 5 * (ghostSum w : ℤ)) :
    ∃ b ∈ [[true, true, true, false, false], [true, true, false, false, true],
        [true, false, false, true, true], [false, false, true, true, true],
        [false, true, true, true, false], [true, true, false, true, false],
        [true, false, true, false, true], [false, true, false, true, true],
        [true, false, true, true, false], [false, true, true, false, true]],
      w = (List.replicate g b).flatten := by
  obtain ⟨z, hz⟩ := hdvd
  have hD : (0 : ℤ) < 2 ^ (5 * g) - 3 ^ (3 * g) := by
    have h : (3 : ℕ) ^ (3 * g) < 2 ^ (5 * g) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have : ((3 : ℕ) ^ (3 * g) : ℤ) < ((2 : ℕ) ^ (5 * g) : ℤ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hC : 0 < ghostSum w := by
    have h1 := ghostSum_lower w
    have h2 : 2 ^ w.count true < 3 ^ w.count true :=
      Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  have hz0 : 0 < z := by
    have hpos : (0 : ℤ) < 5 * (ghostSum w : ℤ) := by positivity
    rw [hz] at hpos
    by_contra h
    nlinarith [not_lt.mp h]
  obtain ⟨x, hxz⟩ : ∃ x : ℕ, (x : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg hz0.le⟩
  have hx : 0 < x := by
    have : (0 : ℤ) < (x : ℤ) := by rw [hxz]; exact hz0
    exact_mod_cast this
  have heqZ : ((2 : ℤ) ^ w.length * x) = 3 ^ w.count true * x + ghostSum w * 5 := by
    rw [hlen, hcnt, hxz]
    linarith
  have heq : 2 ^ w.length * x = 3 ^ w.count true * x + ghostSum w * 5 := by exact_mod_cast heqZ
  have htr := ghostTrace_of_count_equation 5 (by decide) w x x heq
  have hw : w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hmem := valley_wall_q5_slope_five_thirds w x hx hw (by omega) htr
  have hfin : ∀ (b : List Bool), b.length = 5 → ghostTrace 5 b x x →
      w = (List.replicate g b).flatten := fun b hb5 hb =>
    word_eq_replicate_of_trace 5 b w x g hb htr (by rw [hlen, hb5, Nat.mul_comm])
  have tr : ∀ (b : List Bool) (y : ℕ),
      2 ^ b.length * y = 3 ^ b.count true * y + ghostSum b * 5 → ghostTrace 5 b y y :=
    fun b y h => ghostTrace_of_count_equation 5 (by decide) b y y h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by simp, hfin [true, true, true, false, false] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [true, true, false, false, true] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [true, false, false, true, true] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [false, false, true, true, true] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [false, true, true, true, false] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [true, true, false, true, false] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [true, false, true, false, true] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [false, true, false, true, true] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [true, false, true, true, false] rfl (tr _ _ (by decide))⟩
  · exact ⟨_, by simp, hfin [false, true, true, false, true] rfl (tr _ _ (by decide))⟩

/-! ## 7. `3n + 1`: tight slopes are closed for every multiple of the signature -/

/-- **Valley closure of a slope.**  Suppose `(3 m + 1) ^ k < m ^ k * 2 ^ s`, every odd `n < m`
is in `{1, 2}` after `T` shortcut steps, and `s < 2 k`.  Then `3n + 1` has no cycle whose
signature `(K, S)` satisfies `k S = s K`: every multiple `(g k, g s)` and every word is covered,
balanced or not. -/
theorem no_cycle_of_slope (k s m T : ℕ) (hk : 0 < k)
    (hgap : (3 * m + 1) ^ k < m ^ k * 2 ^ s)
    (hreach : ∀ n < m, n % 2 = 1 → (ghostStep 1)^[T] n ∈ [1, 2])
    (hs : 2 ^ s < 4 ^ k)
    (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : k * w.length = s * w.count true) : ¬ ghostTrace 1 w x x := by
  intro htr
  have hS : 0 < w.length := List.length_pos_iff.mpr hw
  have hK : 0 < w.count true := by
    by_contra h0
    have h00 : w.count true = 0 := by omega
    rw [h00, Nat.mul_zero] at hsl
    have := Nat.mul_pos hk hS
    omega
  have hmem : x ∈ [1, 2] :=
    cycle_mem_of_valley 1 (by decide) m T [1, 2] (by decide) hreach w x hx htr
      (slope_lt (3 * m + 1) m k s _ _ hK hsl hgap)
  exact not_mem_closed_of_ceiling 1 1 (by decide) [1, 2] (by decide) (by decide) w x hx htr
    (slope_gt (3 * 1 + 1) 1 k s _ _ hK hsl (by simpa using hs)) hmem

/-- No `3n + 1` cycle of signature `(5 g, 8 g)`, for any `g` and any word. -/
theorem no_cycle_slope_8_5 (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : 5 * w.length = 8 * w.count true) : ¬ ghostTrace 1 w x x :=
  no_cycle_of_slope 5 8 32 70 (by decide) (by decide) (by decide +kernel) (by decide)
    w x hx hw hsl

/-- No `3n + 1` cycle of signature `(17 g, 27 g)`, for any `g` and any word. -/
theorem no_cycle_slope_27_17 (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : 17 * w.length = 27 * w.count true) : ¬ ghostTrace 1 w x x :=
  no_cycle_of_slope 17 27 147 77 (by decide) (by decide) (by decide +kernel) (by decide)
    w x hx hw hsl

/-- No `3n + 1` cycle of signature `(29 g, 46 g)`, for any `g` and any word. -/
theorem no_cycle_slope_46_29 (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : 29 * w.length = 46 * w.count true) : ¬ ghostTrace 1 w x x :=
  no_cycle_of_slope 29 46 387 91 (by decide) (by decide) (by decide +kernel) (by decide)
    w x hx hw hsl

/-- No `3n + 1` cycle of signature `(41 g, 65 g)`, for any `g` and any word. -/
theorem no_cycle_slope_65_41 (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : 41 * w.length = 65 * w.count true) : ¬ ghostTrace 1 w x x :=
  no_cycle_of_slope 41 65 1193 115 (by decide) (by decide) (by decide +kernel) (by decide)
    w x hx hw hsl

/-! ## 8. Divisibility is a necklace invariant; two blocks are always balanced -/

/-- Moving the first letter to the end preserves divisibility of the numerator by any `M`
dividing `2 ^ S - 3 ^ K` and prime to `6`. -/
theorem dvd_ghostSum_rotate_one (M : ℕ) (hM2 : Nat.Coprime M 2) (hM3 : Nat.Coprime M 3)
    (b : Bool) (t : List Bool)
    (hD : (M : ℤ) ∣ 2 ^ (b :: t).length - 3 ^ (b :: t).count true) :
    M ∣ ghostSum (b :: t) ↔ M ∣ ghostSum (t ++ [b]) := by
  cases b with
  | false =>
    have e1 : ghostSum (false :: t) = ghostSum t * 2 := by simp [ghostSum, Nat.mul_comm]
    have e2 : ghostSum (t ++ [false]) = ghostSum t := by
      rw [ghostSum_append]
      simp [ghostSum]
    rw [e1, e2]
    exact Nat.Coprime.dvd_mul_right hM2
  | true =>
    have e1 : ghostSum (true :: t) = 3 ^ t.count true + 2 * ghostSum t := by
      simp [ghostSum, ghostMul_eq]
    have e2 : ghostSum (t ++ [true]) = 3 * ghostSum t + 2 ^ t.length := by
      rw [ghostSum_append]
      simp [ghostSum, ghostMul]
    have hkey : ((ghostSum (t ++ [true]) * 2 : ℕ) : ℤ) =
        ((ghostSum (true :: t) * 3 : ℕ) : ℤ) +
          (2 ^ (true :: t).length - 3 ^ (true :: t).count true) := by
      rw [e1, e2]
      simp only [List.length_cons, count_true_cons]
      push_cast
      ring
    have h3 : M ∣ ghostSum (true :: t) ↔ M ∣ ghostSum (true :: t) * 3 :=
      (Nat.Coprime.dvd_mul_right hM3).symm
    have h2 : M ∣ ghostSum (t ++ [true]) ↔ M ∣ ghostSum (t ++ [true]) * 2 :=
      (Nat.Coprime.dvd_mul_right hM2).symm
    rw [h3, h2, ← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast (m := M), hkey]
    exact (dvd_add_left hD).symm

/-- **Divisibility of the numerator is rotation invariant.**  So "balanced" must be read up
to rotation: a word is genuinely unbalanced only if no rotation is balanced. -/
theorem dvd_ghostSum_rotate (M : ℕ) (hM2 : Nat.Coprime M 2) (hM3 : Nat.Coprime M 3)
    (n : ℕ) (w : List Bool) (hD : (M : ℤ) ∣ 2 ^ w.length - 3 ^ w.count true) :
    M ∣ ghostSum w ↔ M ∣ ghostSum (w.rotate n) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons b t =>
      rw [List.rotate_cons_succ, dvd_ghostSum_rotate_one M hM2 hM3 b t hD]
      apply ih
      have e1 : (t ++ [b]).length = (b :: t).length := by simp
      have e2 : (t ++ [b]).count true = (b :: t).count true := by
        rw [List.count_append, List.count_cons, List.count_cons]
        simp
      rw [e1, e2]
      exact hD

private theorem discrete_ivt_up (f : ℕ → ℕ) (c n : ℕ) (hstep : ∀ j < n, f (j + 1) ≤ f j + 1)
    (h0 : f 0 ≤ c) (hn : c ≤ f n) : ∃ j ≤ n, f j = c := by
  induction n with
  | zero => exact ⟨0, le_refl _, by omega⟩
  | succ n ih =>
    by_cases hc : c ≤ f n
    · obtain ⟨j, hj, hfj⟩ := ih (fun j hj => hstep j (by omega)) hc
      exact ⟨j, by omega, hfj⟩
    · have := hstep n (by omega)
      exact ⟨n + 1, le_refl _, by omega⟩

private theorem discrete_ivt_down (f : ℕ → ℕ) (c n : ℕ) (hstep : ∀ j < n, f j ≤ f (j + 1) + 1)
    (h0 : c ≤ f 0) (hn : f n ≤ c) : ∃ j ≤ n, f j = c := by
  induction n with
  | zero => exact ⟨0, le_refl _, by omega⟩
  | succ n ih =>
    by_cases hc : f n ≤ c
    · obtain ⟨j, hj, hfj⟩ := ih (fun j hj => hstep j (by omega)) hc
      exact ⟨j, by omega, hfj⟩
    · have := hstep n (by omega)
      exact ⟨n + 1, le_refl _, by omega⟩

private theorem count_take_succ (w : List Bool) (j : ℕ) :
    (w.take j).count true ≤ (w.take (j + 1)).count true ∧
      (w.take (j + 1)).count true ≤ (w.take j).count true + 1 := by
  rw [List.take_add, List.count_append]
  have h : ((w.drop j).take 1).count true ≤ 1 :=
    le_trans List.count_le_length (by simp [List.length_take])
  omega

private theorem count_window (w : List Bool) (j s : ℕ) :
    ((w.drop j).take s).count true + (w.take j).count true = (w.take (j + s)).count true := by
  rw [List.take_add, List.count_append]
  omega

/-- **Necklace splitting for two blocks.**  Every word of length `2 s` with `2 k` odd steps has
a rotation whose two halves both have `k` odd steps.  Hence for `g = 2` unbalanced weights add
nothing beyond rotation, and Wave 11E's `g = 2` wall applies to all words. -/
theorem exists_balanced_rotation_two (w : List Bool) (s k : ℕ) (hlen : w.length = 2 * s)
    (hcnt : w.count true = 2 * k) :
    ∃ j ≤ s, ((w.rotate j).take s).count true = k ∧ ((w.rotate j).drop s).count true = k := by
  have hwin : ∃ j ≤ s, ((w.drop j).take s).count true = k := by
    have hstepA : ∀ j, ((w.drop (j + 1)).take s).count true ≤ ((w.drop j).take s).count true + 1 ∧
        ((w.drop j).take s).count true ≤ ((w.drop (j + 1)).take s).count true + 1 := by
      intro j
      have a1 := count_window w j s
      have a2 := count_window w (j + 1) s
      have b1 := count_take_succ w j
      have b2 := count_take_succ w (j + s)
      rw [show j + 1 + s = j + s + 1 by omega] at a2
      omega
    have hends : ((w.drop 0).take s).count true + ((w.drop s).take s).count true = 2 * k := by
      have a1 := count_window w s s
      have a0 := count_window w 0 s
      have hfull : (w.take (s + s)).count true = 2 * k := by
        rw [List.take_of_length_le (by omega), hcnt]
      simp only [List.take_zero, List.count_nil, Nat.zero_add, Nat.add_zero] at a0
      rw [List.drop_zero] at a0 ⊢
      omega
    by_cases h0 : ((w.drop 0).take s).count true ≤ k
    · exact discrete_ivt_up (fun j => ((w.drop j).take s).count true) k s
        (fun j _ => (hstepA j).1) h0 (by omega)
    · exact discrete_ivt_down (fun j => ((w.drop j).take s).count true) k s
        (fun j _ => (hstepA j).2) (by omega) (by omega)
  obtain ⟨j, hj, hjk⟩ := hwin
  have hrot : w.rotate j = w.drop j ++ w.take j :=
    List.rotate_eq_drop_append_take (by omega)
  have htake : (w.rotate j).take s = (w.drop j).take s := by
    rw [hrot, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have htot : (w.rotate j).count true = 2 * k := by
    rw [hrot, List.count_append, Nat.add_comm, ← List.count_append, List.take_append_drop, hcnt]
  refine ⟨j, hj, by rw [htake, hjk], ?_⟩
  have hsplit := List.take_append_drop s (w.rotate j)
  have hc : ((w.rotate j).take s).count true + ((w.rotate j).drop s).count true = 2 * k := by
    rw [← List.count_append, hsplit, htot]
  rw [htake, hjk] at hc
  omega

/-- Some rotation of `w` is a concatenation of `g` blocks of weight `(k, s)`. -/
def HasBalancedRotation (w : List Bool) (g s k : ℕ) : Prop :=
  ∃ j < s, ∀ i < g, (((w.rotate j).drop (s * i)).take s).count true = k

instance (w : List Bool) (g s k : ℕ) : Decidable (HasBalancedRotation w g s k) := by
  unfold HasBalancedRotation
  infer_instance

/-! ## 9. Switching climbing and falling blocks -/

/-- **Commutator identity.**  With `D_u = 2 ^ s_u - 3 ^ k_u`,
`C(vu) - C(uv) = D_v * C(u) - D_u * C(v)`; written without subtraction. -/
theorem ghostSum_commutator (u v : List Bool) :
    ghostSum (u ++ v) + 2 ^ v.length * ghostSum u + 3 ^ u.count true * ghostSum v =
      ghostSum (v ++ u) + 3 ^ v.count true * ghostSum u + 2 ^ u.length * ghostSum v := by
  rw [ghostSum_append, ghostSum_append]
  ring

/-- A climbing block has a positive numerator. -/
theorem ghostSum_pos_of_climbing (u : List Bool) (hu : 2 ^ u.length < 3 ^ u.count true) :
    0 < ghostSum u := by
  have h1 := ghostSum_lower u
  have h2 : 2 ^ u.count true ≤ 2 ^ u.length :=
    Nat.pow_le_pow_right (by decide) List.count_le_length
  omega

/-- **Climb-before-fall is strictly smaller.**  If `u` climbs (`3 ^ k_u > 2 ^ s_u`) and `v`
falls (`3 ^ k_v < 2 ^ s_v`), then `C(uv) < C(vu)`: such blocks never commute. -/
theorem climb_fall_swap_lt (u v : List Bool) (hu : 2 ^ u.length < 3 ^ u.count true)
    (hv : 3 ^ v.count true < 2 ^ v.length) : ghostSum (u ++ v) < ghostSum (v ++ u) := by
  have hC := ghostSum_pos_of_climbing u hu
  have h1 : 3 ^ v.count true * ghostSum u < 2 ^ v.length * ghostSum u :=
    Nat.mul_lt_mul_of_pos_right hv hC
  have h2 : 2 ^ u.length * ghostSum v ≤ 3 ^ u.count true * ghostSum v :=
    Nat.mul_le_mul_right _ hu.le
  have h := ghostSum_commutator u v
  omega

/-- Switching two adjacent blocks inside a word changes the numerator by the commutator,
weighted by `2` to the prefix length and `3` to the suffix odd count. -/
theorem ghostSum_switch (p u v t : List Bool) :
    ghostSum (p ++ (v ++ u) ++ t) + 2 ^ p.length * 3 ^ t.count true * ghostSum (u ++ v) =
      ghostSum (p ++ (u ++ v) ++ t) + 2 ^ p.length * 3 ^ t.count true * ghostSum (v ++ u) := by
  rw [ghostSum_append (p ++ (v ++ u)) t, ghostSum_append p (v ++ u),
    ghostSum_append (p ++ (u ++ v)) t, ghostSum_append p (u ++ v)]
  simp only [List.length_append, List.count_append]
  rw [Nat.add_comm v.length u.length, Nat.add_comm (v.count true) (u.count true)]
  ring

/-- **Switching rigidity.**  Let `D` be prime to `6` (as `2 ^ S - 3 ^ K` always is).  If two
words that differ by one climbing/falling switch both have numerators divisible by `D`, then
`D ≤ C(vu) - C(uv)`.  At a signature where `2 ^ S - 3 ^ K` exceeds every such commutator, two
cycle words can never differ by a single switch. -/
theorem switching_rigidity (D : ℕ) (hD2 : Nat.Coprime D 2) (hD3 : Nat.Coprime D 3)
    (p u v t : List Bool) (hu : 2 ^ u.length < 3 ^ u.count true)
    (hv : 3 ^ v.count true < 2 ^ v.length)
    (h1 : D ∣ ghostSum (p ++ (u ++ v) ++ t)) (h2 : D ∣ ghostSum (p ++ (v ++ u) ++ t)) :
    D ≤ ghostSum (v ++ u) - ghostSum (u ++ v) := by
  have hlt := climb_fall_swap_lt u v hu hv
  have hsw := ghostSum_switch p u v t
  have hdiff : ghostSum (p ++ (v ++ u) ++ t) =
      ghostSum (p ++ (u ++ v) ++ t) +
        2 ^ p.length * 3 ^ t.count true * (ghostSum (v ++ u) - ghostSum (u ++ v)) := by
    have e : ghostSum (v ++ u) = ghostSum (u ++ v) + (ghostSum (v ++ u) - ghostSum (u ++ v)) := by
      omega
    rw [e, Nat.mul_add] at hsw
    omega
  have hd : D ∣ 2 ^ p.length * 3 ^ t.count true * (ghostSum (v ++ u) - ghostSum (u ++ v)) := by
    rw [hdiff] at h2
    exact (Nat.dvd_add_right h1).mp h2
  have hc : Nat.Coprime D (2 ^ p.length * 3 ^ t.count true) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hD2) (Nat.Coprime.pow_right _ hD3)
  have hk := Nat.Coprime.dvd_of_dvd_mul_left hc hd
  exact Nat.le_of_dvd (by omega) hk

/-! ## 10. What unbalanced weights break: verified witnesses -/

/-- All words of a given length. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

theorem mem_allWords (w : List Bool) : w ∈ allWords w.length := by
  induction w with
  | nil => simp [allWords]
  | cons b t ih =>
    cases b <;> simp [allWords, ih]

/-- All blocks of weight `(k, s)`. -/
def blocksOf (s k : ℕ) : List (List Bool) := (allWords s).filter (fun w => w.count true = k)

theorem mem_blocksOf (w : List Bool) (s k : ℕ) (hs : w.length = s) (hk : w.count true = k) :
    w ∈ blocksOf s k := by
  subst hs
  simp [blocksOf, mem_allWords, hk]

/-- **Balanced `Φ_4` wall at `(2, 4)`, `g = 4`.**  For four blocks of weight `(2, 4)`,
`Φ_4(2^4, 3^2) = 337 ∣ C` forces period two in the blocks. -/
theorem phi4_balanced_wall_2_4 (b0 b1 b2 b3 : List Bool)
    (h0 : b0.length = 4 ∧ b0.count true = 2) (h1 : b1.length = 4 ∧ b1.count true = 2)
    (h2 : b2.length = 4 ∧ b2.count true = 2) (h3 : b3.length = 4 ∧ b3.count true = 2)
    (hd : 337 ∣ ghostSum (b0 ++ b1 ++ b2 ++ b3)) : b0 = b2 ∧ b1 = b3 := by
  have key : ∀ c0 ∈ blocksOf 4 2, ∀ c1 ∈ blocksOf 4 2, ∀ c2 ∈ blocksOf 4 2,
      ∀ c3 ∈ blocksOf 4 2, 337 ∣ ghostSum (c0 ++ c1 ++ c2 ++ c3) → c0 = c2 ∧ c1 = c3 := by
    decide +kernel
  exact key b0 (mem_blocksOf _ _ _ h0.1 h0.2) b1 (mem_blocksOf _ _ _ h1.1 h1.2)
    b2 (mem_blocksOf _ _ _ h2.1 h2.2) b3 (mem_blocksOf _ _ _ h3.1 h3.2) hd

/-- **Balanced `Φ_4` wall at `(3, 5)`, `g = 4`.**  For four blocks of weight `(3, 5)`,
`Φ_4(2^5, 3^3) = 1753 ∣ C` forces period two in the blocks. -/
theorem phi4_balanced_wall_3_5 (b0 b1 b2 b3 : List Bool)
    (h0 : b0.length = 5 ∧ b0.count true = 3) (h1 : b1.length = 5 ∧ b1.count true = 3)
    (h2 : b2.length = 5 ∧ b2.count true = 3) (h3 : b3.length = 5 ∧ b3.count true = 3)
    (hd : 1753 ∣ ghostSum (b0 ++ b1 ++ b2 ++ b3)) : b0 = b2 ∧ b1 = b3 := by
  have key : ∀ c0 ∈ blocksOf 5 3, ∀ c1 ∈ blocksOf 5 3, ∀ c2 ∈ blocksOf 5 3,
      ∀ c3 ∈ blocksOf 5 3, 1753 ∣ ghostSum (c0 ++ c1 ++ c2 ++ c3) → c0 = c2 ∧ c1 = c3 := by
    decide +kernel
  exact key b0 (mem_blocksOf _ _ _ h0.1 h0.2) b1 (mem_blocksOf _ _ _ h1.1 h1.2)
    b2 (mem_blocksOf _ _ _ h2.1 h2.2) b3 (mem_blocksOf _ _ _ h3.1 h3.2) hd

/-- The word `1111101000011000` of signature `(8, 16) = 4 * (2, 4)`. -/
def w24 : List Bool := [true, true, true, true, true, false, true, false, false, false, false, true, true, false, false, false]

/-- **Unbalanced weights break the `Φ_4` wall at `(2, 4)`.**  `w24` is primitive, no rotation
of it is a concatenation of four `(2, 4)` blocks, and `Φ_1 * Φ_4 = 7 * 337` divides `C(w24)`
(`11.2` of the `15.8` bits of `2^16 - 3^8 = 25 * 7 * 337`); it is the cycle of `3n + 25`
through `7`. -/
theorem phi4_unbalanced_break_2_4 :
    w24.length = 16 ∧ w24.count true = 8 ∧ 2 ^ 16 - 3 ^ 8 = 25 * (7 * 337) ∧
      7 * 337 ∣ ghostSum w24 ∧ ghostTrace 25 w24 7 7 ∧
      (∀ t < 16, 0 < t → w24.rotate t ≠ w24) ∧ ¬ HasBalancedRotation w24 4 4 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact ghostTrace_of_count_equation 25 (by decide) w24 7 7 (by decide)

/-- `w24` as four blocks of unequal weights `(4,4), (2,4), (1,4), (1,4)` (one climbing, three
falling), with the numerator given by the unbalanced identity. -/
theorem w24_unbalanced_decomposition :
    w24 = [[true, true, true, true], [true, false, true, false], [false, false, false, true],
        [true, false, false, false]].flatten ∧
      ghostSum w24 = 3 ^ 4 * 65 + 2 ^ 4 * 3 ^ 2 * 7 + 2 ^ 8 * 3 ^ 1 * 8 + 2 ^ 12 * 3 ^ 0 * 1 ∧
      2 ^ 4 < 3 ^ 4 ∧ 3 ^ 2 < 2 ^ 4 ∧ 3 ^ 1 < 2 ^ 4 := by
  decide

/-- The word `11111110100001111000` of signature `(12, 20) = 4 * (3, 5)`. -/
def w35 : List Bool := [true, true, true, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, false, false]

/-- **Unbalanced weights break the `Φ_4` wall at `(3, 5)`.**  `w35` is primitive, no rotation
of it is a concatenation of four `(3, 5)` blocks, and `Φ_4(2^5, 3^3) = 1753` divides `C(w35)`;
it is the cycle of `3n + 295` through `601`. -/
theorem phi4_unbalanced_break_3_5 :
    w35.length = 20 ∧ w35.count true = 12 ∧ 2 ^ 20 - 3 ^ 12 = 5 * 59 * 1753 ∧
      1753 ∣ ghostSum w35 ∧ ghostTrace 295 w35 601 601 ∧
      (∀ t < 20, 0 < t → w35.rotate t ≠ w35) ∧ ¬ HasBalancedRotation w35 4 5 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact ghostTrace_of_count_equation 295 (by decide) w35 601 601 (by decide)

/-- The word of the `3n + 13` cycle through `131`, of signature `(15, 24) = 3 * (5, 8)`. -/
def w58 : List Bool := [true, true, true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, false, false, false, false]

/-- **An unbalanced word cancels all of `Q_3` at `(5, 8)`.**  `w58` is primitive, no rotation
is a concatenation of three `(5, 8)` blocks, and `Q_3(2^8, 3^5) = (2^24 - 3^15) / 13 = 186793`
divides `C(w58)` with cofactor `131`. -/
theorem full_cancellation_unbalanced_5_8 :
    w58.length = 24 ∧ w58.count true = 15 ∧ 2 ^ 24 - 3 ^ 15 = 13 * 186793 ∧
      ghostSum w58 = 131 * 186793 ∧ ghostTrace 13 w58 131 131 ∧
      (∀ t < 24, 0 < t → w58.rotate t ≠ w58) ∧ ¬ HasBalancedRotation w58 3 8 5 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact ghostTrace_of_count_equation 13 (by decide) w58 131 131 (by decide)

/-- The word of the `3n + 47` cycle through `25`, of signature `(16, 28) = 4 * (4, 7)`. -/
def w47 : List Bool := [true, true, true, false, false, true, true, true, true, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, false, false, false]

/-- **An unbalanced word cancels all of `Q_4` at `(4, 7)`.**  `w47` is primitive, no rotation
is a concatenation of four `(4, 7)` blocks, and `Q_4(2^7, 3^4) = (2^28 - 3^16) / 47 = 4795505`
divides `C(w47)` with cofactor `25`. -/
theorem full_cancellation_unbalanced_4_7 :
    w47.length = 28 ∧ w47.count true = 16 ∧ 2 ^ 28 - 3 ^ 16 = 47 * 4795505 ∧
      ghostSum w47 = 25 * 4795505 ∧ ghostTrace 47 w47 25 25 ∧
      (∀ t < 28, 0 < t → w47.rotate t ≠ w47) ∧ ¬ HasBalancedRotation w47 4 7 4 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact ghostTrace_of_count_equation 47 (by decide) w47 25 25 (by decide)

/-- A word whose signature is coprime is primitive. -/
theorem primitive_of_coprime_signature (w u : List Bool) (m : ℕ)
    (hco : Nat.Coprime (w.count true) w.length) (hw : w = (List.replicate m u).flatten) :
    m = 1 := by
  have hl : w.length = m * u.length := by
    rw [hw, flatten_length_of_uniform u.length _ (fun c hc => by rw [List.eq_of_mem_replicate hc]),
      List.length_replicate]
  have hc : w.count true = m * u.count true := by
    rw [hw, flatten_count_of_uniform (u.count true) _
      (fun c hc => by rw [List.eq_of_mem_replicate hc]), List.length_replicate]
  have h1 : m ∣ w.count true := ⟨_, hc⟩
  have h2 : m ∣ w.length := ⟨_, hl⟩
  exact Nat.eq_one_of_dvd_coprimes hco h1 h2

/-! ## 11. Straight-line words and kernel-checked modular numerators -/

/-- Straight-line instructions: push a letter, or push the concatenation of two earlier values
(addressed backwards, `0` being the most recent). -/
inductive Ins where
  | bit (b : Bool)
  | cat (i j : ℕ)

/-- Run a program on words; the head of the result is the most recent value. -/
def runWords : List Ins → List (List Bool) → List (List Bool)
  | [], env => env
  | .bit b :: p, env => runWords p ([b] :: env)
  | .cat i j :: p, env => runWords p ((env.getD i [] ++ env.getD j []) :: env)

/-- The word computed by a program. -/
def slpWord (p : List Ins) : List Bool := (runWords p []).headD []

/-- `(S, K, 2 ^ S mod M, 3 ^ K mod M, C(w) mod M)`. -/
def tri (M : ℕ) (w : List Bool) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (w.length, w.count true, 2 ^ w.length % M, 3 ^ w.count true % M, ghostSum w % M)

/-- The summary of a concatenation, from `C(uv) = 3 ^ k_v * C(u) + 2 ^ s_u * C(v)`. -/
def triCat (M : ℕ) (u v : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 * v.2.2.1 % M, u.2.2.2.1 * v.2.2.2.1 % M,
    (v.2.2.2.1 * u.2.2.2.2 + u.2.2.1 * v.2.2.2.2) % M)

def triBit (M : ℕ) (b : Bool) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  if b then (1, 1, 2 % M, 3 % M, 1 % M) else (1, 0, 2 % M, 1 % M, 0)

/-- Run a program on summaries only: no word is ever expanded. -/
def runTri (M : ℕ) : List Ins → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [], env => env
  | .bit b :: p, env => runTri M p (triBit M b :: env)
  | .cat i j :: p, env =>
    runTri M p (triCat M (env.getD i (tri M [])) (env.getD j (tri M [])) :: env)

theorem tri_append (M : ℕ) (u v : List Bool) :
    tri M (u ++ v) = triCat M (tri M u) (tri M v) := by
  simp only [tri, triCat, List.length_append, List.count_append, pow_add, ghostSum_append]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact Nat.mul_mod _ _ _
  · exact Nat.mul_mod _ _ _
  · show (3 ^ v.count true * ghostSum u + 2 ^ u.length * ghostSum v) % M =
      (3 ^ v.count true % M * (ghostSum u % M) + 2 ^ u.length % M * (ghostSum v % M)) % M
    rw [Nat.add_mod, Nat.mul_mod (3 ^ v.count true), Nat.mul_mod (2 ^ u.length)]
    conv_rhs => rw [Nat.add_mod]

theorem tri_bit (M : ℕ) (b : Bool) : tri M [b] = triBit M b := by
  cases b <;> simp [tri, triBit, ghostSum, ghostMul]

/-- **Soundness of the summary evaluator.** -/
theorem runTri_sound (M : ℕ) (p : List Ins) (env : List (List Bool)) :
    runTri M p (env.map (tri M)) = (runWords p env).map (tri M) := by
  induction p generalizing env with
  | nil => rfl
  | cons ins p ih =>
    cases ins with
    | bit b =>
      simp only [runTri, runWords]
      rw [← tri_bit, ← List.map_cons]
      exact ih _
    | cat i j =>
      simp only [runTri, runWords]
      rw [List.getD_map, List.getD_map, ← tri_append, ← List.map_cons]
      exact ih _

/-- The summary of the word of a program, computed without expanding the word. -/
theorem tri_slpWord (M : ℕ) (p : List Ins) :
    tri M (slpWord p) = ((runTri M p []).head?.map id).getD (tri M []) := by
  have h := runTri_sound M p []
  simp only [List.map_nil] at h
  rw [h, slpWord]
  cases runWords p [] with
  | nil => simp
  | cons a l => simp

/-- From a summary: exact length and odd count, `M ∣ C(w)`, and `M ∣ 2 ^ S - 3 ^ K`. -/
theorem slp_certificate (M S K a : ℕ) (p : List Ins)
    (h : ((runTri M p []).head?.map id).getD (tri M []) = (S, K, a, a, 0)) :
    (slpWord p).length = S ∧ (slpWord p).count true = K ∧ M ∣ ghostSum (slpWord p) ∧
      (M : ℤ) ∣ 2 ^ S - 3 ^ K := by
  rw [← tri_slpWord] at h
  simp only [tri, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, Nat.dvd_of_mod_eq_zero h5, ?_⟩
  rw [h1] at h3
  rw [h2] at h4
  have e : (((2 ^ S % M : ℕ) : ℤ)) = ((3 ^ K % M : ℕ) : ℤ) := by rw [h3, h4]
  rw [Int.natCast_mod, Int.natCast_mod] at e
  push_cast at e
  exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)

/-- Program for the `n = 27` word: the standard word of the convergent
`(K, S) = (11571718688839, 18340740190704)` of `log₂ 3`, with 30 occurrences of
`(12,19)^3 (5,8)` switched to `(12,19)^2 (5,8) (12,19)`. -/
def progN27 : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 0 2, .cat 0 0, .cat 0 3,
  .cat 0 0, .cat 0 3, .cat 0 2, .cat 0 3, .cat 4 4, .cat 5 0, .cat 0 8, .cat 3 0,
  .cat 0 8, .cat 0 6, .cat 0 10, .cat 0 8, .cat 0 12, .cat 0 6, .cat 0 14, .cat 0 12,
  .cat 0 13, .cat 0 17, .cat 0 15, .cat 0 19, .cat 0 13, .cat 0 21, .cat 0 15, .cat 0 23,
  .cat 0 21, .cat 0 25, .cat 0 19, .cat 0 20, .cat 0 28, .cat 0 26, .cat 0 30, .cat 0 28,
  .cat 0 32, .cat 0 26, .cat 0 34, .cat 0 32, .cat 0 36, .cat 0 34, .cat 0 38, .cat 0 36,
  .cat 0 33, .cat 0 41, .cat 0 39, .cat 0 43, .cat 0 41, .cat 0 45, .cat 0 39, .cat 0 47,
  .cat 0 45, .cat 0 49, .cat 0 43, .cat 0 44, .cat 0 52, .cat 0 46, .cat 0 54, .cat 0 48,
  .cat 0 56, .cat 0 54, .cat 0 58, .cat 0 52, .cat 0 60, .cat 0 54, .cat 0 62, .cat 0 60,
  .cat 0 61, .cat 0 65, .cat 0 63, .cat 0 67, .cat 0 65, .cat 0 69, .cat 0 67, .cat 0 71,
  .cat 0 65, .cat 0 73, .cat 0 71, .cat 0 72, .cat 0 76, .cat 0 74, .cat 0 78, .cat 0 76,
  .cat 0 80, .cat 0 74, .cat 0 82, .cat 0 80, .cat 0 84, .cat 0 82, .cat 0 86, .cat 0 80,
  .cat 0 81, .cat 0 89, .cat 0 87, .cat 0 91, .cat 0 85, .cat 0 93, .cat 0 91, .cat 0 95,
  .cat 0 89, .cat 0 97, .cat 0 91, .cat 0 96, .cat 0 100, .cat 0 94, .cat 0 102, .cat 0 96,
  .cat 0 104, .cat 0 98, .cat 0 106, .cat 0 100, .cat 0 108, .cat 0 102, .cat 0 110, .cat 0 104,
  .cat 0 105, .cat 0 113, .cat 0 107, .cat 0 115, .cat 0 109, .cat 0 117, .cat 0 111, .cat 0 119,
  .cat 0 113, .cat 0 121, .cat 0 115, .cat 0 116, .cat 0 124, .cat 0 118, .cat 0 126, .cat 0 120,
  .cat 0 128, .cat 0 122, .cat 0 130, .cat 0 124, .cat 0 132, .cat 0 126, .cat 0 134, .cat 0 128,
  .cat 0 129, .cat 0 137, .cat 0 131, .cat 0 139, .cat 0 133, .cat 0 141, .cat 0 135, .cat 0 143,
  .cat 0 137, .cat 0 145, .cat 0 139, .cat 0 140, .cat 0 148, .cat 0 142, .cat 0 150, .cat 0 144,
  .cat 0 152, .cat 0 146, .cat 0 154, .cat 0 148, .cat 0 156, .cat 0 150, .cat 0 158, .cat 0 152,
  .cat 0 153, .cat 0 161, .cat 0 155, .cat 0 163, .cat 0 157, .cat 0 165, .cat 0 159, .cat 0 167,
  .cat 0 161, .cat 0 169, .cat 0 163, .cat 0 164, .cat 0 172, .cat 0 166, .cat 0 174, .cat 0 168,
  .cat 0 176, .cat 0 170, .cat 0 178, .cat 0 172, .cat 0 180, .cat 0 174, .cat 0 182, .cat 0 176,
  .cat 0 177, .cat 0 185, .cat 0 179, .cat 0 187, .cat 0 181, .cat 0 189, .cat 0 183, .cat 0 191,
  .cat 0 185, .cat 0 193, .cat 0 187, .cat 0 188, .cat 0 196, .cat 0 190, .cat 0 198, .cat 0 192,
  .cat 0 200, .cat 0 194, .cat 0 202, .cat 0 196, .cat 0 204, .cat 0 198, .cat 0 206, .cat 0 200,
  .cat 0 201, .cat 0 209, .cat 0 203, .cat 0 211, .cat 0 205, .cat 0 213, .cat 0 207, .cat 0 215,
  .cat 0 209, .cat 0 217, .cat 0 211, .cat 0 212, .cat 0 220, .cat 0 214, .cat 0 222, .cat 0 216,
  .cat 0 224, .cat 0 218, .cat 0 226, .cat 0 220, .cat 0 228, .cat 0 222, .cat 0 230, .cat 0 224,
  .cat 0 225, .cat 0 233, .cat 0 227, .cat 0 235, .cat 0 229, .cat 0 237, .cat 0 231, .cat 0 239,
  .cat 0 233, .cat 0 241, .cat 0 235, .cat 0 236, .cat 0 244, .cat 0 238, .cat 0 246, .cat 0 240,
  .cat 0 248, .cat 0 242, .cat 0 250, .cat 0 244, .cat 0 252, .cat 0 246, .cat 0 254, .cat 0 248,
  .cat 0 249, .cat 0 257, .cat 0 251, .cat 0 259, .cat 0 253, .cat 0 261, .cat 0 255, .cat 0 263,
  .cat 0 257, .cat 0 265, .cat 0 259, .cat 0 260, .cat 0 268, .cat 0 262, .cat 0 270, .cat 0 264,
  .cat 0 272, .cat 0 266, .cat 0 274, .cat 0 268, .cat 0 276, .cat 0 270, .cat 0 278, .cat 0 272,
  .cat 0 273, .cat 0 281, .cat 0 275, .cat 0 283, .cat 0 277, .cat 0 285, .cat 0 279, .cat 0 287,
  .cat 0 281, .cat 0 289, .cat 0 283, .cat 0 284, .cat 0 292, .cat 0 286, .cat 0 294, .cat 0 288,
  .cat 0 296, .cat 0 290, .cat 0 298, .cat 0 292, .cat 0 300, .cat 0 294, .cat 0 302, .cat 0 296,
  .cat 0 297, .cat 0 305, .cat 0 299, .cat 0 307, .cat 0 301, .cat 0 309, .cat 0 303, .cat 0 311,
  .cat 0 305, .cat 0 313, .cat 0 307, .cat 0 308, .cat 0 316, .cat 0 310, .cat 0 318, .cat 0 312,
  .cat 0 320, .cat 0 314, .cat 0 322, .cat 0 316, .cat 0 324, .cat 0 318, .cat 0 326, .cat 0 320,
  .cat 0 321, .cat 0 329, .cat 0 323, .cat 0 331, .cat 0 325, .cat 0 333, .cat 0 327, .cat 0 335,
  .cat 0 329, .cat 0 337, .cat 0 331, .cat 0 332, .cat 0 340, .cat 0 334, .cat 0 342, .cat 0 336,
  .cat 0 344, .cat 0 338, .cat 0 346, .cat 0 340, .cat 0 348, .cat 0 342, .cat 0 350, .cat 0 344,
  .cat 0 345, .cat 0 353, .cat 0 347, .cat 0 355, .cat 0 349, .cat 0 357, .cat 0 351, .cat 0 359,
  .cat 0 353, .cat 0 361, .cat 0 355, .cat 0 356, .cat 0 364, .cat 0 358, .cat 0 366, .cat 0 360,
  .cat 0 368, .cat 0 362, .cat 0 370, .cat 0 364, .cat 0 372, .cat 0 366, .cat 0 374, .cat 0 368,
  .cat 0 369, .cat 0 377, .cat 0 371, .cat 0 379, .cat 0 373, .cat 0 381, .cat 0 375, .cat 0 383,
  .cat 0 377, .cat 0 385, .cat 0 379, .cat 0 380, .cat 0 388, .cat 0 382, .cat 0 390, .cat 0 384,
  .cat 0 392, .cat 0 386, .cat 0 394, .cat 0 388, .cat 0 396, .cat 0 390, .cat 0 398, .cat 0 392,
  .cat 0 393, .cat 0 401, .cat 0 395, .cat 0 403, .cat 0 397, .cat 0 405, .cat 0 399, .cat 0 407,
  .cat 0 401, .cat 0 409, .cat 0 403, .cat 0 404, .cat 0 412, .cat 0 406, .cat 0 414, .cat 0 408,
  .cat 0 416, .cat 0 410, .cat 0 418, .cat 0 412, .cat 0 420, .cat 0 414, .cat 0 422, .cat 0 416,
  .cat 0 417, .cat 0 425, .cat 0 419, .cat 0 427, .cat 0 421, .cat 0 429, .cat 0 423, .cat 0 431,
  .cat 0 425, .cat 0 433, .cat 0 427, .cat 0 428, .cat 0 436, .cat 0 430, .cat 0 438, .cat 0 432,
  .cat 0 440, .cat 0 434, .cat 0 442, .cat 0 436, .cat 0 444, .cat 0 438, .cat 0 446, .cat 0 440,
  .cat 0 441, .cat 0 449, .cat 0 443, .cat 0 451, .cat 0 445, .cat 0 453, .cat 0 447, .cat 0 455,
  .cat 0 449, .cat 0 457, .cat 0 451, .cat 0 452, .cat 0 460, .cat 0 454, .cat 0 462, .cat 0 456,
  .cat 0 464, .cat 0 458, .cat 0 466, .cat 0 460, .cat 0 468, .cat 0 462, .cat 0 470, .cat 0 464,
  .cat 0 465, .cat 0 473, .cat 0 467, .cat 0 475, .cat 0 469, .cat 0 477, .cat 0 471, .cat 0 479,
  .cat 0 473, .cat 0 481, .cat 0 475, .cat 0 476, .cat 0 484, .cat 0 478, .cat 0 486, .cat 0 480,
  .cat 0 488, .cat 0 482, .cat 0 490, .cat 0 484, .cat 0 492, .cat 0 486, .cat 0 494, .cat 0 488,
  .cat 0 489, .cat 0 497, .cat 0 491, .cat 0 499, .cat 0 493, .cat 0 501, .cat 0 495, .cat 0 503,
  .cat 0 497, .cat 0 505, .cat 0 499, .cat 0 500, .cat 0 508, .cat 0 502, .cat 0 510, .cat 0 504,
  .cat 0 512, .cat 0 506, .cat 0 514, .cat 0 508, .cat 0 516, .cat 0 510, .cat 0 518, .cat 0 512,
  .cat 0 513, .cat 0 521, .cat 0 515, .cat 0 523, .cat 0 517, .cat 0 525, .cat 0 519, .cat 0 527,
  .cat 0 521, .cat 0 529, .cat 0 523, .cat 0 524, .cat 0 532, .cat 0 526, .cat 0 534, .cat 0 528,
  .cat 0 536, .cat 0 530, .cat 0 538, .cat 0 532, .cat 0 540, .cat 0 534, .cat 0 542, .cat 0 536,
  .cat 0 537, .cat 0 545, .cat 0 539, .cat 0 547, .cat 0 541, .cat 0 549, .cat 0 543, .cat 0 551,
  .cat 0 545, .cat 0 553, .cat 0 547, .cat 0 548, .cat 0 556, .cat 0 550, .cat 0 558, .cat 0 552,
  .cat 0 560, .cat 0 554, .cat 0 562, .cat 0 556, .cat 0 564, .cat 0 558, .cat 0 566, .cat 0 560,
  .cat 561 568, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 565, .cat 0 0, .cat 0 5, .cat 0 0,
  .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 0 9, .cat 0 8,
  .cat 16 0, .cat 2 2, .cat 0 11, .cat 0 4, .cat 3 0, .cat 0 2, .cat 3 3, .cat 0 8,
  .cat 2 0, .cat 1 6, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 9, .cat 11 0, .cat 0 10, .cat 11 11, .cat 12 0,
  .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 21,
  .cat 0 21, .cat 0 0, .cat 1 0, .cat 0 3, .cat 14 0, .cat 4 4, .cat 0 0, .cat 0 7,
  .cat 0 0, .cat 0 8, .cat 5 0, .cat 0 3, .cat 4 4, .cat 5 0, .cat 0 13, .cat 3 0,
  .cat 1 8, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 0 6,
  .cat 8 0, .cat 0 7, .cat 8 8, .cat 9 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 1 0,
  .cat 0 15, .cat 0 15, .cat 0 0, .cat 0 0, .cat 0 0, .cat 0 4, .cat 12 0, .cat 5 5,
  .cat 0 0, .cat 0 0, .cat 8 0, .cat 0 10, .cat 0 10, .cat 6 0, .cat 2 2, .cat 0 13,
  .cat 0 0, .cat 0 0, .cat 0 6, .cat 5 0, .cat 4 4, .cat 0 0, .cat 6 0, .cat 0 11,
  .cat 0 0, .cat 0 0, .cat 1 0, .cat 0 11, .cat 8 0, .cat 0 5, .cat 6 6, .cat 7 0,
  .cat 1 1, .cat 1 0, .cat 0 18, .cat 5 0]

/-- **Kernel-checked unbalanced knapsack witness at the Bařina-clearing convergent `n = 27`.**
The word has exactly `S = 18340740190704` letters and `K = 11571718688839` odd steps
(`gcd(K, S) = 1`, so it is primitive), and `M = 23 * 563 * 1907 * 18661` divides both `C(w)`
and `2 ^ S - 3 ^ K`. -/
theorem barina_n27_knapsack_witness :
    (slpWord progN27).length = 18340740190704 ∧
      (slpWord progN27).count true = 11571718688839 ∧
      23 * 563 * 1907 * 18661 ∣ ghostSum (slpWord progN27) ∧
      ((23 * 563 * 1907 * 18661 : ℕ) : ℤ) ∣ 2 ^ 18340740190704 - 3 ^ 11571718688839 ∧
      Nat.Coprime 11571718688839 18340740190704 := by
  have h := slp_certificate (23 * 563 * 1907 * 18661) 18340740190704 11571718688839
    292960922617 progN27 (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by decide +kernel⟩

/-- Program for the `n = 23`, `g = 4` word: four copies of the standard word of the convergent
`(137528045312, 217976794617)`, with 63 switched occurrences of `(12,19)^3 (5,8)` spread over
the four copies (19, 15, 16, 13). -/
def progN23G4 : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 0 2, .cat 0 0, .cat 0 3,
  .cat 0 0, .cat 1 0, .cat 0 4, .cat 0 3, .cat 0 1, .cat 0 5, .cat 0 3, .cat 0 7,
  .cat 0 5, .cat 0 9, .cat 0 7, .cat 0 11, .cat 0 9, .cat 0 10, .cat 0 14, .cat 0 12,
  .cat 0 16, .cat 17 17, .cat 0 20, .cat 0 19, .cat 3 0, .cat 0 21, .cat 0 19, .cat 0 23,
  .cat 0 21, .cat 0 25, .cat 0 23, .cat 0 7, .cat 0 28, .cat 0 26, .cat 0 30, .cat 0 28,
  .cat 0 32, .cat 0 30, .cat 0 34, .cat 0 15, .cat 0 36, .cat 0 34, .cat 0 38, .cat 0 36,
  .cat 0 37, .cat 0 41, .cat 0 22, .cat 0 43, .cat 0 41, .cat 0 45, .cat 0 43, .cat 0 47,
  .cat 0 45, .cat 0 49, .cat 0 47, .cat 0 48, .cat 0 52, .cat 0 50, .cat 0 54, .cat 0 52,
  .cat 0 56, .cat 0 37, .cat 0 58, .cat 0 56, .cat 0 60, .cat 0 58, .cat 0 62, .cat 0 60,
  .cat 0 44, .cat 0 65, .cat 0 63, .cat 0 67, .cat 0 65, .cat 0 69, .cat 0 67, .cat 0 71,
  .cat 0 52, .cat 0 73, .cat 0 71, .cat 0 72, .cat 0 76, .cat 0 74, .cat 0 78, .cat 0 76,
  .cat 0 80, .cat 0 78, .cat 0 82, .cat 0 80, .cat 0 84, .cat 0 82, .cat 0 86, .cat 0 67,
  .cat 0 85, .cat 0 89, .cat 0 87, .cat 0 91, .cat 0 89, .cat 0 93, .cat 0 74, .cat 0 95,
  .cat 0 93, .cat 0 97, .cat 0 95, .cat 0 96, .cat 0 100, .cat 0 98, .cat 0 102, .cat 0 100,
  .cat 0 104, .cat 0 102, .cat 0 106, .cat 0 104, .cat 0 108, .cat 0 106, .cat 0 110, .cat 0 108,
  .cat 0 109, .cat 0 113, .cat 0 111, .cat 0 115, .cat 0 113, .cat 0 117, .cat 0 115, .cat 0 119,
  .cat 0 117, .cat 0 121, .cat 0 119, .cat 0 120, .cat 0 124, .cat 0 122, .cat 0 126, .cat 0 124,
  .cat 0 128, .cat 0 126, .cat 0 130, .cat 0 111, .cat 0 132, .cat 0 130, .cat 0 134, .cat 0 132,
  .cat 0 133, .cat 0 137, .cat 0 118, .cat 0 139, .cat 0 137, .cat 0 141, .cat 0 139, .cat 0 143,
  .cat 0 141, .cat 0 145, .cat 0 143, .cat 0 144, .cat 0 148, .cat 0 146, .cat 0 150, .cat 0 148,
  .cat 0 152, .cat 0 133, .cat 0 154, .cat 0 152, .cat 0 156, .cat 0 154, .cat 0 158, .cat 0 156,
  .cat 0 140, .cat 0 161, .cat 0 159, .cat 0 163, .cat 0 161, .cat 0 165, .cat 0 163, .cat 0 167,
  .cat 0 148, .cat 0 169, .cat 0 167, .cat 0 168, .cat 0 172, .cat 0 170, .cat 0 174, .cat 0 155,
  .cat 0 176, .cat 0 174, .cat 0 178, .cat 0 176, .cat 0 180, .cat 0 178, .cat 0 182, .cat 0 163,
  .cat 0 181, .cat 0 185, .cat 0 183, .cat 0 187, .cat 0 185, .cat 0 189, .cat 0 170, .cat 0 191,
  .cat 0 189, .cat 0 193, .cat 0 191, .cat 0 192, .cat 0 196, .cat 0 177, .cat 0 198, .cat 0 196,
  .cat 0 200, .cat 0 198, .cat 0 202, .cat 0 200, .cat 0 204, .cat 0 185, .cat 0 206, .cat 0 204,
  .cat 0 205, .cat 0 209, .cat 0 207, .cat 0 211, .cat 0 209, .cat 0 213, .cat 0 211, .cat 0 215,
  .cat 0 213, .cat 0 217, .cat 0 215, .cat 0 216, .cat 0 220, .cat 0 218, .cat 0 222, .cat 0 220,
  .cat 0 224, .cat 0 222, .cat 0 226, .cat 0 224, .cat 0 228, .cat 0 226, .cat 0 230, .cat 0 228,
  .cat 0 229, .cat 0 233, .cat 0 231, .cat 0 235, .cat 0 233, .cat 0 237, .cat 0 235, .cat 0 239,
  .cat 0 237, .cat 0 241, .cat 0 239, .cat 0 240, .cat 0 244, .cat 0 242, .cat 0 246, .cat 0 244,
  .cat 0 248, .cat 0 246, .cat 0 250, .cat 0 248, .cat 0 252, .cat 0 250, .cat 0 254, .cat 0 252,
  .cat 0 253, .cat 0 257, .cat 0 255, .cat 0 259, .cat 0 257, .cat 0 261, .cat 0 259, .cat 0 263,
  .cat 0 261, .cat 0 265, .cat 0 263, .cat 0 264, .cat 0 268, .cat 0 266, .cat 0 270, .cat 0 268,
  .cat 0 272, .cat 0 270, .cat 0 274, .cat 0 272, .cat 0 276, .cat 0 274, .cat 0 278, .cat 0 276,
  .cat 0 277, .cat 0 281, .cat 0 279, .cat 0 283, .cat 0 281, .cat 0 285, .cat 0 283, .cat 0 287,
  .cat 0 285, .cat 0 289, .cat 0 287, .cat 0 288, .cat 0 292, .cat 0 290, .cat 0 294, .cat 0 292,
  .cat 0 296, .cat 0 294, .cat 0 298, .cat 0 296, .cat 0 300, .cat 0 298, .cat 0 302, .cat 0 300,
  .cat 0 301, .cat 0 305, .cat 0 303, .cat 0 307, .cat 0 305, .cat 0 309, .cat 0 307, .cat 0 311,
  .cat 0 309, .cat 0 313, .cat 0 311, .cat 0 312, .cat 0 316, .cat 0 314, .cat 0 318, .cat 0 316,
  .cat 0 320, .cat 0 318, .cat 0 322, .cat 0 320, .cat 0 324, .cat 0 322, .cat 0 326, .cat 0 324,
  .cat 0 325, .cat 0 329, .cat 0 327, .cat 0 331, .cat 0 329, .cat 0 333, .cat 0 331, .cat 0 335,
  .cat 0 333, .cat 0 337, .cat 0 335, .cat 0 336, .cat 0 340, .cat 0 338, .cat 0 342, .cat 0 340,
  .cat 0 344, .cat 0 342, .cat 0 346, .cat 0 344, .cat 0 348, .cat 0 346, .cat 0 350, .cat 0 348,
  .cat 0 349, .cat 0 353, .cat 0 351, .cat 0 355, .cat 0 353, .cat 0 357, .cat 0 355, .cat 0 359,
  .cat 0 357, .cat 0 361, .cat 0 359, .cat 0 360, .cat 0 364, .cat 0 362, .cat 0 366, .cat 0 364,
  .cat 0 368, .cat 0 366, .cat 0 370, .cat 0 368, .cat 0 372, .cat 0 370, .cat 0 374, .cat 0 372,
  .cat 0 373, .cat 0 377, .cat 0 375, .cat 0 379, .cat 0 377, .cat 0 381, .cat 0 379, .cat 0 383,
  .cat 0 381, .cat 0 385, .cat 0 383, .cat 0 384, .cat 0 388, .cat 0 386, .cat 0 390, .cat 0 388,
  .cat 0 392, .cat 0 390, .cat 0 394, .cat 0 392, .cat 0 396, .cat 0 394, .cat 0 398, .cat 0 396,
  .cat 0 397, .cat 0 401, .cat 0 399, .cat 0 403, .cat 0 401, .cat 0 405, .cat 0 403, .cat 0 407,
  .cat 0 405, .cat 0 409, .cat 0 407, .cat 0 408, .cat 0 412, .cat 0 410, .cat 0 414, .cat 0 412,
  .cat 0 416, .cat 0 414, .cat 0 418, .cat 0 416, .cat 0 420, .cat 0 418, .cat 0 422, .cat 0 420,
  .cat 0 421, .cat 0 425, .cat 0 423, .cat 0 427, .cat 0 425, .cat 0 429, .cat 0 427, .cat 0 431,
  .cat 0 429, .cat 0 433, .cat 0 431, .cat 0 432, .cat 0 436, .cat 0 434, .cat 0 438, .cat 0 436,
  .cat 0 440, .cat 0 438, .cat 0 442, .cat 0 440, .cat 0 444, .cat 0 442, .cat 0 446, .cat 0 444,
  .cat 0 445, .cat 0 449, .cat 0 447, .cat 0 451, .cat 0 449, .cat 0 453, .cat 0 451, .cat 0 455,
  .cat 0 453, .cat 0 457, .cat 0 455, .cat 0 456, .cat 0 460, .cat 0 458, .cat 0 462, .cat 0 460,
  .cat 0 464, .cat 0 462, .cat 0 466, .cat 0 464, .cat 0 468, .cat 0 466, .cat 0 470, .cat 0 468,
  .cat 0 469, .cat 0 473, .cat 0 471, .cat 0 475, .cat 0 473, .cat 0 477, .cat 0 475, .cat 0 479,
  .cat 0 477, .cat 0 481, .cat 0 479, .cat 0 480, .cat 0 484, .cat 0 482, .cat 0 486, .cat 0 484,
  .cat 0 488, .cat 0 486, .cat 0 490, .cat 0 488, .cat 0 492, .cat 0 490, .cat 0 494, .cat 0 492,
  .cat 0 493, .cat 0 497, .cat 0 495, .cat 0 499, .cat 0 497, .cat 0 501, .cat 0 499, .cat 0 503,
  .cat 0 501, .cat 0 505, .cat 0 503, .cat 0 504, .cat 0 508, .cat 0 506, .cat 0 510, .cat 0 508,
  .cat 0 512, .cat 0 510, .cat 0 514, .cat 0 512, .cat 0 516, .cat 0 514, .cat 0 518, .cat 0 516,
  .cat 0 517, .cat 0 521, .cat 0 519, .cat 0 523, .cat 0 521, .cat 0 525, .cat 0 523, .cat 0 527,
  .cat 0 525, .cat 0 529, .cat 0 527, .cat 0 528, .cat 0 532, .cat 0 530, .cat 0 534, .cat 0 532,
  .cat 0 536, .cat 0 534, .cat 0 538, .cat 0 536, .cat 0 540, .cat 0 538, .cat 0 542, .cat 0 540,
  .cat 0 541, .cat 0 545, .cat 0 543, .cat 0 547, .cat 0 545, .cat 0 549, .cat 0 547, .cat 0 551,
  .cat 0 549, .cat 0 553, .cat 0 551, .cat 0 552, .cat 0 556, .cat 0 554, .cat 0 558, .cat 0 556,
  .cat 0 560, .cat 0 558, .cat 0 562, .cat 0 560, .cat 0 564, .cat 0 562, .cat 0 566, .cat 0 564,
  .cat 565 568, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 569, .cat 0 0, .cat 0 5, .cat 0 0,
  .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 0 9, .cat 0 8,
  .cat 16 0, .cat 2 2, .cat 0 11, .cat 0 4, .cat 3 0, .cat 0 2, .cat 3 3, .cat 0 8,
  .cat 2 0, .cat 1 6, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 9, .cat 11 0, .cat 0 10, .cat 11 11, .cat 12 0,
  .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 21,
  .cat 0 21, .cat 0 0, .cat 1 0, .cat 0 3, .cat 14 0, .cat 4 4, .cat 0 0, .cat 0 7,
  .cat 0 0, .cat 0 8, .cat 5 0, .cat 0 3, .cat 4 4, .cat 5 0, .cat 0 13, .cat 3 0,
  .cat 1 8, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 0 6,
  .cat 8 0, .cat 0 7, .cat 8 8, .cat 9 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 1 0,
  .cat 0 15, .cat 0 15, .cat 0 0, .cat 0 0, .cat 0 0, .cat 0 4, .cat 12 0, .cat 5 5,
  .cat 0 0, .cat 0 0, .cat 8 0, .cat 0 10, .cat 0 10, .cat 6 0, .cat 0 659, .cat 0 663,
  .cat 0 661, .cat 0 665, .cat 0 663, .cat 0 667, .cat 0 665, .cat 0 669, .cat 0 667, .cat 0 671,
  .cat 0 652, .cat 0 670, .cat 0 674, .cat 0 672, .cat 0 676, .cat 0 674, .cat 0 678, .cat 0 659,
  .cat 0 680, .cat 0 678, .cat 0 682, .cat 0 680, .cat 0 681, .cat 0 685, .cat 0 683, .cat 0 687,
  .cat 0 685, .cat 0 689, .cat 0 687, .cat 0 691, .cat 0 689, .cat 0 693, .cat 0 674, .cat 0 695,
  .cat 0 693, .cat 0 694, .cat 0 698, .cat 0 696, .cat 0 700, .cat 0 681, .cat 0 702, .cat 0 700,
  .cat 0 704, .cat 0 702, .cat 0 706, .cat 0 704, .cat 0 705, .cat 0 709, .cat 0 707, .cat 0 711,
  .cat 0 709, .cat 0 713, .cat 0 711, .cat 0 715, .cat 0 696, .cat 0 717, .cat 0 715, .cat 0 719,
  .cat 0 717, .cat 0 718, .cat 0 722, .cat 0 703, .cat 0 724, .cat 0 722, .cat 0 726, .cat 0 724,
  .cat 0 728, .cat 0 726, .cat 0 730, .cat 0 728, .cat 0 729, .cat 0 733, .cat 0 731, .cat 0 735,
  .cat 0 733, .cat 0 737, .cat 0 718, .cat 0 739, .cat 0 737, .cat 0 741, .cat 0 739, .cat 0 743,
  .cat 0 741, .cat 0 742, .cat 0 746, .cat 0 744, .cat 0 748, .cat 0 746, .cat 0 750, .cat 0 748,
  .cat 0 752, .cat 0 750, .cat 0 754, .cat 0 752, .cat 0 753, .cat 0 757, .cat 0 755, .cat 0 759,
  .cat 0 757, .cat 0 761, .cat 0 759, .cat 0 763, .cat 0 761, .cat 0 765, .cat 0 763, .cat 0 767,
  .cat 0 765, .cat 0 766, .cat 0 770, .cat 0 768, .cat 0 772, .cat 0 770, .cat 0 774, .cat 0 755,
  .cat 0 776, .cat 0 774, .cat 0 778, .cat 0 776, .cat 0 777, .cat 0 781, .cat 0 762, .cat 0 783,
  .cat 0 781, .cat 0 785, .cat 0 783, .cat 0 787, .cat 0 785, .cat 0 789, .cat 0 770, .cat 0 791,
  .cat 0 789, .cat 0 790, .cat 0 794, .cat 0 792, .cat 0 796, .cat 0 777, .cat 0 798, .cat 0 796,
  .cat 0 800, .cat 0 798, .cat 0 802, .cat 0 800, .cat 0 801, .cat 0 805, .cat 0 803, .cat 0 807,
  .cat 0 805, .cat 0 809, .cat 0 807, .cat 0 811, .cat 0 809, .cat 0 813, .cat 0 811, .cat 0 815,
  .cat 0 813, .cat 0 814, .cat 0 818, .cat 0 816, .cat 0 820, .cat 0 818, .cat 0 822, .cat 0 820,
  .cat 0 824, .cat 0 822, .cat 0 826, .cat 0 807, .cat 0 825, .cat 0 829, .cat 0 827, .cat 0 831,
  .cat 0 829, .cat 0 833, .cat 0 831, .cat 0 835, .cat 0 833, .cat 0 837, .cat 0 835, .cat 0 839,
  .cat 0 837, .cat 0 838, .cat 0 842, .cat 0 840, .cat 0 844, .cat 0 842, .cat 0 846, .cat 0 844,
  .cat 0 848, .cat 0 846, .cat 0 850, .cat 0 848, .cat 0 849, .cat 0 853, .cat 0 851, .cat 0 855,
  .cat 0 836, .cat 0 857, .cat 0 855, .cat 0 859, .cat 0 857, .cat 0 861, .cat 0 859, .cat 0 863,
  .cat 0 844, .cat 0 862, .cat 0 866, .cat 0 864, .cat 0 868, .cat 0 866, .cat 0 870, .cat 0 851,
  .cat 0 872, .cat 0 870, .cat 0 874, .cat 0 872, .cat 0 873, .cat 0 877, .cat 0 875, .cat 0 879,
  .cat 0 877, .cat 0 881, .cat 0 879, .cat 0 883, .cat 0 881, .cat 0 885, .cat 0 883, .cat 0 887,
  .cat 0 885, .cat 0 886, .cat 0 890, .cat 0 888, .cat 0 892, .cat 0 890, .cat 0 894, .cat 0 892,
  .cat 0 896, .cat 0 894, .cat 0 898, .cat 0 896, .cat 0 897, .cat 0 901, .cat 0 899, .cat 0 903,
  .cat 0 901, .cat 0 905, .cat 0 903, .cat 0 907, .cat 0 905, .cat 0 909, .cat 0 907, .cat 0 911,
  .cat 0 909, .cat 0 910, .cat 0 914, .cat 0 912, .cat 0 916, .cat 0 914, .cat 0 918, .cat 0 916,
  .cat 0 920, .cat 0 918, .cat 0 922, .cat 0 920, .cat 0 921, .cat 0 925, .cat 0 923, .cat 0 927,
  .cat 0 925, .cat 0 929, .cat 0 927, .cat 0 931, .cat 0 929, .cat 0 933, .cat 0 931, .cat 0 935,
  .cat 0 933, .cat 0 934, .cat 0 938, .cat 0 936, .cat 0 940, .cat 0 938, .cat 0 942, .cat 0 940,
  .cat 0 944, .cat 0 942, .cat 0 946, .cat 0 944, .cat 0 945, .cat 0 949, .cat 0 947, .cat 0 951,
  .cat 0 949, .cat 0 953, .cat 0 951, .cat 0 955, .cat 0 953, .cat 0 957, .cat 0 955, .cat 0 959,
  .cat 0 957, .cat 0 958, .cat 0 962, .cat 0 960, .cat 0 964, .cat 0 962, .cat 0 966, .cat 0 964,
  .cat 0 968, .cat 0 966, .cat 0 970, .cat 0 968, .cat 0 969, .cat 0 973, .cat 0 971, .cat 0 975,
  .cat 0 973, .cat 0 977, .cat 0 975, .cat 0 979, .cat 0 977, .cat 0 981, .cat 0 979, .cat 0 983,
  .cat 0 981, .cat 0 982, .cat 0 986, .cat 0 984, .cat 0 988, .cat 0 986, .cat 0 990, .cat 0 988,
  .cat 0 992, .cat 0 990, .cat 0 994, .cat 0 992, .cat 0 993, .cat 0 997, .cat 0 995, .cat 0 999,
  .cat 0 997, .cat 0 1001, .cat 0 999, .cat 0 1003, .cat 0 1001, .cat 0 1005, .cat 0 1003, .cat 0 1007,
  .cat 0 1005, .cat 0 1006, .cat 0 1010, .cat 0 1008, .cat 0 1012, .cat 0 1010, .cat 0 1014, .cat 0 1012,
  .cat 0 1016, .cat 0 1014, .cat 0 1018, .cat 0 1016, .cat 0 1017, .cat 0 1021, .cat 0 1019, .cat 0 1023,
  .cat 0 1021, .cat 0 1025, .cat 0 1023, .cat 0 1027, .cat 0 1025, .cat 0 1029, .cat 0 1027, .cat 0 1031,
  .cat 0 1029, .cat 0 1030, .cat 0 1034, .cat 0 1032, .cat 0 1036, .cat 0 1034, .cat 0 1038, .cat 0 1036,
  .cat 0 1040, .cat 0 1038, .cat 0 1042, .cat 0 1040, .cat 0 1041, .cat 0 1045, .cat 0 1043, .cat 0 1047,
  .cat 0 1045, .cat 0 1049, .cat 0 1047, .cat 0 1051, .cat 0 1049, .cat 0 1053, .cat 0 1051, .cat 0 1055,
  .cat 0 1053, .cat 0 1054, .cat 0 1058, .cat 0 1056, .cat 0 1060, .cat 0 1058, .cat 0 1062, .cat 0 1060,
  .cat 0 1064, .cat 0 1062, .cat 0 1066, .cat 0 1064, .cat 0 1065, .cat 0 1069, .cat 0 1067, .cat 0 1071,
  .cat 0 1069, .cat 0 1073, .cat 0 1071, .cat 0 1075, .cat 0 1073, .cat 0 1077, .cat 0 1075, .cat 0 1079,
  .cat 0 1077, .cat 0 1078, .cat 0 1082, .cat 0 1080, .cat 0 1084, .cat 0 1082, .cat 0 1086, .cat 0 1084,
  .cat 0 1088, .cat 0 1086, .cat 0 1090, .cat 0 1088, .cat 0 1089, .cat 0 1093, .cat 0 1091, .cat 0 1095,
  .cat 0 1093, .cat 0 1097, .cat 0 1095, .cat 0 1099, .cat 0 1097, .cat 0 1101, .cat 0 1099, .cat 0 1103,
  .cat 0 1101, .cat 0 1102, .cat 0 1106, .cat 0 1104, .cat 0 1108, .cat 0 1106, .cat 0 1110, .cat 0 1108,
  .cat 0 1112, .cat 0 1110, .cat 0 1114, .cat 0 1112, .cat 0 1113, .cat 0 1117, .cat 0 1115, .cat 0 1119,
  .cat 0 1117, .cat 0 1121, .cat 0 1119, .cat 0 1123, .cat 0 1121, .cat 0 1125, .cat 0 1123, .cat 0 1127,
  .cat 0 1125, .cat 0 1126, .cat 0 1130, .cat 0 1128, .cat 0 1132, .cat 0 1130, .cat 0 1134, .cat 0 1132,
  .cat 0 1136, .cat 0 1134, .cat 0 1138, .cat 0 1136, .cat 0 1137, .cat 0 1141, .cat 0 1139, .cat 0 1143,
  .cat 0 1141, .cat 0 1145, .cat 0 1143, .cat 0 1147, .cat 0 1145, .cat 0 1149, .cat 0 1147, .cat 0 1151,
  .cat 0 1149, .cat 0 1150, .cat 0 1154, .cat 0 1152, .cat 0 1156, .cat 0 1154, .cat 0 1158, .cat 0 1156,
  .cat 0 1160, .cat 0 1158, .cat 0 1162, .cat 0 1160, .cat 0 1161, .cat 0 1165, .cat 0 1163, .cat 0 1167,
  .cat 0 1165, .cat 0 1169, .cat 0 1167, .cat 0 1171, .cat 0 1169, .cat 0 1173, .cat 0 1171, .cat 0 1175,
  .cat 0 1173, .cat 0 1174, .cat 0 1178, .cat 0 1176, .cat 0 1180, .cat 0 1178, .cat 0 1182, .cat 0 1180,
  .cat 0 1184, .cat 0 1182, .cat 0 1186, .cat 0 1184, .cat 0 1185, .cat 0 1189, .cat 0 1187, .cat 0 1191,
  .cat 0 1189, .cat 0 1193, .cat 0 1191, .cat 0 1195, .cat 0 1193, .cat 0 1197, .cat 0 1195, .cat 0 1199,
  .cat 0 1197, .cat 0 1198, .cat 0 1202, .cat 0 1200, .cat 0 1204, .cat 0 1202, .cat 0 1206, .cat 0 1204,
  .cat 0 1208, .cat 0 1206, .cat 0 1210, .cat 0 1208, .cat 0 1209, .cat 0 1213, .cat 0 1211, .cat 0 1215,
  .cat 0 1213, .cat 0 1217, .cat 0 1215, .cat 0 1219, .cat 0 1217, .cat 0 1221, .cat 0 1219, .cat 0 1223,
  .cat 0 1221, .cat 0 641, .cat 0 638, .cat 0 640, .cat 0 636, .cat 0 625, .cat 0 635, .cat 0 611,
  .cat 0 606, .cat 0 609, .cat 0 603, .cat 0 595, .cat 0 602, .cat 0 583, .cat 0 577, .cat 0 1236,
  .cat 0 1240, .cat 0 1238, .cat 0 1242, .cat 0 1240, .cat 0 1244, .cat 0 1242, .cat 0 1246, .cat 0 1244,
  .cat 0 1248, .cat 0 1246, .cat 0 1230, .cat 0 1251, .cat 0 1249, .cat 0 1253, .cat 0 1251, .cat 0 1255,
  .cat 0 1253, .cat 0 1257, .cat 0 1238, .cat 0 1259, .cat 0 1257, .cat 0 1258, .cat 0 1262, .cat 0 1260,
  .cat 0 1264, .cat 0 1262, .cat 0 1266, .cat 0 1264, .cat 0 1268, .cat 0 1266, .cat 0 1270, .cat 0 1268,
  .cat 0 1272, .cat 0 1270, .cat 0 1271, .cat 0 1275, .cat 0 1273, .cat 0 1277, .cat 0 1275, .cat 0 1279,
  .cat 0 1260, .cat 0 1281, .cat 0 1279, .cat 0 1283, .cat 0 1281, .cat 0 1282, .cat 0 1286, .cat 0 1284,
  .cat 0 1288, .cat 0 1286, .cat 0 1290, .cat 0 1288, .cat 0 1292, .cat 0 1290, .cat 0 1294, .cat 0 1292,
  .cat 0 1296, .cat 0 1294, .cat 0 1295, .cat 0 1299, .cat 0 1297, .cat 0 1301, .cat 0 1282, .cat 0 1303,
  .cat 0 1301, .cat 0 1305, .cat 0 1303, .cat 0 1307, .cat 0 1305, .cat 0 1306, .cat 0 1310, .cat 0 1308,
  .cat 0 1312, .cat 0 1310, .cat 0 1314, .cat 0 1312, .cat 0 1316, .cat 0 1297, .cat 0 1318, .cat 0 1316,
  .cat 0 1320, .cat 0 1318, .cat 0 1319, .cat 0 1323, .cat 0 1304, .cat 0 1325, .cat 0 1323, .cat 0 1327,
  .cat 0 1325, .cat 0 1329, .cat 0 1327, .cat 0 1331, .cat 0 1312, .cat 0 1330, .cat 0 1334, .cat 0 1332,
  .cat 0 1336, .cat 0 1334, .cat 0 1338, .cat 0 1319, .cat 0 1340, .cat 0 1338, .cat 0 1342, .cat 0 1340,
  .cat 0 1344, .cat 0 1342, .cat 0 1343, .cat 0 1347, .cat 0 1345, .cat 0 1349, .cat 0 1347, .cat 0 1351,
  .cat 0 1349, .cat 0 1353, .cat 0 1351, .cat 0 1355, .cat 0 1353, .cat 0 1354, .cat 0 1358, .cat 0 1356,
  .cat 0 1360, .cat 0 1341, .cat 0 1362, .cat 0 1360, .cat 0 1364, .cat 0 1362, .cat 0 1366, .cat 0 1364,
  .cat 0 1368, .cat 0 1349, .cat 0 1367, .cat 0 1371, .cat 0 1369, .cat 0 1373, .cat 0 1371, .cat 0 1375,
  .cat 0 1373, .cat 0 1377, .cat 0 1375, .cat 0 1379, .cat 0 1377, .cat 0 1378, .cat 0 1382, .cat 0 1363,
  .cat 0 1384, .cat 0 1382, .cat 0 1386, .cat 0 1384, .cat 0 1388, .cat 0 1386, .cat 0 1390, .cat 0 1371,
  .cat 0 1392, .cat 0 1390, .cat 0 1391, .cat 0 1395, .cat 0 1393, .cat 0 1397, .cat 0 1395, .cat 0 1399,
  .cat 0 1397, .cat 0 1401, .cat 0 1399, .cat 0 1403, .cat 0 1401, .cat 0 1385, .cat 0 1406, .cat 0 1404,
  .cat 0 1408, .cat 0 1406, .cat 0 1410, .cat 0 1408, .cat 0 1412, .cat 0 1410, .cat 0 1414, .cat 0 1412,
  .cat 0 1416, .cat 0 1414, .cat 0 1415, .cat 0 1419, .cat 0 1417, .cat 0 1421, .cat 0 1419, .cat 0 1423,
  .cat 0 1421, .cat 0 1425, .cat 0 1423, .cat 0 1427, .cat 0 1408, .cat 0 1426, .cat 0 1430, .cat 0 1428,
  .cat 0 1432, .cat 0 1430, .cat 0 1434, .cat 0 1415, .cat 0 1436, .cat 0 1434, .cat 0 1438, .cat 0 1436,
  .cat 0 1440, .cat 0 1438, .cat 0 1422, .cat 0 1443, .cat 0 1441, .cat 0 1445, .cat 0 1443, .cat 0 1447,
  .cat 0 1445, .cat 0 1449, .cat 0 1447, .cat 0 1451, .cat 0 1449, .cat 0 1450, .cat 0 1454, .cat 0 1452,
  .cat 0 1456, .cat 0 1454, .cat 0 1458, .cat 0 1456, .cat 0 1460, .cat 0 1458, .cat 0 1462, .cat 0 1460,
  .cat 0 1464, .cat 0 1462, .cat 0 1463, .cat 0 1467, .cat 0 1465, .cat 0 1469, .cat 0 1467, .cat 0 1471,
  .cat 0 1469, .cat 0 1473, .cat 0 1471, .cat 0 1475, .cat 0 1473, .cat 0 1474, .cat 0 1478, .cat 0 1476,
  .cat 0 1480, .cat 0 1478, .cat 0 1482, .cat 0 1480, .cat 0 1484, .cat 0 1482, .cat 0 1486, .cat 0 1484,
  .cat 0 1488, .cat 0 1486, .cat 0 1487, .cat 0 1491, .cat 0 1489, .cat 0 1493, .cat 0 1491, .cat 0 1495,
  .cat 0 1493, .cat 0 1497, .cat 0 1495, .cat 0 1499, .cat 0 1497, .cat 0 1498, .cat 0 1502, .cat 0 1500,
  .cat 0 1504, .cat 0 1502, .cat 0 1506, .cat 0 1504, .cat 0 1508, .cat 0 1506, .cat 0 1510, .cat 0 1508,
  .cat 0 1512, .cat 0 1510, .cat 0 1511, .cat 0 1515, .cat 0 1513, .cat 0 1517, .cat 0 1515, .cat 0 1519,
  .cat 0 1517, .cat 0 1521, .cat 0 1519, .cat 0 1523, .cat 0 1521, .cat 0 1522, .cat 0 1526, .cat 0 1524,
  .cat 0 1528, .cat 0 1526, .cat 0 1530, .cat 0 1528, .cat 0 1532, .cat 0 1530, .cat 0 1534, .cat 0 1532,
  .cat 0 1536, .cat 0 1534, .cat 0 1535, .cat 0 1539, .cat 0 1537, .cat 0 1541, .cat 0 1539, .cat 0 1543,
  .cat 0 1541, .cat 0 1545, .cat 0 1543, .cat 0 1547, .cat 0 1545, .cat 0 1546, .cat 0 1550, .cat 0 1548,
  .cat 0 1552, .cat 0 1550, .cat 0 1554, .cat 0 1552, .cat 0 1556, .cat 0 1554, .cat 0 1558, .cat 0 1556,
  .cat 0 1560, .cat 0 1558, .cat 0 1559, .cat 0 1563, .cat 0 1561, .cat 0 1565, .cat 0 1563, .cat 0 1567,
  .cat 0 1565, .cat 0 1569, .cat 0 1567, .cat 0 1571, .cat 0 1569, .cat 0 1570, .cat 0 1574, .cat 0 1572,
  .cat 0 1576, .cat 0 1574, .cat 0 1578, .cat 0 1576, .cat 0 1580, .cat 0 1578, .cat 0 1582, .cat 0 1580,
  .cat 0 1584, .cat 0 1582, .cat 0 1583, .cat 0 1587, .cat 0 1585, .cat 0 1589, .cat 0 1587, .cat 0 1591,
  .cat 0 1589, .cat 0 1593, .cat 0 1591, .cat 0 1595, .cat 0 1593, .cat 0 1594, .cat 0 1598, .cat 0 1596,
  .cat 0 1600, .cat 0 1598, .cat 0 1602, .cat 0 1600, .cat 0 1604, .cat 0 1602, .cat 0 1606, .cat 0 1604,
  .cat 0 1608, .cat 0 1606, .cat 0 1607, .cat 0 1611, .cat 0 1609, .cat 0 1613, .cat 0 1611, .cat 0 1615,
  .cat 0 1613, .cat 0 1617, .cat 0 1615, .cat 0 1619, .cat 0 1617, .cat 0 1618, .cat 0 1622, .cat 0 1620,
  .cat 0 1624, .cat 0 1622, .cat 0 1626, .cat 0 1624, .cat 0 1628, .cat 0 1626, .cat 0 1630, .cat 0 1628,
  .cat 0 1632, .cat 0 1630, .cat 0 1631, .cat 0 1635, .cat 0 1633, .cat 0 1637, .cat 0 1635, .cat 0 1639,
  .cat 0 1637, .cat 0 1641, .cat 0 1639, .cat 0 1643, .cat 0 1641, .cat 0 1642, .cat 0 1646, .cat 0 1644,
  .cat 0 1648, .cat 0 1646, .cat 0 1650, .cat 0 1648, .cat 0 1652, .cat 0 1650, .cat 0 1654, .cat 0 1652,
  .cat 0 1656, .cat 0 1654, .cat 0 1655, .cat 0 1659, .cat 0 1657, .cat 0 1661, .cat 0 1659, .cat 0 1663,
  .cat 0 1661, .cat 0 1665, .cat 0 1663, .cat 0 1667, .cat 0 1665, .cat 0 1666, .cat 0 1670, .cat 0 1668,
  .cat 0 1672, .cat 0 1670, .cat 0 1674, .cat 0 1672, .cat 0 1676, .cat 0 1674, .cat 0 1678, .cat 0 1676,
  .cat 0 1680, .cat 0 1678, .cat 0 1679, .cat 0 1683, .cat 0 1681, .cat 0 1685, .cat 0 1683, .cat 0 1687,
  .cat 0 1685, .cat 0 1689, .cat 0 1687, .cat 0 1691, .cat 0 1689, .cat 0 1690, .cat 0 1694, .cat 0 1692,
  .cat 0 1696, .cat 0 1694, .cat 0 1698, .cat 0 1696, .cat 0 1700, .cat 0 1698, .cat 0 1702, .cat 0 1700,
  .cat 0 1704, .cat 0 1702, .cat 0 1703, .cat 0 1707, .cat 0 1705, .cat 0 1709, .cat 0 1707, .cat 0 1711,
  .cat 0 1709, .cat 0 1713, .cat 0 1711, .cat 0 1715, .cat 0 1713, .cat 0 1714, .cat 0 1718, .cat 0 1716,
  .cat 0 1720, .cat 0 1718, .cat 0 1722, .cat 0 1720, .cat 0 1724, .cat 0 1722, .cat 0 1726, .cat 0 1724,
  .cat 0 1728, .cat 0 1726, .cat 0 1727, .cat 0 1731, .cat 0 1729, .cat 0 1733, .cat 0 1731, .cat 0 1735,
  .cat 0 1733, .cat 0 1737, .cat 0 1735, .cat 0 1739, .cat 0 1737, .cat 0 1738, .cat 0 1742, .cat 0 1740,
  .cat 0 1744, .cat 0 1742, .cat 0 1746, .cat 0 1744, .cat 0 1748, .cat 0 1746, .cat 0 1750, .cat 0 1748,
  .cat 0 1752, .cat 0 1750, .cat 0 1751, .cat 0 1755, .cat 0 1753, .cat 0 1757, .cat 0 1755, .cat 0 1759,
  .cat 0 1757, .cat 0 1761, .cat 0 1759, .cat 0 1763, .cat 0 1761, .cat 0 1762, .cat 0 1766, .cat 0 1764,
  .cat 0 1768, .cat 0 1766, .cat 0 1770, .cat 0 1768, .cat 0 1772, .cat 0 1770, .cat 0 1774, .cat 0 1772,
  .cat 0 1776, .cat 0 1774, .cat 0 1775, .cat 0 1779, .cat 0 1777, .cat 0 1781, .cat 0 1779, .cat 0 1783,
  .cat 0 1781, .cat 0 1785, .cat 0 1783, .cat 0 1787, .cat 0 1785, .cat 0 1786, .cat 0 1790, .cat 0 1788,
  .cat 0 1792, .cat 0 1790, .cat 0 1794, .cat 0 1792, .cat 0 1796, .cat 0 1794, .cat 0 1798, .cat 0 1796,
  .cat 0 1800, .cat 0 1798, .cat 0 1218, .cat 0 1215, .cat 0 1217, .cat 0 1213, .cat 0 1202, .cat 0 1212,
  .cat 0 1188, .cat 0 1183, .cat 0 1186, .cat 0 1180, .cat 0 1172, .cat 0 1179, .cat 0 1160, .cat 0 1154,
  .cat 0 1813, .cat 0 1817, .cat 0 1815, .cat 0 1819, .cat 0 1817, .cat 0 1821, .cat 0 1802, .cat 0 1823,
  .cat 0 1821, .cat 0 1825, .cat 0 1823, .cat 0 1824, .cat 0 1828, .cat 0 1826, .cat 0 1830, .cat 0 1828,
  .cat 0 1832, .cat 0 1830, .cat 0 1834, .cat 0 1832, .cat 0 1836, .cat 0 1817, .cat 0 1835, .cat 0 1839,
  .cat 0 1837, .cat 0 1841, .cat 0 1839, .cat 0 1843, .cat 0 1841, .cat 0 1845, .cat 0 1843, .cat 0 1847,
  .cat 0 1845, .cat 0 1849, .cat 0 1847, .cat 0 1848, .cat 0 1852, .cat 0 1850, .cat 0 1854, .cat 0 1852,
  .cat 0 1856, .cat 0 1854, .cat 0 1858, .cat 0 1856, .cat 0 1860, .cat 0 1858, .cat 0 1859, .cat 0 1863,
  .cat 0 1861, .cat 0 1865, .cat 0 1846, .cat 0 1867, .cat 0 1865, .cat 0 1869, .cat 0 1867, .cat 0 1871,
  .cat 0 1869, .cat 0 1873, .cat 0 1854, .cat 0 1872, .cat 0 1876, .cat 0 1874, .cat 0 1878, .cat 0 1876,
  .cat 0 1880, .cat 0 1861, .cat 0 1882, .cat 0 1880, .cat 0 1884, .cat 0 1882, .cat 0 1883, .cat 0 1887,
  .cat 0 1885, .cat 0 1889, .cat 0 1887, .cat 0 1891, .cat 0 1889, .cat 0 1893, .cat 0 1891, .cat 0 1895,
  .cat 0 1893, .cat 0 1897, .cat 0 1895, .cat 0 1896, .cat 0 1900, .cat 0 1898, .cat 0 1902, .cat 0 1883,
  .cat 0 1904, .cat 0 1902, .cat 0 1906, .cat 0 1904, .cat 0 1908, .cat 0 1906, .cat 0 1907, .cat 0 1911,
  .cat 0 1909, .cat 0 1913, .cat 0 1911, .cat 0 1915, .cat 0 1913, .cat 0 1917, .cat 0 1898, .cat 0 1919,
  .cat 0 1917, .cat 0 1921, .cat 0 1919, .cat 0 1920, .cat 0 1924, .cat 0 1922, .cat 0 1926, .cat 0 1924,
  .cat 0 1928, .cat 0 1926, .cat 0 1930, .cat 0 1928, .cat 0 1932, .cat 0 1930, .cat 0 1931, .cat 0 1935,
  .cat 0 1933, .cat 0 1937, .cat 0 1935, .cat 0 1939, .cat 0 1937, .cat 0 1941, .cat 0 1939, .cat 0 1943,
  .cat 0 1941, .cat 0 1945, .cat 0 1943, .cat 0 1944, .cat 0 1948, .cat 0 1946, .cat 0 1950, .cat 0 1948,
  .cat 0 1952, .cat 0 1950, .cat 0 1954, .cat 0 1952, .cat 0 1956, .cat 0 1954, .cat 0 1955, .cat 0 1959,
  .cat 0 1957, .cat 0 1961, .cat 0 1942, .cat 0 1963, .cat 0 1961, .cat 0 1965, .cat 0 1963, .cat 0 1967,
  .cat 0 1965, .cat 0 1969, .cat 0 1967, .cat 0 1968, .cat 0 1972, .cat 0 1970, .cat 0 1974, .cat 0 1972,
  .cat 0 1976, .cat 0 1957, .cat 0 1978, .cat 0 1976, .cat 0 1980, .cat 0 1978, .cat 0 1979, .cat 0 1983,
  .cat 0 1981, .cat 0 1985, .cat 0 1983, .cat 0 1987, .cat 0 1985, .cat 0 1989, .cat 0 1987, .cat 0 1991,
  .cat 0 1972, .cat 0 1993, .cat 0 1991, .cat 0 1992, .cat 0 1996, .cat 0 1994, .cat 0 1998, .cat 0 1979,
  .cat 0 2000, .cat 0 1998, .cat 0 2002, .cat 0 2000, .cat 0 2004, .cat 0 2002, .cat 0 1986, .cat 0 2007,
  .cat 0 2005, .cat 0 2009, .cat 0 2007, .cat 0 2011, .cat 0 2009, .cat 0 2013, .cat 0 2011, .cat 0 2015,
  .cat 0 2013, .cat 0 2017, .cat 0 2015, .cat 0 2016, .cat 0 2020, .cat 0 2001, .cat 0 2022, .cat 0 2020,
  .cat 0 2024, .cat 0 2022, .cat 0 2026, .cat 0 2024, .cat 0 2028, .cat 0 2026, .cat 0 2027, .cat 0 2031,
  .cat 0 2029, .cat 0 2033, .cat 0 2031, .cat 0 2035, .cat 0 2033, .cat 0 2037, .cat 0 2035, .cat 0 2039,
  .cat 0 2037, .cat 0 2041, .cat 0 2039, .cat 0 2040, .cat 0 2044, .cat 0 2042, .cat 0 2046, .cat 0 2044,
  .cat 0 2048, .cat 0 2046, .cat 0 2050, .cat 0 2048, .cat 0 2052, .cat 0 2050, .cat 0 2051, .cat 0 2055,
  .cat 0 2053, .cat 0 2057, .cat 0 2055, .cat 0 2059, .cat 0 2057, .cat 0 2061, .cat 0 2059, .cat 0 2063,
  .cat 0 2061, .cat 0 2065, .cat 0 2063, .cat 0 2064, .cat 0 2068, .cat 0 2066, .cat 0 2070, .cat 0 2068,
  .cat 0 2072, .cat 0 2070, .cat 0 2074, .cat 0 2072, .cat 0 2076, .cat 0 2074, .cat 0 2075, .cat 0 2079,
  .cat 0 2077, .cat 0 2081, .cat 0 2079, .cat 0 2083, .cat 0 2081, .cat 0 2085, .cat 0 2083, .cat 0 2087,
  .cat 0 2085, .cat 0 2089, .cat 0 2087, .cat 0 2088, .cat 0 2092, .cat 0 2090, .cat 0 2094, .cat 0 2092,
  .cat 0 2096, .cat 0 2094, .cat 0 2098, .cat 0 2096, .cat 0 2100, .cat 0 2098, .cat 0 2099, .cat 0 2103,
  .cat 0 2101, .cat 0 2105, .cat 0 2103, .cat 0 2107, .cat 0 2105, .cat 0 2109, .cat 0 2107, .cat 0 2111,
  .cat 0 2109, .cat 0 2113, .cat 0 2111, .cat 0 2112, .cat 0 2116, .cat 0 2114, .cat 0 2118, .cat 0 2116,
  .cat 0 2120, .cat 0 2118, .cat 0 2122, .cat 0 2120, .cat 0 2124, .cat 0 2122, .cat 0 2123, .cat 0 2127,
  .cat 0 2125, .cat 0 2129, .cat 0 2127, .cat 0 2131, .cat 0 2129, .cat 0 2133, .cat 0 2131, .cat 0 2135,
  .cat 0 2133, .cat 0 2137, .cat 0 2135, .cat 0 2136, .cat 0 2140, .cat 0 2138, .cat 0 2142, .cat 0 2140,
  .cat 0 2144, .cat 0 2142, .cat 0 2146, .cat 0 2144, .cat 0 2148, .cat 0 2146, .cat 0 2147, .cat 0 2151,
  .cat 0 2149, .cat 0 2153, .cat 0 2151, .cat 0 2155, .cat 0 2153, .cat 0 2157, .cat 0 2155, .cat 0 2159,
  .cat 0 2157, .cat 0 2161, .cat 0 2159, .cat 0 2160, .cat 0 2164, .cat 0 2162, .cat 0 2166, .cat 0 2164,
  .cat 0 2168, .cat 0 2166, .cat 0 2170, .cat 0 2168, .cat 0 2172, .cat 0 2170, .cat 0 2171, .cat 0 2175,
  .cat 0 2173, .cat 0 2177, .cat 0 2175, .cat 0 2179, .cat 0 2177, .cat 0 2181, .cat 0 2179, .cat 0 2183,
  .cat 0 2181, .cat 0 2185, .cat 0 2183, .cat 0 2184, .cat 0 2188, .cat 0 2186, .cat 0 2190, .cat 0 2188,
  .cat 0 2192, .cat 0 2190, .cat 0 2194, .cat 0 2192, .cat 0 2196, .cat 0 2194, .cat 0 2195, .cat 0 2199,
  .cat 0 2197, .cat 0 2201, .cat 0 2199, .cat 0 2203, .cat 0 2201, .cat 0 2205, .cat 0 2203, .cat 0 2207,
  .cat 0 2205, .cat 0 2209, .cat 0 2207, .cat 0 2208, .cat 0 2212, .cat 0 2210, .cat 0 2214, .cat 0 2212,
  .cat 0 2216, .cat 0 2214, .cat 0 2218, .cat 0 2216, .cat 0 2220, .cat 0 2218, .cat 0 2219, .cat 0 2223,
  .cat 0 2221, .cat 0 2225, .cat 0 2223, .cat 0 2227, .cat 0 2225, .cat 0 2229, .cat 0 2227, .cat 0 2231,
  .cat 0 2229, .cat 0 2233, .cat 0 2231, .cat 0 2232, .cat 0 2236, .cat 0 2234, .cat 0 2238, .cat 0 2236,
  .cat 0 2240, .cat 0 2238, .cat 0 2242, .cat 0 2240, .cat 0 2244, .cat 0 2242, .cat 0 2243, .cat 0 2247,
  .cat 0 2245, .cat 0 2249, .cat 0 2247, .cat 0 2251, .cat 0 2249, .cat 0 2253, .cat 0 2251, .cat 0 2255,
  .cat 0 2253, .cat 0 2257, .cat 0 2255, .cat 0 2256, .cat 0 2260, .cat 0 2258, .cat 0 2262, .cat 0 2260,
  .cat 0 2264, .cat 0 2262, .cat 0 2266, .cat 0 2264, .cat 0 2268, .cat 0 2266, .cat 0 2267, .cat 0 2271,
  .cat 0 2269, .cat 0 2273, .cat 0 2271, .cat 0 2275, .cat 0 2273, .cat 0 2277, .cat 0 2275, .cat 0 2279,
  .cat 0 2277, .cat 0 2281, .cat 0 2279, .cat 0 2280, .cat 0 2284, .cat 0 2282, .cat 0 2286, .cat 0 2284,
  .cat 0 2288, .cat 0 2286, .cat 0 2290, .cat 0 2288, .cat 0 2292, .cat 0 2290, .cat 0 2291, .cat 0 2295,
  .cat 0 2293, .cat 0 2297, .cat 0 2295, .cat 0 2299, .cat 0 2297, .cat 0 2301, .cat 0 2299, .cat 0 2303,
  .cat 0 2301, .cat 0 2305, .cat 0 2303, .cat 0 2304, .cat 0 2308, .cat 0 2306, .cat 0 2310, .cat 0 2308,
  .cat 0 2312, .cat 0 2310, .cat 0 2314, .cat 0 2312, .cat 0 2316, .cat 0 2314, .cat 0 2315, .cat 0 2319,
  .cat 0 2317, .cat 0 2321, .cat 0 2319, .cat 0 2323, .cat 0 2321, .cat 0 2325, .cat 0 2323, .cat 0 2327,
  .cat 0 2325, .cat 0 2329, .cat 0 2327, .cat 0 2328, .cat 0 2332, .cat 0 2330, .cat 0 2334, .cat 0 2332,
  .cat 0 2336, .cat 0 2334, .cat 0 2338, .cat 0 2336, .cat 0 2340, .cat 0 2338, .cat 0 2339, .cat 0 2343,
  .cat 0 2341, .cat 0 2345, .cat 0 2343, .cat 0 2347, .cat 0 2345, .cat 0 2349, .cat 0 2347, .cat 0 2351,
  .cat 0 2349, .cat 0 2353, .cat 0 2351, .cat 0 2352, .cat 0 2356, .cat 0 2354, .cat 0 2358, .cat 0 2356,
  .cat 0 2360, .cat 0 2358, .cat 0 2362, .cat 0 2360, .cat 0 2364, .cat 0 2362, .cat 0 2363, .cat 0 2367,
  .cat 0 2365, .cat 0 2369, .cat 0 2367, .cat 0 2371, .cat 0 2369, .cat 0 2373, .cat 0 2371, .cat 0 2375,
  .cat 0 2373, .cat 0 2377, .cat 0 2375, .cat 0 1795, .cat 0 1792, .cat 0 1794, .cat 0 1790, .cat 0 1779,
  .cat 0 1789, .cat 0 1765, .cat 0 1760, .cat 0 1763, .cat 0 1757, .cat 0 1749, .cat 0 1756, .cat 0 1737,
  .cat 0 1731]

/-- **Kernel-checked unbalanced knapsack witness at `n = 23`, `g = 4`.**  The word has
signature `(4 K, 4 S)` with `(K, S) = (137528045312, 217976794617)`, and
`M = 5 * 61 * 67 * 137 * 613 * 7366361` (every prime below `2 ^ 24` dividing
`2 ^ (4S) - 3 ^ (4K)`; all but `67` divide `Φ_4(2^S, 3^K)`) divides `C(w)`. -/
theorem barina_n23_g4_knapsack_witness :
    (slpWord progN23G4).length = 4 * 217976794617 ∧
      (slpWord progN23G4).count true = 4 * 137528045312 ∧
      5 * 61 * 67 * 137 * 613 * 7366361 ∣ ghostSum (slpWord progN23G4) ∧
      ((5 * 61 * 67 * 137 * 613 * 7366361 : ℕ) : ℤ) ∣
        2 ^ (4 * 217976794617) - 3 ^ (4 * 137528045312) := by
  have h := slp_certificate (5 * 61 * 67 * 137 * 613 * 7366361) (4 * 217976794617)
    (4 * 137528045312) 6295810983965536 progN23G4 (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Program for the `n = 27`, `g = 4` word: four copies of the standard word of the convergent
`(11571718688839, 18340740190704)`, with 121 switched occurrences of `(12,19)^3 (5,8)` spread
over the four copies (31, 29, 31, 30). -/
def progN27G4 : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 0 2, .cat 0 0, .cat 0 3,
  .cat 0 0, .cat 1 0, .cat 0 4, .cat 0 3, .cat 0 1, .cat 0 5, .cat 0 3, .cat 0 7,
  .cat 0 5, .cat 0 9, .cat 10 10, .cat 0 13, .cat 0 12, .cat 3 0, .cat 0 14, .cat 0 12,
  .cat 0 13, .cat 0 17, .cat 0 15, .cat 0 19, .cat 0 17, .cat 0 21, .cat 0 19, .cat 0 23,
  .cat 0 21, .cat 0 25, .cat 0 23, .cat 0 24, .cat 0 28, .cat 0 26, .cat 0 30, .cat 0 28,
  .cat 0 32, .cat 0 30, .cat 0 34, .cat 0 22, .cat 0 36, .cat 0 34, .cat 0 38, .cat 0 36,
  .cat 0 37, .cat 0 41, .cat 0 39, .cat 0 43, .cat 0 41, .cat 0 45, .cat 0 43, .cat 0 47,
  .cat 0 45, .cat 0 49, .cat 0 37, .cat 0 48, .cat 0 52, .cat 0 50, .cat 0 54, .cat 0 52,
  .cat 0 56, .cat 0 44, .cat 0 58, .cat 0 56, .cat 0 60, .cat 0 58, .cat 0 62, .cat 0 60,
  .cat 0 61, .cat 0 65, .cat 0 63, .cat 0 67, .cat 0 65, .cat 0 69, .cat 0 67, .cat 0 71,
  .cat 0 59, .cat 0 73, .cat 0 71, .cat 0 72, .cat 0 76, .cat 0 74, .cat 0 78, .cat 0 66,
  .cat 0 80, .cat 0 78, .cat 0 82, .cat 0 80, .cat 0 84, .cat 0 82, .cat 0 86, .cat 0 74,
  .cat 0 85, .cat 0 89, .cat 0 87, .cat 0 91, .cat 0 89, .cat 0 93, .cat 0 81, .cat 0 95,
  .cat 0 93, .cat 0 97, .cat 0 95, .cat 0 96, .cat 0 100, .cat 0 98, .cat 0 102, .cat 0 100,
  .cat 0 104, .cat 0 102, .cat 0 106, .cat 0 104, .cat 0 108, .cat 0 106, .cat 0 110, .cat 0 108,
  .cat 0 109, .cat 0 113, .cat 0 111, .cat 0 115, .cat 0 103, .cat 0 117, .cat 0 115, .cat 0 119,
  .cat 0 117, .cat 0 121, .cat 0 119, .cat 0 110, .cat 0 124, .cat 0 122, .cat 0 126, .cat 0 124,
  .cat 0 128, .cat 0 126, .cat 0 130, .cat 0 118, .cat 0 132, .cat 0 130, .cat 0 134, .cat 0 132,
  .cat 0 133, .cat 0 137, .cat 0 135, .cat 0 139, .cat 0 137, .cat 0 141, .cat 0 139, .cat 0 143,
  .cat 0 141, .cat 0 145, .cat 0 143, .cat 0 144, .cat 0 148, .cat 0 146, .cat 0 150, .cat 0 148,
  .cat 0 152, .cat 0 150, .cat 0 154, .cat 0 152, .cat 0 156, .cat 0 154, .cat 0 158, .cat 0 156,
  .cat 0 157, .cat 0 161, .cat 0 159, .cat 0 163, .cat 0 161, .cat 0 165, .cat 0 163, .cat 0 167,
  .cat 0 155, .cat 0 169, .cat 0 167, .cat 0 168, .cat 0 172, .cat 0 170, .cat 0 174, .cat 0 172,
  .cat 0 176, .cat 0 174, .cat 0 178, .cat 0 176, .cat 0 180, .cat 0 178, .cat 0 182, .cat 0 170,
  .cat 0 181, .cat 0 185, .cat 0 183, .cat 0 187, .cat 0 185, .cat 0 189, .cat 0 187, .cat 0 191,
  .cat 0 189, .cat 0 193, .cat 0 191, .cat 0 192, .cat 0 196, .cat 0 184, .cat 0 198, .cat 0 196,
  .cat 0 200, .cat 0 198, .cat 0 202, .cat 0 200, .cat 0 204, .cat 0 192, .cat 0 206, .cat 0 204,
  .cat 0 205, .cat 0 209, .cat 0 207, .cat 0 211, .cat 0 209, .cat 0 213, .cat 0 211, .cat 0 215,
  .cat 0 213, .cat 0 217, .cat 0 215, .cat 0 206, .cat 0 220, .cat 0 218, .cat 0 222, .cat 0 220,
  .cat 0 224, .cat 0 222, .cat 0 226, .cat 0 214, .cat 0 228, .cat 0 226, .cat 0 230, .cat 0 228,
  .cat 0 229, .cat 0 233, .cat 0 231, .cat 0 235, .cat 0 233, .cat 0 237, .cat 0 235, .cat 0 239,
  .cat 0 237, .cat 0 241, .cat 0 239, .cat 0 240, .cat 0 244, .cat 0 242, .cat 0 246, .cat 0 244,
  .cat 0 248, .cat 0 236, .cat 0 250, .cat 0 248, .cat 0 252, .cat 0 250, .cat 0 254, .cat 0 252,
  .cat 0 243, .cat 0 257, .cat 0 255, .cat 0 259, .cat 0 257, .cat 0 261, .cat 0 259, .cat 0 263,
  .cat 0 251, .cat 0 265, .cat 0 263, .cat 0 264, .cat 0 268, .cat 0 266, .cat 0 270, .cat 0 268,
  .cat 0 272, .cat 0 270, .cat 0 274, .cat 0 272, .cat 0 276, .cat 0 274, .cat 0 278, .cat 0 276,
  .cat 0 277, .cat 0 281, .cat 0 279, .cat 0 283, .cat 0 281, .cat 0 285, .cat 0 273, .cat 0 287,
  .cat 0 285, .cat 0 289, .cat 0 287, .cat 0 288, .cat 0 292, .cat 0 280, .cat 0 294, .cat 0 292,
  .cat 0 296, .cat 0 294, .cat 0 298, .cat 0 296, .cat 0 300, .cat 0 298, .cat 0 302, .cat 0 300,
  .cat 0 301, .cat 0 305, .cat 0 303, .cat 0 307, .cat 0 295, .cat 0 309, .cat 0 307, .cat 0 311,
  .cat 0 309, .cat 0 313, .cat 0 311, .cat 0 302, .cat 0 316, .cat 0 314, .cat 0 318, .cat 0 316,
  .cat 0 320, .cat 0 318, .cat 0 322, .cat 0 310, .cat 0 324, .cat 0 322, .cat 0 326, .cat 0 324,
  .cat 0 325, .cat 0 329, .cat 0 327, .cat 0 331, .cat 0 329, .cat 0 333, .cat 0 331, .cat 0 335,
  .cat 0 333, .cat 0 337, .cat 0 335, .cat 0 336, .cat 0 340, .cat 0 338, .cat 0 342, .cat 0 340,
  .cat 0 344, .cat 0 342, .cat 0 346, .cat 0 344, .cat 0 348, .cat 0 346, .cat 0 350, .cat 0 348,
  .cat 0 349, .cat 0 353, .cat 0 351, .cat 0 355, .cat 0 353, .cat 0 357, .cat 0 355, .cat 0 359,
  .cat 0 347, .cat 0 361, .cat 0 359, .cat 0 360, .cat 0 364, .cat 0 362, .cat 0 366, .cat 0 364,
  .cat 0 368, .cat 0 366, .cat 0 370, .cat 0 368, .cat 0 372, .cat 0 370, .cat 0 374, .cat 0 372,
  .cat 0 373, .cat 0 377, .cat 0 375, .cat 0 379, .cat 0 377, .cat 0 381, .cat 0 369, .cat 0 383,
  .cat 0 381, .cat 0 385, .cat 0 383, .cat 0 384, .cat 0 388, .cat 0 386, .cat 0 390, .cat 0 388,
  .cat 0 392, .cat 0 390, .cat 0 394, .cat 0 392, .cat 0 396, .cat 0 394, .cat 0 398, .cat 0 396,
  .cat 0 397, .cat 0 401, .cat 0 399, .cat 0 403, .cat 0 391, .cat 0 405, .cat 0 403, .cat 0 407,
  .cat 0 405, .cat 0 409, .cat 0 407, .cat 0 398, .cat 0 412, .cat 0 410, .cat 0 414, .cat 0 412,
  .cat 0 416, .cat 0 414, .cat 0 418, .cat 0 416, .cat 0 420, .cat 0 418, .cat 0 422, .cat 0 420,
  .cat 0 421, .cat 0 425, .cat 0 423, .cat 0 427, .cat 0 425, .cat 0 429, .cat 0 427, .cat 0 431,
  .cat 0 429, .cat 0 433, .cat 0 431, .cat 0 432, .cat 0 436, .cat 0 434, .cat 0 438, .cat 0 436,
  .cat 0 440, .cat 0 438, .cat 0 442, .cat 0 440, .cat 0 444, .cat 0 442, .cat 0 446, .cat 0 444,
  .cat 0 445, .cat 0 449, .cat 0 447, .cat 0 451, .cat 0 449, .cat 0 453, .cat 0 451, .cat 0 455,
  .cat 0 443, .cat 0 457, .cat 0 455, .cat 0 456, .cat 0 460, .cat 0 458, .cat 0 462, .cat 0 450,
  .cat 0 464, .cat 0 462, .cat 0 466, .cat 0 464, .cat 0 468, .cat 0 466, .cat 0 470, .cat 0 468,
  .cat 0 469, .cat 0 473, .cat 0 471, .cat 0 475, .cat 0 473, .cat 0 477, .cat 0 475, .cat 0 479,
  .cat 0 477, .cat 0 481, .cat 0 479, .cat 0 480, .cat 0 484, .cat 0 482, .cat 0 486, .cat 0 484,
  .cat 0 488, .cat 0 486, .cat 0 490, .cat 0 488, .cat 0 492, .cat 0 490, .cat 0 494, .cat 0 492,
  .cat 0 493, .cat 0 497, .cat 0 495, .cat 0 499, .cat 0 497, .cat 0 501, .cat 0 499, .cat 0 503,
  .cat 0 501, .cat 0 505, .cat 0 503, .cat 0 504, .cat 0 508, .cat 0 506, .cat 0 510, .cat 0 508,
  .cat 0 512, .cat 0 510, .cat 0 514, .cat 0 512, .cat 0 516, .cat 0 514, .cat 0 518, .cat 0 516,
  .cat 0 517, .cat 0 521, .cat 0 519, .cat 0 523, .cat 0 521, .cat 0 525, .cat 0 523, .cat 0 527,
  .cat 0 525, .cat 0 529, .cat 0 527, .cat 0 528, .cat 0 532, .cat 0 530, .cat 0 534, .cat 0 532,
  .cat 0 536, .cat 0 534, .cat 0 538, .cat 0 536, .cat 0 540, .cat 0 538, .cat 0 542, .cat 0 540,
  .cat 0 541, .cat 0 545, .cat 0 543, .cat 0 547, .cat 0 545, .cat 0 549, .cat 0 547, .cat 0 551,
  .cat 0 549, .cat 0 553, .cat 0 551, .cat 0 552, .cat 0 556, .cat 0 554, .cat 0 558, .cat 0 556,
  .cat 0 560, .cat 0 558, .cat 0 562, .cat 0 560, .cat 0 564, .cat 0 562, .cat 0 566, .cat 0 564,
  .cat 565 568, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 569, .cat 0 0, .cat 0 5, .cat 0 0,
  .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 0 9, .cat 0 8,
  .cat 16 0, .cat 2 2, .cat 0 11, .cat 0 4, .cat 3 0, .cat 0 2, .cat 3 3, .cat 0 8,
  .cat 2 0, .cat 1 6, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 9, .cat 11 0, .cat 0 10, .cat 11 11, .cat 12 0,
  .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 21,
  .cat 0 21, .cat 0 0, .cat 1 0, .cat 0 3, .cat 14 0, .cat 4 4, .cat 0 0, .cat 0 7,
  .cat 0 0, .cat 0 8, .cat 5 0, .cat 0 3, .cat 4 4, .cat 5 0, .cat 0 13, .cat 3 0,
  .cat 1 8, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 0 6,
  .cat 8 0, .cat 0 7, .cat 8 8, .cat 9 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 1 0,
  .cat 0 15, .cat 0 15, .cat 0 0, .cat 0 0, .cat 0 0, .cat 0 4, .cat 12 0, .cat 5 5,
  .cat 0 0, .cat 0 0, .cat 8 0, .cat 0 10, .cat 0 10, .cat 6 0, .cat 2 2, .cat 0 13,
  .cat 0 0, .cat 0 0, .cat 0 6, .cat 5 0, .cat 4 4, .cat 0 0, .cat 6 0, .cat 0 11,
  .cat 0 0, .cat 0 0, .cat 1 0, .cat 0 11, .cat 8 0, .cat 0 5, .cat 6 6, .cat 7 0,
  .cat 1 1, .cat 1 0, .cat 0 18, .cat 5 0, .cat 0 681, .cat 0 685, .cat 0 673, .cat 0 687,
  .cat 0 685, .cat 0 689, .cat 0 687, .cat 0 691, .cat 0 689, .cat 0 693, .cat 0 691, .cat 0 692,
  .cat 0 696, .cat 0 694, .cat 0 698, .cat 0 696, .cat 0 700, .cat 0 688, .cat 0 702, .cat 0 700,
  .cat 0 704, .cat 0 702, .cat 0 703, .cat 0 707, .cat 0 705, .cat 0 709, .cat 0 707, .cat 0 711,
  .cat 0 709, .cat 0 713, .cat 0 711, .cat 0 715, .cat 0 713, .cat 0 717, .cat 0 715, .cat 0 716,
  .cat 0 720, .cat 0 718, .cat 0 722, .cat 0 710, .cat 0 724, .cat 0 722, .cat 0 726, .cat 0 724,
  .cat 0 728, .cat 0 726, .cat 0 727, .cat 0 731, .cat 0 729, .cat 0 733, .cat 0 731, .cat 0 735,
  .cat 0 733, .cat 0 737, .cat 0 725, .cat 0 739, .cat 0 737, .cat 0 741, .cat 0 739, .cat 0 740,
  .cat 0 744, .cat 0 742, .cat 0 746, .cat 0 744, .cat 0 748, .cat 0 746, .cat 0 750, .cat 0 748,
  .cat 0 752, .cat 0 740, .cat 0 751, .cat 0 755, .cat 0 753, .cat 0 757, .cat 0 755, .cat 0 759,
  .cat 0 747, .cat 0 761, .cat 0 759, .cat 0 763, .cat 0 761, .cat 0 765, .cat 0 763, .cat 0 754,
  .cat 0 768, .cat 0 766, .cat 0 770, .cat 0 768, .cat 0 772, .cat 0 770, .cat 0 774, .cat 0 762,
  .cat 0 776, .cat 0 774, .cat 0 775, .cat 0 779, .cat 0 777, .cat 0 781, .cat 0 779, .cat 0 783,
  .cat 0 781, .cat 0 785, .cat 0 783, .cat 0 787, .cat 0 785, .cat 0 789, .cat 0 777, .cat 0 788,
  .cat 0 792, .cat 0 790, .cat 0 794, .cat 0 792, .cat 0 796, .cat 0 794, .cat 0 798, .cat 0 796,
  .cat 0 800, .cat 0 798, .cat 0 799, .cat 0 803, .cat 0 791, .cat 0 805, .cat 0 803, .cat 0 807,
  .cat 0 805, .cat 0 809, .cat 0 807, .cat 0 811, .cat 0 799, .cat 0 813, .cat 0 811, .cat 0 812,
  .cat 0 816, .cat 0 814, .cat 0 818, .cat 0 816, .cat 0 820, .cat 0 818, .cat 0 822, .cat 0 820,
  .cat 0 824, .cat 0 822, .cat 0 823, .cat 0 827, .cat 0 825, .cat 0 829, .cat 0 827, .cat 0 831,
  .cat 0 829, .cat 0 833, .cat 0 831, .cat 0 835, .cat 0 833, .cat 0 837, .cat 0 835, .cat 0 836,
  .cat 0 840, .cat 0 828, .cat 0 842, .cat 0 840, .cat 0 844, .cat 0 842, .cat 0 846, .cat 0 844,
  .cat 0 848, .cat 0 836, .cat 0 847, .cat 0 851, .cat 0 849, .cat 0 853, .cat 0 851, .cat 0 855,
  .cat 0 853, .cat 0 857, .cat 0 855, .cat 0 859, .cat 0 857, .cat 0 861, .cat 0 859, .cat 0 860,
  .cat 0 864, .cat 0 862, .cat 0 866, .cat 0 864, .cat 0 868, .cat 0 866, .cat 0 870, .cat 0 868,
  .cat 0 872, .cat 0 870, .cat 0 871, .cat 0 875, .cat 0 873, .cat 0 877, .cat 0 875, .cat 0 879,
  .cat 0 877, .cat 0 881, .cat 0 879, .cat 0 883, .cat 0 881, .cat 0 885, .cat 0 883, .cat 0 884,
  .cat 0 888, .cat 0 886, .cat 0 890, .cat 0 888, .cat 0 892, .cat 0 890, .cat 0 894, .cat 0 892,
  .cat 0 896, .cat 0 894, .cat 0 895, .cat 0 899, .cat 0 897, .cat 0 901, .cat 0 899, .cat 0 903,
  .cat 0 901, .cat 0 905, .cat 0 903, .cat 0 907, .cat 0 905, .cat 0 909, .cat 0 907, .cat 0 908,
  .cat 0 912, .cat 0 910, .cat 0 914, .cat 0 902, .cat 0 916, .cat 0 914, .cat 0 918, .cat 0 916,
  .cat 0 920, .cat 0 918, .cat 0 919, .cat 0 923, .cat 0 921, .cat 0 925, .cat 0 923, .cat 0 927,
  .cat 0 925, .cat 0 929, .cat 0 927, .cat 0 931, .cat 0 929, .cat 0 933, .cat 0 931, .cat 0 932,
  .cat 0 936, .cat 0 924, .cat 0 938, .cat 0 936, .cat 0 940, .cat 0 938, .cat 0 942, .cat 0 940,
  .cat 0 944, .cat 0 942, .cat 0 943, .cat 0 947, .cat 0 945, .cat 0 949, .cat 0 947, .cat 0 951,
  .cat 0 939, .cat 0 953, .cat 0 951, .cat 0 955, .cat 0 953, .cat 0 957, .cat 0 955, .cat 0 956,
  .cat 0 960, .cat 0 958, .cat 0 962, .cat 0 960, .cat 0 964, .cat 0 962, .cat 0 966, .cat 0 954,
  .cat 0 968, .cat 0 966, .cat 0 967, .cat 0 971, .cat 0 969, .cat 0 973, .cat 0 961, .cat 0 975,
  .cat 0 973, .cat 0 977, .cat 0 975, .cat 0 979, .cat 0 977, .cat 0 981, .cat 0 969, .cat 0 980,
  .cat 0 984, .cat 0 982, .cat 0 986, .cat 0 984, .cat 0 988, .cat 0 986, .cat 0 990, .cat 0 988,
  .cat 0 992, .cat 0 990, .cat 0 991, .cat 0 995, .cat 0 983, .cat 0 997, .cat 0 995, .cat 0 999,
  .cat 0 997, .cat 0 1001, .cat 0 999, .cat 0 1003, .cat 0 991, .cat 0 1005, .cat 0 1003, .cat 0 1004,
  .cat 0 1008, .cat 0 1006, .cat 0 1010, .cat 0 1008, .cat 0 1012, .cat 0 1010, .cat 0 1014, .cat 0 1012,
  .cat 0 1016, .cat 0 1014, .cat 0 1005, .cat 0 1019, .cat 0 1017, .cat 0 1021, .cat 0 1019, .cat 0 1023,
  .cat 0 1021, .cat 0 1025, .cat 0 1013, .cat 0 1027, .cat 0 1025, .cat 0 1029, .cat 0 1027, .cat 0 1028,
  .cat 0 1032, .cat 0 1030, .cat 0 1034, .cat 0 1032, .cat 0 1036, .cat 0 1034, .cat 0 1038, .cat 0 1036,
  .cat 0 1040, .cat 0 1038, .cat 0 1039, .cat 0 1043, .cat 0 1041, .cat 0 1045, .cat 0 1043, .cat 0 1047,
  .cat 0 1035, .cat 0 1049, .cat 0 1047, .cat 0 1051, .cat 0 1049, .cat 0 1053, .cat 0 1051, .cat 0 1052,
  .cat 0 1056, .cat 0 1054, .cat 0 1058, .cat 0 1056, .cat 0 1060, .cat 0 1058, .cat 0 1062, .cat 0 1050,
  .cat 0 1064, .cat 0 1062, .cat 0 1063, .cat 0 1067, .cat 0 1065, .cat 0 1069, .cat 0 1057, .cat 0 1071,
  .cat 0 1069, .cat 0 1073, .cat 0 1071, .cat 0 1075, .cat 0 1073, .cat 0 1077, .cat 0 1065, .cat 0 1076,
  .cat 0 1080, .cat 0 1078, .cat 0 1082, .cat 0 1080, .cat 0 1084, .cat 0 1082, .cat 0 1086, .cat 0 1084,
  .cat 0 1088, .cat 0 1086, .cat 0 1087, .cat 0 1091, .cat 0 1089, .cat 0 1093, .cat 0 1091, .cat 0 1095,
  .cat 0 1093, .cat 0 1097, .cat 0 1095, .cat 0 1099, .cat 0 1097, .cat 0 1101, .cat 0 1099, .cat 0 1100,
  .cat 0 1104, .cat 0 1102, .cat 0 1106, .cat 0 1094, .cat 0 1108, .cat 0 1106, .cat 0 1110, .cat 0 1108,
  .cat 0 1112, .cat 0 1110, .cat 0 1111, .cat 0 1115, .cat 0 1113, .cat 0 1117, .cat 0 1115, .cat 0 1119,
  .cat 0 1117, .cat 0 1121, .cat 0 1119, .cat 0 1123, .cat 0 1121, .cat 0 1125, .cat 0 1123, .cat 0 1124,
  .cat 0 1128, .cat 0 1116, .cat 0 1130, .cat 0 1128, .cat 0 1132, .cat 0 1130, .cat 0 1134, .cat 0 1132,
  .cat 0 1136, .cat 0 1134, .cat 0 1135, .cat 0 1139, .cat 0 1137, .cat 0 1141, .cat 0 1139, .cat 0 1143,
  .cat 0 1141, .cat 0 1145, .cat 0 1143, .cat 0 1147, .cat 0 1145, .cat 0 1149, .cat 0 1147, .cat 0 1148,
  .cat 0 1152, .cat 0 1150, .cat 0 1154, .cat 0 1152, .cat 0 1156, .cat 0 1154, .cat 0 1158, .cat 0 1156,
  .cat 0 1160, .cat 0 1158, .cat 0 1159, .cat 0 1163, .cat 0 1161, .cat 0 1165, .cat 0 1163, .cat 0 1167,
  .cat 0 1165, .cat 0 1169, .cat 0 1167, .cat 0 1171, .cat 0 1169, .cat 0 1173, .cat 0 1171, .cat 0 1172,
  .cat 0 1176, .cat 0 1174, .cat 0 1178, .cat 0 1176, .cat 0 1180, .cat 0 1178, .cat 0 1182, .cat 0 1180,
  .cat 0 1184, .cat 0 1182, .cat 0 1183, .cat 0 1187, .cat 0 1185, .cat 0 1189, .cat 0 1187, .cat 0 1191,
  .cat 0 1189, .cat 0 1193, .cat 0 1191, .cat 0 1195, .cat 0 1193, .cat 0 1197, .cat 0 1195, .cat 0 1196,
  .cat 0 1200, .cat 0 1198, .cat 0 1202, .cat 0 1200, .cat 0 1204, .cat 0 1202, .cat 0 1206, .cat 0 1204,
  .cat 0 1208, .cat 0 1206, .cat 0 1207, .cat 0 1211, .cat 0 1209, .cat 0 1213, .cat 0 1211, .cat 0 1215,
  .cat 0 1213, .cat 0 1217, .cat 0 1215, .cat 0 1219, .cat 0 1217, .cat 0 1221, .cat 0 1219, .cat 0 1220,
  .cat 0 1224, .cat 0 1222, .cat 0 1226, .cat 0 1224, .cat 0 1228, .cat 0 1226, .cat 0 1230, .cat 0 1228,
  .cat 0 1232, .cat 0 1230, .cat 0 1231, .cat 0 1235, .cat 0 1233, .cat 0 1237, .cat 0 1235, .cat 0 1239,
  .cat 0 1237, .cat 0 1241, .cat 0 1239, .cat 0 1243, .cat 0 1241, .cat 0 1245, .cat 0 1243, .cat 0 663,
  .cat 0 660, .cat 0 662, .cat 0 658, .cat 0 647, .cat 0 657, .cat 0 633, .cat 0 628, .cat 0 631,
  .cat 0 625, .cat 0 617, .cat 0 624, .cat 0 605, .cat 0 599, .cat 0 594, .cat 0 586, .cat 0 591,
  .cat 0 581, .cat 0 1262, .cat 0 1266, .cat 0 1264, .cat 0 1268, .cat 0 1256, .cat 0 1270, .cat 0 1268,
  .cat 0 1272, .cat 0 1270, .cat 0 1274, .cat 0 1272, .cat 0 1273, .cat 0 1277, .cat 0 1275, .cat 0 1279,
  .cat 0 1277, .cat 0 1281, .cat 0 1279, .cat 0 1283, .cat 0 1281, .cat 0 1285, .cat 0 1283, .cat 0 1284,
  .cat 0 1288, .cat 0 1286, .cat 0 1290, .cat 0 1278, .cat 0 1292, .cat 0 1290, .cat 0 1294, .cat 0 1292,
  .cat 0 1296, .cat 0 1294, .cat 0 1298, .cat 0 1286, .cat 0 1297, .cat 0 1301, .cat 0 1299, .cat 0 1303,
  .cat 0 1301, .cat 0 1305, .cat 0 1303, .cat 0 1307, .cat 0 1305, .cat 0 1309, .cat 0 1307, .cat 0 1308,
  .cat 0 1312, .cat 0 1300, .cat 0 1314, .cat 0 1312, .cat 0 1316, .cat 0 1314, .cat 0 1318, .cat 0 1316,
  .cat 0 1320, .cat 0 1318, .cat 0 1322, .cat 0 1320, .cat 0 1321, .cat 0 1325, .cat 0 1323, .cat 0 1327,
  .cat 0 1325, .cat 0 1329, .cat 0 1327, .cat 0 1331, .cat 0 1329, .cat 0 1333, .cat 0 1331, .cat 0 1322,
  .cat 0 1336, .cat 0 1334, .cat 0 1338, .cat 0 1336, .cat 0 1340, .cat 0 1338, .cat 0 1342, .cat 0 1330,
  .cat 0 1344, .cat 0 1342, .cat 0 1346, .cat 0 1344, .cat 0 1345, .cat 0 1349, .cat 0 1337, .cat 0 1351,
  .cat 0 1349, .cat 0 1353, .cat 0 1351, .cat 0 1355, .cat 0 1353, .cat 0 1357, .cat 0 1345, .cat 0 1356,
  .cat 0 1360, .cat 0 1358, .cat 0 1362, .cat 0 1360, .cat 0 1364, .cat 0 1362, .cat 0 1366, .cat 0 1364,
  .cat 0 1368, .cat 0 1366, .cat 0 1370, .cat 0 1368, .cat 0 1359, .cat 0 1373, .cat 0 1371, .cat 0 1375,
  .cat 0 1373, .cat 0 1377, .cat 0 1375, .cat 0 1379, .cat 0 1367, .cat 0 1381, .cat 0 1379, .cat 0 1380,
  .cat 0 1384, .cat 0 1382, .cat 0 1386, .cat 0 1374, .cat 0 1388, .cat 0 1386, .cat 0 1390, .cat 0 1388,
  .cat 0 1392, .cat 0 1390, .cat 0 1394, .cat 0 1392, .cat 0 1393, .cat 0 1397, .cat 0 1395, .cat 0 1399,
  .cat 0 1397, .cat 0 1401, .cat 0 1399, .cat 0 1403, .cat 0 1401, .cat 0 1405, .cat 0 1403, .cat 0 1404,
  .cat 0 1408, .cat 0 1396, .cat 0 1410, .cat 0 1408, .cat 0 1412, .cat 0 1410, .cat 0 1414, .cat 0 1412,
  .cat 0 1416, .cat 0 1414, .cat 0 1418, .cat 0 1416, .cat 0 1417, .cat 0 1421, .cat 0 1419, .cat 0 1423,
  .cat 0 1421, .cat 0 1425, .cat 0 1423, .cat 0 1427, .cat 0 1425, .cat 0 1429, .cat 0 1427, .cat 0 1428,
  .cat 0 1432, .cat 0 1430, .cat 0 1434, .cat 0 1432, .cat 0 1436, .cat 0 1434, .cat 0 1438, .cat 0 1436,
  .cat 0 1440, .cat 0 1438, .cat 0 1442, .cat 0 1440, .cat 0 1441, .cat 0 1445, .cat 0 1433, .cat 0 1447,
  .cat 0 1445, .cat 0 1449, .cat 0 1447, .cat 0 1451, .cat 0 1449, .cat 0 1453, .cat 0 1451, .cat 0 1452,
  .cat 0 1456, .cat 0 1454, .cat 0 1458, .cat 0 1456, .cat 0 1460, .cat 0 1458, .cat 0 1462, .cat 0 1460,
  .cat 0 1464, .cat 0 1462, .cat 0 1466, .cat 0 1464, .cat 0 1465, .cat 0 1469, .cat 0 1467, .cat 0 1471,
  .cat 0 1469, .cat 0 1473, .cat 0 1471, .cat 0 1475, .cat 0 1463, .cat 0 1477, .cat 0 1475, .cat 0 1476,
  .cat 0 1480, .cat 0 1478, .cat 0 1482, .cat 0 1480, .cat 0 1484, .cat 0 1482, .cat 0 1486, .cat 0 1484,
  .cat 0 1488, .cat 0 1486, .cat 0 1490, .cat 0 1488, .cat 0 1489, .cat 0 1493, .cat 0 1491, .cat 0 1495,
  .cat 0 1493, .cat 0 1497, .cat 0 1485, .cat 0 1499, .cat 0 1497, .cat 0 1501, .cat 0 1499, .cat 0 1500,
  .cat 0 1504, .cat 0 1502, .cat 0 1506, .cat 0 1504, .cat 0 1508, .cat 0 1506, .cat 0 1510, .cat 0 1508,
  .cat 0 1512, .cat 0 1510, .cat 0 1514, .cat 0 1512, .cat 0 1513, .cat 0 1517, .cat 0 1515, .cat 0 1519,
  .cat 0 1507, .cat 0 1521, .cat 0 1519, .cat 0 1523, .cat 0 1521, .cat 0 1525, .cat 0 1523, .cat 0 1524,
  .cat 0 1528, .cat 0 1526, .cat 0 1530, .cat 0 1528, .cat 0 1532, .cat 0 1530, .cat 0 1534, .cat 0 1522,
  .cat 0 1536, .cat 0 1534, .cat 0 1538, .cat 0 1536, .cat 0 1537, .cat 0 1541, .cat 0 1529, .cat 0 1543,
  .cat 0 1541, .cat 0 1545, .cat 0 1543, .cat 0 1547, .cat 0 1545, .cat 0 1549, .cat 0 1547, .cat 0 1548,
  .cat 0 1552, .cat 0 1550, .cat 0 1554, .cat 0 1552, .cat 0 1556, .cat 0 1554, .cat 0 1558, .cat 0 1556,
  .cat 0 1560, .cat 0 1558, .cat 0 1562, .cat 0 1560, .cat 0 1551, .cat 0 1565, .cat 0 1563, .cat 0 1567,
  .cat 0 1565, .cat 0 1569, .cat 0 1567, .cat 0 1571, .cat 0 1569, .cat 0 1573, .cat 0 1571, .cat 0 1572,
  .cat 0 1576, .cat 0 1574, .cat 0 1578, .cat 0 1576, .cat 0 1580, .cat 0 1578, .cat 0 1582, .cat 0 1580,
  .cat 0 1584, .cat 0 1582, .cat 0 1586, .cat 0 1584, .cat 0 1585, .cat 0 1589, .cat 0 1587, .cat 0 1591,
  .cat 0 1589, .cat 0 1593, .cat 0 1591, .cat 0 1595, .cat 0 1593, .cat 0 1597, .cat 0 1595, .cat 0 1596,
  .cat 0 1600, .cat 0 1598, .cat 0 1602, .cat 0 1600, .cat 0 1604, .cat 0 1602, .cat 0 1606, .cat 0 1604,
  .cat 0 1608, .cat 0 1606, .cat 0 1610, .cat 0 1608, .cat 0 1609, .cat 0 1613, .cat 0 1611, .cat 0 1615,
  .cat 0 1603, .cat 0 1617, .cat 0 1615, .cat 0 1619, .cat 0 1617, .cat 0 1621, .cat 0 1619, .cat 0 1620,
  .cat 0 1624, .cat 0 1622, .cat 0 1626, .cat 0 1624, .cat 0 1628, .cat 0 1626, .cat 0 1630, .cat 0 1628,
  .cat 0 1632, .cat 0 1630, .cat 0 1634, .cat 0 1632, .cat 0 1633, .cat 0 1637, .cat 0 1635, .cat 0 1639,
  .cat 0 1637, .cat 0 1641, .cat 0 1639, .cat 0 1643, .cat 0 1641, .cat 0 1645, .cat 0 1633, .cat 0 1644,
  .cat 0 1648, .cat 0 1646, .cat 0 1650, .cat 0 1648, .cat 0 1652, .cat 0 1640, .cat 0 1654, .cat 0 1652,
  .cat 0 1656, .cat 0 1654, .cat 0 1658, .cat 0 1656, .cat 0 1657, .cat 0 1661, .cat 0 1659, .cat 0 1663,
  .cat 0 1661, .cat 0 1665, .cat 0 1663, .cat 0 1667, .cat 0 1655, .cat 0 1669, .cat 0 1667, .cat 0 1668,
  .cat 0 1672, .cat 0 1670, .cat 0 1674, .cat 0 1662, .cat 0 1676, .cat 0 1674, .cat 0 1678, .cat 0 1676,
  .cat 0 1680, .cat 0 1678, .cat 0 1682, .cat 0 1670, .cat 0 1681, .cat 0 1685, .cat 0 1683, .cat 0 1687,
  .cat 0 1685, .cat 0 1689, .cat 0 1677, .cat 0 1691, .cat 0 1689, .cat 0 1693, .cat 0 1691, .cat 0 1692,
  .cat 0 1696, .cat 0 1684, .cat 0 1698, .cat 0 1696, .cat 0 1700, .cat 0 1698, .cat 0 1702, .cat 0 1700,
  .cat 0 1704, .cat 0 1692, .cat 0 1706, .cat 0 1704, .cat 0 1705, .cat 0 1709, .cat 0 1707, .cat 0 1711,
  .cat 0 1699, .cat 0 1713, .cat 0 1711, .cat 0 1715, .cat 0 1713, .cat 0 1717, .cat 0 1715, .cat 0 1706,
  .cat 0 1720, .cat 0 1718, .cat 0 1722, .cat 0 1720, .cat 0 1724, .cat 0 1722, .cat 0 1726, .cat 0 1714,
  .cat 0 1728, .cat 0 1726, .cat 0 1730, .cat 0 1728, .cat 0 1729, .cat 0 1733, .cat 0 1731, .cat 0 1735,
  .cat 0 1733, .cat 0 1737, .cat 0 1735, .cat 0 1739, .cat 0 1737, .cat 0 1741, .cat 0 1739, .cat 0 1740,
  .cat 0 1744, .cat 0 1742, .cat 0 1746, .cat 0 1744, .cat 0 1748, .cat 0 1746, .cat 0 1750, .cat 0 1748,
  .cat 0 1752, .cat 0 1750, .cat 0 1754, .cat 0 1752, .cat 0 1753, .cat 0 1757, .cat 0 1755, .cat 0 1759,
  .cat 0 1757, .cat 0 1761, .cat 0 1759, .cat 0 1763, .cat 0 1761, .cat 0 1765, .cat 0 1763, .cat 0 1764,
  .cat 0 1768, .cat 0 1766, .cat 0 1770, .cat 0 1768, .cat 0 1772, .cat 0 1770, .cat 0 1774, .cat 0 1772,
  .cat 0 1776, .cat 0 1774, .cat 0 1778, .cat 0 1776, .cat 0 1777, .cat 0 1781, .cat 0 1779, .cat 0 1783,
  .cat 0 1781, .cat 0 1785, .cat 0 1783, .cat 0 1787, .cat 0 1785, .cat 0 1789, .cat 0 1787, .cat 0 1788,
  .cat 0 1792, .cat 0 1790, .cat 0 1794, .cat 0 1792, .cat 0 1796, .cat 0 1794, .cat 0 1798, .cat 0 1796,
  .cat 0 1800, .cat 0 1798, .cat 0 1802, .cat 0 1800, .cat 0 1801, .cat 0 1805, .cat 0 1803, .cat 0 1807,
  .cat 0 1805, .cat 0 1809, .cat 0 1807, .cat 0 1811, .cat 0 1809, .cat 0 1813, .cat 0 1811, .cat 0 1812,
  .cat 0 1816, .cat 0 1814, .cat 0 1818, .cat 0 1816, .cat 0 1820, .cat 0 1818, .cat 0 1822, .cat 0 1820,
  .cat 0 1824, .cat 0 1822, .cat 0 1826, .cat 0 1824, .cat 0 1244, .cat 0 1241, .cat 0 1243, .cat 0 1239,
  .cat 0 1228, .cat 0 1238, .cat 0 1214, .cat 0 1209, .cat 0 1212, .cat 0 1206, .cat 0 1198, .cat 0 1205,
  .cat 0 1186, .cat 0 1180, .cat 0 1175, .cat 0 1167, .cat 0 1172, .cat 0 1162, .cat 0 1843, .cat 0 1847,
  .cat 0 1845, .cat 0 1849, .cat 0 1847, .cat 0 1851, .cat 0 1839, .cat 0 1853, .cat 0 1851, .cat 0 1855,
  .cat 0 1853, .cat 0 1854, .cat 0 1858, .cat 0 1856, .cat 0 1860, .cat 0 1858, .cat 0 1862, .cat 0 1860,
  .cat 0 1864, .cat 0 1862, .cat 0 1866, .cat 0 1854, .cat 0 1865, .cat 0 1869, .cat 0 1867, .cat 0 1871,
  .cat 0 1869, .cat 0 1873, .cat 0 1861, .cat 0 1875, .cat 0 1873, .cat 0 1877, .cat 0 1875, .cat 0 1879,
  .cat 0 1877, .cat 0 1878, .cat 0 1882, .cat 0 1880, .cat 0 1884, .cat 0 1882, .cat 0 1886, .cat 0 1884,
  .cat 0 1888, .cat 0 1886, .cat 0 1890, .cat 0 1888, .cat 0 1889, .cat 0 1893, .cat 0 1891, .cat 0 1895,
  .cat 0 1883, .cat 0 1897, .cat 0 1895, .cat 0 1899, .cat 0 1897, .cat 0 1901, .cat 0 1899, .cat 0 1903,
  .cat 0 1891, .cat 0 1902, .cat 0 1906, .cat 0 1904, .cat 0 1908, .cat 0 1906, .cat 0 1910, .cat 0 1898,
  .cat 0 1912, .cat 0 1910, .cat 0 1914, .cat 0 1912, .cat 0 1913, .cat 0 1917, .cat 0 1915, .cat 0 1919,
  .cat 0 1917, .cat 0 1921, .cat 0 1919, .cat 0 1923, .cat 0 1921, .cat 0 1925, .cat 0 1913, .cat 0 1927,
  .cat 0 1925, .cat 0 1926, .cat 0 1930, .cat 0 1928, .cat 0 1932, .cat 0 1930, .cat 0 1934, .cat 0 1932,
  .cat 0 1936, .cat 0 1934, .cat 0 1938, .cat 0 1936, .cat 0 1927, .cat 0 1941, .cat 0 1939, .cat 0 1943,
  .cat 0 1941, .cat 0 1945, .cat 0 1943, .cat 0 1947, .cat 0 1945, .cat 0 1949, .cat 0 1947, .cat 0 1951,
  .cat 0 1949, .cat 0 1950, .cat 0 1954, .cat 0 1942, .cat 0 1956, .cat 0 1954, .cat 0 1958, .cat 0 1956,
  .cat 0 1960, .cat 0 1958, .cat 0 1962, .cat 0 1960, .cat 0 1961, .cat 0 1965, .cat 0 1963, .cat 0 1967,
  .cat 0 1965, .cat 0 1969, .cat 0 1967, .cat 0 1971, .cat 0 1969, .cat 0 1973, .cat 0 1971, .cat 0 1975,
  .cat 0 1973, .cat 0 1964, .cat 0 1978, .cat 0 1976, .cat 0 1980, .cat 0 1978, .cat 0 1982, .cat 0 1980,
  .cat 0 1984, .cat 0 1972, .cat 0 1986, .cat 0 1984, .cat 0 1985, .cat 0 1989, .cat 0 1987, .cat 0 1991,
  .cat 0 1989, .cat 0 1993, .cat 0 1991, .cat 0 1995, .cat 0 1993, .cat 0 1997, .cat 0 1995, .cat 0 1999,
  .cat 0 1987, .cat 0 1998, .cat 0 2002, .cat 0 2000, .cat 0 2004, .cat 0 2002, .cat 0 2006, .cat 0 1994,
  .cat 0 2008, .cat 0 2006, .cat 0 2010, .cat 0 2008, .cat 0 2009, .cat 0 2013, .cat 0 2001, .cat 0 2015,
  .cat 0 2013, .cat 0 2017, .cat 0 2015, .cat 0 2019, .cat 0 2017, .cat 0 2021, .cat 0 2019, .cat 0 2023,
  .cat 0 2021, .cat 0 2022, .cat 0 2026, .cat 0 2024, .cat 0 2028, .cat 0 2026, .cat 0 2030, .cat 0 2028,
  .cat 0 2032, .cat 0 2030, .cat 0 2034, .cat 0 2032, .cat 0 2023, .cat 0 2037, .cat 0 2035, .cat 0 2039,
  .cat 0 2037, .cat 0 2041, .cat 0 2039, .cat 0 2043, .cat 0 2031, .cat 0 2045, .cat 0 2043, .cat 0 2047,
  .cat 0 2045, .cat 0 2046, .cat 0 2050, .cat 0 2048, .cat 0 2052, .cat 0 2050, .cat 0 2054, .cat 0 2052,
  .cat 0 2056, .cat 0 2054, .cat 0 2058, .cat 0 2056, .cat 0 2057, .cat 0 2061, .cat 0 2059, .cat 0 2063,
  .cat 0 2061, .cat 0 2065, .cat 0 2063, .cat 0 2067, .cat 0 2065, .cat 0 2069, .cat 0 2067, .cat 0 2071,
  .cat 0 2069, .cat 0 2070, .cat 0 2074, .cat 0 2072, .cat 0 2076, .cat 0 2074, .cat 0 2078, .cat 0 2076,
  .cat 0 2080, .cat 0 2068, .cat 0 2082, .cat 0 2080, .cat 0 2081, .cat 0 2085, .cat 0 2083, .cat 0 2087,
  .cat 0 2085, .cat 0 2089, .cat 0 2087, .cat 0 2091, .cat 0 2089, .cat 0 2093, .cat 0 2091, .cat 0 2095,
  .cat 0 2083, .cat 0 2094, .cat 0 2098, .cat 0 2096, .cat 0 2100, .cat 0 2098, .cat 0 2102, .cat 0 2090,
  .cat 0 2104, .cat 0 2102, .cat 0 2106, .cat 0 2104, .cat 0 2105, .cat 0 2109, .cat 0 2097, .cat 0 2111,
  .cat 0 2109, .cat 0 2113, .cat 0 2111, .cat 0 2115, .cat 0 2113, .cat 0 2117, .cat 0 2115, .cat 0 2119,
  .cat 0 2117, .cat 0 2118, .cat 0 2122, .cat 0 2120, .cat 0 2124, .cat 0 2112, .cat 0 2126, .cat 0 2124,
  .cat 0 2128, .cat 0 2126, .cat 0 2130, .cat 0 2128, .cat 0 2119, .cat 0 2133, .cat 0 2131, .cat 0 2135,
  .cat 0 2133, .cat 0 2137, .cat 0 2135, .cat 0 2139, .cat 0 2127, .cat 0 2141, .cat 0 2139, .cat 0 2143,
  .cat 0 2141, .cat 0 2142, .cat 0 2146, .cat 0 2144, .cat 0 2148, .cat 0 2146, .cat 0 2150, .cat 0 2148,
  .cat 0 2152, .cat 0 2150, .cat 0 2154, .cat 0 2152, .cat 0 2153, .cat 0 2157, .cat 0 2155, .cat 0 2159,
  .cat 0 2157, .cat 0 2161, .cat 0 2159, .cat 0 2163, .cat 0 2161, .cat 0 2165, .cat 0 2163, .cat 0 2167,
  .cat 0 2165, .cat 0 2166, .cat 0 2170, .cat 0 2168, .cat 0 2172, .cat 0 2170, .cat 0 2174, .cat 0 2172,
  .cat 0 2176, .cat 0 2164, .cat 0 2178, .cat 0 2176, .cat 0 2177, .cat 0 2181, .cat 0 2179, .cat 0 2183,
  .cat 0 2181, .cat 0 2185, .cat 0 2183, .cat 0 2187, .cat 0 2185, .cat 0 2189, .cat 0 2187, .cat 0 2191,
  .cat 0 2189, .cat 0 2190, .cat 0 2194, .cat 0 2192, .cat 0 2196, .cat 0 2194, .cat 0 2198, .cat 0 2186,
  .cat 0 2200, .cat 0 2198, .cat 0 2202, .cat 0 2200, .cat 0 2201, .cat 0 2205, .cat 0 2193, .cat 0 2207,
  .cat 0 2205, .cat 0 2209, .cat 0 2207, .cat 0 2211, .cat 0 2209, .cat 0 2213, .cat 0 2201, .cat 0 2215,
  .cat 0 2213, .cat 0 2214, .cat 0 2218, .cat 0 2216, .cat 0 2220, .cat 0 2218, .cat 0 2222, .cat 0 2220,
  .cat 0 2224, .cat 0 2222, .cat 0 2226, .cat 0 2224, .cat 0 2225, .cat 0 2229, .cat 0 2227, .cat 0 2231,
  .cat 0 2229, .cat 0 2233, .cat 0 2231, .cat 0 2235, .cat 0 2233, .cat 0 2237, .cat 0 2235, .cat 0 2239,
  .cat 0 2237, .cat 0 2238, .cat 0 2242, .cat 0 2240, .cat 0 2244, .cat 0 2242, .cat 0 2246, .cat 0 2244,
  .cat 0 2248, .cat 0 2246, .cat 0 2250, .cat 0 2238, .cat 0 2249, .cat 0 2253, .cat 0 2251, .cat 0 2255,
  .cat 0 2253, .cat 0 2257, .cat 0 2255, .cat 0 2259, .cat 0 2257, .cat 0 2261, .cat 0 2259, .cat 0 2263,
  .cat 0 2261, .cat 0 2262, .cat 0 2266, .cat 0 2264, .cat 0 2268, .cat 0 2266, .cat 0 2270, .cat 0 2268,
  .cat 0 2272, .cat 0 2270, .cat 0 2274, .cat 0 2272, .cat 0 2273, .cat 0 2277, .cat 0 2275, .cat 0 2279,
  .cat 0 2267, .cat 0 2281, .cat 0 2279, .cat 0 2283, .cat 0 2281, .cat 0 2285, .cat 0 2283, .cat 0 2287,
  .cat 0 2285, .cat 0 2286, .cat 0 2290, .cat 0 2288, .cat 0 2292, .cat 0 2290, .cat 0 2294, .cat 0 2292,
  .cat 0 2296, .cat 0 2294, .cat 0 2298, .cat 0 2296, .cat 0 2297, .cat 0 2301, .cat 0 2289, .cat 0 2303,
  .cat 0 2301, .cat 0 2305, .cat 0 2303, .cat 0 2307, .cat 0 2305, .cat 0 2309, .cat 0 2307, .cat 0 2311,
  .cat 0 2309, .cat 0 2310, .cat 0 2314, .cat 0 2312, .cat 0 2316, .cat 0 2314, .cat 0 2318, .cat 0 2316,
  .cat 0 2320, .cat 0 2318, .cat 0 2322, .cat 0 2320, .cat 0 2321, .cat 0 2325, .cat 0 2323, .cat 0 2327,
  .cat 0 2325, .cat 0 2329, .cat 0 2327, .cat 0 2331, .cat 0 2329, .cat 0 2333, .cat 0 2331, .cat 0 2335,
  .cat 0 2333, .cat 0 2334, .cat 0 2338, .cat 0 2336, .cat 0 2340, .cat 0 2338, .cat 0 2342, .cat 0 2340,
  .cat 0 2344, .cat 0 2342, .cat 0 2346, .cat 0 2344, .cat 0 2345, .cat 0 2349, .cat 0 2347, .cat 0 2351,
  .cat 0 2349, .cat 0 2353, .cat 0 2351, .cat 0 2355, .cat 0 2353, .cat 0 2357, .cat 0 2355, .cat 0 2359,
  .cat 0 2357, .cat 0 2358, .cat 0 2362, .cat 0 2360, .cat 0 2364, .cat 0 2362, .cat 0 2366, .cat 0 2364,
  .cat 0 2368, .cat 0 2366, .cat 0 2370, .cat 0 2368, .cat 0 2369, .cat 0 2373, .cat 0 2371, .cat 0 2375,
  .cat 0 2373, .cat 0 2377, .cat 0 2375, .cat 0 2379, .cat 0 2377, .cat 0 2381, .cat 0 2379, .cat 0 2383,
  .cat 0 2381, .cat 0 2382, .cat 0 2386, .cat 0 2384, .cat 0 2388, .cat 0 2386, .cat 0 2390, .cat 0 2388,
  .cat 0 2392, .cat 0 2390, .cat 0 2394, .cat 0 2392, .cat 0 2393, .cat 0 2397, .cat 0 2395, .cat 0 2399,
  .cat 0 2397, .cat 0 2401, .cat 0 2399, .cat 0 2403, .cat 0 2401, .cat 0 2405, .cat 0 2403, .cat 0 2407,
  .cat 0 2405, .cat 0 1825, .cat 0 1822, .cat 0 1824, .cat 0 1820, .cat 0 1809, .cat 0 1819, .cat 0 1795,
  .cat 0 1790, .cat 0 1793, .cat 0 1787, .cat 0 1779, .cat 0 1786, .cat 0 1767, .cat 0 1761, .cat 0 1756,
  .cat 0 1748, .cat 0 1753, .cat 0 1743]

/-- **Kernel-checked unbalanced knapsack witness at `n = 27`, `g = 4`.**  The word has
signature `(4 K, 4 S)` with `(K, S) = (11571718688839, 18340740190704)`, and the 75-bit
`M = 5 * 23 * 61 * 73 * 563 * 787 * 1907 * 2389 * 18661` divides `C(w)` and
`2 ^ (4S) - 3 ^ (4K)`: the four known primes of `Φ_1 = 2^S - 3^K` together with primes of
`Φ_2` and `Φ_4`. -/
theorem barina_n27_g4_knapsack_witness :
    (slpWord progN27G4).length = 4 * 18340740190704 ∧
      (slpWord progN27G4).count true = 4 * 11571718688839 ∧
      5 * 23 * 61 * 73 * 563 * 787 * 1907 * 2389 * 18661 ∣ ghostSum (slpWord progN27G4) ∧
      ((5 * 23 * 61 * 73 * 563 * 787 * 1907 * 2389 * 18661 : ℕ) : ℤ) ∣
        2 ^ (4 * 18340740190704) - 3 ^ (4 * 11571718688839) := by
  have h := slp_certificate (5 * 23 * 61 * 73 * 563 * 787 * 1907 * 2389 * 18661)
    (4 * 18340740190704) (4 * 11571718688839) 3036011138016876233351 progN27G4 (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end Collatz.Wave12E

/-! ## Axiom audit -/

#print axioms Collatz.Wave12E.ghostMul_append
#print axioms Collatz.Wave12E.ghostSum_append
#print axioms Collatz.Wave12E.ghostSum_unbalanced_blocks
#print axioms Collatz.Wave12E.flatten_length_of_uniform
#print axioms Collatz.Wave12E.flatten_count_of_uniform
#print axioms Collatz.Wave12E.unbalanced_reduces_to_balanced
#print axioms Collatz.Wave12E.ghostTrace_append
#print axioms Collatz.Wave12E.ghostTrace_equation
#print axioms Collatz.Wave12E.ghostTrace_of_count_equation
#print axioms Collatz.Wave12E.ghostTrace_iterate
#print axioms Collatz.Wave12E.ghostTrace_word_unique
#print axioms Collatz.Wave12E.ghostTrace_replicate
#print axioms Collatz.Wave12E.word_eq_replicate_of_trace
#print axioms Collatz.Wave12E.ghostSum_lower
#print axioms Collatz.Wave12E.ghostSum_upper
#print axioms Collatz.Wave12E.block_drift_lower
#print axioms Collatz.Wave12E.block_drift_upper
#print axioms Collatz.Wave12E.block_climb_ceiling
#print axioms Collatz.Wave12E.valley_product_bound
#print axioms Collatz.Wave12E.ceiling_product_bound
#print axioms Collatz.Wave12E.block_excursion_window
#print axioms Collatz.Wave12E.cycle_floor_obstruction
#print axioms Collatz.Wave12E.barina_floor_signature_constraint
#print axioms Collatz.Wave12E.barina_block_excursion
#print axioms Collatz.Wave12E.exists_low_odd_state
#print axioms Collatz.Wave12E.oddCeil_of_closed
#print axioms Collatz.Wave12E.iterate_period_mul
#print axioms Collatz.Wave12E.iterate_mem_of_closed
#print axioms Collatz.Wave12E.periodic_mem_of_reaches
#print axioms Collatz.Wave12E.cycle_mem_of_valley
#print axioms Collatz.Wave12E.slope_lt
#print axioms Collatz.Wave12E.slope_gt
#print axioms Collatz.Wave12E.not_mem_closed_of_ceiling
#print axioms Collatz.Wave12E.valley_wall_q7_slope_two
#print axioms Collatz.Wave12E.full_Q_wall_2_4_all_words
#print axioms Collatz.Wave12E.valley_wall_q5_slope_five_thirds
#print axioms Collatz.Wave12E.full_Q_wall_3_5_all_words
#print axioms Collatz.Wave12E.no_cycle_of_slope
#print axioms Collatz.Wave12E.no_cycle_slope_8_5
#print axioms Collatz.Wave12E.no_cycle_slope_27_17
#print axioms Collatz.Wave12E.no_cycle_slope_46_29
#print axioms Collatz.Wave12E.no_cycle_slope_65_41
#print axioms Collatz.Wave12E.dvd_ghostSum_rotate_one
#print axioms Collatz.Wave12E.dvd_ghostSum_rotate
#print axioms Collatz.Wave12E.exists_balanced_rotation_two
#print axioms Collatz.Wave12E.ghostSum_commutator
#print axioms Collatz.Wave12E.ghostSum_pos_of_climbing
#print axioms Collatz.Wave12E.climb_fall_swap_lt
#print axioms Collatz.Wave12E.ghostSum_switch
#print axioms Collatz.Wave12E.switching_rigidity
#print axioms Collatz.Wave12E.mem_allWords
#print axioms Collatz.Wave12E.mem_blocksOf
#print axioms Collatz.Wave12E.phi4_balanced_wall_2_4
#print axioms Collatz.Wave12E.phi4_balanced_wall_3_5
#print axioms Collatz.Wave12E.phi4_unbalanced_break_2_4
#print axioms Collatz.Wave12E.w24_unbalanced_decomposition
#print axioms Collatz.Wave12E.phi4_unbalanced_break_3_5
#print axioms Collatz.Wave12E.full_cancellation_unbalanced_5_8
#print axioms Collatz.Wave12E.full_cancellation_unbalanced_4_7
#print axioms Collatz.Wave12E.primitive_of_coprime_signature
#print axioms Collatz.Wave12E.tri_append
#print axioms Collatz.Wave12E.tri_bit
#print axioms Collatz.Wave12E.runTri_sound
#print axioms Collatz.Wave12E.tri_slpWord
#print axioms Collatz.Wave12E.slp_certificate
#print axioms Collatz.Wave12E.barina_n27_knapsack_witness
#print axioms Collatz.Wave12E.barina_n23_g4_knapsack_witness
#print axioms Collatz.Wave12E.barina_n27_g4_knapsack_witness
