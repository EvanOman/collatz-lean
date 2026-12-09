import Collatz.Statement

namespace Collatz.Wave1.AdversarialBarriers

/-- The parity-word convention takes the compulsory halving inside each odd step. -/
def shortStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def shortIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => shortIter k (shortStep n)

/-- Each compressed step consists of one or two of the frozen ordinary steps. -/
theorem shortStep_eq_iter (n : Nat) :
    shortStep n = Collatz.iter (if n % 2 = 0 then 1 else 2) n := by
  by_cases h : n % 2 = 0
  · simp [h, shortStep, Collatz.iter, Collatz.step]
  · have he : (3 * n + 1) % 2 = 0 := by omega
    simp [h, he, shortStep, Collatz.iter, Collatz.step]

private theorem iter_add (a b n : Nat) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simp [Nat.succ_add, Collatz.iter, ih]

theorem shortIter_realized (k n : Nat) :
    ∃ j, k ≤ j ∧ j ≤ 2 * k ∧ shortIter k n = Collatz.iter j n := by
  induction k generalizing n with
  | zero => exact ⟨0, by decide, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨j, h₁, h₂, hj⟩ := ih (shortStep n)
    let e := if n % 2 = 0 then 1 else 2
    have he : 1 ≤ e ∧ e ≤ 2 := by dsimp [e]; split <;> decide
    refine ⟨e + j, by omega, by omega, ?_⟩
    rw [shortIter, hj, iter_add, ← shortStep_eq_iter]

private theorem shortStep_predecessor (a : Nat) (ha : 0 < a) :
    shortStep (2 * a - 1) = 3 * a - 1 := by
  have ho : (2 * a - 1) % 2 ≠ 0 := by omega
  simp [shortStep, ho]
  omega

private theorem shortIter_block (k r a : Nat) (ha : 0 < a) :
    shortIter k (2 ^ (r + k) * a - 1) = 2 ^ r * (3 ^ k * a) - 1 := by
  induction k generalizing a with
  | zero => simp [shortIter]
  | succ k ih =>
    have hp : 0 < 2 ^ (r + k) * a := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    rw [Nat.add_succ r k, Nat.pow_succ 2 (r + k), Nat.mul_right_comm (2 ^ (r + k)) 2 a,
      Nat.mul_comm (2 ^ (r + k) * a) 2, shortIter, shortStep_predecessor _ hp]
    rw [Nat.mul_left_comm 3 (2 ^ (r + k)) a, ih (3 * a) (by omega), Nat.pow_succ, Nat.mul_assoc]

/-- Exact orbit for any member of the full all-odd class, through its last forced step. -/
theorem allOdd_formula (m k a : Nat) (ha : 0 < a) (hk : k ≤ m) :
    shortIter k (2 ^ m * a - 1) = 3 ^ k * 2 ^ (m - k) * a - 1 := by
  have h := shortIter_block k (m - k) a ha
  rw [Nat.sub_add_cancel hk] at h
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

theorem allOdd_strict (m k a : Nat) (ha : 0 < a) (hk : k < m) :
    shortIter k (2 ^ m * a - 1) < shortIter (k + 1) (2 ^ m * a - 1) := by
  rw [allOdd_formula m k a ha (by omega), allOdd_formula m (k + 1) a ha (by omega)]
  have he : m - k = (m - (k + 1)) + 1 := by omega
  rw [he, Nat.pow_succ, Nat.pow_succ]
  let u := 3 ^ k * 2 ^ (m - (k + 1)) * a
  have hu : 0 < u := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ha
  have h₂ : 3 ^ k * (2 ^ (m - (k + 1)) * 2) * a = 2 * u := by
    simp only [u, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have h₃ : 3 ^ k * 3 * 2 ^ (m - (k + 1)) * a = 3 * u := by
    simp only [u, Nat.mul_comm, Nat.mul_left_comm]
  omega

private theorem pred_multiple_mod (M a : Nat) (hM : 0 < M) (ha : 0 < a) :
    (M * a - 1) % M = M - 1 := by
  cases a with
  | zero => contradiction
  | succ a =>
    rw [Nat.mul_succ]
    have h : M * a + M - 1 = M * a + (M - 1) := by omega
    rw [h, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Every positive modulus has arbitrarily large starts and arbitrarily long rising
blocks *entirely inside one residue class*. The horizon and modulus are independent. -/
theorem fixedModulus_climb (M B N : Nat) (hM : 0 < M) :
    ∃ n, N < n ∧
      (∀ k, k ≤ B → shortIter k n % M = M - 1) ∧
      (∀ k, k < B → shortIter k n < shortIter (k + 1) n) := by
  let a := M * (N + 2)
  have ha : 0 < a := Nat.mul_pos hM (by omega)
  refine ⟨2 ^ B * a - 1, ?_, ?_, fun k hk => allOdd_strict B k a ha hk⟩
  · have h₁ : N + 2 ≤ a := Nat.le_mul_of_pos_left _ hM
    have h₂ : a ≤ 2 ^ B * a := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    omega
  · intro k hk
    rw [allOdd_formula B k a ha hk]
    have he : 3 ^ k * 2 ^ (B - k) * a =
        M * (3 ^ k * 2 ^ (B - k) * (N + 2)) := by
      simp only [a, Nat.mul_comm, Nat.mul_assoc]
    rw [he, pred_multiple_mod]
    · exact hM
    · exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (by omega)

/-- This even allows a different nondecreasing potential on each residue class,
including arbitrary jumps between classes. -/
theorem no_bounded_residueMonotone_descent (M B : Nat) (hM : 0 < M) (V : Nat → Nat)
    (hV : ∀ x y, x % M = y % M → x ≤ y → V x ≤ V y) :
    ¬ (∀ n, 1 < n → ∃ k, 0 < k ∧ k ≤ B ∧ V (shortIter k n) < V n) := by
  obtain ⟨n, hn, hres, hrise⟩ := fixedModulus_climb M B 1 hM
  intro hd
  obtain ⟨k, _, hk, hdrop⟩ := hd n hn
  have hle (j : Nat) (hj : j ≤ B) : n ≤ shortIter j n := by
    induction j with
    | zero => exact Nat.le_refl n
    | succ j ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hrise j (by omega)))
  have hmod : n % M = shortIter k n % M := (hres 0 (by omega)).trans (hres k hk).symm
  exact (Nat.not_lt_of_ge (hV n (shortIter k n) hmod (hle k hk))) hdrop

theorem no_bounded_monotone_descent (B : Nat) (V : Nat → Nat)
    (hV : ∀ x y, x ≤ y → V x ≤ V y) :
    ¬ (∀ n, 1 < n → ∃ k, 0 < k ∧ k ≤ B ∧ V (shortIter k n) < V n) :=
  no_bounded_residueMonotone_descent 1 B (by decide) V (fun x y _ => hV x y)

private theorem iter_two_mul_allOdd (k r a : Nat) (ha : 0 < a) :
    Collatz.iter (2 * k) (2 ^ (r + k) * a - 1) = 2 ^ r * (3 ^ k * a) - 1 := by
  induction k generalizing a with
  | zero => simp [Collatz.iter]
  | succ k ih =>
    let x := 2 ^ (r + k) * a
    have hx : 0 < x := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    have ho : (2*x-1) % 2 ≠ 0 := by omega
    have hs : Collatz.iter 2 (2*x-1) = 3*x-1 := by
      have h := shortStep_eq_iter (2*x-1)
      rw [ite_eq_right ho, shortStep_predecessor _ hx] at h
      exact h.symm
    have he : 2 ^ (r + (k+1)) * a = 2*x := by
      rw [Nat.add_succ, Nat.pow_succ]
      dsimp [x]
      ac_rfl
    have ht : 2*(k+1) = 2+2*k := by omega
    have h₃ : 3*x = 2^(r+k)*(3*a) := by dsimp [x]; ac_rfl
    rw [he, ht, iter_add, hs, h₃, ih (3*a) (by omega), Nat.pow_succ 3 k, Nat.mul_assoc]

/-- The raw iterates between compressed odd steps are peaks. Thus the frozen
iteration also admits no bounded-horizon descent in any nondecreasing potential. -/
theorem no_bounded_ordinary_descent (B : Nat) (V : Nat → Nat)
    (hV : ∀ x y, x ≤ y → V x ≤ V y) :
    ¬ (∀ n, 1 < n → ∃ j, 0 < j ∧ j ≤ B ∧ V (Collatz.iter j n) < V n) := by
  let n := 2 ^ B * 3 - 1
  have hn : 1 < n := by dsimp [n]; have := Nat.two_pow_pos B; omega
  have heven (k : Nat) (hk : k ≤ B) : Collatz.iter (2*k) n = shortIter k n := by
    have h := iter_two_mul_allOdd k (B-k) 3 (by decide)
    have h' := shortIter_block k (B-k) 3 (by decide)
    rw [Nat.sub_add_cancel hk] at h h'
    exact h.trans h'.symm
  have hle (k : Nat) (hk : k ≤ B) : n ≤ shortIter k n := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (allOdd_strict B k 3 (by decide) (by omega)))
  intro hd
  obtain ⟨j, _, hj, hdrop⟩ := hd n hn
  let k := j / 2
  have hk : k ≤ B := by dsimp [k]; omega
  have hl : n ≤ Collatz.iter (2*k) n := (heven k hk).symm ▸ hle k hk
  have hval : n ≤ Collatz.iter j n := by
    by_cases hj' : j = 2*k
    · simpa [hj'] using hl
    · have he : j = 2*k+1 := by dsimp [k] at *; omega
      have hk' : k < B := by omega
      have ho : shortIter k n % 2 ≠ 0 := by
        rw [allOdd_formula B k 3 (by decide) hk]
        have hb : B - k = (B-k-1) + 1 := by omega
        rw [hb, Nat.pow_succ]
        have hpos : 0 < 3 ^ k * 2 ^ (B-k-1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        rw [← Nat.mul_assoc]
        omega
      rw [he, iter_add, heven k hk]
      simpa [Collatz.iter, Collatz.step, ho] using
        (show n ≤ 3 * shortIter k n + 1 by have := hle k hk; omega)
  exact (Nat.not_lt_of_ge (hV _ _ hval)) hdrop

/-! ## The exact alternatives for a disproof of the frozen conjecture -/

private theorem iter_pos (k n : Nat) (hn : 0 < n) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold Collatz.step
    split <;> omega

private theorem iter_mul_period (n p : Nat) (hp : Collatz.iter p n = n) (q : Nat) :
    Collatz.iter (p * q) n = n := by
  induction q with
  | zero => simp [Collatz.iter]
  | succ q ih => rw [Nat.mul_succ, iter_add, ih, hp]

/-- One finite cycle check certifies that its seed misses 1 for all time. -/
theorem cycle_misses_one (n p : Nat) (hp : 0 < p) (hret : Collatz.iter p n = n)
    (havoid : ∀ i, i < p → Collatz.iter i n ≠ 1) (k : Nat) : Collatz.iter k n ≠ 1 := by
  have hsplit := Nat.div_add_mod k p
  calc Collatz.iter k n = Collatz.iter (p * (k / p) + k % p) n :=
         congrArg (fun j => Collatz.iter j n) hsplit.symm
       _ = Collatz.iter (k % p) n := by rw [iter_add, iter_mul_period n p hret]
       _ ≠ 1 := havoid _ (Nat.mod_lt k hp)

/-- A nonrepeating orbit leaves each finite initial segment of the naturals for good. -/
private theorem no_repeat_escapes (n : Nat) (hn : 0 < n)
    (hnr : ¬ ∃ i j, i < j ∧ Collatz.iter i n = Collatz.iter j n) :
    ∀ B, ∃ K, ∀ j, K ≤ j → B < Collatz.iter j n := by
  intro B
  induction B with
  | zero => exact ⟨0, fun j _ => iter_pos j n hn⟩
  | succ B ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases h : ∃ t, Collatz.iter t n = B + 1
    · obtain ⟨t, ht⟩ := h
      refine ⟨K + t + 1, ?_⟩
      intro j hj
      have hjB := hK j (by omega)
      have hjt : Collatz.iter j n ≠ B + 1 := fun hh =>
        hnr ⟨t, j, by omega, ht.trans hh.symm⟩
      omega
    · refine ⟨K, ?_⟩
      intro j hj
      have hjB := hK j hj
      have hjt : Collatz.iter j n ≠ B + 1 := fun hh => h ⟨j, hh⟩
      omega

/-- Exact alternatives for a disproof of the frozen ordinary-step conjecture.
The cycle clause only inspects a single finite period. Escape means eventually
exceeding each bound, with a possibly different cutoff for each bound. -/
theorem neg_conjecture_iff_cycle_or_escape :
    ¬ Collatz.Conjecture ↔
      (∃ n p, 0 < n ∧ 0 < p ∧ Collatz.iter p n = n ∧
        ∀ j, j < p → Collatz.iter j n ≠ 1) ∨
      (∃ n, 0 < n ∧ ∀ B, ∃ K, ∀ j, K ≤ j → B < Collatz.iter j n) := by
  classical
  constructor
  · intro hneg
    have hbad : ∃ n, 0 < n ∧ ∀ j, Collatz.iter j n ≠ 1 := by
      apply Classical.byContradiction
      intro hnone
      apply hneg
      intro n hn
      apply Classical.byContradiction
      intro hnever
      exact hnone ⟨n, hn, fun j he => hnever ⟨j, he⟩⟩
    obtain ⟨n, hn, hnever⟩ := hbad
    by_cases hr : ∃ i j, i < j ∧ Collatz.iter i n = Collatz.iter j n
    · obtain ⟨i, j, hij, he⟩ := hr
      left
      refine ⟨Collatz.iter i n, j - i, iter_pos i n hn, by omega, ?_, ?_⟩
      · rw [← iter_add]
        have hs : i + (j - i) = j := by omega
        rw [hs, ← he]
      · intro k _
        rw [← iter_add]
        exact hnever _
    · exact Or.inr ⟨n, hn, no_repeat_escapes n hn hr⟩
  · intro halt hconj
    rcases halt with ⟨n, p, hn, hp, hret, havoid⟩ | ⟨n, hn, hesc⟩
    · obtain ⟨k, hk⟩ := hconj n hn
      exact cycle_misses_one n p hp hret havoid k hk
    · obtain ⟨k, hk⟩ := hconj n hn
      obtain ⟨K, hK⟩ := hesc 1
      have hhigh := hK (k + 3 * K) (by omega)
      rw [iter_add, hk, iter_mul_period 1 3 (by decide)] at hhigh
      omega

/-! ## Exact control cycles and sign reflection -/

/-- An ordinary, uncompressed iteration. Odd updates and halvings count separately. -/
def controlIter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (controlIter f k x)

def minusControl (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

def plusControl (a d n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else a * n + d

/-- Exact least return period, together with avoidance of 1 at every time. -/
def ControlCycle (f : Nat → Nat) (x p : Nat) : Prop :=
  0 < p ∧ controlIter f p x = x ∧
    (∀ i : Fin p, 0 < i.val → controlIter f i.val x ≠ x) ∧
    ∀ k : Nat, 1 < controlIter f k x

private theorem controlIter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    controlIter f (a + b) x = controlIter f b (controlIter f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

private theorem certifyControlCycle (f : Nat → Nat) (x p : Nat)
    (hp : 0 < p) (hret : controlIter f p x = x)
    (window : ∀ i : Fin p, 1 < controlIter f i.val x ∧
      (0 < i.val → controlIter f i.val x ≠ x)) : ControlCycle f x p := by
  refine ⟨hp, hret, fun i => (window i).2, ?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < p
    · exact (window ⟨k, h⟩).1
    · have hk : k = p + (k - p) := by omega
      rw [hk, controlIter_add, hret]
      exact ih (k - p) (by omega)

theorem minusControl_cycles :
    ControlCycle minusControl 5 5 ∧ ControlCycle minusControl 17 18 := by
  constructor <;> apply certifyControlCycle <;> decide

theorem fiveControl_cycles :
    ControlCycle (plusControl 5 1) 13 10 ∧ ControlCycle (plusControl 5 1) 17 10 := by
  constructor <;> apply certifyControlCycle <;> decide

/-- Coprimality excludes the integer cycles obtained by scaling a smaller offset. -/
theorem primitiveOffset_controls :
    (ControlCycle (plusControl 3 5) 19 8 ∧ Nat.gcd 19 5 = 1) ∧
    (ControlCycle (plusControl 3 7) 5 6 ∧ Nat.gcd 5 7 = 1) ∧
    (ControlCycle (plusControl 3 11) 13 22 ∧ Nat.gcd 13 11 = 1) ∧
    (ControlCycle (plusControl 3 13) 211 13 ∧ Nat.gcd 211 13 = 1) := by
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩⟩
  all_goals apply certifyControlCycle <;> decide

def signedControl (d n : Int) : Int :=
  if n % 2 = 0 then n / 2 else 3 * n + d

theorem signedControl_reflection (d n : Int) :
    signedControl d (-n) = -signedControl (-d) n := by
  unfold signedControl
  split <;> split <;> omega

theorem signedIter_reflection (d n : Int) (k : Nat) :
    controlIter (signedControl d) k (-n) = -controlIter (signedControl (-d)) k n := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [controlIter, ih, signedControl_reflection]

theorem negativeControl_returns :
    controlIter (signedControl 1) 2 (-1) = -1 ∧
    controlIter (signedControl 1) 5 (-5) = -5 ∧
    controlIter (signedControl 1) 18 (-17) = -17 := by decide

/-! ## Lifting compatible residues to an ordinary natural -/

/-- The least residue on a deeper binary cylinder reduces to the earlier one. -/
def CompatibleResidues (r : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → r j % 2^i = r i

private theorem boundedSequence_attainsMax (r : Nat → Nat) (B : Nat)
    (hb : ∀ j, r j ≤ B) : ∃ i, ∀ j, r j ≤ r i := by
  induction B with
  | zero => exact ⟨0, fun j => Nat.le_trans (hb j) (Nat.zero_le _)⟩
  | succ B ih =>
    classical
    by_cases h : ∃ i, r i = B+1
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j => hi ▸ hb j⟩
    · apply ih
      intro j
      have hj := hb j
      have hn : r j ≠ B+1 := fun e => h ⟨j, e⟩
      omega

/-- A compatible tower has an ordinary natural representative exactly when its
least nonnegative representatives stay bounded in the ordinary ordering. -/
theorem naturalLift_iff_bounded (r : Nat → Nat) (hc : CompatibleResidues r) :
    (∃ n : Nat, ∀ i, n % 2^i = r i) ↔ ∃ B, ∀ i, r i ≤ B := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i => hn i ▸ Nat.mod_le _ _⟩
  · rintro ⟨B, hb⟩
    obtain ⟨s, hs⟩ := boundedSequence_attainsMax r B hb
    refine ⟨r s, fun i => ?_⟩
    have hmono (a b : Nat) (h : a ≤ b) : r a ≤ r b := by
      rw [← hc a b h]
      apply Nat.mod_le
    rcases Nat.le_total i s with h | h
    · exact hc i s h
    · have he : r s = r i := Nat.le_antisymm (hmono s i h) (hs i)
      rw [he]
      exact hc i i (Nat.le_refl i)

/-- Every finite all-ones congruence has positive solutions. Their common lift
is the 2-adic integer -1, which has no natural-number representative. -/
theorem noNatural_allOnesLift :
    ¬ ∃ n : Nat, ∀ m, n % 2^m = 2^m - 1 := by
  rintro ⟨n, hn⟩
  have h := hn (n+2)
  have hlarge : n+2 < 2^(n+2) := Nat.lt_two_pow_self
  have hle := Nat.mod_le n (2^(n+2))
  omega

/-! ## Rational periodic points and their finite parity observations -/

/-- Numerator update for x/q with q fixed and odd. -/
def ghostStep (q x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + q) / 2

/-- Read the bits chronologically, checking every branch and the final numerator. -/
def ghostTrace (q : Nat) : List Bool → Nat → Nat → Prop
  | [], x, y => x = y
  | b :: t, x, y => x % 2 = b.toNat ∧ ghostTrace q t (ghostStep q x) y

def ghostMul : List Bool → Nat
  | [] => 1
  | false :: t => ghostMul t
  | true :: t => 3 * ghostMul t

def ghostSum : List Bool → Nat
  | [] => 0
  | false :: t => 2 * ghostSum t
  | true :: t => ghostMul t + 2 * ghostSum t

private theorem ghostMul_odd (w : List Bool) : ghostMul w % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => exact ih
    | true =>
      change (3 * ghostMul t) % 2 = 1
      omega

/-- The affine equation forces all prescribed branches, including their parities. -/
theorem ghostTrace_of_equation (w : List Bool) (q x y : Nat) (hq : q % 2 = 1)
    (heq : 2 ^ w.length * y = ghostMul w * x + ghostSum w * q) :
    ghostTrace q w x y := by
  induction w generalizing x with
  | nil => simpa [ghostTrace, ghostMul, ghostSum] using heq.symm
  | cons b t ih =>
    have ht := ghostMul_odd t
    cases b with
    | false =>
      simp only [List.length_cons, Nat.pow_succ, ghostSum, ghostMul] at heq
      have hmod := congrArg (· % 2) heq
      have hx : x % 2 = 0 := by
        simpa [Nat.mul_mod, Nat.add_mod, ht] using hmod.symm
      refine ⟨hx, ih _ ?_⟩
      simp only [ghostStep, hx, ite_true]
      have hx' : 2 * (x / 2) = x := by omega
      grind
    | true =>
      simp only [List.length_cons, Nat.pow_succ, ghostSum, ghostMul] at heq
      have hmod := congrArg (· % 2) heq
      have hx : x % 2 = 1 := by
        simp [Nat.mul_mod, Nat.add_mod, ht, hq] at hmod
        omega
      refine ⟨hx, ih _ ?_⟩
      simp only [ghostStep, hx, Nat.reduceEqDiff, ite_false]
      have hx' : 2 * ((3*x+q)/2) = 3*x+q := by omega
      grind

theorem ghostMul_eq (w : List Bool) : ghostMul w = 3 ^ w.count true := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp [ghostMul, Nat.pow_succ, ih, Nat.mul_comm]

/-- A contracting word yields a periodic rational with the cycle-equation denominator. -/
theorem ghostCycle_of_word (w : List Bool) (h : 3 ^ w.count true < 2 ^ w.length) :
    let q := 2 ^ w.length - 3 ^ w.count true
    q % 2 = 1 ∧ ghostTrace q w (ghostSum w) (ghostSum w) := by
  rw [← ghostMul_eq] at h ⊢
  dsimp only
  have heven : 2 ^ w.length % 2 = 0 := by
    cases w with
    | nil => simp [ghostMul] at h
    | cons _ _ => simp [Nat.pow_succ]
  have hodd := ghostMul_odd w
  have hq : (2 ^ w.length - ghostMul w) % 2 = 1 := by omega
  refine ⟨hq, ghostTrace_of_equation _ _ _ _ hq ?_⟩
  have hsplit : 2 ^ w.length = ghostMul w + (2 ^ w.length - ghostMul w) := by omega
  calc
    _ = (ghostMul w + (2 ^ w.length - ghostMul w)) * ghostSum w := congrArg (· * ghostSum w) hsplit
    _ = _ := by simp [Nat.add_mul, Nat.mul_comm]

/-- Every feasible pair of counts has a positive periodic rational with the exact
(unreduced) denominator. The trace also checks its prescribed length and odd count. -/
theorem ghostForCounts (S k : Nat) (hk : 0 < k) (h : 3^k < 2^S) :
    ∃ (w : List Bool) (p : Nat), w.length = S ∧ w.count true = k ∧
      0 < p ∧ (2^S - 3^k) % 2 = 1 ∧ ghostTrace (2^S - 3^k) w p p := by
  have hkS : k ≤ S := by
    apply Nat.le_of_not_gt
    intro hb
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show S ≤ k by omega)
    have h₂ := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
    omega
  let t := List.replicate (k-1) true ++ List.replicate (S-k) false
  let w := true :: t
  have hl : w.length = S := by simp [w, t]; omega
  have hc : w.count true = k := by simp [w, t, List.count_replicate]; omega
  have hpos : 0 < ghostSum w := by
    have hm : 0 < ghostMul t := ghostMul_eq t ▸ Nat.pow_pos (by decide)
    change 0 < ghostMul t + 2 * ghostSum t
    omega
  have htrue := ghostCycle_of_word w (by simpa only [hl, hc] using h)
  dsimp only at htrue
  rw [hl, hc] at htrue
  exact ⟨w, ghostSum w, hl, hc, hpos, htrue⟩

private theorem ghostEvens (n : Nat) :
    ghostMul (List.replicate n false) = 1 ∧ ghostSum (List.replicate n false) = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [List.replicate_succ, ghostMul, ghostSum, ih]

private theorem ghostPad (w : List Bool) (n : Nat) :
    ghostMul (w ++ List.replicate n false) = ghostMul w ∧
    ghostSum (w ++ List.replicate n false) = ghostSum w := by
  induction w with
  | nil => exact ghostEvens n
  | cons b _ ih => cases b <;> simp [ghostMul, ghostSum, ih]

private theorem ghostSum_append_true_pos (w : List Bool) : 0 < ghostSum (w ++ [true]) := by
  induction w with
  | nil => decide
  | cons b t ih => cases b <;> simp only [List.cons_append, ghostSum] <;> omega

/-- Every finite parity prefix occurs on a periodic positive proper fraction p/q. -/
theorem ghostEveryPrefix (u : List Bool) :
    ∃ (v : List Bool) (p q : Nat), 0 < p ∧ p < q ∧ q % 2 = 1 ∧ ghostTrace q (u ++ v) p p := by
  let w := u ++ [true]
  let n := ghostMul w + ghostSum w
  let z := List.replicate n false
  have hlen : 2 ^ n ≤ 2 ^ (w ++ z).length := by
    simp only [z, List.length_append, List.length_replicate, Nat.pow_add]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hg : ghostMul w + ghostSum w < 2 ^ (w ++ z).length :=
    Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := n)) hlen
  have ⟨hm, hs⟩ := ghostPad w n
  change ghostMul (w ++ z) = ghostMul w at hm
  change ghostSum (w ++ z) = ghostSum w at hs
  have h : 3 ^ (w ++ z).count true < 2 ^ (w ++ z).length := by rw [← ghostMul_eq, hm]; omega
  have hc := ghostCycle_of_word (w ++ z) h
  dsimp only at hc
  rw [← ghostMul_eq, hm, hs] at hc
  refine ⟨[true] ++ z, ghostSum w, 2 ^ (w ++ z).length - ghostMul w,
    ghostSum_append_true_pos _, by omega, hc.1, ?_⟩
  simpa [w, List.append_assoc] using hc.2

private theorem ghostEquation_of_trace {w : List Bool} {q x y : Nat} (hq : q % 2 = 1)
    (h : ghostTrace q w x y) : 2 ^ w.length * y = ghostMul w * x + ghostSum w * q := by
  induction w generalizing x with
  | nil => simpa [ghostTrace, ghostMul, ghostSum] using h.symm
  | cons b w ih =>
    have he := ih h.2
    have hp := h.1
    cases b with
    | false =>
      change x % 2 = 0 at hp
      simp [ghostStep, hp] at he
      have ht : 2 * (x / 2) = x := by omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      grind
    | true =>
      change x % 2 = 1 at hp
      simp [ghostStep, hp] at he
      have ht : 2 * ((3 * x + q) / 2) = 3 * x + q := by omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      grind

private theorem ghostNaturalTrace (m r : Nat) :
    ∃ w y, w.length = m ∧ ghostTrace 1 w r y := by
  induction m generalizing r with
  | zero => exact ⟨[], r, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨w, y, hl, ht⟩ := ih (ghostStep 1 r)
    by_cases h : r % 2 = 0
    · exact ⟨false :: w, y, by simp [hl], h, ht⟩
    · exact ⟨true :: w, y, by simp [hl], by change r % 2 = 1; omega, ht⟩

private theorem ghostTrace_prefix {u v : List Bool} {q x y : Nat} (ht : ghostTrace q (u ++ v) x y) :
    ∃ t, ghostTrace q u x t := by
  induction u generalizing x with
  | nil => exact ⟨x, rfl⟩
  | cons b u ih =>
    obtain ⟨t, h⟩ := ih ht.2
    exact ⟨t, ht.1, h⟩

/-- Each dyadic residue contains a periodic positive proper fraction with a nonempty period. -/
theorem ghostEveryResidue (m r : Nat) :
    ∃ (w : List Bool) (p q : Nat), w ≠ [] ∧ 0 < p ∧ p < q ∧ q % 2 = 1 ∧
      p % 2 ^ m = (q * r) % 2 ^ m ∧ ghostTrace q w p p := by
  obtain ⟨u, y, hl, hu⟩ := ghostNaturalTrace m r
  obtain ⟨v, p, q, hp, hpq, hq, hper⟩ := ghostEveryPrefix (u ++ [false])
  refine ⟨(u ++ [false]) ++ v, p, q, by simp, hp, hpq, hq, ?_, hper⟩
  rw [List.append_assoc] at hper
  obtain ⟨t, ht⟩ := ghostTrace_prefix hper
  have he := ghostEquation_of_trace hq ht
  have hf := ghostEquation_of_trace (q := 1) (by decide) hu
  rw [hl] at he hf
  let d := 2 ^ m
  let a := ghostMul u
  have hc : d.gcd a = 1 := by
    change (2 ^ m).gcd (ghostMul u) = 1
    rw [ghostMul_eq]
    exact (Nat.Coprime.pow m _ (by decide : Nat.Coprime 2 3)).gcd_eq_one
  have he' := congrArg (fun n : Nat => (n : Int)) he
  have hf' := congrArg (fun n : Nat => (n : Int)) hf
  simp only [Int.natCast_add, Int.natCast_mul, Nat.mul_one] at he' hf'
  have hd : (d : Int) ∣ (a : Int) * ((p : Int) - ↑(q*r)) := by
    refine ⟨(t : Int) - (q : Int) * y, ?_⟩
    dsimp [a, d]
    push_cast
    grind
  have hh := Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
  rw [Int.gcd_natCast_natCast, hc] at hh
  simp only [Int.natCast_one, Int.one_mul] at hh
  exact Int.natCast_inj.mp (by
    simp only [Int.natCast_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hh))

/-- For a contracting word, cancellation of the entire cycle denominator is exactly
what turns its rational fixed point into a natural fixed point. -/
theorem integralCycle_iff_dvd (w : List Bool) (h : ghostMul w < 2 ^ w.length) :
    (∃ x, ghostTrace 1 w x x) ↔ (2 ^ w.length - ghostMul w) ∣ ghostSum w := by
  let d := 2 ^ w.length - ghostMul w
  have hs : 2 ^ w.length = ghostMul w + d := by dsimp [d]; omega
  constructor
  · rintro ⟨x, hx⟩
    have he := ghostEquation_of_trace (by decide) hx
    refine ⟨x, ?_⟩
    change ghostSum w = d * x
    rw [hs, Nat.add_mul, Nat.mul_one] at he
    omega
  · rintro ⟨x, hx⟩
    change ghostSum w = d * x at hx
    refine ⟨x, ghostTrace_of_equation w 1 x x (by decide) ?_⟩
    rw [hs, Nat.add_mul, hx, Nat.mul_one]

/-- A 31-step ghost simultaneously close to 5 in ordinary, 2-adic and 3-adic size. -/
theorem ghostNearFive :
    let p : Nat := 8800274323
    let q : Nat := 1760063159
    let w := "1000101011101111001011111110000".toList.map (· == '1')
    Nat.gcd p q = 1 ∧ q % 2 = 1 ∧ 5*q - p = 2^9 * 3^4 ∧
      p < 5*q ∧ 40000*(5*q-p) < q ∧ p % 512 = (5*q) % 512 ∧
      p % 81 = (5*q) % 81 ∧ ghostTrace q w p p := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  repeat' constructor

/-! ## Convergent positive integers with prescribed initial behavior -/

theorem returningClimb_divisibility (t : Nat) : 3 ^ (t + 1) ∣ 2 ^ (3 ^ t) + 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    let b := 2 ^ (3 ^ t)
    have h3 : 3 ∣ b + 1 := Nat.dvd_trans
      (show 3 ∣ 3 ^ (t + 1) from Nat.pow_succ 3 t ▸ Nat.dvd_mul_left 3 (3 ^ t)) ih
    obtain ⟨s, hs⟩ := h3
    cases s with
    | zero => simp at hs
    | succ s =>
      have hb : b = 3 * s + 2 := by omega
      obtain ⟨q, hq⟩ := ih
      change b + 1 = 3 ^ (t + 1) * q at hq
      refine ⟨q * (3 * s ^ 2 + 3 * s + 1), ?_⟩
      calc
        2 ^ (3 ^ (t + 1)) + 1 = b ^ 3 + 1 := by rw [Nat.pow_succ 3 t, Nat.pow_mul]
        _ = 3 * (b + 1) * (3 * s ^ 2 + 3 * s + 1) := by rw [hb]; grind
        _ = 3 ^ (t + 1 + 1) * (q * (3 * s ^ 2 + 3 * s + 1)) := by
          rw [hq, Nat.pow_succ 3 (t + 1)]
          ac_rfl

/-- The start of a returning block of t+1 consecutive odd steps. -/
def returningClimbSeed (t : Nat) : Nat :=
  2 ^ (t + 1) * ((2 ^ (3 ^ t) + 1) / 3 ^ (t + 1)) - 1

private theorem shortIter_add_returning (a b n : Nat) :
    shortIter (a + b) n = shortIter b (shortIter a n) := by
  induction a generalizing n with
  | zero => simp [shortIter]
  | succ a ih => simp [Nat.succ_add, shortIter, ih]

private theorem shortIter_power_two (h : Nat) : shortIter h (2 ^ h) = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [shortIter, Nat.pow_succ, shortStep] using ih

theorem returningClimb_certificate (t : Nat) :
    (∀ k, k < t + 1 → shortIter k (returningClimbSeed t) <
                        shortIter (k + 1) (returningClimbSeed t)) ∧
    shortIter (t + 1) (returningClimbSeed t) = 2 ^ (3 ^ t) ∧
    shortIter (t + 1 + 3 ^ t) (returningClimbSeed t) = 1 ∧
    ∃ j, Collatz.iter j (returningClimbSeed t) = 1 := by
  let a := (2 ^ (3 ^ t) + 1) / 3 ^ (t + 1)
  have hq : 3 ^ (t + 1) * a = 2 ^ (3 ^ t) + 1 :=
    Nat.mul_div_cancel' (returningClimb_divisibility t)
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hq
    simp at hq
  have hpower : shortIter (t + 1) (returningClimbSeed t) = 2 ^ (3 ^ t) := by
    change shortIter (t + 1) (2 ^ (t + 1) * a - 1) = _
    rw [allOdd_formula (t + 1) (t + 1) a ha (Nat.le_refl _)]
    simp [hq]
  have hone : shortIter (t + 1 + 3 ^ t) (returningClimbSeed t) = 1 := by
    rw [shortIter_add_returning, hpower, shortIter_power_two]
  obtain ⟨j, _, _, hj⟩ := shortIter_realized (t + 1 + 3 ^ t) (returningClimbSeed t)
  exact ⟨fun k hk => allOdd_strict _ k a ha hk, hpower, hone, j, hj.symm.trans hone⟩

private theorem unit_lift_period (t : Nat) :
    ∃ E s, 2 ^ E = 1 + 3 ^ (t + 1) * s ∧ s % 3 = 1 := by
  induction t with
  | zero => exact ⟨2, 1, by decide, by decide⟩
  | succ t ih =>
    obtain ⟨E, s, he, hs⟩ := ih
    let v := 3 ^ t * s
    have hb : 2 ^ E = 1 + 3 * v := by simpa [v, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using he
    refine ⟨E * 3, s * (1 + 3 * v + 3 * v ^ 2), ?_, ?_⟩
    · rw [Nat.pow_mul, hb, Nat.pow_succ 3 (t + 1), Nat.pow_succ 3 t]
      dsimp [v]
      grind
    · simp [Nat.mul_mod, Nat.add_mod, hs]

/-- Every unit residue modulo a power of 3 occurs at arbitrarily late powers of 2. -/
private theorem power_two_unit_lifts (t C L : Nat) (hC : C % 3 ≠ 0) :
    ∃ j q, L ≤ j ∧ 2 ^ j = C + 3 ^ (t + 1) * q := by
  induction t with
  | zero =>
    let A := C + L + 1
    have hf : 4 ^ A % 3 = 1 := by
      induction A with
      | zero => decide
      | succ i ih => simpa [Nat.pow_succ, Nat.mul_mod] using ih
    have hl : C ≤ 2 ^ (2 * A) := Nat.le_trans (by dsimp [A]; omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := 2 * A)))
    have he : 2 ^ (2 * A) % 3 = 1 := by rw [Nat.pow_mul]; exact hf
    by_cases hc1 : C % 3 = 1
    · refine ⟨2 * A, (2 ^ (2 * A) - C) / 3, by dsimp [A]; omega, ?_⟩
      change 2 ^ (2 * A) = C + 3 * _
      omega
    · refine ⟨2 * A + 1, (2 ^ (2 * A + 1) - C) / 3, by dsimp [A]; omega, ?_⟩
      change 2 ^ (2 * A + 1) = C + 3 * _
      rw [Nat.pow_succ]
      omega
  | succ t ih =>
    obtain ⟨j, q, hj, he⟩ := ih
    obtain ⟨E, s, hE, hs⟩ := unit_lift_period t
    let M := 3 ^ (t + 1)
    let u := 2 ^ j * s
    let v := 2 ^ (j + E) * s
    have h₀ : 2 ^ j = C + M * q := he
    have h₁ : 2 ^ (j + E) = C + M * (q + u) := by
      rw [Nat.pow_add, hE]
      change 2 ^ j * (1 + M * s) = C + M * (q + 2 ^ j * s)
      grind
    have h₂ : 2 ^ (j + E + E) = C + M * (q + u + v) := by
      rw [Nat.pow_add 2 (j + E) E, hE]
      change 2 ^ (j + E) * (1 + M * s) = C + M * (q + u + 2 ^ (j + E) * s)
      grind
    have hM : M % 3 = 0 := by simp [M, Nat.pow_succ]
    have hu : u % 3 = C % 3 := by simp [u, h₀, Nat.mul_mod, Nat.add_mod, hs, hM]
    have hv : v % 3 = C % 3 := by simp [v, h₁, Nat.mul_mod, Nat.add_mod, hs, hM]
    have wrap (J Q : Nat) (hJ : L ≤ J) (hQ : Q % 3 = 0) (hval : 2 ^ J = C + M * Q) :
        ∃ j q, L ≤ j ∧ 2 ^ j = C + 3 ^ (t + 1 + 1) * q := by
      obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hQ
      exact ⟨J, a, hJ, by rw [hval, ha, Nat.pow_succ 3 (t+1), Nat.mul_assoc]⟩
    by_cases h0 : q % 3 = 0
    · exact wrap j q hj h0 h₀
    by_cases h1 : (q + u) % 3 = 0
    · exact wrap _ _ (by omega) h1 h₁
    apply wrap _ _ (by omega) _ h₂
    have hc : C % 3 = 1 ∨ C % 3 = 2 := by omega
    have hq : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hc with hc | hc <;> rcases hq with hq | hq <;>
      simp [Nat.add_mod, hu, hv, hc, hq] at h1 ⊢

private theorem affine_unit_cases (w : List Bool) :
    (ghostMul w = 1 ∧ ghostSum w = 0) ∨ (ghostMul w % 3 = 0 ∧ ghostSum w % 3 ≠ 0) := by
  induction w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons b t ih =>
    rcases ih with ⟨hm, hc⟩ | ⟨hm, hc⟩
    · cases b <;> simp [ghostMul, ghostSum, hm, hc]
    · right
      have h : ghostSum t % 3 = 1 ∨ ghostSum t % 3 = 2 := by omega
      cases b <;> rcases h with h | h <;>
        simp [ghostMul, ghostSum, Nat.add_mod, Nat.mul_mod, hm, h]

private theorem unitTrace_shortIter (w : List Bool) (n y : Nat) (h : ghostTrace 1 w n y) :
    shortIter w.length n = y := by
  induction w generalizing n with
  | nil => exact h
  | cons b w ih => exact ih (ghostStep 1 n) h.2

/-- Every finite parity word occurs on arbitrarily large ordinary positive starts
whose compressed orbit then reaches a power of two, and whose frozen orbit reaches 1. -/
theorem returningEveryPrefix (w : List Bool) (N : Nat) :
    ∃ n H, N < n ∧ ghostTrace 1 w n (2 ^ H) ∧ ∃ j, Collatz.iter j n = 1 := by
  let M := ghostMul w
  let C := ghostSum w
  let L := w.length + C + M * (N + 1)
  have rep : ∃ J n, L ≤ J ∧ 2 ^ J = C + M * n := by
    rcases affine_unit_cases w with ⟨hm, hc⟩ | ⟨hm, hc⟩
    · exact ⟨L, 2 ^ L, Nat.le_refl _, by simp [C, M, hc, hm]⟩
    · have hcount : w.count true ≠ 0 := by
        intro hz
        simp [ghostMul_eq, hz] at hm
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hcount
      simpa [M, ghostMul_eq, ht] using power_two_unit_lifts t C L hc
  obtain ⟨J, n, hJ, hj⟩ := rep
  have hn : N < n := by
    apply Classical.byContradiction
    intro hle
    have h := Nat.mul_le_mul_left M (show n ≤ N + 1 by omega)
    have hlarge := Nat.lt_two_pow_self (n := J)
    dsimp only [L] at hJ
    omega
  have hlen : w.length + (J - w.length) = J := by dsimp only [L] at hJ; omega
  have htrace : ghostTrace 1 w n (2 ^ (J - w.length)) := by
    apply ghostTrace_of_equation w 1 n _ (by decide)
    rw [← Nat.pow_add, hlen, hj]
    simp [C, M, Nat.add_comm]
  have hone : shortIter (w.length + (J - w.length)) n = 1 := by
    rw [shortIter_add_returning, unitTrace_shortIter w _ _ htrace, shortIter_power_two]
  obtain ⟨j, _, _, he⟩ := shortIter_realized _ n
  exact ⟨n, J - w.length, hn, htrace, j, he.symm.trans hone⟩

/-! ## Size bounds for candidate infinite parity paths -/

/-- The shifted height grows by at most 3/2 per compressed step. -/
theorem shiftedHeight_bound (t n : Nat) :
    2 ^ t * (shortIter t n + 1) ≤ 3 ^ t * (n + 1) := by
  induction t generalizing n with
  | zero => simp [shortIter]
  | succ t ih =>
    have hs : 2 * (shortStep n + 1) ≤ 3 * (n + 1) := by
      unfold shortStep
      split <;> omega
    calc
      2 ^ (t + 1) * (shortIter (t + 1) n + 1) =
          2 * (2 ^ t * (shortIter t (shortStep n) + 1)) := by
            rw [shortIter, Nat.pow_succ]; ac_rfl
      _ ≤ 2 * (3 ^ t * (shortStep n + 1)) := Nat.mul_le_mul_left _ (ih _)
      _ = 3 ^ t * (2 * (shortStep n + 1)) := by ac_rfl
      _ ≤ 3 ^ t * (3 * (n + 1)) := Nat.mul_le_mul_left _ hs
      _ = 3 ^ (t + 1) * (n + 1) := by rw [Nat.pow_succ]; ac_rfl

private theorem oddBlock_identity (L n : Nat) (ho : ∀ i, i < L → shortIter i n % 2 = 1) :
    2 ^ L * (shortIter L n + 1) = 3 ^ L * (n + 1) := by
  induction L generalizing n with
  | zero => simp [shortIter]
  | succ L ih =>
    have hodd : n % 2 = 1 := ho 0 (by omega)
    have hs : 2 * (shortStep n + 1) = 3 * (n + 1) := by
      simp [shortStep, hodd]; omega
    have h := ih (shortStep n) (fun i hi => ho (i + 1) (by omega))
    calc
      2 ^ (L + 1) * (shortIter (L + 1) n + 1) =
          2 * (2 ^ L * (shortIter L (shortStep n) + 1)) := by
            rw [shortIter, Nat.pow_succ]; ac_rfl
      _ = 3 ^ L * (2 * (shortStep n + 1)) := by rw [h]; ac_rfl
      _ = 3 ^ (L + 1) * (n + 1) := by rw [hs, Nat.pow_succ]; ac_rfl

/-- Size obstruction to realizing a specified long odd block on an ordinary natural orbit. -/
theorem oddBlock_size_bound (n t L : Nat)
    (ho : ∀ i, i < L → shortIter (t + i) n % 2 = 1) :
    2 ^ (t + L) ≤ 3 ^ t * (n + 1) := by
  have he := oddBlock_identity L (shortIter t n) (fun i hi => by
    rw [← shortIter_add_returning]; exact ho i hi)
  have hc : (2 ^ L).Coprime (3 ^ L) := Nat.Coprime.pow L L (by decide)
  have hd := hc.dvd_of_dvd_mul_left (he ▸ Nat.dvd_mul_right (2 ^ L) (shortIter L (shortIter t n) + 1))
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hd)) (shiftedHeight_bound t n)

private theorem bernoulliFourThirds (t : Nat) : (t + 3) * 3 ^ t ≤ 3 * 4 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h := Nat.mul_le_mul_right 4 ih
    rw [Nat.pow_succ 3 t, Nat.pow_succ 4 t]
    grind

theorem oddBlock_start_bound (n t L : Nat) (hL : t ≤ L)
    (ho : ∀ i, i < L → shortIter (t + i) n % 2 = 1) : t ≤ 3 * n := by
  have h := oddBlock_size_bound n t L ho
  have hpow : 4 ^ t ≤ 2 ^ (t + L) := by
    calc
      4 ^ t = 2 ^ (2 * t) := (Nat.pow_mul 2 2 t).symm
      _ ≤ 2 ^ (t + L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp := Nat.mul_le_mul_left 3 (Nat.le_trans hpow h)
  have ht := Nat.le_trans (bernoulliFourThirds t) hp
  have he : 3 * (3 ^ t * (n + 1)) = (3 * (n + 1)) * 3 ^ t := by ac_rfl
  rw [he] at ht
  have hcancel := Nat.le_of_mul_le_mul_right ht (Nat.pow_pos (by decide))
  omega

/-- Even steps cannot be confined to the times 1, 3, 9, ... on a natural orbit. -/
theorem noNatural_sparseEvenPowersThree :
    ¬ ∃ n : Nat, ∀ k, shortIter k n % 2 = 0 → ∃ i : Nat, k = 3 ^ i := by
  rintro ⟨n, hn⟩
  let j := 3 * n + 1
  let t := 3 ^ j + 1
  have hj : j < 3 ^ j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) j)
  have ho (a : Nat) (ha : a < t) : shortIter (t + a) n % 2 = 1 := by
    by_cases h : shortIter (t + a) n % 2 = 0
    · obtain ⟨i, hi⟩ := hn _ h
      by_cases hij : i ≤ j
      · have hl := Nat.pow_le_pow_right (n := 3) (by decide) hij
        dsimp [t] at hi
        omega
      · have hu := Nat.pow_le_pow_right (n := 3) (by decide) (show j + 1 ≤ i by omega)
        rw [Nat.pow_succ 3 j] at hu
        have hbase : 1 < 3 ^ j := Nat.lt_of_le_of_lt (by dsimp [j]; omega) hj
        change 3 ^ j + 1 + a = 3 ^ i at hi
        change a < 3 ^ j + 1 at ha
        omega
    · omega
  have hh := oddBlock_start_bound n t t (Nat.le_refl _) ho
  dsimp [t, j] at hh
  dsimp [j] at hj
  omega

end Collatz.Wave1.AdversarialBarriers

open Collatz.Wave1.AdversarialBarriers

#print axioms shortStep_eq_iter
#print axioms shortIter_realized
#print axioms allOdd_formula
#print axioms allOdd_strict
#print axioms fixedModulus_climb
#print axioms no_bounded_residueMonotone_descent
#print axioms no_bounded_monotone_descent
#print axioms no_bounded_ordinary_descent
#print axioms cycle_misses_one
#print axioms neg_conjecture_iff_cycle_or_escape
#print axioms minusControl_cycles
#print axioms fiveControl_cycles
#print axioms primitiveOffset_controls
#print axioms signedControl_reflection
#print axioms signedIter_reflection
#print axioms negativeControl_returns
#print axioms naturalLift_iff_bounded
#print axioms noNatural_allOnesLift
#print axioms ghostTrace_of_equation
#print axioms ghostMul_eq
#print axioms ghostCycle_of_word
#print axioms ghostForCounts
#print axioms ghostEveryPrefix
#print axioms ghostEveryResidue
#print axioms integralCycle_iff_dvd
#print axioms ghostNearFive
#print axioms returningClimb_divisibility
#print axioms returningClimb_certificate
#print axioms returningEveryPrefix
#print axioms shiftedHeight_bound
#print axioms oddBlock_size_bound
#print axioms oddBlock_start_bound
#print axioms noNatural_sparseEvenPowersThree
