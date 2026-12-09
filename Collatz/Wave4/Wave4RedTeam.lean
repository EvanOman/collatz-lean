import Mathlib.Tactic
import Collatz.Wave1.AdversarialBarriers
import Collatz.Wave2.EscapeObstruction
import Collatz.Wave3.TwoSidedCycles
import Collatz.Wave3.Wave3RedTeam

namespace Collatz.Wave4.RedTeam.Rewriting

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave3.RedTeam.Rewriting (F2Step)

local notation "F" => (bin 0)
local notation "T" => (bin 1)
local notation "Z" => (ter 0)
local notation "O" => (ter 1)
local notation "D" => (ter 2)

private theorem swapAt (p s : Word) (i j) :
    Convert (p ++ ter j :: bin i :: s) (p ++ bin (lowBit i j) :: ter (carry i j) :: s) := by
  induction p with
  | nil => exact .swap i j s
  | cons d _ ih => exact .outer d ih

private theorem f2At (p s : Word) :
    F2Step (p ++ D :: F :: s) (p ++ F :: O :: s) := by
  induction p with
  | nil => exact .swap s
  | cons d _ ih => exact .outer d ih

private theorem leadAt (p : Word) (j) : Convert (p ++ [ter j]) (p ++ lead j) := by
  induction p with
  | nil => exact .leading j
  | cons d _ ih => exact .outer d ih

/-- Higher-digit prefixes (stored low-first) at the seven signed odd steps of
the canonical binary-normalized loop through 17. -/
def minus17OddContexts : List Word :=
  [[F,F,F], [F,F,T], [F,T,F,F], [T,T,F,T], [F,F,T,F], [F,T,T,T], [T,F,T,T,F]]

/-- A relative ranking of f2 against the nine conversions and the even
boundary must violate the minus odd boundary at one of seven concrete words.
The target may be any preorder, without a well-foundedness assumption. -/
theorem minus17_boundary_obstruction {α : Type*} [Preorder α] (rank : Word → α)
    (cw : ∀ {u v}, Convert u v → rank v ≤ rank u)
    (ew : ∀ w, rank w ≤ rank (F :: w))
    (fs : ∀ {u v}, F2Step u v → rank v < rank u) :
    ¬ ∀ w ∈ minus17OddContexts, rank (O :: w) ≤ rank (T :: w) := by
  intro ow
  apply lt_irrefl (rank [T,F,F,F])
  calc
    rank [T,F,F,F] ≤ rank [F,T,F,F,F] := ew [T,F,F,F]
    _ ≤ rank [F,F,T,F,F,F] := ew [F,T,F,F,F]
    _ ≤ rank [F,F,F,T,F,F,F] := ew [F,F,T,F,F,F]
    _ ≤ rank [F,F,F,T,F,O] := cw (leadAt [F,F,F,T,F] 1)
    _ < rank [F,F,F,T,D,F] := fs (f2At [F,F,F,T] [])
    _ ≤ rank [F,F,F,D,T,F] := cw (swapAt [F,F,F] [F] 1 2)
    _ ≤ rank [F,F,O,T,T,F] := cw (swapAt [F,F] [T,F] 1 1)
    _ < rank [F,D,F,T,T,F] := fs (f2At [F] [T,T,F])
    _ ≤ rank [O,T,F,T,T,F] := cw (swapAt [] [F,T,T,F] 1 1)
    _ ≤ rank [T,T,F,T,T,F] := ow [T,F,T,T,F] (by decide)
    _ ≤ rank [T,T,F,T,D] := cw (leadAt [T,T,F,T] 2)
    _ ≤ rank [T,T,F,D,T] := cw (swapAt [T,T,F] [] 1 2)
    _ ≤ rank [T,T,O,T,T] := cw (swapAt [T,T] [T] 1 1)
    _ ≤ rank [T,Z,T,T,T] := cw (swapAt [T] [T,T] 1 0)
    _ ≤ rank [O,F,T,T,T] := cw (swapAt [] [T,T,T] 0 1)
    _ ≤ rank [T,F,T,T,T] := ow [F,T,T,T] (by decide)
    _ ≤ rank [T,F,T,T,Z] := cw (leadAt [T,F,T,T] 0)
    _ ≤ rank [T,F,T,O,F] := cw (swapAt [T,F,T] [] 0 1)
    _ ≤ rank [T,F,Z,T,F] := cw (swapAt [T,F] [F] 1 0)
    _ ≤ rank [T,Z,F,T,F] := cw (swapAt [T] [T,F] 0 0)
    _ ≤ rank [O,F,F,T,F] := cw (swapAt [] [F,T,F] 0 1)
    _ ≤ rank [T,F,F,T,F] := ow [F,F,T,F] (by decide)
    _ ≤ rank [F,T,F,F,T,F] := ew [T,F,F,T,F]
    _ ≤ rank [F,T,F,F,D] := cw (leadAt [F,T,F,F] 2)
    _ ≤ rank [F,T,F,O,T] := cw (swapAt [F,T,F] [] 1 1)
    _ < rank [F,T,D,F,T] := fs (f2At [F,T] [T])
    _ ≤ rank [F,D,T,F,T] := cw (swapAt [F] [F,T] 1 2)
    _ ≤ rank [O,T,T,F,T] := cw (swapAt [] [T,F,T] 1 1)
    _ ≤ rank [T,T,T,F,T] := ow [T,T,F,T] (by decide)
    _ ≤ rank [T,T,T,F,Z] := cw (leadAt [T,T,T,F] 0)
    _ ≤ rank [T,T,T,Z,F] := cw (swapAt [T,T,T] [] 0 0)
    _ ≤ rank [T,T,O,F,F] := cw (swapAt [T,T] [F] 0 1)
    _ ≤ rank [T,Z,T,F,F] := cw (swapAt [T] [F,F] 1 0)
    _ ≤ rank [O,F,T,F,F] := cw (swapAt [] [T,F,F] 0 1)
    _ ≤ rank [T,F,T,F,F] := ow [F,T,F,F] (by decide)
    _ ≤ rank [T,F,T,O] := cw (leadAt [T,F,T] 1)
    _ ≤ rank [T,F,Z,T] := cw (swapAt [T,F] [] 1 0)
    _ ≤ rank [T,Z,F,T] := cw (swapAt [T] [T] 0 0)
    _ ≤ rank [O,F,F,T] := cw (swapAt [] [F,T] 0 1)
    _ ≤ rank [T,F,F,T] := ow [F,F,T] (by decide)
    _ ≤ rank [T,F,F,Z] := cw (leadAt [T,F,F] 0)
    _ ≤ rank [T,F,Z,F] := cw (swapAt [T,F] [] 0 0)
    _ ≤ rank [T,Z,F,F] := cw (swapAt [T] [F] 0 0)
    _ ≤ rank [O,F,F,F] := cw (swapAt [] [F,F] 0 1)
    _ ≤ rank [T,F,F,F] := ow [F,F,F] (by decide)

/-- The commuting mixed-radix blocks have the common normalized digit value
1/5, since binary 0011 = (16−1)/5 and ternary 0121 = (81−1)/5. -/
private def A : Word := [O,D,O,Z]
private def B : Word := [T,T,F,F]

private theorem sw01 (p s : Word) : Convert (p ++ O :: F :: s) (p ++ T :: Z :: s) :=
  swapAt p s 0 1

private theorem sw10 (p s : Word) : Convert (p ++ Z :: T :: s) (p ++ T :: O :: s) :=
  swapAt p s 1 0

private theorem sw11 (p s : Word) : Convert (p ++ O :: T :: s) (p ++ F :: D :: s) :=
  swapAt p s 1 1

/-- Move one four-digit ternary block through one four-digit binary block.
The following sixteen swaps include exactly four marked f2 steps. -/
private theorem tile (rank : Word → Nat)
    (cw : ∀ {u v}, Convert u v → rank v ≤ rank u)
    (fs : ∀ {u v}, F2Step u v → rank v < rank u) (p s : Word) :
    rank (p ++ B ++ A ++ s) + 4 ≤ rank (p ++ A ++ B ++ s) := by
  have h0 : rank (p ++ [O,D,O,T,O,T,F,F] ++ s) ≤ rank (p ++ [O,D,O,Z,T,T,F,F] ++ s) := by
    simpa [List.append_assoc] using cw (sw10 (p ++ [O,D,O]) ([T,F,F] ++ s))
  have h1 : rank (p ++ [O,D,O,T,F,D,F,F] ++ s) ≤ rank (p ++ [O,D,O,T,O,T,F,F] ++ s) := by
    simpa [List.append_assoc] using cw (sw11 (p ++ [O,D,O,T]) ([F,F] ++ s))
  have h2 : rank (p ++ [O,D,O,T,F,F,O,F] ++ s) < rank (p ++ [O,D,O,T,F,D,F,F] ++ s) := by
    simpa [List.append_assoc] using fs (f2At (p ++ [O,D,O,T,F]) ([F] ++ s))
  have h3 : rank (p ++ [O,D,O,T,F,F,T,Z] ++ s) ≤ rank (p ++ [O,D,O,T,F,F,O,F] ++ s) := by
    simpa [List.append_assoc] using cw (sw01 (p ++ [O,D,O,T,F,F]) s)
  have h4 : rank (p ++ [O,D,F,D,F,F,T,Z] ++ s) ≤ rank (p ++ [O,D,O,T,F,F,T,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw11 (p ++ [O,D]) ([F,F,T,Z] ++ s))
  have h5 : rank (p ++ [O,D,F,F,O,F,T,Z] ++ s) < rank (p ++ [O,D,F,D,F,F,T,Z] ++ s) := by
    simpa [List.append_assoc] using fs (f2At (p ++ [O,D,F]) ([F,T,Z] ++ s))
  have h6 : rank (p ++ [O,D,F,F,T,Z,T,Z] ++ s) ≤ rank (p ++ [O,D,F,F,O,F,T,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw01 (p ++ [O,D,F,F]) ([T,Z] ++ s))
  have h7 : rank (p ++ [O,F,O,F,T,Z,T,Z] ++ s) < rank (p ++ [O,D,F,F,T,Z,T,Z] ++ s) := by
    simpa [List.append_assoc] using fs (f2At (p ++ [O]) ([F,T,Z,T,Z] ++ s))
  have h8 : rank (p ++ [O,F,T,Z,T,Z,T,Z] ++ s) ≤ rank (p ++ [O,F,O,F,T,Z,T,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw01 (p ++ [O,F]) ([T,Z,T,Z] ++ s))
  have h9 : rank (p ++ [T,Z,T,Z,T,Z,T,Z] ++ s) ≤ rank (p ++ [O,F,T,Z,T,Z,T,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw01 p ([T,Z,T,Z,T,Z] ++ s))
  have h10 : rank (p ++ [T,Z,T,Z,T,T,O,Z] ++ s) ≤ rank (p ++ [T,Z,T,Z,T,Z,T,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw10 (p ++ [T,Z,T,Z,T]) ([Z] ++ s))
  have h11 : rank (p ++ [T,Z,T,T,O,T,O,Z] ++ s) ≤ rank (p ++ [T,Z,T,Z,T,T,O,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw10 (p ++ [T,Z,T]) ([T,O,Z] ++ s))
  have h12 : rank (p ++ [T,T,O,T,O,T,O,Z] ++ s) ≤ rank (p ++ [T,Z,T,T,O,T,O,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw10 (p ++ [T]) ([T,O,T,O,Z] ++ s))
  have h13 : rank (p ++ [T,T,O,T,F,D,O,Z] ++ s) ≤ rank (p ++ [T,T,O,T,O,T,O,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw11 (p ++ [T,T,O,T]) ([O,Z] ++ s))
  have h14 : rank (p ++ [T,T,F,D,F,D,O,Z] ++ s) ≤ rank (p ++ [T,T,O,T,F,D,O,Z] ++ s) := by
    simpa [List.append_assoc] using cw (sw11 (p ++ [T,T]) ([F,D,O,Z] ++ s))
  have h15 : rank (p ++ [T,T,F,F,O,D,O,Z] ++ s) < rank (p ++ [T,T,F,D,F,D,O,Z] ++ s) := by
    simpa [List.append_assoc] using fs (f2At (p ++ [T,T,F]) ([D,O,Z] ++ s))
  simp only [A, B, List.append_assoc, List.cons_append, List.nil_append] at *
  omega

/-- Concatenate n identical blocks. -/
def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ copies w n

private theorem copies_length (w : Word) (n : Nat) : (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

/-- Four f2 steps per crossing of two four-letter blocks, in all outer contexts. -/
theorem f2_quadratic_grid (rank : Word → Nat)
    (cw : ∀ {u v}, Convert u v → rank v ≤ rank u)
    (fs : ∀ {u v}, F2Step u v → rank v < rank u) (m n : Nat) :
    rank (copies [T,T,F,F] n ++ copies [O,D,O,Z] m) + 4 * m * n ≤
      rank (copies [O,D,O,Z] m ++ copies [T,T,F,F] n) := by
  have row (n : Nat) (p s : Word) :
      rank (p ++ copies B n ++ A ++ s) + 4*n ≤ rank (p ++ A ++ copies B n ++ s) := by
    induction n generalizing p s with
    | zero => simp [copies]
    | succ n ih =>
      have h₁ := tile rank cw fs p (copies B n ++ s)
      have h₂ := ih (p ++ B) s
      simp only [copies, List.append_assoc, Nat.mul_succ] at h₁ h₂ ⊢
      omega
  have grid (m : Nat) (p s : Word) :
      rank (p ++ copies B n ++ copies A m ++ s) + 4*m*n ≤
        rank (p ++ copies A m ++ copies B n ++ s) := by
    induction m generalizing p s with
    | zero => simp [copies]
    | succ m ih =>
      have h₁ := ih (p ++ A) s
      have h₂ := row n p (copies A m ++ s)
      simp only [copies, List.append_assoc, Nat.mul_succ, Nat.add_mul] at h₁ h₂ ⊢
      omega
  simpa [A,B] using grid m [] []

/-- Rules out all linearly bounded natural scores, including arbitrary
finite-state additive scores with finite transition costs. -/
theorem no_linear_f2_rank (rank : Word → Nat)
    (cw : ∀ {u v}, Convert u v → rank v ≤ rank u)
    (fs : ∀ {u v}, F2Step u v → rank v < rank u) :
    ¬ ∃ C D₀ : Nat, ∀ w, rank w ≤ C*w.length + D₀ := by
  rintro ⟨C, D₀, bound⟩
  let n := 8*C+D₀+1
  have h := f2_quadratic_grid rank cw fs n n
  have b := bound (copies [O,D,O,Z] n ++ copies [T,T,F,F] n)
  simp only [List.length_append, copies_length, List.length_cons, List.length_nil] at b
  have hn : n = 8*C+D₀+1 := rfl
  nlinarith

/-- A scalar interpretation may use arbitrary unary digit maps. -/
def scalarScore (op : Digit → Nat → Nat) (z : Nat) (w : Word) := w.foldr op z

/-- Even nonlinear scalar digit maps cannot rank the missing step if the
binary-one map is strictly increasing. No bound on coefficients or degree is used. -/
theorem no_scalar_relative_f2 (op : Digit → Nat → Nat) (z : Nat) (ht : StrictMono (op T))
    (weak : ∀ {u v}, Rewrite u v → scalarScore op z v ≤ scalarScore op z u) :
    ¬ ∀ {u v}, F2Step u v → scalarScore op z v < scalarScore op z u := by
  intro strict
  have e₀ : z ≤ op F z := weak (.even [])
  have o₂ : op D z ≤ op T z := weak (.odd [])
  have l₂ : op T (op F z) ≤ op D z := weak (.convert (.leading 2))
  have ef : op F z = z := le_antisymm (ht.le_iff_le.mp (l₂.trans o₂)) e₀
  have l₀ : op T z ≤ op Z z := weak (.convert (.leading 0))
  have s₁ : op T (op Z z) ≤ op O (op F z) := weak (.convert (.swap 0 1 []))
  have e₁ : op O z ≤ op F (op O z) := weak (.even [O])
  have s₂ : op F (op O z) < op D (op F z) := strict (.swap [])
  rw [ef] at s₁ s₂
  have ht₀ : op T z ≤ op T (op Z z) := ht.monotone ((ht.id_le z).trans l₀)
  omega

/-- All one-dimensional natural affine interpretations, including zero
slopes. A zero binary-one slope erases every strict comparison in that context. -/
theorem no_scalar_affine_relative_f2 (mul add : Digit → Nat) (z : Nat)
    (weak : ∀ {u v}, Rewrite u v →
      scalarScore (fun d x => mul d * x + add d) z v ≤ scalarScore (fun d x => mul d * x + add d) z u) :
    ¬ ∀ {u v}, F2Step u v →
      scalarScore (fun d x => mul d * x + add d) z v < scalarScore (fun d x => mul d * x + add d) z u := by
  intro strict
  by_cases h : mul T = 0
  · have bad := strict (F2Step.outer T (.swap []))
    simp [scalarScore, List.foldr, h] at bad
  · apply no_scalar_relative_f2 _ z _ weak strict
    exact fun _ _ hxy => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy (Nat.pos_of_ne_zero h)) _

#print axioms no_scalar_affine_relative_f2

/-- The minus odd boundary and all nine conversions alone admit a strict
lexicographic rank. The even boundary is essential to the 17-loop argument. -/
def minusOddRank (w : Word) : Nat × Nat :=
  ((value w - 1).factorization 2, conversionWeight w)

theorem minus_odd_and_conversions_strict :
    (∀ {u v}, Convert u v → Prod.Lex Nat.lt Nat.lt (minusOddRank v) (minusOddRank u)) ∧
    (∀ w, Prod.Lex Nat.lt Nat.lt (minusOddRank (O :: w)) (minusOddRank (T :: w))) := by
  constructor
  · intro u v h
    have ⟨hv,hw⟩ := conversion_sound h
    unfold minusOddRank
    rw [hv]
    exact Prod.Lex.right _ hw
  · intro w
    apply Prod.Lex.left
    change ((3 * value w + 1 - 1).factorization 2) < ((2 * value w + 1 - 1).factorization 2)
    have positive (u : Word) : 0 < value u := by
      induction u with
      | nil => decide
      | cons d _ ih => cases d <;> simp only [value] <;> omega
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
      Nat.factorization_mul (by decide) (positive w).ne',
      Nat.factorization_mul (by decide) (positive w).ne']
    simp only [Finsupp.add_apply]
    have h₃ : Nat.factorization 3 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have h₂ : Nat.factorization 2 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    omega

open Collatz.Wave3.RedTeam.Rewriting (Interpretation wordState)

/-- Public shorthand for the first coordinate of the Wave 3D matrix semantics. -/
abbrev colorScore (I : Interpretation n) (w : Word) := (wordState I w).1

private theorem score_cons (I : Interpretation n) (d : Digit) (w : Word) :
    colorScore I (d :: w) = I.mult d * colorScore I w + I.cost (wordState I w).2 d := rfl

private theorem color_cons (I : Interpretation n) (d : Digit) (w : Word) :
    (wordState I (d :: w)).2 = I.color d := rfl

private theorem slope_order {x : Word → Nat} (unb : ∀ N, ∃ w, N < x w)
    {a b c d : Nat} (hw : ∀ w, a*x w+b ≤ c*x w+d) : a ≤ c := by
  by_contra! h
  obtain ⟨w, hx⟩ := unb d
  have hm := Nat.mul_le_mul_right (x w) (show c+1 ≤ a by omega)
  have both := hw w
  rw [Nat.add_mul, one_mul] at hm
  omega

/-- In a reset-color interpretation with arbitrary positive digit
multipliers, weak orientation and strict f2 force radix-uniform multipliers. -/
theorem relative_multiplier_rigidity (I : Interpretation n)
    (weak : ∀ {u v}, Rewrite u v → colorScore I v ≤ colorScore I u)
    (strict : ∀ {u v}, F2Step u v → colorScore I v < colorScore I u) :
    I.mult F = I.mult T ∧ I.mult Z = I.mult O ∧ I.mult O = I.mult D ∧ I.mult D ≤ I.mult T := by
  have unb (N : Nat) : ∃ w, N < colorScore I (F :: w) := by
    by_contra! bounded
    apply no_linear_f2_rank (colorScore I) (fun h => weak (.convert h)) strict
    exact ⟨0,N,fun w => by simpa using (weak (.even w)).trans (bounded w)⟩
  have swap (i : Fin 2) (j : Fin 3) :
      I.mult (bin (lowBit i j)) * I.mult (ter (carry i j)) ≤ I.mult (ter j) * I.mult (bin i) := by
    apply slope_order (x := fun w => colorScore I (F :: w)) unb
      (b := I.mult (bin (lowBit i j)) * I.cost (I.color F) (ter (carry i j)) +
            I.cost (I.color (ter (carry i j))) (bin (lowBit i j)))
      (d := I.mult (ter j) * I.cost (I.color F) (bin i) + I.cost (I.color (bin i)) (ter j))
    intro w
    have hw := weak (.convert (.swap i j (F :: w)))
    simp only [score_cons, color_cons, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] at hw ⊢
    exact hw
  have s01 : I.mult T * I.mult Z ≤ I.mult O * I.mult F := swap 0 1
  have s02 : I.mult F * I.mult O ≤ I.mult D * I.mult F := swap 0 2
  have s10 : I.mult T * I.mult O ≤ I.mult Z * I.mult T := swap 1 0
  have s11 : I.mult F * I.mult D ≤ I.mult O * I.mult T := swap 1 1
  have d₀ : I.mult O ≤ I.mult D := by
    rw [Nat.mul_comm (I.mult D)] at s02
    exact Nat.le_of_mul_le_mul_left s02 (I.positive F)
  have z₀ : I.mult O ≤ I.mult Z := by
    rw [Nat.mul_comm (I.mult Z)] at s10
    exact Nat.le_of_mul_le_mul_left s10 (I.positive T)
  have tf : I.mult T ≤ I.mult F :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ z₀).trans (by simpa [Nat.mul_comm] using s01)) (I.positive O)
  have ft : I.mult F ≤ I.mult T :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ d₀).trans (by simpa [Nat.mul_comm] using s11)) (I.positive O)
  have hft := le_antisymm ft tf
  rw [hft, Nat.mul_comm (I.mult O)] at s01 s11
  have oddSlope : I.mult D ≤ I.mult T := by
    apply slope_order unb (b := I.cost (I.color F) D) (d := I.cost (I.color F) T)
    intro w
    exact weak (.odd (F :: w))
  exact ⟨hft, le_antisymm (Nat.le_of_mul_le_mul_left s01 (I.positive T)) z₀,
    le_antisymm d₀ (Nat.le_of_mul_le_mul_left s11 (I.positive T)), oddSlope⟩

private inductive Binary : Word → Prop where
  | nil : Binary []
  | bit (i) {w} : Binary w → Binary (bin i :: w)

private theorem val_pos (w : Word) : 0 < value w := by
  induction w with
  | nil => decide
  | cons d _ ih => cases d <;> simp only [value] <;> omega

private theorem binary_exists (n : Nat) (hn : 0 < n) : ∃ w, Binary w ∧ value w = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · exact ⟨[], .nil, h.symm⟩
    obtain ⟨w,hw,hv⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨bin ⟨n%2,Nat.mod_lt _ (by decide)⟩ :: w, .bit _ hw, ?_⟩
    simp only [value, hv]
    omega

private theorem binary_inj {u v : Word} (hu : Binary u) (hv : Binary v)
    (eqv : value u = value v) : u = v := by
  induction hu generalizing v with
  | nil =>
    cases hv with
    | nil => rfl
    | @bit i w _ => have := val_pos w; simp only [value] at eqv; omega
  | @bit i w _ ih =>
    cases hv with
    | nil => have := val_pos w; simp only [value] at eqv; omega
    | @bit j v hv =>
      simp only [value] at eqv
      have hi := i.isLt
      have hj := j.isLt
      have eij : i = j := Fin.ext (by omega)
      rw [eij, ih hv (by omega)]

private theorem binary_low {w : Word} (h : Binary w) : 2^w.length ≤ value w := by
  induction h with
  | nil => decide
  | bit i h ih => simp only [List.length_cons, pow_succ, value]; omega

private theorem binary_or_convert (w : Word) : Binary w ∨ ∃ v, Convert w v := by
  induction w with
  | nil => exact .inl .nil
  | cons d w ih =>
    rcases ih with h | ⟨v,hv⟩
    · cases d with
      | bin i => exact .inl (.bit i h)
      | ter j =>
        cases h with
        | nil => exact .inr ⟨_, .leading _⟩
        | bit i _ => exact .inr ⟨_, .swap i j _⟩
    · exact .inr ⟨_, .outer d hv⟩

private theorem normalize (rank : Word → Nat)
    (weak : ∀ {u v}, Convert u v → rank v ≤ rank u) (w : Word) :
    ∃ v, Binary v ∧ value v = value w ∧ rank v ≤ rank w := by
  rcases binary_or_convert w with h | ⟨y,hy⟩
  · exact ⟨w,h,rfl,le_rfl⟩
  · obtain ⟨v,hv,ev,rv⟩ := normalize rank weak y
    exact ⟨v,hv,ev.trans (conversion_sound hy).1,rv.trans (weak hy)⟩
termination_by conversionWeight w
decreasing_by exact (conversion_sound hy).2

private theorem odd_run (rank : Word → Nat)
    (weak : ∀ {u v}, Rewrite u v → rank v ≤ rank u) (k : Nat) (w : Word) :
    rank (List.replicate k D ++ w) ≤ rank (List.replicate k T ++ w) := by
  have bubble (p : Word) (k : Nat) (s : Word) :
      rank (p ++ T :: (List.replicate k D ++ s)) ≤ rank (p ++ List.replicate k D ++ T :: s) := by
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      have h₁ := ih (p ++ [D])
      have h₂ : rank (p ++ T :: D :: (List.replicate k D ++ s)) ≤
          rank (p ++ D :: T :: (List.replicate k D ++ s)) :=
        weak (.convert (swapAt p (List.replicate k D ++ s) 1 2))
      simp only [List.replicate_succ, List.cons_append, List.append_assoc, List.nil_append] at h₁ h₂ ⊢
      exact h₂.trans h₁
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have h₁ := ih (T::w)
    have h₂ := bubble [] k w
    have h₃ := weak (.odd (List.replicate k D ++ w))
    have eD : List.replicate (k+1) D ++ w = D :: (List.replicate k D ++ w) := by simp [List.replicate_succ]
    have eT : List.replicate (k+1) T ++ w = List.replicate k T ++ T :: w := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [eD,eT]
    exact h₃.trans (h₂.trans h₁)

private theorem ternary_value (k : Nat) (w : Word) :
    value (List.replicate k D ++ w) + 1 = 3^k * (value w + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, value, pow_succ]
    change 3 * value (List.replicate k D ++ w) + 2 + 1 = _
    nlinarith

private theorem costs_bounded (I : Interpretation n) : ∃ M : Nat, ∀ q d, I.cost q d ≤ M := by
  let row (q : Fin n) := I.cost q F + I.cost q T + I.cost q Z + I.cost q O + I.cost q D
  refine ⟨∑ q, row q, ?_⟩
  intro q d
  have h : row q ≤ ∑ r, row r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  apply le_trans _ h
  cases d with
  | bin i => fin_cases i <;> simp [row] <;> omega
  | ter i => fin_cases i <;> simp [row] <;> omega

private theorem prefix_score (I : Interpretation n) (b : Nat) (same : ∀ i, I.mult (bin i) = b)
    (five : 0 < colorScore I [T,F]) (j : Nat) (w : Word) (hw : Binary w)
    (lo : 5*2^j ≤ value w) (hi : value w < 6*2^j) : b^j ≤ colorScore I w := by
  induction j generalizing w with
  | zero =>
    have eq₅ : value w = value [T,F] := by change value w = 5; simp at lo hi; omega
    rw [binary_inj hw (.bit _ (.bit _ .nil)) eq₅]
    rw [pow_zero]; omega
  | succ j ih =>
    rw [pow_succ] at lo hi ⊢
    cases hw with
    | nil => change 5 * (2^j*2) ≤ 1 at lo; have := Nat.two_pow_pos j; omega
    | @bit i w hw =>
      simp only [value] at lo hi
      have hᵢ := i.isLt
      have p := ih w hw (by omega) (by omega)
      have m := Nat.mul_le_mul_left b p
      rw [score_cons, same, Nat.mul_comm (b^j)]
      omega

set_option maxHeartbeats 1200000 in
/-- No reset-color matrix from Wave 3D, in any dimension, can weakly
rank all positive rules and strictly rank f2. Multipliers are arbitrary
positive natural numbers and all costs and state colors are unrestricted. -/
theorem no_reset_color_relative_f2 (I : Interpretation n)
    (weak : ∀ {u v}, Rewrite u v → colorScore I v ≤ colorScore I u) :
    ¬ ∀ {u v}, F2Step u v → colorScore I v < colorScore I u := by
  intro strict
  obtain ⟨hf,hz,ho,hdt⟩ := relative_multiplier_rigidity I weak strict
  obtain ⟨M,bound⟩ := costs_bounded I
  let b := I.mult T
  have same (i : Fin 2) : I.mult (bin i) = b := by fin_cases i <;> first | exact hf | rfl
  by_cases hb : b ≤ 1
  · have hb₁ : I.mult T = 1 := Nat.le_antisymm hb (I.positive T)
    have hd₁ : I.mult D = 1 := Nat.le_antisymm (by omega) (I.positive D)
    have h₁ : ∀ d, I.mult d = 1 := by
      intro d
      cases d with
      | bin i => exact (same i).trans hb₁
      | ter i => fin_cases i <;> first | exact hz.trans (ho.trans hd₁) | exact ho.trans hd₁ | exact hd₁
    apply no_linear_f2_rank (colorScore I) (fun h => weak (.convert h)) strict
    refine ⟨M,0,?_⟩
    intro w
    induction w with
    | nil => exact Nat.zero_le _
    | cons d w ih =>
      rw [score_cons, h₁, one_mul, List.length_cons, Nat.mul_succ]
      have hc := bound (wordState I w).2 d
      omega
  have b₂ : 2 ≤ b := by omega
  have upper (w : Word) (hw : Binary w) : colorScore I w + M ≤ b^w.length * M := by
    induction hw with
    | nil => simp [colorScore, wordState]
    | @bit i w _ ih =>
      rw [score_cons, same, List.length_cons, pow_succ]
      have hc := bound (wordState I w).2 (bin i)
      have hm := Nat.mul_le_mul_left b ih
      have hh := Nat.mul_le_mul_right M b₂
      nlinarith
  have five : 0 < colorScore I [T,F] := by
    have h₁ := weak (.odd [F])
    have h₂ := strict (F2Step.swap [])
    exact lt_of_le_of_lt (Nat.zero_le _) (h₂.trans_le h₁)
  let j := M+4
  let P := 2^(4*j)
  let Q := 3^(2*j)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have qL : 2^(3*j) ≤ Q := by
    dsimp [Q]; rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide) j
  have qU : Q ≤ P := by
    dsimp [Q,P]; rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide) j
  let q := 5*P/Q
  have remainder := Nat.mod_lt (5*P) hQ
  have division := Nat.mod_add_div (5*P) Q
  change 5*P%Q + Q*q = 5*P at division
  have qpos : 0 < q := Nat.div_pos (by omega : Q ≤ 5*P) hQ
  obtain ⟨w,hw,hval⟩ := binary_exists q qpos
  have powP : P = 2^(3*j) * 2^j := by
    change 2^(4*j) = _
    rw [show 4*j = 3*j+j by omega, pow_add]
  have qbound : q ≤ 5*2^j := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^(3*j) by positivity)
    calc
      2^(3*j)*q ≤ Q*q := Nat.mul_le_mul_right _ qL
      _ ≤ 5*P := division ▸ Nat.le_add_left _ _
      _ = 2^(3*j)*(5*2^j) := by rw [powP]; ring
  have lenw : w.length ≤ j+3 := by
    have hh := binary_low hw
    rw [hval] at hh
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^w.length ≤ 5*2^j := hh.trans qbound
      _ ≤ 2^(j+3) := by
        rw [pow_add 2 j 3, Nat.mul_comm 5]
        exact Nat.mul_le_mul_left _ (by decide : 5 ≤ 2^3)
  let x := List.replicate (2*j) T ++ w
  let y := List.replicate (2*j) D ++ w
  have bx : Binary x := by
    have ext (k : Nat) : Binary (List.replicate k T ++ w) := by
      induction k with
      | zero => exact hw
      | succ k ih => exact .bit 1 (by simpa [List.replicate_succ] using ih)
    exact ext _
  have lenx : x.length ≤ 3*j+3 := by simp only [x,List.length_append,List.length_replicate]; omega
  obtain ⟨v,hv,vval,vrank⟩ := normalize (colorScore I) (fun h => weak (.convert h)) y
  have eqY : value v + 1 = Q*(q+1) := by rw [vval]; simpa [y,Q,hval] using ternary_value (2*j) w
  have lowv : 5*P ≤ value v := by rw [Nat.mul_add, Nat.mul_one] at eqY; omega
  have highv : value v < 6*P := by rw [Nat.mul_add, Nat.mul_one] at eqY; omega
  have lower := prefix_score I b same five (4*j) v hv lowv highv
  have run : colorScore I y ≤ colorScore I x := odd_run (colorScore I) weak (2*j) w
  have upperx := upper x bx
  have atlen := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega : 0 < b) lenx)
  have ht : M < b^(M+1) := by
    have h₂ := (M+1).lt_two_pow_self
    have h₃ := Nat.pow_le_pow_left b₂ (M+1)
    omega
  have power : b^(4*j) = b^(3*j+3)*b^(M+1) := by
    rw [show 4*j = (3*j+3)+(M+1) by dsimp [j]; omega, pow_add]
  rw [power] at lower
  have hlast := Nat.mul_lt_mul_of_pos_left ht (show 0 < b^(3*j+3) by positivity)
  omega

#print axioms no_reset_color_relative_f2
#print axioms relative_multiplier_rigidity
#print axioms no_scalar_relative_f2
#print axioms minus_odd_and_conversions_strict
#print axioms minus17_boundary_obstruction
#print axioms f2_quadratic_grid
#print axioms no_linear_f2_rank

end Collatz.Wave4.RedTeam.Rewriting

namespace Collatz.Wave4.RedTeam.Controls

open Collatz.Wave1.AdversarialBarriers (plusControl)
open Collatz.Wave3.RedTeam.Basins (basin comparable_of_common_start)
open Function

/-- For an odd offset and j ≥ 1, this congruence is precisely the exact
valuation-j condition on 3x+d. The unique class is odd (reduce modulo 2). -/
theorem one_valuation_class (d j : ℕ) :
    ∃! x : ZMod (2^(j+1)), 3*x + d = 2^j := by
  have hu : IsUnit (3 : ZMod (2^(j+1))) := by
    exact (ZMod.isUnit_iff_coprime 3 _).mpr ((by decide : Nat.Coprime 3 2).pow_right _)
  obtain ⟨u, hu⟩ := hu
  refine ⟨↑u⁻¹ * (2^j - d), ?_, ?_⟩
  · dsimp only
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  · intro y hy
    rw [← hu] at hy
    have hh : (u : ZMod (2^(j+1))) * y = 2^j - d := eq_sub_of_add_eq hy
    rw [← hh, ← mul_assoc, Units.inv_mul, one_mul]

/-- Scaling intertwines the entire raw orbit on the multiples of an odd offset. -/
theorem scaled_offset_orbit {d : ℕ} (hd : d % 2 = 1) (k n : ℕ) :
    (plusControl 3 d)^[k] (d*n) = d * Collatz.iter k n := by
  have step (x : ℕ) : plusControl 3 d (d*x) = d * Collatz.step x := by
    have hpar : (d*x)%2 = x%2 := by rw [Nat.mul_mod, hd, one_mul, Nat.mod_mod]
    unfold plusControl Collatz.step
    rw [hpar]
    split
    · rename_i h
      obtain ⟨y, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      simp [show d*(2*y) = 2*(d*y) by ring]
    · ring
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, step, ih, Collatz.iter]

/-- Zero-based indices represent the starts 1,...,X. -/
def rawSurvivors (d X h : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun i => ∀ t : Fin (h+1), (plusControl 3 d)^[t.val] (i+1) ≠ 1

/-- A fixed raw horizon can remove at most 2^h positive starts, also for d=1. -/
theorem fixed_raw_horizon_floor (d X h : ℕ) :
    X-2^h ≤ (rawSurvivors d X h).card := by
  have cost (t n : ℕ) : n ≤ 2^t * (plusControl 3 d)^[t] n := by
    induction t generalizing n with
    | zero => simp
    | succ t ih =>
      have step : n ≤ 2 * plusControl 3 d n := by unfold plusControl; split <;> omega
      rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
      exact step.trans (Nat.mul_le_mul_left _ (ih _))
  rw [← Nat.card_Ico (2^h) X]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨lo, hx⟩ := Finset.mem_Ico.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, fun t ht => ?_⟩
  have hc := cost t.val (i+1)
  rw [ht, Nat.mul_one] at hc
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ t.isLt)
  omega

/-- At *every* horizon and cutoff an explicit residue class survives. -/
theorem offset_survivor_floor {d : ℕ} (hd : d % 2 = 1) (hn : 1 < d) (X h : ℕ) :
    X/d ≤ (rawSurvivors d X h).card := by
  rw [← Nat.card_multiples X d]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, m, hm⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi, fun t ht => ?_⟩
  rw [hm, scaled_offset_orbit hd] at ht
  exact (Nat.ne_of_gt hn) (Nat.dvd_one.mp ⟨_, ht.symm⟩)

private theorem separate {f : ℕ → ℕ} {a b p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : IsPeriodicPt f p a) (hb : IsPeriodicPt f q b)
    (hab : ∀ i : Fin p, f^[i.val] a ≠ b) (hba : ∀ i : Fin q, f^[i.val] b ≠ a) :
    Disjoint (basin f a) (basin f b) := by
  apply Set.disjoint_left.mpr
  intro n h₁ h₂
  rcases comparable_of_common_start h₁ h₂ with ⟨k,h⟩ | ⟨k,h⟩
  · exact hab ⟨_, Nat.mod_lt k hp⟩ ((ha.iterate_mod_apply k).trans h)
  · exact hba ⟨_, Nat.mod_lt k hq⟩ ((hb.iterate_mod_apply k).trans h)

theorem offset_five_separates :
    Disjoint (basin (plusControl 3 5) 1) (basin (plusControl 3 5) 19) := by
  apply separate (p := 4) (q := 8) <;> decide

theorem offset_thirteen_separates :
    Disjoint (basin (plusControl 3 13) 1) (basin (plusControl 3 13) 211) := by
  apply separate (p := 5) (q := 13) <;> decide

/-- In this control, 1 itself enters the cycle of 5. -/
theorem offset_seven_overlap :
    1 ∈ basin (plusControl 3 7) 1 ∩ basin (plusControl 3 7) 5 :=
  ⟨⟨by decide, 0, rfl⟩, ⟨by decide, 2, by decide⟩⟩

set_option maxRecDepth 10000 in
theorem offset_twenty_nine_separates :
    Disjoint (basin (plusControl 3 29) 1) (basin (plusControl 3 29) 3811) := by
  apply separate (p := 6) (q := 106) <;> decide

set_option maxRecDepth 10000 in
theorem large_minimum_cycle :
    IsPeriodicPt (plusControl 3 29) 106 3811 ∧
      (∀ i : Fin 106, 0 < i.val → 3811 < (plusControl 3 29)^[i.val] 3811) ∧
      Nat.Coprime 3811 29 := by decide

#print axioms one_valuation_class
#print axioms fixed_raw_horizon_floor
#print axioms scaled_offset_orbit
#print axioms offset_survivor_floor
#print axioms offset_five_separates
#print axioms offset_thirteen_separates
#print axioms offset_seven_overlap
#print axioms offset_twenty_nine_separates
#print axioms large_minimum_cycle

end Collatz.Wave4.RedTeam.Controls

namespace Collatz.Wave4.RedTeam.SmoothParts

open Collatz.Theory

/-- The peak plus one t supplies a two-prime divisor of a fixed separable
quadratic whenever the intervening fall is fixed. A bound t*A on the divisor
transfers directly to the combined rise length. -/
theorem consecutive_rise_divisor {c b : Circuit} {x y z : ℕ}
    (hc : c.Fits x y) (hb : b.Fits y z) :
    let t := 2^c.fall*y+1
    let P := 2^(c.fall+b.rise)*3^c.rise
    P ∣ t*(t+(2^c.fall-1)) ∧
      ∀ A : ℕ, P ≤ t*A → 2^(c.fall+c.rise+b.rise) ≤ (x+1)*A := by
  obtain ⟨d, _, _, hx, ht, _⟩ := hc
  obtain ⟨e, _, _, hy, _, _⟩ := hb
  dsimp only
  have hF : 0 < 2^c.fall := by positivity
  have hshift : 2^c.fall*y+1+(2^c.fall-1) = 2^(c.fall+b.rise)*e := by
    calc
      _ = 2^c.fall*(y+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = _ := by rw [hy, pow_add, Nat.mul_assoc]
  constructor
  · rw [hshift, ht]
    exact ⟨d*e, by ac_rfl⟩
  · intro A h
    rw [ht, Nat.mul_assoc, Nat.mul_comm _ (3^c.rise)] at h
    have h' := Nat.le_of_mul_le_mul_left h (by positivity : 0 < 3^c.rise)
    rw [show c.fall+c.rise+b.rise = c.rise+(c.fall+b.rise) by omega, pow_add, hx,
      Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h'


/-- A pointwise logarithmic budget, with the S-part estimate left as an
explicit input. E measures the log of the two-prime divisor over t. -/
theorem two_circuit_log_budget {c b : Circuit} {x y z : ℕ}
    (hc : c.Fits x y) (hb : b.Fits y z) (E : ℝ)
    (h : Real.log ((2:ℝ)^(c.fall+b.rise)*3^c.rise) ≤
      Real.log ((2:ℝ)^c.fall*y+1)+E) :
    ((c.fall+c.rise+b.rise : ℕ) : ℝ)*Real.log 2 ≤ Real.log ((x:ℝ)+1)+E ∧
    Real.log ((z:ℝ)+1) ≤ Real.log ((x:ℝ)+1) +
      (Real.log ((x:ℝ)+1)+E) * (Real.log 3/Real.log 2-1) := by
  have gain {l : Circuit} {v w : ℕ} (fit : l.Fits v w) :
      Real.log ((w:ℝ)+1) ≤ Real.log ((v:ℝ)+1) +
        l.rise*(Real.log 3-Real.log 2) := by
    obtain ⟨d, _, _, hx, ht, _⟩ := fit
    have hd : 0 < d := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hx
    have hx' : (v:ℝ)+1 = 2^l.rise*d := by exact_mod_cast hx
    have ht' : (w:ℝ)+1 ≤ 3^l.rise*d := by
      exact_mod_cast (show w+1 ≤ 3^l.rise*d by
        rw [← ht]; gcongr; exact Nat.le_mul_of_pos_left _ (by positivity))
    have hh := Real.log_le_log (by positivity) ht'
    rw [hx', Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
    linarith
  have h₁ := gain hc
  have h₂ := gain hb
  obtain ⟨d, _, _, hx, ht, _⟩ := hc
  have hd : 0 < d := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hx
  have hx' : (x:ℝ)+1 = 2^c.rise*d := by exact_mod_cast hx
  have ht' : (2:ℝ)^c.fall*y+1 = 3^c.rise*d := by exact_mod_cast ht
  rw [ht', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hr : ((c.fall+c.rise+b.rise : ℕ) : ℝ)*Real.log 2 ≤ Real.log ((x:ℝ)+1)+E := by
    rw [hx', Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  refine ⟨hr, ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log 3-Real.log 2 := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hr' : (c.rise+b.rise:ℝ) * Real.log 2 ≤ Real.log ((x:ℝ)+1)+E := by
    push_cast at hr
    nlinarith [mul_nonneg (Nat.cast_nonneg c.fall : (0:ℝ) ≤ c.fall) hlog.le]
  have hbound := mul_le_mul_of_nonneg_right hr' hpos.le
  rw [← sub_le_iff_le_add', show Real.log 3 / Real.log 2 - 1 =
    (Real.log 3 - Real.log 2) / Real.log 2 by field_simp, ← mul_div_assoc,
    le_div_iff₀ hlog]
  nlinarith [mul_le_mul_of_nonneg_right
    (show Real.log ((z:ℝ)+1)-Real.log ((x:ℝ)+1) ≤
      (c.rise+b.rise:ℝ) * (Real.log 3-Real.log 2) by linarith) hlog.le]
#print axioms consecutive_rise_divisor
#print axioms two_circuit_log_budget

end Collatz.Wave4.RedTeam.SmoothParts

namespace Collatz.Wave4D.Circuits

open Collatz.Theory
open Fin.CommRing

/-- The final valley is odd, including for the empty tail used in backward lifting. -/
def Realizes (cs : List Circuit) (x : ℕ) : Prop :=
  ∃ y, CircuitPath x cs y ∧ y % 2 = 1

/-- Invert the odd multiplier of the first rise modulo the remaining dyadic precision. -/
def pullCofactor (c : Circuit) (t b : ℕ) : ℕ :=
  let m := 2 ^ (c.fall + t)
  let u : Fin m := (bezoutCoeffs (3 ^ c.rise) m).1
  (u * ↑(2 ^ c.fall * b + 1 : ℕ)).val

/-- Least initial valley for a list of maximal circuits with an odd endpoint. -/
def valleySeed : List Circuit → ℕ
  | [] => 1
  | c :: cs => 2 ^ c.rise * pullCofactor c (circuitSteps cs + 1) (valleySeed cs) - 1

private theorem mod_progression {n b m : ℕ} (hb : b < m) :
    n ≡ b [MOD m] ↔ ∃ j, n = b + m * j := by
  constructor
  · intro h
    have e := Nat.mod_add_div n m
    change n % m = b % m at h
    exact ⟨n/m, by rw [h, Nat.mod_eq_of_lt hb] at e; exact e.symm⟩
  · rintro ⟨j, rfl⟩
    exact Nat.add_mul_mod_self_left _ _ _

private theorem pull_spec (c : Circuit) (t b : ℕ) :
    3 ^ c.rise * pullCofactor c t b ≡ 2 ^ c.fall * b + 1 [MOD 2 ^ (c.fall + t)] := by
  let m := 2 ^ (c.fall + t)
  let u : Fin m := (bezoutCoeffs (3 ^ c.rise) m).1
  have hi : (↑(3 ^ c.rise : ℕ) : Fin m) * u = 1 :=
    bezout_inverse (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
  change _ % m = _ % m
  rw [← Fin.val_natCast, ← Fin.val_natCast, Nat.cast_mul]
  apply congrArg Fin.val
  change (↑(3 ^ c.rise : ℕ) : Fin m) * ↑(u * ↑(2 ^ c.fall * b + 1 : ℕ)).val = _
  rw [Fin.cast_val_eq_self, ← mul_assoc, hi, one_mul]

private theorem power_two_even {i : ℕ} (hi : 0 < i) : 2 ∣ 2^i :=
  dvd_pow_self 2 (by omega)

private theorem pull_odd (c : Circuit) (hf : 0 < c.fall) (t b : ℕ) :
    pullCofactor c t b % 2 = 1 := by
  have h := (pull_spec c t b).of_dvd (power_two_even (show 0 < c.fall+t by omega))
  have he := Nat.mod_eq_zero_of_dvd (power_two_even hf)
  change _ % 2 = _ % 2 at h
  simp [Nat.add_mod, Nat.mul_mod, he, Nat.pow_mod 3] at h
  exact h

private theorem pull_step {c : Circuit} (hr : 0 < c.rise) (hf : 0 < c.fall)
    {t b x : ℕ} (ht : 0 < t) (hb : b < 2^t) (ho : b % 2 = 1) :
    (∃ y, c.Fits x y ∧ ∃ j, y = b + 2^t * j) ↔
      ∃ q, x + 1 = 2^c.rise *
        (pullCofactor c t b + 2^(c.fall+t) * q) := by
  let L := 2 ^ c.fall
  let M := 2 ^ t
  let A := 3 ^ c.rise
  let D := pullCofactor c t b
  let P := 2 ^ (c.fall+t)
  have hP : P = L*M := pow_add .. 
  have hL : 1 < L := Nat.one_lt_pow (by omega) (by decide)
  have hb' : L*b+1 < P := by
    have h := Nat.mul_le_mul_left L (show b+1 ≤ M from hb)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have hD : D < P := Fin.isLt _
  have hd : A*D ≡ L*b+1 [MOD P] := pull_spec c t b
  constructor
  · rintro ⟨y, ⟨d, _, _, hx, hy, _⟩, j, rfl⟩
    have eq : A*d = (L*b+1)+P*j := by
      change L * (b + M*j) + 1 = A*d at hy
      rw [← hy, hP]; ring
    have h := (mod_progression hb').2 ⟨j, eq⟩
    have hc : P.Coprime A := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
    obtain ⟨q, hq⟩ := (mod_progression hD).1 (Nat.ModEq.cancel_left_of_coprime hc (h.trans hd.symm))
    exact ⟨q, hx.trans (congrArg _ hq)⟩
  · rintro ⟨q, hx⟩
    let d := D+P*q
    have h := Nat.ModEq.mul_left A ((mod_progression hD).2 (show ∃ i, d=D+P*i from ⟨q,rfl⟩))
    obtain ⟨j, hj⟩ := (mod_progression hb').1 (h.trans hd)
    refine ⟨b+M*j, ⟨d,hr,hf,hx,?_,?_⟩,j,rfl⟩
    · change L*(b+M*j)+1=A*d
      rw [hj,hP]; ring
    · have hm := Nat.mod_eq_zero_of_dvd (power_two_even ht)
      simp [Nat.add_mod,Nat.mul_mod,M,hm,ho]

private theorem seed_data {cs : List Circuit}
    (hv : ∀ c ∈ cs, 0 < c.rise ∧ 0 < c.fall) :
    valleySeed cs < 2^(circuitSteps cs+1) ∧ valleySeed cs % 2 = 1 ∧
      ∀ x, Realizes cs x ↔ ∃ j, x = valleySeed cs + 2^(circuitSteps cs+1)*j := by
  induction cs with
  | nil =>
    refine ⟨by decide, by decide, ?_⟩
    intro x
    change (∃ y, CircuitPath x [] y ∧ y%2=1) ↔ ∃ j, x = 1+2*j
    constructor
    · rintro ⟨y,h,ho⟩
      cases h
      exact ⟨x/2, by omega⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,.nil _, by omega⟩
  | cons c cs ih =>
    obtain ⟨hr,hf⟩ := hv c (by simp)
    obtain ⟨hb,ho,ih⟩ := ih (fun e he => hv e (by simp [he]))
    let t := circuitSteps cs+1
    let D := pullCofactor c t (valleySeed cs)
    let K := 2^c.rise
    let P := 2^(c.fall+t)
    have hd : D < P := Fin.isLt _
    have hodd : D%2=1 := pull_odd _ hf _ _
    have hkp : 0 < K*D := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    have hs : valleySeed (c::cs) = K*D-1 := rfl
    have hw : 2^(circuitSteps (c::cs)+1) = K*P := by
      change 2 ^ ((c.rise+c.fall+circuitSteps cs)+1) = 2^c.rise * 2^(c.fall+(circuitSteps cs+1))
      rw [← pow_add]; congr 1; omega
    rw [hs,hw]
    refine ⟨by have := Nat.mul_lt_mul_of_pos_left hd (show 0<K from pow_pos (by decide) _); omega, ?_, ?_⟩
    · have h := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (power_two_even hr) D)
      change (K*D)%2=0 at h
      omega
    · intro x
      have H : Realizes (c::cs) x ↔ ∃ y, c.Fits x y ∧ ∃ j, y=valleySeed cs + 2^t*j := by
        constructor
        · rintro ⟨z,h,ho'⟩
          cases h with
          | cons f p => exact ⟨_,f,(ih _).1 ⟨_,p,ho'⟩⟩
        · rintro ⟨y,f,j,hj⟩
          obtain ⟨z,p,ho'⟩ := (ih y).2 ⟨j,hj⟩
          exact ⟨z,.cons f p,ho'⟩
      rw [H, pull_step hr hf (t := t) (by exact Nat.zero_lt_succ _) hb ho]
      change (∃ q, x+1=K*(D+P*q)) ↔ ∃ j, x=K*D-1+K*P*j
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      have e := Nat.sub_add_cancel (show 1 ≤ K*D from hkp)
      constructor <;> rintro ⟨j,h⟩ <;> exact ⟨j,by clear * - e h; omega⟩

/-- All positive prescribed rise/fall lists occur, with exact least start and spacing. -/
theorem multi_circuit_realizability {cs : List Circuit}
    (hv : ∀ c ∈ cs, 0 < c.rise ∧ 0 < c.fall) :
    0 < valleySeed cs ∧ valleySeed cs < 2^(circuitSteps cs+1) ∧
      ∀ x, Realizes cs x ↔ ∃ j, x = valleySeed cs + 2^(circuitSteps cs+1)*j := by
  obtain ⟨hb,ho,h⟩ := seed_data hv
  exact ⟨by omega,hb,h⟩

/-- The least *cofactor* is computed before inserting the initial dyadic rise.
    Its modulus costs only the first fall, remaining circuits, and terminal odd bit. -/
theorem exact_first_cofactor {c : Circuit} {cs : List Circuit}
    (hv : ∀ b ∈ c::cs, 0 < b.rise ∧ 0 < b.fall) :
    let t := circuitSteps cs+1
    let D := pullCofactor c t (valleySeed cs)
    D % 2 = 1 ∧ D < 2^(c.fall+t) ∧ ∀ d,
      (0 < d ∧ Realizes (c::cs) (2^c.rise*d-1)) ↔
        ∃ j, d = D + 2^(c.fall+t)*j := by
  obtain ⟨hr,hf⟩ := hv c (by simp)
  dsimp only
  have ho := pull_odd c hf (circuitSteps cs+1) (valleySeed cs)
  refine ⟨ho, Fin.isLt _, ?_⟩
  intro d
  let K := 2^c.rise
  let D := pullCofactor c (circuitSteps cs+1) (valleySeed cs)
  let P := 2^(c.fall+(circuitSteps cs+1))
  have hk : 0 < K := pow_pos (by decide) _
  have hd : 0 < D := by change D%2=1 at ho; omega
  have hkd := Nat.mul_pos hk hd
  have hw : 2^(circuitSteps (c::cs)+1) = K*P := by
    change 2 ^ ((c.rise+c.fall+circuitSteps cs)+1) = 2^c.rise * 2^(c.fall+(circuitSteps cs+1))
    rw [← pow_add]; congr 1; omega
  rw [(multi_circuit_realizability hv).2.2,hw]
  change (0<d ∧ ∃ j, K*d-1=K*D-1+K*P*j) ↔ ∃ j, d=D+P*j
  constructor
  · rintro ⟨hp,j,h⟩
    have := Nat.mul_pos hk hp
    refine ⟨j,Nat.eq_of_mul_eq_mul_left hk ?_⟩
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  · rintro ⟨j,rfl⟩
    refine ⟨by omega,j,?_⟩
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega

/-- The total gain contributed by the odd inputs bounds every fixed-shape chain. -/
theorem chain_growth {cs : List Circuit} {x z : ℕ} (hp : CircuitPath x cs z) :
    2^circuitOdds cs * (z+1) ≤ 3^circuitOdds cs * (x+1) := by
  induction hp with
  | nil => simp [circuitOdds]
  | @cons x y z c cs hf _ ih =>
    obtain ⟨d,_,_,hx,hy,_⟩ := hf
    have h : y+1 ≤ 3^c.rise*d := by
      have := Nat.le_mul_of_pos_left y (show 0<2^c.fall from pow_pos (by decide) _)
      omega
    simp only [circuitOdds,List.map_cons,List.sum_cons] at ih ⊢
    rw [pow_add,pow_add,hx]
    calc
      _ = 2^c.rise*(2^(cs.map Circuit.rise).sum*(z+1)) := by ring
      _ ≤ 2^c.rise*(3^(cs.map Circuit.rise).sum*(y+1)) := Nat.mul_le_mul_left _ ih
      _ ≤ 2^c.rise*(3^(cs.map Circuit.rise).sum*(3^c.rise*d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = _ := by ring


open Collatz.Wave3.TwoSidedCycles (delta)

/-- A cap on the total rises in units of the first rise limits log-height gain. -/
theorem comparable_rises_log_bound {x z a : ℕ} {c : Circuit} {cs : List Circuit}
    (hp : CircuitPath x (c::cs) z) (hK : circuitOdds (c::cs) ≤ a*c.rise) :
    Real.log ((z:ℝ)+1) ≤ (1 + (a:ℝ)*(delta-1)) * Real.log ((x:ℝ)+1) := by
  let k := circuitOdds (c::cs)
  have h := chain_growth hp
  have hR : (2:ℝ)^k * ((z:ℝ)+1) ≤ 3^k * ((x:ℝ)+1) := by exact_mod_cast h
  have logs := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at logs
  have hc : (2:ℕ)^c.rise ≤ x+1 := by
    cases hp with
    | cons hf _ =>
      obtain ⟨d,_,_,hx,hy,_⟩ := hf
      have hd : 0<d := by
        cases d with
        | zero => simp at hx
        | succ j => omega
      rw [hx]; exact Nat.le_mul_of_pos_right _ hd
  have hcr : (2:ℝ)^c.rise ≤ (x:ℝ)+1 := by exact_mod_cast hc
  have hl := Real.log_le_log (by positivity) hcr
  rw [Real.log_pow] at hl
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have h3 := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)
  have he : delta * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ h2.ne'
  have hδ : 0 ≤ delta-1 := by rw [delta]; apply sub_nonneg.mpr; rw [le_div_iff₀ h2]; linarith
  have hk : (k:ℝ) ≤ (a:ℝ)*c.rise := by exact_mod_cast hK
  calc
    Real.log ((z:ℝ)+1) ≤ Real.log ((x:ℝ)+1) + k*(Real.log 3-Real.log 2) := by linarith
    _ ≤ Real.log ((x:ℝ)+1) + ((a:ℝ)*c.rise)*(Real.log 3-Real.log 2) := by gcongr
    _ = Real.log ((x:ℝ)+1) + ((a:ℝ)*(delta-1))*(c.rise*Real.log 2) := by
      rw [← he]; ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg a) hδ); linarith

/-- Equal arbitrarily long first and second rises have a uniform exponent gap. -/
theorem equal_rise_pair_gap {x z : ℕ} {c e : Circuit} (hp : CircuitPath x [c,e] z)
    (he : e.rise = c.rise) :
    Real.log ((z:ℝ)+1) ≤ (2*delta-1)*Real.log ((x:ℝ)+1) ∧ 2*delta-1 < delta^2 := by
  have h := comparable_rises_log_bound (a := 2) hp (by simp [circuitOdds,he]; omega)
  have hd : 1 < delta := by
    rw [delta,lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  constructor
  · convert h using 1; push_cast; ring
  · nlinarith [sq_pos_of_pos (sub_pos.mpr hd)]

#print axioms comparable_rises_log_bound
#print axioms equal_rise_pair_gap

#print axioms multi_circuit_realizability
#print axioms exact_first_cofactor
#print axioms chain_growth

end Collatz.Wave4D.Circuits

namespace Collatz.Wave4D.Circuits
open Collatz.Theory

/-- At any fixed ternary precision, every prescribed shape has a genuine integer
comparison in the arriving residue, with explicit uniform bounds at both ends. -/
theorem bounded_ternary_comparison {cs : List Circuit}
    (hv : ∀ c ∈ cs, 0 < c.rise ∧ 0 < c.fall) (b a : ℕ) :
    let M := 2^(circuitSteps cs+1)*3^b
    ∃ x z, 0<x ∧ x<M ∧ x ≡ a [MOD 3^b] ∧ CircuitPath x cs z ∧
      2^circuitOdds cs * (z+1) ≤ 3^circuitOdds cs * M := by
  let P := 2^(circuitSteps cs+1)
  let Q := 3^b
  have hc : P.Coprime Q := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  let v := valleySeed cs
  let x := (Nat.chineseRemainder hc v a).val
  obtain ⟨hvpos,hvlt,hr⟩ := multi_circuit_realizability hv
  have hrep := (Nat.chineseRemainder hc v a).prop
  obtain ⟨t,ht⟩ := (mod_progression hvlt).1 hrep.1
  have hx : x<P*Q := Nat.chineseRemainder_lt_mul hc v a (by dsimp [P]; positivity)
    (by dsimp [Q]; positivity)
  obtain ⟨z,hp,_⟩ := (hr x).2 ⟨t,ht⟩
  refine ⟨x,z,?_,hx,hrep.2,hp,(chain_growth hp).trans (Nat.mul_le_mul_left _ hx)⟩
  change x = valleySeed cs + P*t at ht
  omega

#print axioms bounded_ternary_comparison
end Collatz.Wave4D.Circuits

namespace Collatz.Wave4D.Circuits
open Collatz.Theory

private def readCircuit (x : ℕ) : ℕ × ℕ :=
  let k := padicVal 2 (x+1)
  let peak := Collatz.iter (2*k) x
  (k, peak/2^padicVal 2 peak)

private theorem readCircuit_spec {c : Circuit} {x y : ℕ} (h : c.Fits x y) :
    readCircuit x = (c.rise,y) := by
  obtain ⟨d,ho,hx,hp,_,_,_⟩ := h.boundaries
  have hk := padicVal_eq_of_factor (by decide : 2 ≤ 2) (by omega : 0 < x+1) hx (by omega)
  obtain ⟨_,_,_,_,_,hy⟩ := h
  have hpos : 0 < 2^c.fall*y := Nat.mul_pos (by positivity) (by omega)
  have hf := padicVal_eq_of_factor (by decide : 2 ≤ 2) hpos (rfl : 2^c.fall*y=2^c.fall*y) (by omega)
  simp [readCircuit,hk,hp,hf,Nat.mul_div_cancel_left _ (show 0<2^c.fall from by positivity)]

private def twoRow (x : ℕ) : Bool :=
  let (k,y) := readCircuit x
  let (k',z) := readCircuit y
  decide (z < 2^21 → k+k' ≤ 8)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem phase_two_table :
    (List.range 60).all (fun j => twoRow (3469+4374*j)) = true := by decide +kernel

/-- Both caps are rounded outwards. The two-circuit ghost at phase 2 requires nine rises. -/
theorem phase_two_ternary_cap {c e : Circuit} {x z : ℕ} (h : CircuitPath x [c,e] z)
    (hx : x < 2^18) (ha : x % 2187 = 1282) (hz : z < 2^21) : c.rise+e.rise ≤ 8 := by
  cases h with
  | cons f tail =>
    cases tail with
    | cons g tail =>
      cases tail
      have fcopy := f
      obtain ⟨d,hr,_,hw,_,_⟩ := f
      have hd := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (power_two_even hr) d)
      have ho : x%2=1 := by omega
      have hm := Nat.mod_add_div x 2187
      rw [ha] at hm
      let j := x/4374
      have hj : j < 60 := by dsimp [j]; norm_num at hx; omega
      have eq : x=3469+4374*j := by dsimp [j]; omega
      have hh := List.all_eq_true.mp phase_two_table j (List.mem_range.mpr hj)
      rw [← eq] at hh
      simp [twoRow,readCircuit_spec fcopy,readCircuit_spec g] at hh
      exact hh.resolve_left (by norm_num at hz; omega)

#print axioms phase_two_ternary_cap
end Collatz.Wave4D.Circuits

namespace Collatz.Wave4D.Circuits
open Collatz.Theory

/-- The lower endpoint is the pure affine slope after shifting both heights by one. -/
theorem chain_growth_lower {cs : List Circuit} {x z : ℕ} (hp : CircuitPath x cs z) :
    3^circuitOdds cs * (x+1) ≤ 2^circuitSteps cs * (z+1) := by
  induction hp with
  | nil => simp [circuitOdds,circuitSteps]
  | @cons x y z c cs fit _ ih =>
    obtain ⟨d,_,_,hx,hy,_⟩ := fit
    have h : 3^c.rise*d ≤ 2^c.fall*(y+1) := by
      rw [← hy,Nat.mul_add,Nat.mul_one]
      have : 0 < 2^c.fall := pow_pos (by decide) _
      omega
    simp only [circuitOdds,circuitSteps,List.map_cons,List.sum_cons] at ih ⊢
    rw [pow_add,pow_add,pow_add,hx]
    calc
      _ = 2^c.rise*(3^(cs.map Circuit.rise).sum*(3^c.rise*d)) := by ring
      _ ≤ 2^c.rise*(3^(cs.map Circuit.rise).sum*(2^c.fall*(y+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = 2^c.rise*2^c.fall*(3^(cs.map Circuit.rise).sum*(y+1)) := by ring
      _ ≤ 2^c.rise*2^c.fall * (2^(cs.map (fun e => e.rise+e.fall)).sum*(z+1)) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- For two unit falls, the least starting height pays at most h+3 bits beyond
    the first rise. The terminal height pays only h+2 bits off 3^(k+h). -/
theorem least_pair_sandwich (k h : ℕ) (hk : 0 < k) (hh : 0 < h) :
    let cs := [Circuit.mk k 1, Circuit.mk h 1]
    let x := valleySeed cs
    2^k ≤ x+1 ∧ x+1 ≤ 2^(k+h+3) ∧
      ∃ z, CircuitPath x cs z ∧ 3^(k+h) ≤ 2^(h+2)*(z+1) := by
  let cs := [Circuit.mk k 1, Circuit.mk h 1]
  let x := valleySeed cs
  have hv : ∀ e ∈ cs, 0 < e.rise ∧ 0 < e.fall := by
    intro e he
    simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> exact ⟨by assumption,Nat.one_pos⟩
  obtain ⟨_,hub,hr⟩ := multi_circuit_realizability hv
  obtain ⟨z,p,_⟩ := (hr x).2 ⟨0,by simp [x]⟩
  have hh0 : 2^k ≤ x+1 := by
    change CircuitPath x [⟨k,1⟩,⟨h,1⟩] z at p
    cases p with
    | cons f _ =>
      obtain ⟨d,_,_,hx,_⟩ := f
      have hd : 0<d := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
      rw [hx]; exact Nat.le_mul_of_pos_right _ hd
  have hs : circuitSteps cs = k+h+2 := by simp [cs,circuitSteps]; omega
  have ho : circuitOdds cs = k+h := by simp [cs,circuitOdds]
  rw [hs] at hub
  refine ⟨hh0,hub,z,p,?_⟩
  have hlo := chain_growth_lower p
  rw [hs,ho,show k+h+2=k+(h+2) by omega,pow_add (2:ℕ) k (h+2)] at hlo
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k from pow_pos (by decide) _)
  calc
    _ = 3^(k+h) * 2^k := by ring
    _ ≤ 3^(k+h) * (x+1) := Nat.mul_le_mul_left _ hh0
    _ ≤ _ := by simpa only [Nat.mul_assoc] using hlo

#print axioms chain_growth_lower
#print axioms least_pair_sandwich
end Collatz.Wave4D.Circuits

namespace Collatz.Wave4D.Circuits
open Collatz.Theory

/-- Transfer the explicit 57/200 cofactor separation to a rational log-height
    bound. Here d,e are the odd cofactors of the two successive valleys. -/
theorem cofactor_separation_nine_fourths {c f : Circuit} {x y z d e : ℕ}
    (hc : c.Fits x y) (hf : f.Fits y z)
    (hxd : x+1 = 2^c.rise*d) (hye : y+1 = 2^f.rise*e)
    (sep : (3^c.rise*d)^57 ≤ (d*e)^200) :
    (z+1)^4 ≤ (x+1)^9 := by
  have path := CircuitPath.cons hc (CircuitPath.cons hf (.nil z))
  obtain ⟨d',_,_,hx,ht,_⟩ := hc
  have heq := Nat.eq_of_mul_eq_mul_left (show 0<2^c.rise from by positivity) (hx.symm.trans hxd)
  subst d'
  have hd : 0<d := Nat.pos_of_ne_zero (by intro h; simp [h] at hxd)
  have he : 0<e := Nat.pos_of_ne_zero (by intro h; simp [h] at hye)
  let t : ℝ := 3^c.rise * (d:ℝ)
  let U : ℝ := (x:ℝ)+1
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have heR : 0 < (e:ℝ) := by exact_mod_cast he
  have htR : 0 < t := by dsimp [t]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have h1 : (2^f.rise : ℕ)*e ≤ 3^c.rise*d := by
    rw [← hye,← ht]
    gcongr
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h1R : (2:ℝ)^f.rise * e ≤ t := by dsimp [t]; exact_mod_cast h1
  have hcR : U = (2:ℝ)^c.rise*d := by dsimp [U]; exact_mod_cast hxd
  have logU := congrArg Real.log hcR
  rw [Real.log_mul (by positivity) hdR.ne',Real.log_pow] at logU
  have logT : Real.log t = c.rise*Real.log 3 + Real.log d := by
    dsimp [t]
    rw [Real.log_mul (by positivity) hdR.ne',Real.log_pow]
  have sR : t^57 ≤ ((d:ℝ)*e)^200 := by dsimp [t]; exact_mod_cast sep
  have s := Real.log_le_log (by positivity) sR
  rw [Real.log_pow,Real.log_pow,Real.log_mul hdR.ne' heR.ne'] at s
  push_cast at s
  have b := Real.log_le_log (by positivity) h1R
  rw [Real.log_mul (by positivity) heR.ne',Real.log_pow] at b
  have hab := Real.log_le_log (by positivity : (0:ℝ) < 3^41)
    (show (3:ℝ)^41 ≤ 2^65 by norm_num)
  rw [Real.log_pow, Real.log_pow] at hab
  push_cast at hab
  have capT : 41*Real.log t ≤ 65*Real.log U := by
    nlinarith only [logU,logT,Real.log_natCast_nonneg d,
      mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg c.rise)]
  let K := c.rise+f.rise
  have sum : 8200*(K:ℝ)*Real.log 2 ≤ 17495*Real.log U := by
    dsimp [K]; push_cast
    linarith only [s,b,logU,capT]
  have g := chain_growth path
  have gR : (2:ℝ)^K*((z:ℝ)+1) ≤ 3^K*U := by
    dsimp only [U]
    exact_mod_cast (show (2:ℕ)^K*(z+1) ≤ 3^K*(x+1) by simpa [K,circuitOdds] using g)
  have lg := Real.log_le_log (by positivity) gR
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hU.ne',
    Real.log_pow,Real.log_pow] at lg
  have lu : 0 ≤ Real.log U := Real.log_nonneg (by dsimp [U]; linarith [Nat.cast_nonneg x (α := ℝ)])
  have bound : 4*Real.log ((z:ℝ)+1) ≤ 9*Real.log U := by
    nlinarith only [lg,sum,lu, mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg K)]
  have final : ((z:ℝ)+1)^4 ≤ U^9 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simpa only [Real.log_pow,Nat.cast_ofNat] using bound
  dsimp only [U] at final
  exact_mod_cast final

private def smallPair (x : ℕ) : Bool :=
  let (_,y) := readCircuit x
  let (_,z) := readCircuit y
  decide ((z+1)^4 ≤ (x+1)^9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem small_pair_table :
    (List.range 500).all (fun j => smallPair (2*j+1)) = true := by decide +kernel

/-- Finite complementary range of the explicit separation theorem. -/
theorem small_pair_nine_fourths {c f : Circuit} {x y z : ℕ}
    (hc : c.Fits x y) (hf : f.Fits y z) (hx : x ≤ 1000) : (z+1)^4 ≤ (x+1)^9 := by
  have hr0 := readCircuit_spec hc
  obtain ⟨d,hr,_,hd,_,_⟩ := hc
  have h := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (power_two_even hr) d)
  have ho : x%2=1 := by omega
  have hh := List.all_eq_true.mp small_pair_table (x/2) (List.mem_range.mpr (by omega))
  rw [show 2*(x/2)+1=x by omega] at hh
  simpa [smallPair, hr0,readCircuit_spec hf] using hh

#print axioms cofactor_separation_nine_fourths
#print axioms small_pair_nine_fourths
end Collatz.Wave4D.Circuits
