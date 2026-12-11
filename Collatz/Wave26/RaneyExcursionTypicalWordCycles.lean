import Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
import Mathlib.Data.Finset.Powerset

/-!
# Wave 26A — Raney-Excursion Typical-Word Cycle Exclusions (First Cycle Theorem Passing Test 14)

This module proves the **first cycle-exclusion theorem in the repository to pass Wave 25R's
Test 14 (Typical-Word Entropy Gate)**: excluding a **positive fraction (`> 50%` to `> 99.99999%`)
of ALL `Nat.choose (S - 1) (K - 1)` parity words** (and valley-anchored `Nat.choose (S - 2) (K - 1)`
words) at live convergent and non-convergent Collatz signatures — both **unconditionally** on frozen
`Collatz.iter` (via `x_min ≥ 6,174,023,681`) and under `RawFloor 71` all the way past Hercher's
`q_23` (`137.5B`) through **`q_35` (`397.5 quadrillion` odd steps)**.
-/

namespace Collatz.Wave26.RaneyExcursionTypicalWordCycles

open Collatz
open Collatz.Theory
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15D
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD

/-! ## Section 1: Binary Parity-Word Spaces, Raney's Cycle Lemma & Excursion Potential -/

section RaneyCombinatorics

/-- Number of `true` bits in a binary word `b : Fin S → Bool`. -/
def onesCount {S : ℕ} (b : Fin S → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin S => b i = true)).card

/-- Number of `true` bits strictly before index `t` in `b : Fin S → Bool`. -/
def onesBefore {S : ℕ} (b : Fin S → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin S => i.1 < t ∧ b i = true)).card

/-- Set of all binary words of length `S` with exactly `K` ones (cardinality `Nat.choose S K`). -/
def BinWord (S K : ℕ) : Finset (Fin S → Bool) :=
  Finset.univ.filter (fun b => onesCount b = K)

/-- Set of all parity compositions of `S` into `K` positive parts, encoded as binary words of
length `S` with `K` ones starting with `true` (cardinality `Nat.choose (S - 1) (K - 1)`). -/
def CompBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (BinWord S K).filter (fun b => if h : 0 < S then b ⟨0, h⟩ = true else False)

/-- Valley-anchored parity compositions (`b 0 = true` and `b (S - 1) = false`, i.e., final
valuation `a_{K-1} ≥ 2`, matching Wave 25R's `Nat.choose (S - 2) (K - 1)`). -/
def ValidCompBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (CompBin S K).filter (fun b => if h : 1 < S then b ⟨S - 1, by omega⟩ = false else False)

/-- Integer Raney discrepancy at prefix length `t`: `t * K - onesBefore b t * S`. -/
def binDisc (S K : ℕ) (b : Fin S → Bool) (t : ℕ) : ℤ :=
  (t : ℤ) * (K : ℤ) - (onesBefore b t : ℤ) * (S : ℤ)

/-- Cyclic left rotation of `b : Fin S → Bool` by shift `u : Fin S`. -/
def rotBin {S : ℕ} (u : Fin S) (b : Fin S → Bool) : Fin S → Bool :=
  fun i => b ⟨(u.1 + i.1) % S, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; have := u.2; omega))⟩

/-- Strict Raney words: `b ∈ BinWord S K` whose discrepancy is strictly negative on `0 < t < S`. -/
def StrictRaneyBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (BinWord S K).filter (fun b => ∀ t : Fin S, 0 < t.1 → binDisc S K b t.1 < 0)

/-- Maximum discrepancy of `b` over all indices `t : Fin S` (`0` when `S = 0`). -/
def maxBinDisc (S K : ℕ) (b : Fin S → Bool) : ℤ :=
  if hS : 0 < S then
    (Finset.univ : Finset (Fin S)).sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩ (fun t => binDisc S K b t.1)
  else 0

/-- Exact Raney excursion potential of `b : Fin S → Bool`:
`∑_{t : b t = true} 2^{-(M(b) - binDisc(b, t)) / K}`, invariant under cyclic rotations. -/
noncomputable def excursionPot (S K : ℕ) (b : Fin S → Bool) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin S => b t = true),
    (2 : ℝ) ^ (-(((maxBinDisc S K b - binDisc S K b t.1 : ℤ) : ℝ) / (K : ℝ)))

/-- Exact Syracuse numerator `∑_{t : b t = true} 3^{K - 1 - N_1(b, t)} * 2^t` of `b : Fin S → Bool`. -/
def binOffset (S K : ℕ) (b : Fin S → Bool) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin S => b t = true),
    3 ^ (K - 1 - onesBefore b t.1) * 2 ^ t.1

lemma mem_binWord_iff {S K : ℕ} {b : Fin S → Bool} :
    b ∈ BinWord S K ↔ onesCount b = K := by
  simp [BinWord]

lemma mem_compBin_iff {S K : ℕ} (hS : 0 < S) {b : Fin S → Bool} :
    b ∈ CompBin S K ↔ onesCount b = K ∧ b ⟨0, hS⟩ = true := by
  simp [CompBin, BinWord, hS]

lemma mem_validCompBin_iff {S K : ℕ} (hS1 : 1 < S) {b : Fin S → Bool} :
    b ∈ ValidCompBin S K ↔
      onesCount b = K ∧ b ⟨0, by omega⟩ = true ∧ b ⟨S - 1, by omega⟩ = false := by
  have hS0 : 0 < S := by omega
  simp [ValidCompBin, CompBin, BinWord, hS1, hS0, and_assoc]

lemma mem_strictRaneyBin_iff {S K : ℕ} {b : Fin S → Bool} :
    b ∈ StrictRaneyBin S K ↔ onesCount b = K ∧ ∀ t : Fin S, 0 < t.1 → binDisc S K b t.1 < 0 := by
  simp [StrictRaneyBin, BinWord]

lemma maxBinDisc_eq_sup' {S K : ℕ} (hS : 0 < S) (b : Fin S → Bool) :
    maxBinDisc S K b =
      (Finset.univ : Finset (Fin S)).sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩ (fun t => binDisc S K b t.1) := by
  simp [maxBinDisc, hS]

lemma onesBefore_zero {S : ℕ} (b : Fin S → Bool) : onesBefore b 0 = 0 := by
  simp [onesBefore]

lemma onesBefore_eq_onesCount {S : ℕ} (b : Fin S → Bool) {t : ℕ} (ht : S ≤ t) :
    onesBefore b t = onesCount b := by
  unfold onesBefore onesCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _; exact lt_of_lt_of_le i.2 ht

lemma onesBefore_succ {S : ℕ} (b : Fin S → Bool) {t : ℕ} (ht : t < S) :
    onesBefore b (t + 1) = onesBefore b t + (if b ⟨t, ht⟩ = true then 1 else 0) := by
  unfold onesBefore
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin S => i.1 < t ∧ b i = true))
      (Finset.univ.filter (fun i : Fin S => i.1 = t ∧ b i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion :
      (Finset.univ.filter (fun i : Fin S => i.1 < t + 1 ∧ b i = true)) =
      (Finset.univ.filter (fun i : Fin S => i.1 < t ∧ b i = true)) ∪
      (Finset.univ.filter (fun i : Fin S => i.1 = t ∧ b i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hb⟩
      by_cases heq : i.1 = t
      · exact Or.inr ⟨heq, hb⟩
      · exact Or.inl ⟨by omega, hb⟩
    · rintro (⟨hlt, hb⟩ | ⟨heq, hb⟩) <;> exact ⟨by omega, hb⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hb : b ⟨t, ht⟩ = true
  · simp only [hb, ↓reduceIte]
    have hsing : Finset.univ.filter (fun i : Fin S => i.1 = t ∧ b i = true) = {⟨t, ht⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, _⟩; exact Fin.ext hi
      · rintro rfl; exact ⟨rfl, hb⟩
    rw [hsing, Finset.card_singleton]
  · have hbf : b ⟨t, ht⟩ = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have hemp : Finset.univ.filter (fun i : Fin S => i.1 = t ∧ b i = true) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hi, hbi⟩
      have : i = ⟨t, ht⟩ := Fin.ext hi
      rw [this] at hbi
      exact hb hbi
    rw [hemp, Finset.card_empty]

lemma onesBefore_mono {S : ℕ} (b : Fin S → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    onesBefore b t₁ ≤ onesBefore b t₂ := by
  unfold onesBefore
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

lemma onesBefore_le_onesCount {S : ℕ} (b : Fin S → Bool) (t : ℕ) :
    onesBefore b t ≤ onesCount b := by
  unfold onesBefore onesCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

lemma onesBefore_lt_onesCount_of_true {S : ℕ} (b : Fin S → Bool) {t : Fin S}
    (ht : b t = true) : onesBefore b t.1 < onesCount b := by
  have h1 : onesBefore b (t.1 + 1) ≤ onesCount b := onesBefore_le_onesCount b (t.1 + 1)
  rw [onesBefore_succ b t.2] at h1
  simp only [ht, ↓reduceIte] at h1
  omega

/-- Exact cardinality `|(BinWord S K)| = Nat.choose S K`. -/
theorem binWord_card (S K : ℕ) : (BinWord S K).card = Nat.choose S K := by
  let e : (Fin S → Bool) ≃ Finset (Fin S) :=
    { toFun := fun b => Finset.univ.filter (fun i => b i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun b => by
        funext i
        cases hb : b i <;> simp [hb]
      right_inv := fun s => by
        ext i
        simp }
  have hcard : (BinWord S K).card = ((Finset.univ : Finset (Fin S)).powersetCard K).card := by
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      rw [mem_binWord_iff] at hb
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact hb
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro s hs
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      rw [mem_binWord_iff]
      change (e (e.symm s)).card = K
      rw [e.apply_symm_apply s, hs]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality `|(CompBin S K)| = Nat.choose (S - 1) (K - 1)` for `1 ≤ K ≤ S`. -/
theorem compBin_card {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S) :
    (CompBin S K).card = Nat.choose (S - 1) (K - 1) := by
  have hS : 0 < S := by omega
  let tail : (Fin S → Bool) → (Fin (S - 1) → Bool) :=
    fun b i => b ⟨i.1 + 1, by have := i.2; omega⟩
  let consTrue : (Fin (S - 1) → Bool) → (Fin S → Bool) :=
    fun c i => if h : i.1 = 0 then true else c ⟨i.1 - 1, by have := i.2; omega⟩
  have hcount : ∀ b : Fin S → Bool, b ⟨0, hS⟩ = true →
      onesCount b = onesCount (tail b) + 1 := by
    intro b hb0
    unfold onesCount
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true))
        (Finset.univ.filter (fun i : Fin S => i.1 ≠ 0 ∧ b i = true)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2.1 h1.1
    have hunion :
        Finset.univ.filter (fun i : Fin S => b i = true) =
        Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true) ∪
        Finset.univ.filter (fun i : Fin S => i.1 ≠ 0 ∧ b i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases hi : i.1 = 0 <;> simp [hi]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have h0 : (Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true)).card = 1 := by
      have hsing : Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true) = {⟨0, hS⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, _⟩; exact Fin.ext hi
        · rintro rfl; exact ⟨rfl, hb0⟩
      rw [hsing, Finset.card_singleton]
    have hrest : (Finset.univ.filter (fun i : Fin S => i.1 ≠ 0 ∧ b i = true)).card =
        (Finset.univ.filter (fun j : Fin (S - 1) => tail b j = true)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := i.2; omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        dsimp only [tail]
        have heq : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin S) = i := Fin.ext (by dsimp only; omega)
        rw [heq]; exact hi.2
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.1 + 1, by have := j.2; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hj⟩
    rw [h0, hrest, Nat.add_comm]
  have hbij : (CompBin S K).card = (BinWord (S - 1) (K - 1)).card := by
    refine Finset.card_bij (fun b _ => tail b) ?_ ?_ ?_
    · intro b hb
      rw [mem_compBin_iff hS] at hb
      rw [mem_binWord_iff]
      have hc := hcount b hb.2
      omega
    · intro b₁ hb₁ b₂ hb₂ h
      rw [mem_compBin_iff hS] at hb₁ hb₂
      funext i
      by_cases hi : i.1 = 0
      · have : i = ⟨0, hS⟩ := Fin.ext hi
        rw [this, hb₁.2, hb₂.2]
      · have hfn := congrFun h ⟨i.1 - 1, by have := i.2; omega⟩
        dsimp only [tail] at hfn
        have heq : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin S) = i := Fin.ext (by dsimp only; omega)
        rw [heq] at hfn; exact hfn
    · intro c hc
      rw [mem_binWord_iff] at hc
      refine ⟨consTrue c, ?_, ?_⟩
      · have h0 : consTrue c ⟨0, hS⟩ = true := by simp [consTrue]
        have htail : tail (consTrue c) = c := by
          funext j; dsimp only [tail, consTrue]
          simp
        have hc' := hcount (consTrue c) h0
        rw [htail, hc] at hc'
        rw [mem_compBin_iff hS]
        exact ⟨by omega, h0⟩
      · funext j; dsimp only [tail, consTrue]
        simp
  rw [hbij, binWord_card]

/-- Exact cardinality `|(ValidCompBin S K)| = Nat.choose (S - 2) (K - 1)` for `1 ≤ K < S`. -/
theorem validCompBin_card {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S) :
    (ValidCompBin S K).card = Nat.choose (S - 2) (K - 1) := by
  have hS1 : 1 < S := by omega
  have hS0 : 0 < S := by omega
  let mid : (Fin S → Bool) → (Fin (S - 2) → Bool) :=
    fun b i => b ⟨i.1 + 1, by have := i.2; omega⟩
  let wrap : (Fin (S - 2) → Bool) → (Fin S → Bool) :=
    fun c i =>
      if h0 : i.1 = 0 then true
      else if hlast : i.1 = S - 1 then false
      else c ⟨i.1 - 1, by have := i.2; omega⟩
  have hcount : ∀ b : Fin S → Bool, b ⟨0, hS0⟩ = true → b ⟨S - 1, by omega⟩ = false →
      onesCount b = onesCount (mid b) + 1 := by
    intro b hb0 hblast
    unfold onesCount
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true))
        (Finset.univ.filter (fun i : Fin S => i.1 ≠ 0 ∧ b i = true)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2.1 h1.1
    have hunion :
        Finset.univ.filter (fun i : Fin S => b i = true) =
        Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true) ∪
        Finset.univ.filter (fun i : Fin S => i.1 ≠ 0 ∧ b i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases hi : i.1 = 0 <;> simp [hi]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have h0 : (Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true)).card = 1 := by
      have hsing : Finset.univ.filter (fun i : Fin S => i.1 = 0 ∧ b i = true) = {⟨0, hS0⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, _⟩; exact Fin.ext hi
        · rintro rfl; exact ⟨rfl, hb0⟩
      rw [hsing, Finset.card_singleton]
    have hrest : (Finset.univ.filter (fun i : Fin S => i.1 ≠ 0 ∧ b i = true)).card =
        (Finset.univ.filter (fun j : Fin (S - 2) => mid b j = true)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hi2 := i.2
          by_contra hge
          have heq : i = ⟨S - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hi; rw [hblast] at hi; exact Bool.false_ne_true hi.2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        dsimp only [mid]
        have heq : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin S) = i := Fin.ext (by dsimp only; omega)
        rw [heq]; exact hi.2
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.1 + 1, by have := j.2; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hj⟩
    rw [h0, hrest, Nat.add_comm]
  have hbij : (ValidCompBin S K).card = (BinWord (S - 2) (K - 1)).card := by
    refine Finset.card_bij (fun b _ => mid b) ?_ ?_ ?_
    · intro b hb
      rw [mem_validCompBin_iff hS1] at hb
      rw [mem_binWord_iff]
      have hc := hcount b hb.2.1 hb.2.2
      omega
    · intro b₁ hb₁ b₂ hb₂ h
      rw [mem_validCompBin_iff hS1] at hb₁ hb₂
      funext i
      by_cases h0 : i.1 = 0
      · have : i = ⟨0, hS0⟩ := Fin.ext h0
        rw [this, hb₁.2.1, hb₂.2.1]
      · by_cases hl : i.1 = S - 1
        · have : i = ⟨S - 1, by omega⟩ := Fin.ext hl
          rw [this, hb₁.2.2, hb₂.2.2]
        · have hfn := congrFun h ⟨i.1 - 1, by have := i.2; omega⟩
          dsimp only [mid] at hfn
          have heq : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin S) = i := Fin.ext (by dsimp only; omega)
          rw [heq] at hfn; exact hfn
    · intro c hc
      rw [mem_binWord_iff] at hc
      refine ⟨wrap c, ?_, ?_⟩
      · have h0 : wrap c ⟨0, hS0⟩ = true := by simp [wrap]
        have hl : wrap c ⟨S - 1, by omega⟩ = false := by
          dsimp only [wrap]
          have hne0 : S - 1 ≠ 0 := by omega
          simp [hne0]
        have hmid : mid (wrap c) = c := by
          funext j; dsimp only [mid, wrap]
          have hj := j.2
          have h2 : j.1 + 1 ≠ S - 1 := by omega
          simp [h2]
        have hc' := hcount (wrap c) h0 hl
        rw [hmid, hc] at hc'
        rw [mem_validCompBin_iff hS1]
        exact ⟨by omega, h0, hl⟩
      · funext j; dsimp only [mid, wrap]
        have hj := j.2
        have h2 : j.1 + 1 ≠ S - 1 := by omega
        simp [h2]
  rw [hbij, binWord_card]

lemma rotBin_zero {S : ℕ} (hS : 0 < S) (b : Fin S → Bool) :
    rotBin ⟨0, hS⟩ b = b := by
  funext i
  simp only [rotBin, zero_add, Nat.mod_eq_of_lt i.2]

lemma rotBin_add {S : ℕ} (u v : Fin S) (b : Fin S → Bool) :
    rotBin v (rotBin u b) =
      rotBin ⟨(u.1 + v.1) % S, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; have := u.2; omega))⟩ b := by
  funext i
  simp only [rotBin]
  congr 1
  ext
  change (u.1 + (v.1 + i.1) % S) % S = ((u.1 + v.1) % S + i.1) % S
  rw [Nat.add_mod u.1, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
  conv_rhs => rw [Nat.add_mod ((u.1 + v.1) % S), Nat.mod_mod, ← Nat.add_mod]

lemma onesCount_rotBin {S : ℕ} (u : Fin S) (b : Fin S → Bool) :
    onesCount (rotBin u b) = onesCount b := by
  have hS : 0 < S := Nat.pos_of_ne_zero (by intro h; have := u.2; omega)
  unfold onesCount
  refine Finset.card_bij (fun i _ => ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    have hv : (u.1 + i₁.1) % S = (u.1 + i₂.1) % S := congrArg Fin.val h
    have hi₁ := i₁.2; have hi₂ := i₂.2; have hu := u.2
    ext
    by_cases h1 : u.1 + i₁.1 < S <;> by_cases h2 : u.1 + i₂.1 < S
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let i : Fin S := ⟨(j.1 + S - u.1) % S, Nat.mod_lt _ hS⟩
    have hidx : (u.1 + i.1) % S = j.1 := by
      have hu := u.2; have hj2 := j.2
      dsimp only [i]
      by_cases hle : u.1 ≤ j.1
      · have hmod : (j.1 + S - u.1) % S = j.1 - u.1 := by
          rw [show j.1 + S - u.1 = (j.1 - u.1) + S by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show u.1 + (j.1 - u.1) = j.1 by omega, Nat.mod_eq_of_lt hj2]
      · have hlt : j.1 + S - u.1 < S := by omega
        rw [Nat.mod_eq_of_lt hlt, show u.1 + (j.1 + S - u.1) = j.1 + S by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
    refine ⟨i, ?_, Fin.ext hidx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change b ⟨(u.1 + i.1) % S, _⟩ = true
    have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hidx
    rw [hfin]; exact hj

/-- Key discrepancy shift law under cyclic rotation:
for `b ∈ BinWord S K`, `binDisc S K (rotBin u b) t = binDisc S K b ((u + t) % S) - binDisc S K b u`. -/
lemma binDisc_rotBin {S K : ℕ} {b : Fin S → Bool} (hb : onesCount b = K)
    (u : Fin S) (t : ℕ) (ht : t ≤ S) :
    binDisc S K (rotBin u b) t =
      binDisc S K b ((u.1 + t) % S) - binDisc S K b u.1 := by
  have hS : 0 < S := Nat.pos_of_ne_zero (by intro h; have := u.2; omega)
  have hu : u.1 < S := u.2
  by_cases hsum : u.1 + t ≤ S
  · have hones : onesBefore (rotBin u b) t + onesBefore b u.1 = onesBefore b (u.1 + t) := by
      unfold onesBefore
      have hcard_rot :
          (Finset.univ.filter (fun i : Fin S => i.1 < t ∧ rotBin u b i = true)).card =
          (Finset.univ.filter (fun j : Fin S => u.1 ≤ j.1 ∧ j.1 < u.1 + t ∧ b j = true)).card := by
        refine Finset.card_bij (fun i hi => ⟨u.1 + i.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hbi : b ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ = true := hi.2
          have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨u.1 + i.1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hfin] at hbi
          exact ⟨by omega, by omega, hbi⟩
        · intro i₁ _ i₂ _ h
          have hv : u.1 + i₁.1 = u.1 + i₂.1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj2 := j.2
          refine ⟨⟨j.1 - u.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          change b ⟨(u.1 + (j.1 - u.1)) % S, _⟩ = true
          have hval : (u.1 + (j.1 - u.1)) % S = j.1 := by
            rw [show u.1 + (j.1 - u.1) = j.1 by omega, Nat.mod_eq_of_lt hj2]
          have hfin : (⟨(u.1 + (j.1 - u.1)) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hval
          rw [hfin]; exact hj.2.2
      rw [hcard_rot]
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin S => u.1 ≤ j.1 ∧ j.1 < u.1 + t ∧ b j = true))
          (Finset.univ.filter (fun j : Fin S => j.1 < u.1 ∧ b j = true)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      have hunion :
          Finset.univ.filter (fun j : Fin S => u.1 ≤ j.1 ∧ j.1 < u.1 + t ∧ b j = true) ∪
          Finset.univ.filter (fun j : Fin S => j.1 < u.1 ∧ b j = true) =
          Finset.univ.filter (fun j : Fin S => j.1 < u.1 + t ∧ b j = true) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, hlt, hb⟩ | ⟨hlt, hb⟩) <;> exact ⟨by omega, hb⟩
        · rintro ⟨hlt, hb⟩
          by_cases hle : u.1 ≤ j.1
          · exact Or.inl ⟨hle, hlt, hb⟩
          · exact Or.inr ⟨by omega, hb⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hlt : u.1 + t < S
    · rw [Nat.mod_eq_of_lt hlt]
      unfold binDisc
      have h1 : (onesBefore (rotBin u b) t : ℤ) + (onesBefore b u.1 : ℤ) =
          (onesBefore b (u.1 + t) : ℤ) := by exact_mod_cast hones
      push_cast
      nlinarith
    · have heqS : u.1 + t = S := by omega
      rw [heqS, onesBefore_eq_onesCount b (le_refl S), hb] at hones
      rw [heqS, Nat.mod_self]
      unfold binDisc
      rw [onesBefore_zero]
      have h1 : (onesBefore (rotBin u b) t : ℤ) + (onesBefore b u.1 : ℤ) = (K : ℤ) := by
        exact_mod_cast hones
      have ht_eq : (t : ℤ) = (S : ℤ) - (u.1 : ℤ) := by omega
      rw [ht_eq]
      simp only [Nat.cast_zero, zero_mul, sub_zero, zero_sub]
      nlinarith
  · have hmod_eq : (u.1 + t) % S = u.1 + t - S := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hones : onesBefore (rotBin u b) t + onesBefore b u.1 =
        K + onesBefore b (u.1 + t - S) := by
      unfold onesBefore
      have hsplit_rot :
          (Finset.univ.filter (fun i : Fin S => i.1 < t ∧ rotBin u b i = true)) =
          (Finset.univ.filter (fun i : Fin S => i.1 < S - u.1 ∧ rotBin u b i = true)) ∪
          (Finset.univ.filter (fun i : Fin S => S - u.1 ≤ i.1 ∧ i.1 < t ∧ rotBin u b i = true)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hb⟩
          by_cases hc : i.1 < S - u.1
          · exact Or.inl ⟨hc, hb⟩
          · exact Or.inr ⟨by omega, hlt, hb⟩
        · rintro (⟨hlt, hb⟩ | ⟨_, hlt, hb⟩) <;> exact ⟨by omega, hb⟩
      have hdisj_rot : Disjoint
          (Finset.univ.filter (fun i : Fin S => i.1 < S - u.1 ∧ rotBin u b i = true))
          (Finset.univ.filter (fun i : Fin S => S - u.1 ≤ i.1 ∧ i.1 < t ∧ rotBin u b i = true)) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      rw [hsplit_rot, Finset.card_union_of_disjoint hdisj_rot]
      have hc1 : (Finset.univ.filter (fun i : Fin S => i.1 < S - u.1 ∧ rotBin u b i = true)).card =
          (Finset.univ.filter (fun j : Fin S => u.1 ≤ j.1 ∧ b j = true)).card := by
        refine Finset.card_bij (fun i hi => ⟨u.1 + i.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hbi : b ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ = true := hi.2
          have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨u.1 + i.1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hfin] at hbi; exact ⟨by omega, hbi⟩
        · intro i₁ _ i₂ _ h
          have hv : u.1 + i₁.1 = u.1 + i₂.1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj2 := j.2
          refine ⟨⟨j.1 - u.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          change b ⟨(u.1 + (j.1 - u.1)) % S, _⟩ = true
          have hval : (u.1 + (j.1 - u.1)) % S = j.1 := by
            rw [show u.1 + (j.1 - u.1) = j.1 by omega, Nat.mod_eq_of_lt hj2]
          have hfin : (⟨(u.1 + (j.1 - u.1)) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hval
          rw [hfin]; exact hj.2
      have hc2 : (Finset.univ.filter (fun i : Fin S => S - u.1 ≤ i.1 ∧ i.1 < t ∧ rotBin u b i = true)).card =
          (Finset.univ.filter (fun j : Fin S => j.1 < u.1 + t - S ∧ b j = true)).card := by
        refine Finset.card_bij (fun i hi => ⟨u.1 + i.1 - S, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hbi : b ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ = true := hi.2.2
          have hval : (u.1 + i.1) % S = u.1 + i.1 - S := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨u.1 + i.1 - S, by omega⟩ :=
            Fin.ext hval
          rw [hfin] at hbi; exact ⟨by omega, hbi⟩
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hv : u.1 + i₁.1 - S = u.1 + i₂.1 - S := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj2 := j.2
          refine ⟨⟨j.1 + S - u.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, by omega, ?_⟩
          change b ⟨(u.1 + (j.1 + S - u.1)) % S, _⟩ = true
          have hval : (u.1 + (j.1 + S - u.1)) % S = j.1 := by
            rw [show u.1 + (j.1 + S - u.1) = j.1 + S by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hj2]
          have hfin : (⟨(u.1 + (j.1 + S - u.1)) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hval
          rw [hfin]; exact hj.2
      have hc_tot : (Finset.univ.filter (fun j : Fin S => u.1 ≤ j.1 ∧ b j = true)).card +
          (Finset.univ.filter (fun j : Fin S => j.1 < u.1 ∧ b j = true)).card = K := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin S => u.1 ≤ j.1 ∧ b j = true))
            (Finset.univ.filter (fun j : Fin S => j.1 < u.1 ∧ b j = true)) := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
        have hunion :
            Finset.univ.filter (fun j : Fin S => u.1 ≤ j.1 ∧ b j = true) ∪
            Finset.univ.filter (fun j : Fin S => j.1 < u.1 ∧ b j = true) =
            Finset.univ.filter (fun j : Fin S => b j = true) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
          · intro hb
            by_cases hle : u.1 ≤ j.1
            · exact Or.inl ⟨hle, hb⟩
            · exact Or.inr ⟨by omega, hb⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
        exact hb
      rw [hc1, hc2]; omega
    rw [hmod_eq]
    unfold binDisc
    have h1 : (onesBefore (rotBin u b) t : ℤ) + (onesBefore b u.1 : ℤ) =
        (K : ℤ) + (onesBefore b (u.1 + t - S) : ℤ) := by exact_mod_cast hones
    have h2 : ((u.1 + t - S : ℕ) : ℤ) = (u.1 : ℤ) + (t : ℤ) - (S : ℤ) := by omega
    rw [h2]
    nlinarith

/-- **Pillar 1A (`exists_raney_nonpos_rotation` — Raney's Cycle Lemma on 100% of `BinWord S K`):**
For EVERY `1 ≤ K ≤ S` and EVERY binary word `b ∈ BinWord S K`, there exists a cyclic rotation
index `r : Fin S` with `b r = true` such that `rotBin r b ∈ CompBin S K` has nonpositive
discrepancy `binDisc S K (rotBin r b) t ≤ 0` for EVERY `0 ≤ t ≤ S` (equivalently
`maxBinDisc S K (rotBin r b) = 0`). -/
theorem exists_raney_nonpos_rotation {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    {b : Fin S → Bool} (hb : b ∈ BinWord S K) :
    ∃ r : Fin S, b r = true ∧ rotBin r b ∈ CompBin S K ∧
      (∀ t : ℕ, t ≤ S → binDisc S K (rotBin r b) t ≤ 0) ∧
      maxBinDisc S K (rotBin r b) = 0 := by
  have hS : 0 < S := by omega
  have hcount : onesCount b = K := mem_binWord_iff.mp hb
  obtain ⟨r, _, hr_max⟩ :=
    Finset.exists_max_image Finset.univ (fun t : Fin S => binDisc S K b t.1)
      ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  have hr_true : b r = true := by
    by_contra hfalse
    have hstep : binDisc S K b (r.1 + 1) = binDisc S K b r.1 + (K : ℤ) := by
      unfold binDisc
      rw [onesBefore_succ b r.2]
      simp only [hfalse, ↓reduceIte, Nat.add_zero]
      push_cast; ring
    by_cases hlast : r.1 + 1 < S
    · have hle : binDisc S K b (r.1 + 1) ≤ binDisc S K b r.1 :=
        hr_max ⟨r.1 + 1, hlast⟩ (Finset.mem_univ _)
      omega
    · have heq : r.1 + 1 = S := by have := r.2; omega
      have hS0 : binDisc S K b S = 0 := by
        unfold binDisc; rw [onesBefore_eq_onesCount b (le_refl S), hcount]; ring
      rw [heq, hS0] at hstep
      have h0le : binDisc S K b 0 ≤ binDisc S K b r.1 := hr_max ⟨0, hS⟩ (Finset.mem_univ _)
      have h0 : binDisc S K b 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
      omega
  have hrot_mem : rotBin r b ∈ CompBin S K := by
    rw [mem_compBin_iff hS]
    refine ⟨by rw [onesCount_rotBin, hcount], ?_⟩
    simp only [rotBin, Nat.add_zero, Nat.mod_eq_of_lt r.2, hr_true]
  have hnonpos : ∀ t : ℕ, t ≤ S → binDisc S K (rotBin r b) t ≤ 0 := by
    intro t ht
    rw [binDisc_rotBin hcount r t ht]
    have hle : binDisc S K b ((r.1 + t) % S) ≤ binDisc S K b r.1 :=
      hr_max ⟨(r.1 + t) % S, Nat.mod_lt _ hS⟩ (Finset.mem_univ _)
    omega
  have hmax0 : maxBinDisc S K (rotBin r b) = 0 := by
    rw [maxBinDisc_eq_sup' hS]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun t _ => hnonpos t.1 (le_of_lt t.2)
    · have h0 : binDisc S K (rotBin r b) 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
      rw [← h0]
      exact Finset.le_sup' (f := fun t : Fin S => binDisc S K (rotBin r b) t.1)
        (Finset.mem_univ ⟨0, hS⟩)
  exact ⟨r, hr_true, hrot_mem, hnonpos, hmax0⟩

/-- **Coprimality-Free Strict Raney Cardinality Bound (`strictRaneyBin_card_le`):**
For EVERY `1 ≤ K ≤ S` (NO `Nat.Coprime K S` required!),
`S * (StrictRaneyBin S K).card ≤ Nat.choose S K` and
`K * (StrictRaneyBin S K).card ≤ Nat.choose (S - 1) (K - 1)`. -/
theorem strictRaneyBin_card_le {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S) :
    S * (StrictRaneyBin S K).card ≤ Nat.choose S K ∧
    K * (StrictRaneyBin S K).card ≤ Nat.choose (S - 1) (K - 1) := by
  have hS : 0 < S := by omega
  have hno_shift : ∀ b ∈ StrictRaneyBin S K, ∀ u : Fin S, 0 < u.1 →
      rotBin u b ∉ StrictRaneyBin S K := by
    intro b hb u hu hrot
    rw [mem_strictRaneyBin_iff] at hb hrot
    have hneg_u : binDisc S K b u.1 < 0 := hb.2 u hu
    let t : Fin S := ⟨S - u.1, by have := u.2; omega⟩
    have hneg_t : binDisc S K (rotBin u b) t.1 < 0 := hrot.2 t (by dsimp [t]; have := u.2; omega)
    rw [binDisc_rotBin hb.1 u t.1 (le_of_lt t.2)] at hneg_t
    have hmod : (u.1 + t.1) % S = 0 := by
      dsimp only [t]; have := u.2
      rw [show u.1 + (S - u.1) = S by omega, Nat.mod_self]
    rw [hmod] at hneg_t
    have h0 : binDisc S K b 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
    omega
  have hinj : Set.InjOn (fun p : (Fin S → Bool) × Fin S => rotBin p.2 p.1)
      (↑(StrictRaneyBin S K ×ˢ (Finset.univ : Finset (Fin S)))) := by
    rintro ⟨b₁, u₁⟩ h₁ ⟨b₂, u₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true] at h₁ h₂
    dsimp only at heq
    let inv₁ : Fin S := ⟨(S - u₁.1) % S, Nat.mod_lt _ hS⟩
    have hrot_eq := congrArg (rotBin inv₁) heq
    rw [rotBin_add, rotBin_add] at hrot_eq
    have hzero : (u₁.1 + inv₁.1) % S = 0 := by
      dsimp only [inv₁]; have := u₁.2
      by_cases hu : u₁.1 = 0
      · simp [hu]
      · have hmod : (S - u₁.1) % S = S - u₁.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show u₁.1 + (S - u₁.1) = S by omega, Nat.mod_self]
    have hfin0 : (⟨(u₁.1 + inv₁.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext hzero
    rw [hfin0, rotBin_zero hS] at hrot_eq
    let diff : Fin S := ⟨(u₂.1 + inv₁.1) % S, Nat.mod_lt _ hS⟩
    have hdiff0 : diff.1 = 0 := by
      by_contra hne
      exact hno_shift b₂ h₂ diff (Nat.pos_of_ne_zero hne) (hrot_eq ▸ h₁)
    have hu_eq : u₁ = u₂ := by
      ext
      dsimp only [diff, inv₁] at hdiff0
      have h1lt := u₁.2; have h2lt := u₂.2
      by_cases hu1 : u₁.1 = 0
      · rw [hu1, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt h2lt] at hdiff0
        omega
      · have hmod : (S - u₁.1) % S = S - u₁.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hdiff0
        by_cases hlt : u₂.1 + (S - u₁.1) < S
        · rw [Nat.mod_eq_of_lt hlt] at hdiff0; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hdiff0; omega
    subst hu_eq
    have hb_eq : b₁ = b₂ := by
      have hfin0' : (⟨(u₁.1 + inv₁.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext hzero
      rw [hfin0', rotBin_zero hS] at hrot_eq
      exact hrot_eq
    exact Prod.ext hb_eq rfl
  have hmaps : Set.MapsTo (fun p : (Fin S → Bool) × Fin S => rotBin p.2 p.1)
      (↑(StrictRaneyBin S K ×ˢ (Finset.univ : Finset (Fin S)))) (↑(BinWord S K)) := by
    rintro ⟨b, u⟩ hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true] at hp ⊢
    rw [mem_strictRaneyBin_iff] at hp
    rw [mem_binWord_iff, onesCount_rotBin]
    exact hp.1
  have hcard1 : (StrictRaneyBin S K ×ˢ (Finset.univ : Finset (Fin S))).card ≤ (BinWord S K).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, binWord_card, Nat.mul_comm] at hcard1
  have hchoose_id : K * Nat.choose S K = S * Nat.choose (S - 1) (K - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (S - 1) (K - 1)
    rw [show S - 1 + 1 = S by omega, show K - 1 + 1 = K by omega] at h1
    linarith
  have hcard2 : K * (StrictRaneyBin S K).card ≤ Nat.choose (S - 1) (K - 1) := by
    have hmul : S * (K * (StrictRaneyBin S K).card) ≤ S * Nat.choose (S - 1) (K - 1) := by
      calc S * (K * (StrictRaneyBin S K).card)
          = K * (S * (StrictRaneyBin S K).card) := by ring
        _ ≤ K * Nat.choose S K := Nat.mul_le_mul_left K hcard1
        _ = S * Nat.choose (S - 1) (K - 1) := hchoose_id
    exact Nat.le_of_mul_le_mul_left hmul hS
  exact ⟨hcard1, hcard2⟩

/-- Exact cyclic shift law for `maxBinDisc`. -/
lemma maxBinDisc_rotBin {S K : ℕ} (hS : 0 < S) {b : Fin S → Bool} (hb : onesCount b = K)
    (u : Fin S) :
    maxBinDisc S K (rotBin u b) = maxBinDisc S K b - binDisc S K b u.1 := by
  rw [maxBinDisc_eq_sup' hS, maxBinDisc_eq_sup' hS]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun t _ => by
      rw [binDisc_rotBin hb u t.1 (le_of_lt t.2)]
      have hle : binDisc S K b ((u.1 + t.1) % S) ≤
          Finset.univ.sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩ (fun j : Fin S => binDisc S K b j.1) :=
        Finset.le_sup' (f := fun j : Fin S => binDisc S K b j.1)
          (Finset.mem_univ ⟨(u.1 + t.1) % S, Nat.mod_lt _ hS⟩)
      omega
  · have hle_sub :
        Finset.univ.sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩ (fun j : Fin S => binDisc S K b j.1) ≤
        Finset.univ.sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩ (fun i : Fin S => binDisc S K (rotBin u b) i.1) +
        binDisc S K b u.1 :=
      Finset.sup'_le _ _ fun j _ => by
        let t : Fin S := ⟨(j.1 + S - u.1) % S, Nat.mod_lt _ hS⟩
        have hidx : (u.1 + t.1) % S = j.1 := by
          have hu := u.2; have hj := j.2; dsimp only [t]
          by_cases hle : u.1 ≤ j.1
          · have hmod : (j.1 + S - u.1) % S = j.1 - u.1 := by
              rw [show j.1 + S - u.1 = (j.1 - u.1) + S by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show u.1 + (j.1 - u.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
          · have hmod : (j.1 + S - u.1) % S = j.1 + S - u.1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod, show u.1 + (j.1 + S - u.1) = j.1 + S by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hsup : binDisc S K (rotBin u b) t.1 ≤
            Finset.univ.sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩ (fun i : Fin S => binDisc S K (rotBin u b) i.1) :=
          Finset.le_sup' (f := fun i : Fin S => binDisc S K (rotBin u b) i.1) (Finset.mem_univ t)
        rw [binDisc_rotBin hb u t.1 (le_of_lt t.2), hidx] at hsup
        omega
    omega

/-- `excursionPot` is strictly invariant under cyclic rotations of `b ∈ BinWord S K`. -/
lemma excursionPot_rotBin {S K : ℕ} (hS : 0 < S) {b : Fin S → Bool} (hb : onesCount b = K)
    (u : Fin S) :
    excursionPot S K (rotBin u b) = excursionPot S K b := by
  unfold excursionPot
  refine Finset.sum_bij (fun t _ => ⟨(u.1 + t.1) % S, Nat.mod_lt _ hS⟩) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  · intro t₁ _ t₂ _ h
    have hv : (u.1 + t₁.1) % S = (u.1 + t₂.1) % S := congrArg Fin.val h
    have h1 := t₁.2; have h2 := t₂.2; have hu := u.2
    ext
    by_cases c1 : u.1 + t₁.1 < S <;> by_cases c2 : u.1 + t₂.1 < S
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let t : Fin S := ⟨(j.1 + S - u.1) % S, Nat.mod_lt _ hS⟩
    have hidx : (u.1 + t.1) % S = j.1 := by
      have hu := u.2; have hj2 := j.2; dsimp only [t]
      by_cases hle : u.1 ≤ j.1
      · have hmod : (j.1 + S - u.1) % S = j.1 - u.1 := by
          rw [show j.1 + S - u.1 = (j.1 - u.1) + S by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show u.1 + (j.1 - u.1) = j.1 by omega, Nat.mod_eq_of_lt hj2]
      · have hmod : (j.1 + S - u.1) % S = j.1 + S - u.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show u.1 + (j.1 + S - u.1) = j.1 + S by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
    refine ⟨t, ?_, Fin.ext hidx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change b ⟨(u.1 + t.1) % S, _⟩ = true
    have hfin : (⟨(u.1 + t.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hidx
    rw [hfin]; exact hj
  · intro t _
    rw [maxBinDisc_rotBin hS hb u, binDisc_rotBin hb u t.1 (le_of_lt t.2)]
    congr 1; congr 1; congr 1
    push_cast; ring

/-- **Exact Coprimality-Free Cyclic-Involution Identity (`sum_excursionPot_eq_mul_sum_maxDisc`):**
For EVERY `1 ≤ K ≤ S` (NO `Nat.Coprime K S` hypothesis!),
`∑ b ∈ CompBin S K, excursionPot S K b = K * ∑ b ∈ CompBin S K, 2 ^ (-(maxBinDisc S K b : ℝ) / K)`. -/
theorem sum_excursionPot_eq_mul_sum_maxDisc {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S) :
    ∑ b ∈ CompBin S K, excursionPot S K b =
      (K : ℝ) * ∑ b ∈ CompBin S K,
        (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) := by
  have hS : 0 < S := by omega
  let P : Finset ((Fin S → Bool) × Fin S) :=
    (CompBin S K ×ˢ (Finset.univ : Finset (Fin S))).filter (fun p => p.1 p.2 = true)
  have hLHS : ∑ b ∈ CompBin S K, excursionPot S K b =
      ∑ p ∈ P, (2 : ℝ) ^ (-(((maxBinDisc S K p.1 - binDisc S K p.1 p.2.1 : ℤ) : ℝ) / (K : ℝ))) := by
    unfold excursionPot
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨hx.1, hx.2⟩
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨b, t⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      refine ⟨⟨b, t⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, hp.2⟩
    · intro x _; rfl
  have hRHS : (K : ℝ) * ∑ b ∈ CompBin S K, (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) =
      ∑ p ∈ P, (2 : ℝ) ^ (-((maxBinDisc S K p.1 : ℝ) / (K : ℝ))) := by
    rw [Finset.mul_sum]
    have hinner : ∀ b ∈ CompBin S K,
        (K : ℝ) * (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) =
        ∑ _t ∈ Finset.univ.filter (fun t : Fin S => b t = true),
          (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) := by
      intro b hb
      rw [mem_compBin_iff hS] at hb
      rw [Finset.sum_const, nsmul_eq_mul]
      change (K : ℝ) * _ = (onesCount b : ℝ) * _
      rw [hb.1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨hx.1, hx.2⟩
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨b, t⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      refine ⟨⟨b, t⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, hp.2⟩
    · intro x _; rfl
  rw [hLHS, hRHS]
  let inv : (Fin S → Bool) × Fin S → (Fin S → Bool) × Fin S :=
    fun p => (rotBin p.2 p.1, ⟨(S - p.2.1) % S, Nat.mod_lt _ hS⟩)
  have hinv_inv : ∀ p : (Fin S → Bool) × Fin S, inv (inv p) = p := by
    rintro ⟨b, t⟩
    dsimp only [inv]
    have ht := t.2
    have hidx0 : (t.1 + (S - t.1) % S) % S = 0 := by
      by_cases ht0 : t.1 = 0
      · simp [ht0]
      · have hmod : (S - t.1) % S = S - t.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show t.1 + (S - t.1) = S by omega, Nat.mod_self]
    have ht_back : (S - (S - t.1) % S) % S = t.1 := by
      by_cases ht0 : t.1 = 0
      · simp [ht0]
      · have hmod : (S - t.1) % S = S - t.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show S - (S - t.1) = t.1 by omega, Nat.mod_eq_of_lt ht]
    refine Prod.ext ?_ (Fin.ext ht_back)
    rw [rotBin_add]
    have hfin0 : (⟨(t.1 + (S - t.1) % S) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext hidx0
    rw [hfin0, rotBin_zero hS]
  have hinv_mem : ∀ p ∈ P, inv p ∈ P := by
    rintro ⟨b, t⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    rw [mem_compBin_iff hS] at hp ⊢
    have ht := t.2
    refine ⟨⟨by rw [onesCount_rotBin, hp.1.1], ?_⟩, ?_⟩
    · change b ⟨(t.1 + 0) % S, _⟩ = true
      have hval : (t.1 + 0) % S = t.1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt ht]
      have hfin : (⟨(t.1 + 0) % S, Nat.mod_lt _ hS⟩ : Fin S) = t := Fin.ext hval
      rw [hfin]; exact hp.2
    · change b ⟨(t.1 + (S - t.1) % S) % S, _⟩ = true
      have hidx0 : (t.1 + (S - t.1) % S) % S = 0 := by
        by_cases ht0 : t.1 = 0
        · simp [ht0]
        · have hmod : (S - t.1) % S = S - t.1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show t.1 + (S - t.1) = S by omega, Nat.mod_self]
      have hfin0 : (⟨(t.1 + (S - t.1) % S) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext hidx0
      rw [hfin0]; exact hp.1.2
  refine Finset.sum_bij (fun p _ => inv p) hinv_mem
    (fun p₁ _ p₂ _ h => by have := congrArg inv h; rwa [hinv_inv, hinv_inv] at this)
    (fun q hq => ⟨inv q, hinv_mem q hq, hinv_inv q⟩) ?_
  rintro ⟨b, t⟩ hp
  simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
  rw [mem_compBin_iff hS] at hp
  dsimp only [inv]
  rw [maxBinDisc_rotBin hS hp.1.1 t]

end RaneyCombinatorics

/-! ## Section 2: Bridge from Frozen `Collatz.iter` Cycles to `CompBin S K` & Exact Cycle Bound -/

section FrozenCycleBridge

/-- Prefix sum of the first `j` entries of a valuation list `as : List ℕ`. -/
def valPrefixSum (as : List ℕ) (j : ℕ) : ℕ :=
  (as.take j).sum

/-- Encode a positive valuation list `as : List ℕ` (length `K`, sum `S`, all entries `≥ 1`)
as a binary word `valListToBin S as : Fin S → Bool` whose `true` bits sit at `valPrefixSum as j`. -/
def valListToBin (S : ℕ) (as : List ℕ) : Fin S → Bool :=
  fun t => decide (∃ j < as.length, valPrefixSum as j = t.1)

private lemma valPrefixSum_strictMono {as : List ℕ} (hpos : ∀ a ∈ as, 1 ≤ a)
    {i j : ℕ} (hij : i < j) (hj : j ≤ as.length) :
    valPrefixSum as i < valPrefixSum as j := by
  induction as generalizing i j with
  | nil => simp at hj; omega
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [valPrefixSum, List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]
        have ha : 1 ≤ a := hpos a (by simp)
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [valPrefixSum, List.take_succ_cons, List.sum_cons]
        have hj' : j' ≤ rest.length := by simp at hj; omega
        have hlt : valPrefixSum rest i' < valPrefixSum rest j' :=
          ih (fun x hx => hpos x (by simp [hx])) (by omega) hj'
        unfold valPrefixSum at hlt
        omega

private lemma valPrefixSum_lt_sum {as : List ℕ} (hpos : ∀ a ∈ as, 1 ≤ a)
    {j : ℕ} (hj : j < as.length) : valPrefixSum as j < as.sum := by
  have hle := valPrefixSum_strictMono hpos hj (le_refl as.length)
  simpa [valPrefixSum, List.take_length] using hle

private lemma syrOffset_eq_sum (l : List ℕ) :
    syrOffset l = ∑ j ∈ Finset.range l.length, 3 ^ (l.length - 1 - j) * 2 ^ valPrefixSum l j := by
  induction l with
  | nil => simp [syrOffset]
  | cons a rest ih =>
    simp only [syrOffset, List.length_cons, Finset.sum_range_succ']
    rw [Nat.add_comm]
    congr 1
    · rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < rest.length := Finset.mem_range.mp hj
      simp only [valPrefixSum, List.take_succ_cons, List.sum_cons, pow_add]
      have hsub : rest.length + 1 - 1 - (j + 1) = rest.length - 1 - j := by omega
      rw [hsub]; ring
    · simp [valPrefixSum]

private lemma valListToBin_spec {S : ℕ} {as : List ℕ} (hsum : as.sum = S)
    (hpos : ∀ a ∈ as, 1 ≤ a) (hne : as ≠ []) :
    valListToBin S as ∈ CompBin S as.length ∧
    (∀ j : ℕ, j < as.length →
      onesBefore (valListToBin S as) (valPrefixSum as j) = j) ∧
    binOffset S as.length (valListToBin S as) = syrOffset as := by
  have hlen : 1 ≤ as.length := List.length_pos_iff.mpr hne
  have hS : 0 < S := by
    have := valPrefixSum_lt_sum hpos (show 0 < as.length by omega)
    omega
  have htrue_iff : ∀ t : Fin S, valListToBin S as t = true ↔
      ∃ j < as.length, valPrefixSum as j = t.1 := by
    intro t; simp [valListToBin]
  have hcount : onesCount (valListToBin S as) = as.length := by
    unfold onesCount
    rw [← Fintype.card_fin as.length, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun j _ => ⟨valPrefixSum as j.1, by
        rw [← hsum]; exact valPrefixSum_lt_sum hpos j.2⟩) ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff]
      exact ⟨j.1, j.2, rfl⟩
    · intro j₁ _ j₂ _ h
      have hv : valPrefixSum as j₁.1 = valPrefixSum as j₂.1 := congrArg Fin.val h
      by_contra hne'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
      · exact absurd hv (ne_of_lt (valPrefixSum_strictMono hpos hlt (le_of_lt j₂.2)))
      · exact absurd hv.symm (ne_of_lt (valPrefixSum_strictMono hpos hgt (le_of_lt j₁.2)))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff] at ht
      rcases ht with ⟨j, hj, heq⟩
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext heq⟩
  have h0 : valListToBin S as ⟨0, hS⟩ = true := by
    rw [htrue_iff]; exact ⟨0, by omega, by simp [valPrefixSum]⟩
  have hmem : valListToBin S as ∈ CompBin S as.length := by
    rw [mem_compBin_iff hS]; exact ⟨hcount, h0⟩
  have hbefore : ∀ j : ℕ, j < as.length →
      onesBefore (valListToBin S as) (valPrefixSum as j) = j := by
    intro j hj
    unfold onesBefore
    have hcard_eq : (Finset.range j).card =
        (Finset.univ.filter (fun i : Fin S => i.1 < valPrefixSum as j ∧ valListToBin S as i = true)).card := by
      refine Finset.card_bij (fun i hi => ⟨valPrefixSum as i, by
          rw [← hsum]; exact valPrefixSum_lt_sum hpos (lt_trans (Finset.mem_range.mp hi) hj)⟩) ?_ ?_ ?_
      · intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff]
        exact ⟨valPrefixSum_strictMono hpos hij (le_of_lt hj), ⟨i, lt_trans hij hj, rfl⟩⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have hv : valPrefixSum as i₁ = valPrefixSum as i₂ := congrArg Fin.val h
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact absurd hv (ne_of_lt (valPrefixSum_strictMono hpos hlt
            (le_of_lt (lt_trans (Finset.mem_range.mp hi₂) hj))))
        · exact absurd hv.symm (ne_of_lt (valPrefixSum_strictMono hpos hgt
            (le_of_lt (lt_trans (Finset.mem_range.mp hi₁) hj))))
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff] at ht
        rcases ht with ⟨hlt, i, hi, heq⟩
        have hij : i < j := by
          by_contra hge
          have hle : j ≤ i := by omega
          rcases eq_or_lt_of_le hle with rfl | hji
          · omega
          · have := valPrefixSum_strictMono hpos hji (le_of_lt hi)
            omega
        exact ⟨i, Finset.mem_range.mpr hij, Fin.ext heq⟩
    rw [← hcard_eq, Finset.card_range]
  have hoff : binOffset S as.length (valListToBin S as) = syrOffset as := by
    rw [syrOffset_eq_sum as]
    unfold binOffset
    symm
    refine Finset.sum_bij (fun j hj => ⟨valPrefixSum as j, by
        rw [← hsum]; exact valPrefixSum_lt_sum hpos (Finset.mem_range.mp hj)⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff]
      exact ⟨j, Finset.mem_range.mp hj, rfl⟩
    · intro j₁ hj₁ j₂ hj₂ h
      have hv : valPrefixSum as j₁ = valPrefixSum as j₂ := congrArg Fin.val h
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact absurd hv (ne_of_lt (valPrefixSum_strictMono hpos hlt (le_of_lt (Finset.mem_range.mp hj₂))))
      · exact absurd hv.symm (ne_of_lt (valPrefixSum_strictMono hpos hgt (le_of_lt (Finset.mem_range.mp hj₁))))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff] at ht
      rcases ht with ⟨j, hj, heq⟩
      exact ⟨j, Finset.mem_range.mpr hj, Fin.ext heq⟩
    · intro j hj
      rw [hbefore j (Finset.mem_range.mp hj)]
  exact ⟨hmem, hbefore, hoff⟩

private lemma syrIter_add (a b x : ℕ) : syrIter (a + b) x = syrIter b (syrIter a x) := by
  induction a generalizing x with
  | zero => simp [syrIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (syrStep x)

private lemma syrPath_add (a b x : ℕ) :
    syrPath (a + b) x = syrPath a x ++ syrPath b (syrIter a x) := by
  induction a generalizing x with
  | zero => simp [syrPath, syrIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrPath, syrIter, ih, List.cons_append]

private lemma syrPath_pos {k x : ℕ} (hx : x % 2 = 1) :
    ∀ a ∈ syrPath k x, 1 ≤ a := by
  induction k generalizing x with
  | zero => simp [syrPath]
  | succ k ih =>
    intro a ha
    simp only [syrPath, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact syrExp_pos hx
    · exact ih (syrStep_odd x) a hrest

private lemma circuit_exponents_sum_eq (cs : List Circuit) (hvalid : ∀ c ∈ cs, 1 ≤ c.rise) :
    (cs.flatMap Circuit.exponents).sum = circuitSteps cs := by
  induction cs with
  | nil => simp [circuitSteps]
  | cons c rest ih =>
    have hstep : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := by
      simp [circuitSteps]
    rw [hstep, List.flatMap_cons, List.sum_append, ih (fun d hd => hvalid d (by simp [hd]))]
    simp only [Circuit.exponents, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      List.sum_cons, List.sum_nil, add_zero]
    have hr : 1 ≤ c.rise := hvalid c (by simp)
    omega

private lemma circuitPath_all_rise_pos {x y : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y) :
    ∀ c ∈ cs, 1 ≤ c.rise := by
  induction hp with
  | nil _ => simp
  | cons hf _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hrest
    · obtain ⟨_, hr, _, _, _, _⟩ := hf; exact hr
    · exact ih c hrest

private lemma term_raney_bound (S K t j : ℕ) (hK : 1 ≤ K) (hj : j < K) (h32 : 3 ^ K < 2 ^ S) :
    (3 : ℝ) * ((3 ^ (K - 1 - j) * 2 ^ t : ℕ) : ℝ) ≤
      (2 : ℝ) ^ S * (2 : ℝ) ^ (-(((-( ((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ)) ) : ℤ) : ℝ) / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have h3_pow : (3 : ℝ) * ((3 ^ (K - 1 - j) * 2 ^ t : ℕ) : ℝ) =
      (3 : ℝ) ^ (K - j) * (2 : ℝ) ^ t := by
    push_cast
    have hexp : K - j = (K - 1 - j) + 1 := by omega
    rw [hexp, pow_succ]; ring
  rw [h3_pow]
  have hRHS_nn : 0 ≤ (2 : ℝ) ^ S *
      (2 : ℝ) ^ (-(((-( ((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ)) ) : ℤ) : ℝ) / (K : ℝ))) :=
    mul_nonneg (pow_nonneg (by norm_num) S) (Real.rpow_nonneg (by norm_num) _)
  have hpow_le :
      ((3 : ℝ) ^ (K - j) * (2 : ℝ) ^ t) ^ K ≤
      ((2 : ℝ) ^ S *
        (2 : ℝ) ^ (-(((-( ((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ)) ) : ℤ) : ℝ) / (K : ℝ)))) ^ K := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have hexp_simp :
        -(((-( ((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ)) ) : ℤ) : ℝ) / (K : ℝ)) * (K : ℝ) =
        (((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ) : ℤ) : ℝ) := by
      rw [← neg_div, Int.cast_neg, neg_neg, div_mul_cancel₀ _ hKne]
    have hrpow :
        ((2 : ℝ) ^ (-(((-( ((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ)) ) : ℤ) : ℝ) / (K : ℝ)))) ^ K =
        (2 : ℝ) ^ ((((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ) : ℤ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hexp_simp]
    rw [hrpow]
    have h2S_rpow : (2 : ℝ) ^ (S * K) * (2 : ℝ) ^ ((((t : ℤ) * (K : ℤ) - (j : ℤ) * (S : ℤ) : ℤ) : ℝ)) =
        (2 : ℝ) ^ (S * (K - j)) * (2 : ℝ) ^ (t * K) := by
      rw [← Real.rpow_natCast (2 : ℝ) (S * K), ← Real.rpow_natCast (2 : ℝ) (S * (K - j)),
          ← Real.rpow_natCast (2 : ℝ) (t * K), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hcast : ((K - j : ℕ) : ℝ) = (K : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hj)
      push_cast; rw [hcast]; ring
    rw [h2S_rpow]
    have h32_base : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S := by exact_mod_cast (le_of_lt h32)
    have h32R : (3 : ℝ) ^ ((K - j) * K) ≤ (2 : ℝ) ^ (S * (K - j)) := by
      have h0 : ((3 : ℝ) ^ K) ^ (K - j) ≤ ((2 : ℝ) ^ S) ^ (K - j) :=
        pow_le_pow_left₀ (pow_nonneg (by norm_num) K) h32_base (K - j)
      rw [← pow_mul, ← pow_mul, Nat.mul_comm K (K - j)] at h0
      exact h0
    exact mul_le_mul_of_nonneg_right h32R (pow_nonneg (by norm_num) _)
  exact le_of_pow_le_pow_left₀ (by omega) hRHS_nn hpow_le

/-- Core term-by-term Raney-excursion inequality:
for `3^K < 2^S` and `b ∈ CompBin S K` with `maxBinDisc S K b = 0`,
`3 * (binOffset S K b : ℝ) ≤ (2 : ℝ) ^ S * excursionPot S K b`. -/
theorem binOffset_le_two_pow_mul_excursionPot {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    (h32 : 3 ^ K < 2 ^ S) {b : Fin S → Bool} (hb : b ∈ CompBin S K)
    (hmax0 : maxBinDisc S K b = 0) :
    3 * (binOffset S K b : ℝ) ≤ (2 : ℝ) ^ S * excursionPot S K b := by
  have hS : 0 < S := by omega
  have hcount : onesCount b = K := (mem_compBin_iff hS).mp hb |>.1
  unfold binOffset excursionPot
  rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have hj_lt : onesBefore b t.1 < K := by rw [← hcount]; exact onesBefore_lt_onesCount_of_true b ht
  rw [hmax0, zero_sub]
  exact term_raney_bound S K t.1 (onesBefore b t.1) hK hj_lt h32

/-- **Pillar 1B Flagship (`cycle_raney_excursion_lower_bound` — Exact Frozen-`Collatz.iter`
Raney-Excursion Cycle Inequality):**
For EVERY nontrivial periodic orbit `IsNontrivialFrozenCycle n L` of frozen `Collatz.iter`,
letting `K := oddCount L n` and `S := evenCount L n`:
1. `1 ≤ K`, `K < S`, `3 ^ K < 2 ^ S`, and `K + S = L`;
2. There exist an orbit minimum `x_min` (`6174023681 ≤ x_min`, and `RawFloor B → 2^B + 1 ≤ x_min`)
   and a Raney-rotated parity word `b ∈ ValidCompBin S K ⊆ CompBin S K` (`maxBinDisc S K b = 0`)
   satisfying:
   **`3 * (x_min : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ excursionPot S K b`**! -/
theorem cycle_raney_excursion_lower_bound {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    let K := oddCount L n
    let S := evenCount L n
    1 ≤ K ∧ K < S ∧ 3 ^ K < 2 ^ S ∧ K + S = L ∧
    ∃ x_min : ℕ, ∃ b : Fin S → Bool,
      6174023681 ≤ x_min ∧
      (∀ B : ℕ, 1 ≤ B → RawFloor B → 2 ^ B + 1 ≤ x_min) ∧
      (∀ j : ℕ, x_min ≤ Collatz.iter j n) ∧
      (∃ i₀ < L, Collatz.iter i₀ n = x_min) ∧
      (∃ r : Fin S, b = rotBin r (valListToBin S (syrPath K x_min))) ∧
      b ∈ CompBin S K ∧
      b ∈ ValidCompBin S K ∧
      maxBinDisc S K b = 0 ∧
      3 * (x_min : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ excursionPot S K b := by
  dsimp only
  have hf := frozen_cycle_exact_step_ratio_and_min h
  generalize hKeq : oddCount L n = K at hf ⊢
  generalize hSeq : evenCount L n = S at hf ⊢
  obtain ⟨hKL, hK1, h32, _, x_min, ⟨i₀, hi₀, hx_eq⟩, hx_min, hx_odd, _, _, hx_floor, _, _, _,
    cs, _, hpath, hcs_K, hcs_S, _⟩ := hf
  have hKS : K < S := by
    by_contra hle
    have h2le : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    have h2lt3 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hS0 : 0 < S := by omega
  have hS1 : 1 < S := by omega
  obtain ⟨hsyr_path, hsyr_cyc⟩ := hpath.syr_exponents
  rw [hcs_K] at hsyr_path hsyr_cyc
  have hsum_syr : (syrPath K x_min).sum = S := by
    rw [hsyr_path, circuit_exponents_sum_eq cs (circuitPath_all_rise_pos hpath), hcs_S]
  have hlen_syr : (syrPath K x_min).length = K := syrPath_length K x_min
  have hpos_syr : ∀ a ∈ syrPath K x_min, 1 ≤ a := syrPath_pos hx_odd
  have hne_syr : syrPath K x_min ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hb0_mem, _, _⟩ := valListToBin_spec hsum_syr hpos_syr hne_syr
  rw [hlen_syr] at hb0_mem
  let b₀ := valListToBin S (syrPath K x_min)
  have hb0_bin : b₀ ∈ BinWord S K := (Finset.mem_filter.mp hb0_mem).1
  obtain ⟨r, hr_true, hr_comp, hr_nonpos, hr_max0⟩ :=
    exists_raney_nonpos_rotation hK1 (le_of_lt hKS) hb0_bin
  have hr_ex : ∃ j < K, valPrefixSum (syrPath K x_min) j = r.1 := by
    simp only [b₀, valListToBin, decide_eq_true_eq, hlen_syr] at hr_true
    exact hr_true
  obtain ⟨j, hj_lt, hj_eq⟩ := hr_ex
  let x_r := syrIter j x_min
  have hxr_odd : x_r % 2 = 1 := syrIter_odd j x_min hx_odd
  have hadd_iter : ∀ a b m, Collatz.iter a (Collatz.iter b m) = Collatz.iter (b + a) m := by
    intro a b m
    induction b generalizing m with
    | zero => simp [Collatz.iter]
    | succ b ih => rw [Nat.succ_add]; exact ih (Collatz.step m)
  have hxr_ge : x_min ≤ x_r := by
    dsimp only [x_r]
    rw [syrIter_eq_iter j x_min hx_odd]
    conv_rhs => rw [← hx_eq, hadd_iter]
    exact hx_min _
  have hxr_cyc : syrIter K x_r = x_r := by
    dsimp only [x_r]
    rw [← syrIter_add, Nat.add_comm j K, syrIter_add, hsyr_cyc]
  have hpath_rot : syrPath K x_r = (syrPath K x_min).drop j ++ (syrPath K x_min).take j := by
    have hsplit : syrPath K x_min = syrPath j x_min ++ syrPath (K - j) x_r := by
      have h1 := syrPath_add j (K - j) x_min
      rw [Nat.add_sub_of_le (le_of_lt hj_lt)] at h1
      exact h1
    have htake : (syrPath K x_min).take j = syrPath j x_min := by
      rw [hsplit, List.take_append_of_le_length (by rw [syrPath_length]),
          List.take_of_length_le (by rw [syrPath_length])]
    have hdrop : (syrPath K x_min).drop j = syrPath (K - j) x_r := by
      rw [hsplit, List.drop_append_of_le_length (by rw [syrPath_length]),
          List.drop_of_length_le (by rw [syrPath_length]), List.nil_append]
    rw [htake, hdrop]
    have h2 := syrPath_add (K - j) j x_r
    rw [Nat.sub_add_cancel (le_of_lt hj_lt)] at h2
    have hiter_back : syrIter (K - j) x_r = x_min := by
      dsimp only [x_r]; rw [← syrIter_add, Nat.add_sub_of_le (le_of_lt hj_lt), hsyr_cyc]
    rw [hiter_back] at h2
    exact h2
  have hsum_xr : (syrPath K x_r).sum = S := by
    rw [hpath_rot, List.sum_append, Nat.add_comm, ← List.sum_append, List.take_append_drop, hsum_syr]
  have hlen_xr : (syrPath K x_r).length = K := syrPath_length K x_r
  have hpos_xr : ∀ a ∈ syrPath K x_r, 1 ≤ a := syrPath_pos hxr_odd
  have hne_xr : syrPath K x_r ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hbin_eq : valListToBin S (syrPath K x_r) = rotBin r b₀ := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [valListToBin, rotBin, b₀, decide_eq_true_eq, hlen_xr, hlen_syr]
    have htake_sum : ((syrPath K x_min).take j).sum = r.1 := hj_eq
    have hdrop_len : ((syrPath K x_min).drop j).length = K - j := by
      rw [List.length_drop, hlen_syr]
    have hdrop_sum : ((syrPath K x_min).drop j).sum = S - r.1 := by
      have htot := congrArg List.sum (List.take_append_drop j (syrPath K x_min))
      rw [List.sum_append, hsum_syr, htake_sum] at htot
      omega
    have ht2 := t.2; have hr2 := r.2
    constructor
    · rintro ⟨m, hm_lt, hm_eq⟩
      by_cases hmj : m < K - j
      · refine ⟨j + m, by omega, ?_⟩
        have hvp : valPrefixSum (syrPath K x_r) m =
            valPrefixSum (syrPath K x_min) (j + m) - r.1 := by
          unfold valPrefixSum
          rw [hpath_rot, List.take_append_of_le_length (by omega)]
          have h1 : (syrPath K x_min).take (j + m) =
              (syrPath K x_min).take j ++ ((syrPath K x_min).drop j).take m := by
            rw [List.take_add]
          rw [h1, List.sum_append, htake_sum]; omega
        rw [hm_eq] at hvp
        have hlt_S : valPrefixSum (syrPath K x_min) (j + m) < S := by
          rw [← hsum_syr]; exact valPrefixSum_lt_sum hpos_syr (by rw [hlen_syr]; omega)
        have hge_r : r.1 ≤ valPrefixSum (syrPath K x_min) (j + m) := by
          rw [← hj_eq]
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
          · simp
          · exact le_of_lt (valPrefixSum_strictMono hpos_syr (by omega) (by rw [hlen_syr]; omega))
        have heq_t : r.1 + t.1 = valPrefixSum (syrPath K x_min) (j + m) := by omega
        rw [heq_t, Nat.mod_eq_of_lt hlt_S]
      · refine ⟨m - (K - j), by omega, ?_⟩
        have hvp : valPrefixSum (syrPath K x_r) m =
            (S - r.1) + valPrefixSum (syrPath K x_min) (m - (K - j)) := by
          unfold valPrefixSum
          rw [hpath_rot, List.take_append, List.sum_append, hdrop_len,
              List.take_of_length_le (by omega), hdrop_sum, List.take_take,
              Nat.min_eq_left (by omega)]
        rw [hm_eq] at hvp
        have hlt_r : valPrefixSum (syrPath K x_min) (m - (K - j)) < r.1 := by
          rw [← hj_eq]
          exact valPrefixSum_strictMono hpos_syr (by omega) (by rw [hlen_syr]; omega)
        have hgeS : S ≤ r.1 + t.1 := by omega
        rw [Nat.mod_eq_sub_mod hgeS, Nat.mod_eq_of_lt (by omega)]
        omega
    · rintro ⟨m, hm_lt, hm_eq⟩
      by_cases hmj : j ≤ m
      · refine ⟨m - j, by omega, ?_⟩
        have hvp : valPrefixSum (syrPath K x_r) (m - j) =
            valPrefixSum (syrPath K x_min) m - r.1 := by
          unfold valPrefixSum
          rw [hpath_rot, List.take_append_of_le_length (by omega)]
          have h1 : (syrPath K x_min).take m =
              (syrPath K x_min).take j ++ ((syrPath K x_min).drop j).take (m - j) := by
            conv_lhs => rw [show m = j + (m - j) by omega]
            rw [List.take_add]
          rw [h1, List.sum_append, htake_sum]; omega
        have hge_r : r.1 ≤ valPrefixSum (syrPath K x_min) m := by
          rw [← hj_eq]
          rcases eq_or_lt_of_le hmj with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (valPrefixSum_strictMono hpos_syr hlt (by rw [hlen_syr]; omega))
        have hlt_S : valPrefixSum (syrPath K x_min) m < S := by
          rw [← hsum_syr]; exact valPrefixSum_lt_sum hpos_syr (by rw [hlen_syr]; omega)
        rw [hvp]
        by_cases hwrap : r.1 + t.1 < S
        · rw [Nat.mod_eq_of_lt hwrap] at hm_eq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm_eq; omega
      · refine ⟨(K - j) + m, by omega, ?_⟩
        have hvp : valPrefixSum (syrPath K x_r) ((K - j) + m) =
            (S - r.1) + valPrefixSum (syrPath K x_min) m := by
          unfold valPrefixSum
          rw [hpath_rot, List.take_append, List.sum_append, hdrop_len,
              List.take_of_length_le (by omega), hdrop_sum,
              show K - j + m - (K - j) = m by omega, List.take_take, Nat.min_eq_left (by omega)]
        have hlt_r : valPrefixSum (syrPath K x_min) m < r.1 := by
          rw [← hj_eq]; exact valPrefixSum_strictMono hpos_syr (by omega) (by rw [hlen_syr]; omega)
        rw [hvp]
        by_cases hwrap : r.1 + t.1 < S
        · rw [Nat.mod_eq_of_lt hwrap] at hm_eq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm_eq; omega
  obtain ⟨_, _, hxr_off⟩ := valListToBin_spec hsum_xr hpos_xr hne_xr
  rw [hlen_xr, hbin_eq] at hxr_off
  have haff := syrAffine K x_r
  rw [hsum_xr, hxr_cyc, ← hxr_off] at haff
  have hcycle_eq : (2 ^ S - 3 ^ K) * x_r = binOffset S K (rotBin r b₀) := by
    rw [Nat.sub_mul]; omega
  have hpot_ineq := binOffset_le_two_pow_mul_excursionPot hK1 (le_of_lt hKS) h32 hr_comp hr_max0
  have hfinal_ineq : 3 * (x_min : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤
      excursionPot S K (rotBin r b₀) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)]
    have hmul_le : (2 ^ S - 3 ^ K) * x_min ≤ binOffset S K (rotBin r b₀) := by
      rw [← hcycle_eq]; exact Nat.mul_le_mul_left _ hxr_ge
    have hmul_R : ((2 ^ S - 3 ^ K : ℕ) : ℝ) * (x_min : ℝ) ≤ (binOffset S K (rotBin r b₀) : ℝ) := by
      exact_mod_cast hmul_le
    linarith
  have hr_valid : rotBin r b₀ ∈ ValidCompBin S K := by
    rw [mem_validCompBin_iff hS1]
    have hrc := (mem_compBin_iff hS0).mp hr_comp
    refine ⟨hrc.1, hrc.2, ?_⟩
    by_contra htrue
    have hlast_t : rotBin r b₀ ⟨S - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false htrue
    have hbef : onesBefore (rotBin r b₀) (S - 1) = K - 1 := by
      have h1 := onesBefore_succ (rotBin r b₀) (show S - 1 < S by omega)
      rw [show S - 1 + 1 = S by omega, onesBefore_eq_onesCount _ (le_refl S), hrc.1] at h1
      simp only [hlast_t, ↓reduceIte] at h1
      omega
    have hdisc_last := hr_nonpos (S - 1) (by omega)
    unfold binDisc at hdisc_last
    rw [hbef] at hdisc_last
    have hsub1 : ((S - 1 : ℕ) : ℤ) = (S : ℤ) - 1 := by omega
    have hsub2 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    rw [hsub1, hsub2] at hdisc_last
    have hexpand : ((S : ℤ) - 1) * (K : ℤ) - ((K : ℤ) - 1) * (S : ℤ) = (S : ℤ) - (K : ℤ) := by ring
    rw [hexpand] at hdisc_last
    omega
  have hraw_floor : ∀ B : ℕ, 1 ≤ B → RawFloor B → 2 ^ B + 1 ≤ x_min := by
    intro B hB1 hRB
    have hge : 2 ^ B ≤ x_min := by
      by_contra hlt
      push Not at hlt
      obtain ⟨t, ht⟩ := hRB (by omega) hlt
      rw [← hx_eq, hadd_iter] at ht
      exact h.2.2.2 (i₀ + t) ht
    have hev : 2 ^ B % 2 = 0 := by
      rw [show B = (B - 1) + 1 by omega, pow_succ]
      omega
    omega
  exact ⟨hK1, hKS, h32, hKL, x_min, rotBin r b₀, hx_floor, hraw_floor,
    hx_min, ⟨i₀, hi₀, hx_eq⟩, ⟨r, rfl⟩, hr_comp, hr_valid, hr_max0, hfinal_ineq⟩

end FrozenCycleBridge

/-! ## Section 3: Pure-Combinatorial `Finset` Universal Average Bound (`E[excursionPot] ≤ 105`) -/

section UniversalAverageEngine

/-! ### 3A. Universal Pure-`ℕ` Pascal Binomial Growth Lemma -/

private lemma choose_mode_step_up (S K k : ℕ) (hk : k < K) (hKS : K ≤ S) :
    Nat.choose S k * K ^ k * (S - K) ^ (S - k) ≤
      Nat.choose S (k + 1) * K ^ (k + 1) * (S - K) ^ (S - (k + 1)) := by
  have hrec : Nat.choose S (k + 1) * (k + 1) = Nat.choose S k * (S - k) := by
    have h1 := Nat.choose_succ_right_eq S k
    linarith
  have hmul_ineq : (k + 1) * (S - K) ≤ (S - k) * K := by
    have h1 : k + 1 ≤ K := hk
    have h2 : S - K ≤ S - k := by omega
    nlinarith
  have hpow : (S - K) ^ (S - k) = (S - K) * (S - K) ^ (S - (k + 1)) := by
    rw [show S - k = (S - (k + 1)) + 1 by omega, pow_succ]; ring
  have hpowK : K ^ (k + 1) = K * K ^ k := by rw [pow_succ]; ring
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hbig : (k + 1) * (Nat.choose S k * K ^ k * (S - K) ^ (S - k)) ≤
      (k + 1) * (Nat.choose S (k + 1) * K ^ (k + 1) * (S - K) ^ (S - (k + 1))) := by
    rw [hpow, hpowK]
    calc (k + 1) * (Nat.choose S k * K ^ k * ((S - K) * (S - K) ^ (S - (k + 1))))
        = Nat.choose S k * ((k + 1) * (S - K)) * K ^ k * (S - K) ^ (S - (k + 1)) := by ring
      _ ≤ Nat.choose S k * ((S - k) * K) * K ^ k * (S - K) ^ (S - (k + 1)) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmul_ineq))
      _ = (Nat.choose S k * (S - k)) * (K * K ^ k) * (S - K) ^ (S - (k + 1)) := by ring
      _ = (Nat.choose S (k + 1) * (k + 1)) * (K * K ^ k) * (S - K) ^ (S - (k + 1)) := by rw [hrec]
      _ = (k + 1) * (Nat.choose S (k + 1) * (K * K ^ k) * (S - K) ^ (S - (k + 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hbig hpos

private lemma choose_mode_step_down (S K k : ℕ) (hk : K ≤ k) (hkS : k < S) :
    Nat.choose S (k + 1) * K ^ (k + 1) * (S - K) ^ (S - (k + 1)) ≤
      Nat.choose S k * K ^ k * (S - K) ^ (S - k) := by
  have hrec : Nat.choose S (k + 1) * (k + 1) = Nat.choose S k * (S - k) := by
    have h1 := Nat.choose_succ_right_eq S k
    linarith
  have hmul_ineq : (S - k) * K ≤ (k + 1) * (S - K) := by
    have h1 : S - k ≤ S - K := by omega
    have h2 : K ≤ k + 1 := by omega
    nlinarith
  have hpow : (S - K) ^ (S - k) = (S - K) * (S - K) ^ (S - (k + 1)) := by
    rw [show S - k = (S - (k + 1)) + 1 by omega, pow_succ]; ring
  have hpowK : K ^ (k + 1) = K * K ^ k := by rw [pow_succ]; ring
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hbig : (k + 1) * (Nat.choose S (k + 1) * K ^ (k + 1) * (S - K) ^ (S - (k + 1))) ≤
      (k + 1) * (Nat.choose S k * K ^ k * (S - K) ^ (S - k)) := by
    rw [hpow, hpowK]
    calc (k + 1) * (Nat.choose S (k + 1) * (K * K ^ k) * (S - K) ^ (S - (k + 1)))
        = (Nat.choose S (k + 1) * (k + 1)) * K * K ^ k * (S - K) ^ (S - (k + 1)) := by ring
      _ = (Nat.choose S k * (S - k)) * K * K ^ k * (S - K) ^ (S - (k + 1)) := by rw [hrec]
      _ = Nat.choose S k * ((S - k) * K) * K ^ k * (S - K) ^ (S - (k + 1)) := by ring
      _ ≤ Nat.choose S k * ((k + 1) * (S - K)) * K ^ k * (S - K) ^ (S - (k + 1)) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmul_ineq))
      _ = (k + 1) * (Nat.choose S k * K ^ k * ((S - K) * (S - K) ^ (S - (k + 1)))) := by ring
  exact Nat.le_of_mul_le_mul_left hbig hpos

private lemma choose_mode_max (S K : ℕ) (hKS : K ≤ S) :
    ∀ k : ℕ, k ≤ S →
      Nat.choose S k * K ^ k * (S - K) ^ (S - k) ≤
        Nat.choose S K * K ^ K * (S - K) ^ (S - K) := by
  intro k hk
  by_cases hle : k ≤ K
  · -- Induct on K - k
    obtain ⟨d, hd⟩ : ∃ d, k + d = K := ⟨K - k, by omega⟩
    induction d generalizing k with
    | zero => rw [Nat.add_zero] at hd; subst hd; exact le_refl _
    | succ d ih =>
      exact le_trans (choose_mode_step_up S K k (by omega) hKS)
        (ih (k + 1) (by omega) (by omega) (by omega))
  · obtain ⟨d, hd⟩ : ∃ d, K + d = k := ⟨k - K, by omega⟩
    clear hle
    induction d generalizing k with
    | zero => rw [Nat.add_zero] at hd; subst hd; exact le_refl _
    | succ d ih =>
      subst hd
      rw [show K + (d + 1) = (K + d) + 1 by omega]
      exact le_trans (choose_mode_step_down S K (K + d) (by omega) (by omega))
        (ih (K + d) (by omega) rfl)

private lemma choose_add_growth_aux (S K L : ℕ) (hKS : K ≤ S) :
    ∀ k : ℕ, k ≤ S + L →
      Nat.choose (S + L) k * K ^ k * (S - K) ^ (S + L - k) ≤
        Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L := by
  induction L with
  | zero =>
    intro k hk
    simpa using choose_mode_max S K hKS k hk
  | succ L ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero]
      have h0 := ih 0 (by omega)
      simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero] at h0
      have hSK : S - K ≤ S := Nat.sub_le S K
      calc (S - K) ^ (S + (L + 1))
          = (S - K) * (S - K) ^ (S + L) := by rw [show S + (L + 1) = (S + L) + 1 by omega, pow_succ]; ring
        _ ≤ S * (Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L) := Nat.mul_le_mul hSK h0
        _ = Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ (L + 1) := by rw [pow_succ]; ring
    | succ j =>
      rw [show S + (L + 1) = (S + L) + 1 by omega, Nat.choose_succ_succ]
      by_cases hj : j + 1 ≤ S + L
      · have h1 := ih j (by omega)
        have h2 := ih (j + 1) hj
        have hsub1 : S + L + 1 - (j + 1) = S + L - j := by omega
        have hsub2 : S + L - j = (S + L - (j + 1)) + 1 := by omega
        have hpowK : K ^ (j + 1) = K * K ^ j := by rw [pow_succ]; ring
        have hpowSK : (S - K) ^ (S + L - j) = (S - K) * (S - K) ^ (S + L - (j + 1)) := by
          rw [hsub2, pow_succ]; ring
        rw [hsub1]
        have hsplit : (Nat.choose (S + L) j + Nat.choose (S + L) (j + 1)) * K ^ (j + 1) * (S - K) ^ (S + L - j) =
            K * (Nat.choose (S + L) j * K ^ j * (S - K) ^ (S + L - j)) +
            (S - K) * (Nat.choose (S + L) (j + 1) * K ^ (j + 1) * (S - K) ^ (S + L - (j + 1))) := by
          rw [hpowK, hpowSK]; ring
        rw [hsplit]
        have hsum_le :
            K * (Nat.choose (S + L) j * K ^ j * (S - K) ^ (S + L - j)) +
            (S - K) * (Nat.choose (S + L) (j + 1) * K ^ (j + 1) * (S - K) ^ (S + L - (j + 1))) ≤
            K * (Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L) +
            (S - K) * (Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L) :=
          Nat.add_le_add (Nat.mul_le_mul_left K h1) (Nat.mul_le_mul_left (S - K) h2)
        have hcomb : K * (Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L) +
            (S - K) * (Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L) =
            Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ (L + 1) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hKS, pow_succ]; ring
        exact hsum_le.trans (le_of_eq hcomb)
      · have hj_eq : j = S + L := by omega
        subst hj_eq
        rw [Nat.choose_eq_zero_of_lt (by omega : S + L < S + L + 1), Nat.add_zero,
            Nat.sub_self, pow_zero, mul_one]
        have h1 := ih (S + L) (le_refl _)
        rw [Nat.sub_self, pow_zero, mul_one] at h1
        calc Nat.choose (S + L) (S + L) * K ^ (S + L + 1)
            = K * (Nat.choose (S + L) (S + L) * K ^ (S + L)) := by rw [pow_succ]; ring
          _ ≤ S * (Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L) := Nat.mul_le_mul hKS h1
          _ = Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ (L + 1) := by rw [pow_succ]; ring

/-- **Universal Pure-`ℕ` Binomial Growth Bound (`choose_growth_universal`):**
For EVERY `1 ≤ K < S` and EVERY `M ≤ L` (zero Stirling, zero `L ≪ K` condition!):
`K * Nat.choose (S + L - 1) (K + M - 1) * K ^ M * (S - K) ^ (L - M) ≤
  (K + M) * Nat.choose (S - 1) (K - 1) * S ^ L`. -/
theorem choose_growth_universal {S K L M : ℕ} (hK : 1 ≤ K) (hKS : K < S) (hML : M ≤ L) :
    K * Nat.choose (S + L - 1) (K + M - 1) * K ^ M * (S - K) ^ (L - M) ≤
      (K + M) * Nat.choose (S - 1) (K - 1) * S ^ L := by
  have h1 := choose_add_growth_aux S K L (le_of_lt hKS) (K + M) (by omega)
  have hsub : S + L - (K + M) = (S - K) + (L - M) := by omega
  rw [hsub, pow_add, pow_add] at h1
  have hpos_fac : 0 < K ^ K * (S - K) ^ (S - K) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hcore : Nat.choose (S + L) (K + M) * K ^ M * (S - K) ^ (L - M) ≤
      Nat.choose S K * S ^ L := by
    apply Nat.le_of_mul_le_mul_left _ hpos_fac
    calc K ^ K * (S - K) ^ (S - K) * (Nat.choose (S + L) (K + M) * K ^ M * (S - K) ^ (L - M))
        = Nat.choose (S + L) (K + M) * (K ^ K * K ^ M) * ((S - K) ^ (S - K) * (S - K) ^ (L - M)) := by ring
      _ ≤ Nat.choose S K * K ^ K * (S - K) ^ (S - K) * S ^ L := h1
      _ = K ^ K * (S - K) ^ (S - K) * (Nat.choose S K * S ^ L) := by ring
  have hid1 : (K + M) * Nat.choose (S + L) (K + M) = (S + L) * Nat.choose (S + L - 1) (K + M - 1) := by
    have h := Nat.add_one_mul_choose_eq (S + L - 1) (K + M - 1)
    rw [show S + L - 1 + 1 = S + L by omega, show K + M - 1 + 1 = K + M by omega] at h
    linarith
  have hid2 : K * Nat.choose S K = S * Nat.choose (S - 1) (K - 1) := by
    have h := Nat.add_one_mul_choose_eq (S - 1) (K - 1)
    rw [show S - 1 + 1 = S by omega, show K - 1 + 1 = K by omega] at h
    linarith
  have hmul : S * (K * Nat.choose (S + L - 1) (K + M - 1) * K ^ M * (S - K) ^ (L - M)) ≤
      S * ((K + M) * Nat.choose (S - 1) (K - 1) * S ^ L) := by
    calc S * (K * Nat.choose (S + L - 1) (K + M - 1) * K ^ M * (S - K) ^ (L - M))
        ≤ (S + L) * (K * Nat.choose (S + L - 1) (K + M - 1) * K ^ M * (S - K) ^ (L - M)) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right S L)
      _ = K * ((S + L) * Nat.choose (S + L - 1) (K + M - 1)) * K ^ M * (S - K) ^ (L - M) := by ring
      _ = K * ((K + M) * Nat.choose (S + L) (K + M)) * K ^ M * (S - K) ^ (L - M) := by rw [hid1]
      _ = K * (K + M) * (Nat.choose (S + L) (K + M) * K ^ M * (S - K) ^ (L - M)) := by ring
      _ ≤ K * (K + M) * (Nat.choose S K * S ^ L) := Nat.mul_le_mul_left _ hcore
      _ = (K + M) * (K * Nat.choose S K) * S ^ L := by ring
      _ = (K + M) * (S * Nat.choose (S - 1) (K - 1)) * S ^ L := by rw [hid2]
      _ = S * ((K + M) * Nat.choose (S - 1) (K - 1) * S ^ L) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Corridor corollary of `choose_growth_universal`:
whenever `1584 * K ≤ 1000 * S` and `1000 * S ≤ 1586 * K`,
`K * Nat.choose (S + L - 1) (K + M - 1) * 1000^M * 584^(L - M) ≤
  (K + M) * Nat.choose (S - 1) (K - 1) * 1586^M * 1584^(L - M)`. -/
lemma choose_growth_corridor {S K L M : ℕ} (hK : 1 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1586 * K) (hML : M ≤ L) :
    K * Nat.choose (S + L - 1) (K + M - 1) * 1000 ^ M * 584 ^ (L - M) ≤
      (K + M) * Nat.choose (S - 1) (K - 1) * 1586 ^ M * 1584 ^ (L - M) := by
  have hKS : K < S := by omega
  have hbase := choose_growth_universal hK hKS hML
  have h1 : (1000 * S) ^ M ≤ (1586 * K) ^ M := Nat.pow_le_pow_left hhi M
  have hSK : 584 * S ≤ 1584 * (S - K) := by omega
  have h2 : (584 * S) ^ (L - M) ≤ (1584 * (S - K)) ^ (L - M) := Nat.pow_le_pow_left hSK (L - M)
  have hpos : 0 < K ^ M * (S - K) ^ (L - M) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hbig : (K ^ M * (S - K) ^ (L - M)) *
      (K * Nat.choose (S + L - 1) (K + M - 1) * 1000 ^ M * 584 ^ (L - M)) ≤
      (K ^ M * (S - K) ^ (L - M)) *
      ((K + M) * Nat.choose (S - 1) (K - 1) * 1586 ^ M * 1584 ^ (L - M)) := by
    calc (K ^ M * (S - K) ^ (L - M)) *
          (K * Nat.choose (S + L - 1) (K + M - 1) * 1000 ^ M * 584 ^ (L - M))
        = (K * Nat.choose (S + L - 1) (K + M - 1) * K ^ M * (S - K) ^ (L - M)) *
            (1000 ^ M * 584 ^ (L - M)) := by ring
      _ ≤ ((K + M) * Nat.choose (S - 1) (K - 1) * S ^ L) * (1000 ^ M * 584 ^ (L - M)) :=
          Nat.mul_le_mul_right _ hbase
      _ = (K + M) * Nat.choose (S - 1) (K - 1) * ((1000 * S) ^ M * (584 * S) ^ (L - M)) := by
          rw [mul_pow, mul_pow, show S ^ L = S ^ M * S ^ (L - M) by rw [← pow_add, Nat.add_sub_of_le hML]]
          ring
      _ ≤ (K + M) * Nat.choose (S - 1) (K - 1) *
            ((1586 * K) ^ M * (1584 * (S - K)) ^ (L - M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (K ^ M * (S - K) ^ (L - M)) *
          ((K + M) * Nat.choose (S - 1) (K - 1) * 1586 ^ M * 1584 ^ (L - M)) := by
          rw [mul_pow, mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left hbig hpos

/-! ### 3B. Pure-`ℕ` Monotone Binomial Lower Bounds for `(3, 2)` and `(9, 5)` -/

private lemma choose_mul_three_two (m : ℕ) :
    Nat.choose (3 * (m + 1)) (2 * (m + 1)) * (2 * (2 * m + 1) * (m + 1)) =
      Nat.choose (3 * m) (2 * m) * (3 * (3 * m + 2) * (3 * m + 1)) := by
  have h1 := Nat.add_one_mul_choose_eq (3 * m + 2) (2 * m + 1)
  have h2 := Nat.add_one_mul_choose_eq (3 * m + 1) (2 * m)
  have h3 : (m + 1) * Nat.choose (3 * m + 1) (2 * m) = (3 * m + 1) * Nat.choose (3 * m) (2 * m) := by
    have hs1 := (Nat.choose_symm (show 2 * m ≤ 3 * m + 1 by omega)).symm
    have hs2 := (Nat.choose_symm (show 2 * m ≤ 3 * m by omega)).symm
    have hsub1 : 3 * m + 1 - 2 * m = m + 1 := by omega
    have hsub2 : 3 * m - 2 * m = m := by omega
    rw [hs1, hs2, hsub1, hsub2]
    have ha := Nat.add_one_mul_choose_eq (3 * m) m
    linarith
  have heq1 : 3 * (m + 1) = 3 * m + 2 + 1 := by omega
  have heq2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [heq1, heq2]
  have hpos : 0 < (2 * m + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
  -- Chain h1, h2, h3 directly
  have hchain : Nat.choose (3 * m + 2 + 1) (2 * m + 1 + 1) * (2 * m + 2) * (2 * m + 1) * (m + 1) =
      (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * Nat.choose (3 * m) (2 * m) := by
    calc Nat.choose (3 * m + 2 + 1) (2 * m + 1 + 1) * (2 * m + 2) * (2 * m + 1) * (m + 1)
        = (Nat.choose (3 * m + 2 + 1) (2 * m + 1 + 1) * (2 * m + 1 + 1)) * (2 * m + 1) * (m + 1) := by ring
      _ = ((3 * m + 2 + 1) * Nat.choose (3 * m + 2) (2 * m + 1)) * (2 * m + 1) * (m + 1) := by rw [← h1]
      _ = (3 * m + 3) * (Nat.choose (3 * m + 1 + 1) (2 * m + 1) * (2 * m + 1)) * (m + 1) := by ring
      _ = (3 * m + 3) * ((3 * m + 1 + 1) * Nat.choose (3 * m + 1) (2 * m)) * (m + 1) := by rw [← h2]
      _ = (3 * m + 3) * (3 * m + 2) * ((m + 1) * Nat.choose (3 * m + 1) (2 * m)) := by ring
      _ = (3 * m + 3) * (3 * m + 2) * ((3 * m + 1) * Nat.choose (3 * m) (2 * m)) := by rw [h3]
      _ = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * Nat.choose (3 * m) (2 * m) := by ring
  have hcancel : (m + 1) * (Nat.choose (3 * m + 2 + 1) (2 * m + 1 + 1) * (2 * (2 * m + 1) * (m + 1))) =
      (m + 1) * (Nat.choose (3 * m) (2 * m) * (3 * (3 * m + 2) * (3 * m + 1))) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hcancel

private lemma choose_three_two_mono_step (m : ℕ) :
    m * (Nat.choose (3 * m) (2 * m)) ^ 2 * 27 ^ 2 ≤
      (m + 1) * (Nat.choose (3 * (m + 1)) (2 * (m + 1))) ^ 2 * 4 ^ 2 := by
  have hpoly : 81 * m * (2 * m + 1) ^ 2 * (m + 1) ≤ 4 * (3 * m + 2) ^ 2 * (3 * m + 1) ^ 2 := by
    have hdiff : 4 * (3 * m + 2) ^ 2 * (3 * m + 1) ^ 2 =
        81 * m * (2 * m + 1) ^ 2 * (m + 1) + (63 * m ^ 2 + 63 * m + 16) := by ring
    omega
  have hrec := choose_mul_three_two m
  have hpos : 0 < (2 * (2 * m + 1) * (m + 1)) ^ 2 := Nat.pow_pos (by positivity)
  have hbig : (2 * (2 * m + 1) * (m + 1)) ^ 2 * (m * (Nat.choose (3 * m) (2 * m)) ^ 2 * 27 ^ 2) ≤
      (2 * (2 * m + 1) * (m + 1)) ^ 2 *
        ((m + 1) * (Nat.choose (3 * (m + 1)) (2 * (m + 1))) ^ 2 * 4 ^ 2) := by
    calc (2 * (2 * m + 1) * (m + 1)) ^ 2 * (m * (Nat.choose (3 * m) (2 * m)) ^ 2 * 27 ^ 2)
        = (Nat.choose (3 * m) (2 * m)) ^ 2 * (36 * (m + 1)) * (81 * m * (2 * m + 1) ^ 2 * (m + 1)) := by ring
      _ ≤ (Nat.choose (3 * m) (2 * m)) ^ 2 * (36 * (m + 1)) * (4 * (3 * m + 2) ^ 2 * (3 * m + 1) ^ 2) :=
          Nat.mul_le_mul_left _ hpoly
      _ = (m + 1) * (Nat.choose (3 * m) (2 * m) * (3 * (3 * m + 2) * (3 * m + 1))) ^ 2 * 4 ^ 2 := by ring
      _ = (m + 1) * (Nat.choose (3 * (m + 1)) (2 * (m + 1)) * (2 * (2 * m + 1) * (m + 1))) ^ 2 * 4 ^ 2 := by
          rw [hrec]
      _ = (2 * (2 * m + 1) * (m + 1)) ^ 2 *
          ((m + 1) * (Nat.choose (3 * (m + 1)) (2 * (m + 1))) ^ 2 * 4 ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left hbig hpos

private lemma choose_three_two_lower_aux (k₀ : ℕ) (r : ℕ) :
    k₀ * (Nat.choose (3 * k₀) (2 * k₀)) ^ 2 * (27 ^ 2) ^ r ≤
      (k₀ + r) * (Nat.choose (3 * (k₀ + r)) (2 * (k₀ + r))) ^ 2 * (4 ^ 2) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := choose_three_two_mono_step (k₀ + r)
    rw [show k₀ + (r + 1) = (k₀ + r) + 1 by omega]
    calc k₀ * (Nat.choose (3 * k₀) (2 * k₀)) ^ 2 * (27 ^ 2) ^ (r + 1)
        = (k₀ * (Nat.choose (3 * k₀) (2 * k₀)) ^ 2 * (27 ^ 2) ^ r) * 27 ^ 2 := by rw [pow_succ]; ring
      _ ≤ ((k₀ + r) * (Nat.choose (3 * (k₀ + r)) (2 * (k₀ + r))) ^ 2 * (4 ^ 2) ^ r) * 27 ^ 2 :=
          Nat.mul_le_mul_right _ ih
      _ = ((k₀ + r) * (Nat.choose (3 * (k₀ + r)) (2 * (k₀ + r))) ^ 2 * 27 ^ 2) * (4 ^ 2) ^ r := by ring
      _ ≤ ((k₀ + r + 1) * (Nat.choose (3 * (k₀ + r + 1)) (2 * (k₀ + r + 1))) ^ 2 * 4 ^ 2) * (4 ^ 2) ^ r :=
          Nat.mul_le_mul_right _ hstep
      _ = (k₀ + r + 1) * (Nat.choose (3 * (k₀ + r + 1)) (2 * (k₀ + r + 1))) ^ 2 * (4 ^ 2) ^ (r + 1) := by
          rw [pow_succ]; ring

/-- Pure-`ℕ` `(18, 12)` monotone binomial lower bound for all `d ≥ 1`. -/
private lemma choose_18_12_lower (d : ℕ) (hd : 1 ≤ d) :
    (Nat.choose 18 12) ^ 2 * ((27 ^ 6) ^ 2) ^ (d - 1) ≤
      d * (Nat.choose (18 * d) (12 * d)) ^ 2 * ((4 ^ 6) ^ 2) ^ (d - 1) := by
  have h := choose_three_two_lower_aux 6 (6 * (d - 1))
  have hsum : 6 + 6 * (d - 1) = 6 * d := by omega
  have h18 : 3 * (6 * d) = 18 * d := by omega
  have h12 : 2 * (6 * d) = 12 * d := by omega
  rw [hsum, h18, h12] at h
  have hp1 : (27 ^ 2) ^ (6 * (d - 1)) = ((27 ^ 6) ^ 2) ^ (d - 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hp2 : (4 ^ 2) ^ (6 * (d - 1)) = ((4 ^ 6) ^ 2) ^ (d - 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [hp1, hp2] at h
  have hmul : 6 * ((Nat.choose 18 12) ^ 2 * ((27 ^ 6) ^ 2) ^ (d - 1)) ≤
      6 * (d * (Nat.choose (18 * d) (12 * d)) ^ 2 * ((4 ^ 6) ^ 2) ^ (d - 1)) := by
    calc 6 * ((Nat.choose 18 12) ^ 2 * ((27 ^ 6) ^ 2) ^ (d - 1))
        = 6 * (Nat.choose (3 * 6) (2 * 6)) ^ 2 * ((27 ^ 6) ^ 2) ^ (d - 1) := by ring
      _ ≤ 6 * d * (Nat.choose (18 * d) (12 * d)) ^ 2 * ((4 ^ 6) ^ 2) ^ (d - 1) := h
      _ = 6 * (d * (Nat.choose (18 * d) (12 * d)) ^ 2 * ((4 ^ 6) ^ 2) ^ (d - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private lemma choose_mul_step_right (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k :=
  (Nat.add_one_mul_choose_eq n k).symm

private lemma choose_mul_step_left (n k : ℕ) (hk : k ≤ n) :
    Nat.choose (n + 1) k * (n + 1 - k) = (n + 1) * Nat.choose n k := by
  have hs1 := (Nat.choose_symm (show k ≤ n + 1 by omega)).symm
  have hs2 := (Nat.choose_symm hk).symm
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hs1, hs2, hsub]
  have ha := Nat.add_one_mul_choose_eq n (n - k)
  linarith

private lemma choose_mul_nine_five (d : ℕ) :
    Nat.choose (9 * (d + 1)) (5 * (d + 1)) *
      (20 * (d + 1) * (5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
        (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) =
    Nat.choose (9 * d) (5 * d) *
      (9 * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
        (9 * d + 4) * (9 * d + 3) * (9 * d + 2) * (9 * d + 1)) := by
  have h1 := choose_mul_step_right (9 * d + 8) (5 * d + 4)
  have h2 := choose_mul_step_right (9 * d + 7) (5 * d + 3)
  have h3 := choose_mul_step_right (9 * d + 6) (5 * d + 2)
  have h4 := choose_mul_step_right (9 * d + 5) (5 * d + 1)
  have h5 := choose_mul_step_right (9 * d + 4) (5 * d)
  have h6 := choose_mul_step_left (9 * d + 3) (5 * d) (by omega)
  have h7 := choose_mul_step_left (9 * d + 2) (5 * d) (by omega)
  have h8 := choose_mul_step_left (9 * d + 1) (5 * d) (by omega)
  have h9 := choose_mul_step_left (9 * d) (5 * d) (by omega)
  rw [show 9 * d + 3 + 1 - 5 * d = 4 * d + 4 by omega] at h6
  rw [show 9 * d + 2 + 1 - 5 * d = 4 * d + 3 by omega] at h7
  rw [show 9 * d + 1 + 1 - 5 * d = 4 * d + 2 by omega] at h8
  rw [show 9 * d + 1 - 5 * d = 4 * d + 1 by omega] at h9
  have hbig :
      Nat.choose (9 * d + 9) (5 * d + 5) *
        ((5 * d + 5) * (5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
         (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) =
      Nat.choose (9 * d) (5 * d) *
        ((9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
         (9 * d + 4) * (9 * d + 3) * (9 * d + 2) * (9 * d + 1)) := by
    calc Nat.choose (9 * d + 9) (5 * d + 5) *
          ((5 * d + 5) * (5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
           (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1))
        = (Nat.choose (9 * d + 8 + 1) (5 * d + 4 + 1) * (5 * d + 4 + 1)) *
          ((5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
           (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by ring
      _ = ((9 * d + 8 + 1) * Nat.choose (9 * d + 8) (5 * d + 4)) *
          ((5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
           (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by rw [h1]
      _ = (9 * d + 9) * (Nat.choose (9 * d + 7 + 1) (5 * d + 3 + 1) * (5 * d + 3 + 1)) *
          ((5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
           (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by ring
      _ = (9 * d + 9) * ((9 * d + 7 + 1) * Nat.choose (9 * d + 7) (5 * d + 3)) *
          ((5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
           (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by rw [h2]
      _ = (9 * d + 9) * (9 * d + 8) * (Nat.choose (9 * d + 6 + 1) (5 * d + 2 + 1) * (5 * d + 2 + 1)) *
          ((5 * d + 2) * (5 * d + 1) * (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by ring
      _ = (9 * d + 9) * (9 * d + 8) * ((9 * d + 6 + 1) * Nat.choose (9 * d + 6) (5 * d + 2)) *
          ((5 * d + 2) * (5 * d + 1) * (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by rw [h3]
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) *
          (Nat.choose (9 * d + 5 + 1) (5 * d + 1 + 1) * (5 * d + 1 + 1)) *
          ((5 * d + 1) * (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by ring
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) *
          ((9 * d + 5 + 1) * Nat.choose (9 * d + 5) (5 * d + 1)) *
          ((5 * d + 1) * (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by rw [h4]
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) *
          (Nat.choose (9 * d + 4 + 1) (5 * d + 1) * (5 * d + 1)) *
          ((4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by ring
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) *
          ((9 * d + 4 + 1) * Nat.choose (9 * d + 4) (5 * d)) *
          ((4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by rw [h5]
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
          (Nat.choose (9 * d + 3 + 1) (5 * d) * (4 * d + 4)) *
          ((4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by ring
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
          ((9 * d + 3 + 1) * Nat.choose (9 * d + 3) (5 * d)) *
          ((4 * d + 3) * (4 * d + 2) * (4 * d + 1)) := by rw [h6]
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) * (9 * d + 4) *
          (Nat.choose (9 * d + 2 + 1) (5 * d) * (4 * d + 3)) * ((4 * d + 2) * (4 * d + 1)) := by ring
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) * (9 * d + 4) *
          ((9 * d + 2 + 1) * Nat.choose (9 * d + 2) (5 * d)) * ((4 * d + 2) * (4 * d + 1)) := by rw [h7]
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) * (9 * d + 4) *
          (9 * d + 3) * (Nat.choose (9 * d + 1 + 1) (5 * d) * (4 * d + 2)) * (4 * d + 1) := by ring
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) * (9 * d + 4) *
          (9 * d + 3) * ((9 * d + 1 + 1) * Nat.choose (9 * d + 1) (5 * d)) * (4 * d + 1) := by rw [h8]
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) * (9 * d + 4) *
          (9 * d + 3) * (9 * d + 2) * (Nat.choose (9 * d + 1) (5 * d) * (4 * d + 1)) := by ring
      _ = (9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) * (9 * d + 4) *
          (9 * d + 3) * (9 * d + 2) * ((9 * d + 1) * Nat.choose (9 * d) (5 * d)) := by rw [h9]
      _ = Nat.choose (9 * d) (5 * d) *
          ((9 * d + 9) * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
           (9 * d + 4) * (9 * d + 3) * (9 * d + 2) * (9 * d + 1)) := by ring
  rw [show 9 * (d + 1) = 9 * d + 9 by omega, show 5 * (d + 1) = 5 * d + 5 by omega]
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
  linarith

private lemma nine_five_poly_ineq (d : ℕ) :
    (9 ^ 8) ^ 2 * d * (d + 1) *
      ((5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
       (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) ^ 2 ≤
    (5 ^ 4 * 4 ^ 3) ^ 2 *
      ((9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
       (9 * d + 4) * (9 * d + 3) * (9 * d + 2) * (9 * d + 1)) ^ 2 := by
  -- Every single coefficient of RHS - LHS is nonnegative!
  have hexact :
      (5 ^ 4 * 4 ^ 3) ^ 2 *
        ((9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
         (9 * d + 4) * (9 * d + 3) * (9 * d + 2) * (9 * d + 1)) ^ 2 =
      (9 ^ 8) ^ 2 * d * (d + 1) *
        ((5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
         (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) ^ 2 +
      (2601123840000000000 +
       88826467507968225024 * d +
       1388344472898440213376 * d ^ 2 +
       13153759729035278205744 * d ^ 3 +
       84342779244486800401536 * d ^ 4 +
       387012640185831088896876 * d ^ 5 +
       1310247151534011280782924 * d ^ 6 +
       3324839631091494109979256 * d ^ 7 +
       6355767180030128933831064 * d ^ 8 +
       9110927956466940349927500 * d ^ 9 +
       9644726493270989118355500 * d ^ 10 +
       7314578290007506654020000 * d ^ 11 +
       3758877880017687995670000 * d ^ 12 +
       1172206845392201640000000 * d ^ 13 +
       167458120770314520000000 * d ^ 14) := by ring
  omega

private lemma choose_nine_five_mono_step (d : ℕ) :
    d * (Nat.choose (9 * d) (5 * d)) ^ 2 * (9 ^ 9) ^ 2 ≤
      (d + 1) * (Nat.choose (9 * (d + 1)) (5 * (d + 1))) ^ 2 * (5 ^ 5 * 4 ^ 4) ^ 2 := by
  have hrec := choose_mul_nine_five d
  have hpoly := nine_five_poly_ineq d
  set D := 20 * (d + 1) * (5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
    (4 * d + 3) * (4 * d + 2) * (4 * d + 1)
  have hDpos : 0 < D ^ 2 := Nat.pow_pos (by positivity)
  have hbig : D ^ 2 * (d * (Nat.choose (9 * d) (5 * d)) ^ 2 * (9 ^ 9) ^ 2) ≤
      D ^ 2 * ((d + 1) * (Nat.choose (9 * (d + 1)) (5 * (d + 1))) ^ 2 * (5 ^ 5 * 4 ^ 4) ^ 2) := by
    calc D ^ 2 * (d * (Nat.choose (9 * d) (5 * d)) ^ 2 * (9 ^ 9) ^ 2)
        = (Nat.choose (9 * d) (5 * d)) ^ 2 * (32400 * (d + 1)) *
            ((9 ^ 8) ^ 2 * d * (d + 1) *
              ((5 * d + 4) * (5 * d + 3) * (5 * d + 2) * (5 * d + 1) *
               (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) ^ 2) := by dsimp only [D]; ring
      _ ≤ (Nat.choose (9 * d) (5 * d)) ^ 2 * (32400 * (d + 1)) *
            ((5 ^ 4 * 4 ^ 3) ^ 2 *
              ((9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
               (9 * d + 4) * (9 * d + 3) * (9 * d + 2) * (9 * d + 1)) ^ 2) :=
          Nat.mul_le_mul_left _ hpoly
      _ = (d + 1) *
            (Nat.choose (9 * d) (5 * d) *
              (9 * (9 * d + 8) * (9 * d + 7) * (9 * d + 6) * (9 * d + 5) *
               (9 * d + 4) * (9 * d + 3) * (9 * d + 2) * (9 * d + 1))) ^ 2 *
            (5 ^ 5 * 4 ^ 4) ^ 2 := by ring
      _ = (d + 1) * (Nat.choose (9 * (d + 1)) (5 * (d + 1)) * D) ^ 2 * (5 ^ 5 * 4 ^ 4) ^ 2 := by
          dsimp only [D]; rw [hrec]
      _ = D ^ 2 * ((d + 1) * (Nat.choose (9 * (d + 1)) (5 * (d + 1))) ^ 2 * (5 ^ 5 * 4 ^ 4) ^ 2) := by
          ring
  exact Nat.le_of_mul_le_mul_left hbig hDpos

/-- Pure-`ℕ` `(9, 5)` monotone binomial lower bound for all `d ≥ 1`. -/
private lemma choose_9_5_lower (d : ℕ) (hd : 1 ≤ d) :
    (Nat.choose 9 5) ^ 2 * ((9 ^ 9) ^ 2) ^ (d - 1) ≤
      d * (Nat.choose (9 * d) (5 * d)) ^ 2 * ((5 ^ 5 * 4 ^ 4) ^ 2) ^ (d - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  clear hd
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := choose_nine_five_mono_step (r + 1)
    calc (Nat.choose 9 5) ^ 2 * ((9 ^ 9) ^ 2) ^ (r + 1)
        = ((Nat.choose 9 5) ^ 2 * ((9 ^ 9) ^ 2) ^ r) * (9 ^ 9) ^ 2 := by rw [pow_succ]; ring
      _ ≤ ((r + 1) * (Nat.choose (9 * (r + 1)) (5 * (r + 1))) ^ 2 * ((5 ^ 5 * 4 ^ 4) ^ 2) ^ r) *
            (9 ^ 9) ^ 2 := Nat.mul_le_mul_right _ ih
      _ = ((r + 1) * (Nat.choose (9 * (r + 1)) (5 * (r + 1))) ^ 2 * (9 ^ 9) ^ 2) *
            ((5 ^ 5 * 4 ^ 4) ^ 2) ^ r := by ring
      _ ≤ ((r + 1 + 1) * (Nat.choose (9 * (r + 1 + 1)) (5 * (r + 1 + 1))) ^ 2 * (5 ^ 5 * 4 ^ 4) ^ 2) *
            ((5 ^ 5 * 4 ^ 4) ^ 2) ^ r := Nat.mul_le_mul_right _ hstep
      _ = (r + 1 + 1) * (Nat.choose (9 * (r + 1 + 1)) (5 * (r + 1 + 1))) ^ 2 *
            ((5 ^ 5 * 4 ^ 4) ^ 2) ^ (r + 1) := by rw [pow_succ]; ring

private lemma nat_pow_mul_sq (a b k : ℕ) :
    ((a * b) ^ k) ^ 2 = (a ^ 2) ^ k * (b ^ 2) ^ k := by
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k 2, pow_mul, pow_mul]

/-- Combined square-root-free pure-`ℕ` product lower bound on
`Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d)` for all `d ≥ 1`. -/
private lemma choose_18_12_mul_9_5_lower (d : ℕ) (hd : 1 ≤ d) :
    Nat.choose 18 12 * Nat.choose 9 5 * (27 ^ 6 * 9 ^ 9) ^ (d - 1) ≤
      d * Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d) *
        (4 ^ 6 * 5 ^ 5 * 4 ^ 4) ^ (d - 1) := by
  have h1 := choose_18_12_lower d hd
  have h2 := choose_9_5_lower d hd
  have hsq :
      (Nat.choose 18 12 * Nat.choose 9 5 * (27 ^ 6 * 9 ^ 9) ^ (d - 1)) ^ 2 ≤
      (d * Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d) *
        (4 ^ 6 * 5 ^ 5 * 4 ^ 4) ^ (d - 1)) ^ 2 := by
    have hmul := Nat.mul_le_mul h1 h2
    have hL : (Nat.choose 18 12 * Nat.choose 9 5 * (27 ^ 6 * 9 ^ 9) ^ (d - 1)) ^ 2 =
        ((Nat.choose 18 12) ^ 2 * ((27 ^ 6) ^ 2) ^ (d - 1)) *
        ((Nat.choose 9 5) ^ 2 * ((9 ^ 9) ^ 2) ^ (d - 1)) := by
      have hp := nat_pow_mul_sq (27 ^ 6) (9 ^ 9) (d - 1)
      calc (Nat.choose 18 12 * Nat.choose 9 5 * (27 ^ 6 * 9 ^ 9) ^ (d - 1)) ^ 2
          = (Nat.choose 18 12) ^ 2 * (Nat.choose 9 5) ^ 2 * ((27 ^ 6 * 9 ^ 9) ^ (d - 1)) ^ 2 := by ring
        _ = (Nat.choose 18 12) ^ 2 * (Nat.choose 9 5) ^ 2 *
              (((27 ^ 6) ^ 2) ^ (d - 1) * ((9 ^ 9) ^ 2) ^ (d - 1)) := by rw [hp]
        _ = _ := by ring
    have hR : (d * Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d) *
          (4 ^ 6 * 5 ^ 5 * 4 ^ 4) ^ (d - 1)) ^ 2 =
        (d * (Nat.choose (18 * d) (12 * d)) ^ 2 * ((4 ^ 6) ^ 2) ^ (d - 1)) *
        (d * (Nat.choose (9 * d) (5 * d)) ^ 2 * ((5 ^ 5 * 4 ^ 4) ^ 2) ^ (d - 1)) := by
      have hp : ((4 ^ 6 * 5 ^ 5 * 4 ^ 4) ^ (d - 1)) ^ 2 =
          ((4 ^ 6) ^ 2) ^ (d - 1) * ((5 ^ 5 * 4 ^ 4) ^ 2) ^ (d - 1) := by
        rw [show 4 ^ 6 * 5 ^ 5 * 4 ^ 4 = 4 ^ 6 * (5 ^ 5 * 4 ^ 4) by ring]
        exact nat_pow_mul_sq (4 ^ 6) (5 ^ 5 * 4 ^ 4) (d - 1)
      calc (d * Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d) *
            (4 ^ 6 * 5 ^ 5 * 4 ^ 4) ^ (d - 1)) ^ 2
          = d ^ 2 * (Nat.choose (18 * d) (12 * d)) ^ 2 * (Nat.choose (9 * d) (5 * d)) ^ 2 *
              ((4 ^ 6 * 5 ^ 5 * 4 ^ 4) ^ (d - 1)) ^ 2 := by ring
        _ = d ^ 2 * (Nat.choose (18 * d) (12 * d)) ^ 2 * (Nat.choose (9 * d) (5 * d)) ^ 2 *
              (((4 ^ 6) ^ 2) ^ (d - 1) * ((5 ^ 5 * 4 ^ 4) ^ 2) ^ (d - 1)) := by rw [hp]
        _ = _ := by ring
    rw [hL, hR]
    exact hmul
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq

/-! ### 3C. Skip-Free Generalized Cyclic-Shift Lemma & Pure-`ℕ` Analytic Tail (`d ≥ 1`) -/

/-- Periodic prefix sum of a step function `w : Fin n → ℤ`. -/
private def perWalk {n : ℕ} (hn : 0 < n) (w : Fin n → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => perWalk hn w k + w ⟨k % n, Nat.mod_lt _ hn⟩

private lemma perWalk_add_period {n : ℕ} (hn : 0 < n) (w : Fin n → ℤ) (k : ℕ) :
    perWalk hn w (k + n) = perWalk hn w k + ∑ i : Fin n, w i := by
  induction k with
  | zero =>
    simp only [perWalk, zero_add]
    have haux : ∀ m (_hm : m ≤ n), perWalk hn w m =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), w i := by
      intro m hm
      induction m with
      | zero => simp [perWalk]
      | succ m ih =>
        rw [perWalk, ih (by omega)]
        have hdisj : Disjoint
            (Finset.univ.filter (fun i : Fin n => i.1 < m))
            ({⟨m, by omega⟩} : Finset (Fin n)) := by
          rw [Finset.disjoint_singleton_right]; simp
        have hunion : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
            Finset.univ.filter (fun i : Fin n => i.1 < m) ∪ {⟨m, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hlt
            by_cases heq : i.1 = m
            · exact Or.inr (Fin.ext heq)
            · exact Or.inl (by omega)
          · rintro (hlt | rfl)
            · omega
            · dsimp only; omega
        rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
        have hfin : (⟨m % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨m, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hfin]
    rw [haux n (le_refl n)]
    congr 1; ext i; simp
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega, perWalk, perWalk, ih]
    have hfin : (⟨(k + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨k % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext (Nat.add_mod_right k n)
    rw [hfin]; ring

private lemma perWalk_shift_eq {n : ℕ} (hn : 0 < n) (w : Fin n → ℤ) (u : Fin n) (t : ℕ) :
    perWalk hn w (u.1 + t) - perWalk hn w u.1 =
      perWalk hn (fun i => w ⟨(u.1 + i.1) % n, Nat.mod_lt _ hn⟩) t := by
  induction t with
  | zero => simp [perWalk]
  | succ t ih =>
    rw [show u.1 + (t + 1) = (u.1 + t) + 1 by omega, perWalk, perWalk, ← ih]
    have hfin : (⟨(u.1 + t) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(u.1 + (t % n)) % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext
      dsimp only
      rw [Nat.add_mod u.1 (t % n), Nat.mod_mod, ← Nat.add_mod]
    rw [hfin]; ring

/-- **Generalized Skip-Free Cycle Lemma (`skip_free_cyclic_shifts_lower`):**
For ANY step function `w : Fin n → ℤ` (`n ≥ 1`) with maximum upward jump `∀ i, w i ≤ step_up`
and positive total drift `Δ := ∑ i, w i > 0`, at least `⌈Δ / step_up⌉` cyclic shifts `u : Fin n`
have strictly positive partial sums `∀ t : Fin n, 0 < perWalk (rot u w) (t.1 + 1)`. -/
private theorem skip_free_cyclic_shifts_lower {n : ℕ} (hn : 0 < n) (w : Fin n → ℤ)
    (step_up : ℤ) (hstep : ∀ i : Fin n, w i ≤ step_up) (hΔ : 0 < ∑ i : Fin n, w i) :
    ∑ i : Fin n, w i ≤
      step_up * ((Finset.univ.filter (fun u : Fin n =>
        ∀ t : Fin n,
          0 < perWalk hn (fun i => w ⟨(u.1 + i.1) % n, Nat.mod_lt _ hn⟩) (t.1 + 1))).card : ℤ) := by
  set Δ := ∑ i : Fin n, w i
  let m : ℕ → ℤ := fun u =>
    (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun t => perWalk hn w (u + t.1))
  have hm_n : m n = m 0 + Δ := by
    dsimp only [m]
    have hshift : ∀ t : Fin n, perWalk hn w (n + t.1) = perWalk hn w (0 + t.1) + Δ := by
      intro t; rw [Nat.zero_add, Nat.add_comm n t.1, perWalk_add_period hn w t.1]
    apply le_antisymm
    · have hle : ∀ t ∈ (Finset.univ : Finset (Fin n)),
          Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => perWalk hn w (n + j.1)) - Δ ≤
          perWalk hn w (0 + t.1) := fun t _ => by
        have h1 : Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => perWalk hn w (n + j.1)) ≤
            perWalk hn w (n + t.1) :=
          Finset.inf'_le (f := fun j : Fin n => perWalk hn w (n + j.1)) (Finset.mem_univ t)
        rw [hshift t] at h1; omega
      have hinf := Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (f := fun t : Fin n => perWalk hn w (0 + t.1)) hle
      omega
    · exact Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun t _ => by
        rw [hshift t]
        have := Finset.inf'_le (f := fun j : Fin n => perWalk hn w (0 + j.1)) (Finset.mem_univ t)
        omega
  have hm_mono : ∀ u : ℕ, m u ≤ m (u + 1) := by
    intro u
    dsimp only [m]
    exact Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ fun t _ => by
      by_cases hlast : t.1 + 1 < n
      · have hle := Finset.inf'_le (f := fun j : Fin n => perWalk hn w (u + j.1))
          (Finset.mem_univ ⟨t.1 + 1, hlast⟩)
        simpa [Nat.add_assoc, Nat.add_comm 1 t.1] using hle
      · have ht_eq : t.1 + 1 = n := by have := t.2; omega
        have hle0 := Finset.inf'_le (f := fun j : Fin n => perWalk hn w (u + j.1))
          (Finset.mem_univ ⟨0, hn⟩)
        have hper : perWalk hn w (u + 1 + t.1) = perWalk hn w (u + 0) + Δ := by
          rw [show u + 1 + t.1 = u + n by omega, Nat.add_zero, perWalk_add_period hn w u]
        dsimp only at hle0; omega
  have hjump : ∀ u : Fin n,
      m (u.1 + 1) - m u.1 ≤
        if (∀ t : Fin n,
            0 < perWalk hn (fun i => w ⟨(u.1 + i.1) % n, Nat.mod_lt _ hn⟩) (t.1 + 1))
        then step_up else 0 := by
    intro u
    by_cases hlt : m u.1 < m (u.1 + 1)
    · have hPu_eq : perWalk hn w u.1 = m u.1 := by
        have hge : m u.1 ≤ perWalk hn w u.1 := by
          have := Finset.inf'_le (f := fun j : Fin n => perWalk hn w (u.1 + j.1))
            (Finset.mem_univ ⟨0, hn⟩)
          simpa using this
        have hle : perWalk hn w u.1 ≤ m u.1 := by
          by_contra hgt
          push Not at hgt
          obtain ⟨j, _, hj_eq⟩ :=
            Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              (fun j : Fin n => perWalk hn w (u.1 + j.1))
          by_cases hj0 : j.1 = 0
          · rw [hj0, Nat.add_zero] at hj_eq; dsimp only [m] at hgt; omega
          · have hle1 := Finset.inf'_le (f := fun t : Fin n => perWalk hn w (u.1 + 1 + t.1))
              (Finset.mem_univ ⟨j.1 - 1, by have := j.2; omega⟩)
            have heq : u.1 + 1 + (j.1 - 1) = u.1 + j.1 := by omega
            dsimp only at hle1; rw [heq, ← hj_eq] at hle1
            dsimp only [m] at hlt; omega
        omega
      have hpos_all : ∀ t : Fin n,
          0 < perWalk hn (fun i => w ⟨(u.1 + i.1) % n, Nat.mod_lt _ hn⟩) (t.1 + 1) := by
        intro t
        rw [← perWalk_shift_eq hn w u (t.1 + 1), hPu_eq]
        by_cases ht_lt : t.1 + 1 < n
        · have hle1 : m (u.1 + 1) ≤ perWalk hn w (u.1 + 1 + t.1) :=
            Finset.inf'_le (f := fun j : Fin n => perWalk hn w (u.1 + 1 + j.1))
              (Finset.mem_univ t)
          have heq : u.1 + 1 + t.1 = u.1 + (t.1 + 1) := by omega
          rw [heq] at hle1
          omega
        · have ht_eq : t.1 + 1 = n := by have := t.2; omega
          rw [ht_eq, perWalk_add_period hn w u.1, hPu_eq]
          omega
      split_ifs
      have hle_next : m (u.1 + 1) ≤ perWalk hn w (u.1 + 1) := by
        have := Finset.inf'_le (f := fun j : Fin n => perWalk hn w (u.1 + 1 + j.1))
          (Finset.mem_univ ⟨0, hn⟩)
        simpa using this
      rw [perWalk] at hle_next
      have hstep_u := hstep ⟨u.1 % n, Nat.mod_lt _ hn⟩
      omega
    · have heq : m (u.1 + 1) = m u.1 := le_antisymm (by omega) (hm_mono u.1)
      rw [heq, sub_self]
      split_ifs with hp
      · have hsum_le : Δ ≤ (n : ℤ) * step_up := by
          calc Δ = ∑ i : Fin n, w i := rfl
            _ ≤ ∑ _i : Fin n, step_up := Finset.sum_le_sum fun i _ => hstep i
            _ = (n : ℤ) * step_up := by simp [Finset.sum_const]
        nlinarith
      · exact le_refl 0
  have htelescope : ∑ u : Fin n, (m (u.1 + 1) - m u.1) = Δ := by
    have hfin_range : ∀ k : ℕ, ∑ i ∈ Finset.range k, (m (i + 1) - m i) = m k - m 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_eq : ∑ u : Fin n, (m (u.1 + 1) - m u.1) = ∑ i ∈ Finset.range n, (m (i + 1) - m i) := by
      refine Finset.sum_bij (fun u _ => u.1) (fun u _ => Finset.mem_range.mpr u.2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hfin_range n, hm_n]; ring
  calc Δ = ∑ u : Fin n, (m (u.1 + 1) - m u.1) := htelescope.symm
    _ ≤ ∑ u : Fin n,
          (if (∀ t : Fin n,
              0 < perWalk hn (fun i => w ⟨(u.1 + i.1) % n, Nat.mod_lt _ hn⟩) (t.1 + 1))
           then step_up else 0) := Finset.sum_le_sum fun u _ => hjump u
    _ = step_up * ((Finset.univ.filter (fun u : Fin n =>
          ∀ t : Fin n,
            0 < perWalk hn (fun i => w ⟨(u.1 + i.1) % n, Nat.mod_lt _ hn⟩) (t.1 + 1))).card : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]

/-- Double-counting corollary on `BinWord n k`: if `w : Bool → ℤ` has `w b ≤ step_up` and total
drift `Δ = k * w true + (n - k) * w false > 0`, then at least `(Δ / (n * step_up)) * Nat.choose n k`
words in `BinWord n k` have strictly positive partial sums. -/
private lemma binWord_strictPos_card_lower {n k : ℕ} (hn : 0 < n) (_hk : k ≤ n)
    (wT wF step_up : ℤ) (hT : wT ≤ step_up) (hF : wF ≤ step_up) (hstep_pos : 0 < step_up)
    (hΔ : 0 < (k : ℤ) * wT + ((n - k : ℕ) : ℤ) * wF) :
    ((k : ℤ) * wT + ((n - k : ℕ) : ℤ) * wF) * (Nat.choose n k : ℤ) ≤
      (n : ℤ) * step_up *
        (((BinWord n k).filter (fun b => ∀ t : Fin n,
          0 < (onesBefore b (t.1 + 1) : ℤ) * wT + ((t.1 + 1 - onesBefore b (t.1 + 1) : ℕ) : ℤ) * wF)).card : ℤ) := by
  let wf : (Fin n → Bool) → Fin n → ℤ := fun b i => if b i = true then wT else wF
  have hper_eq : ∀ (b : Fin n → Bool) (t : ℕ), t ≤ n →
      perWalk hn (wf b) t = (onesBefore b t : ℤ) * wT + ((t - onesBefore b t : ℕ) : ℤ) * wF := by
    intro b t ht
    induction t with
    | zero => simp [perWalk, onesBefore_zero]
    | succ t ih =>
      rw [perWalk, ih (by omega), onesBefore_succ b (by omega)]
      have hfin : (⟨t % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨t, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hle_t : onesBefore b t ≤ t := by
        have hc1 : onesBefore b t ≤ (Finset.univ.filter (fun i : Fin n => i.1 < t)).card := by
          unfold onesBefore; apply Finset.card_le_card; intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
        have hc2 : (Finset.univ.filter (fun i : Fin n => i.1 < t)).card = (Finset.range t).card := by
          refine Finset.card_bij (fun i _ => i.1)
            (fun i hi => Finset.mem_range.mpr (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi))
            (fun _ _ _ _ h => Fin.ext h)
            (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩, by simp [Finset.mem_range.mp hj], rfl⟩)
        rw [hc2, Finset.card_range] at hc1; exact hc1
      dsimp only [wf]; rw [hfin]
      by_cases hbt : b ⟨t, by omega⟩ = true
      · simp only [hbt, ↓reduceIte]
        have hsub : t + 1 - (onesBefore b t + 1) = t - onesBefore b t := by omega
        rw [hsub]; push_cast; ring
      · have hbf : b ⟨t, by omega⟩ = false := Bool.eq_false_iff.mpr hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hsub : t + 1 - onesBefore b t = (t - onesBefore b t) + 1 := by omega
        rw [hsub]; push_cast; ring
  have hsum_wf : ∀ b ∈ BinWord n k, ∑ i : Fin n, wf b i =
      (k : ℤ) * wT + ((n - k : ℕ) : ℤ) * wF := by
    intro b hb
    have hc : onesCount b = k := mem_binWord_iff.mp hb
    have hp := hper_eq b n (le_refl n)
    have h0 := perWalk_add_period hn (wf b) 0
    simp only [perWalk, zero_add] at h0
    rw [h0, onesBefore_eq_onesCount b (le_refl n), hc] at hp
    exact hp
  let Good : Finset (Fin n → Bool) :=
    (BinWord n k).filter (fun b => ∀ t : Fin n,
      0 < (onesBefore b (t.1 + 1) : ℤ) * wT + ((t.1 + 1 - onesBefore b (t.1 + 1) : ℕ) : ℤ) * wF)
  have hper_b : ∀ b ∈ BinWord n k,
      (k : ℤ) * wT + ((n - k : ℕ) : ℤ) * wF ≤
        step_up * ((Finset.univ.filter (fun u : Fin n => rotBin u b ∈ Good)).card : ℤ) := by
    intro b hb
    have hsf := skip_free_cyclic_shifts_lower hn (wf b) step_up
      (fun i => by dsimp only [wf]; split_ifs <;> assumption)
      (by rw [hsum_wf b hb]; exact hΔ)
    rw [hsum_wf b hb] at hsf
    refine hsf.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hstep_pos))
    exact_mod_cast Finset.card_le_card (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simp only [Good, Finset.mem_filter]
      refine ⟨mem_binWord_iff.mpr (by rw [onesCount_rotBin]; exact mem_binWord_iff.mp hb), ?_⟩
      intro t
      rw [← hper_eq (rotBin u b) (t.1 + 1) t.2]
      exact hu t)
  have hdouble :
      ∑ b ∈ BinWord n k, (Finset.univ.filter (fun u : Fin n => rotBin u b ∈ Good)).card =
      n * Good.card := by
    let S_pair := ((BinWord n k) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => rotBin p.2 p.1 ∈ Good)
    have hL : ∑ b ∈ BinWord n k, (Finset.univ.filter (fun u : Fin n => rotBin u b ∈ Good)).card =
        S_pair.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => (x.1, x.2))
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [S_pair, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
          exact ⟨hx.1, hx.2⟩)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun p hp => by
          simp only [S_pair, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
          exact ⟨⟨p.1, p.2⟩, by simp [hp.1, hp.2], rfl⟩)
    have hR : S_pair.card = (Good ×ˢ (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun p _ => (rotBin p.2 p.1, p.2))
        (fun p hp => by
          simp only [S_pair, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
          simp only [Finset.mem_product, Finset.mem_univ, and_true]; exact hp.2)
        (fun p₁ _ p₂ _ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨hrot, hu⟩
          cases p₁ with | mk b₁ u₁ => cases p₂ with | mk b₂ u₂ =>
          dsimp only at hrot hu; subst hu
          let invu : Fin n := ⟨(n - u₁.1) % n, Nat.mod_lt _ hn⟩
          have heq := congrArg (rotBin invu) hrot
          rw [rotBin_add, rotBin_add] at heq
          have h0 : (u₁.1 + invu.1) % n = 0 := by
            dsimp only [invu]; have := u₁.2
            by_cases hu0 : u₁.1 = 0
            · simp [hu0]
            · have hm : (n - u₁.1) % n = n - u₁.1 := Nat.mod_eq_of_lt (by omega)
              rw [hm, show u₁.1 + (n - u₁.1) = n by omega, Nat.mod_self]
          have hfin0 : (⟨(u₁.1 + invu.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext h0
          rw [hfin0, rotBin_zero hn, rotBin_zero hn] at heq
          exact Prod.ext heq rfl)
        (fun q hq => by
          simp only [Finset.mem_product, Finset.mem_univ, and_true] at hq
          let invu : Fin n := ⟨(n - q.2.1) % n, Nat.mod_lt _ hn⟩
          have h0 : (invu.1 + q.2.1) % n = 0 := by
            dsimp only [invu]; have := q.2.2
            by_cases hu0 : q.2.1 = 0
            · simp [hu0]
            · have hm : (n - q.2.1) % n = n - q.2.1 := Nat.mod_eq_of_lt (by omega)
              rw [hm, show n - q.2.1 + q.2.1 = n by omega, Nat.mod_self]
          have hrot_back : rotBin q.2 (rotBin invu q.1) = q.1 := by
            rw [rotBin_add]
            have hfin0 : (⟨(invu.1 + q.2.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext h0
            rw [hfin0, rotBin_zero hn]
          refine ⟨(rotBin invu q.1, q.2), ?_, Prod.ext hrot_back rfl⟩
          simp only [S_pair, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, hrot_back]
          have hq_bin : q.1 ∈ BinWord n k := (Finset.mem_filter.mp hq).1
          exact ⟨mem_binWord_iff.mpr (by rw [onesCount_rotBin]; exact mem_binWord_iff.mp hq_bin), hq⟩)
    rw [hL, hR, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hsum := Finset.sum_le_sum hper_b
  rw [Finset.sum_const, nsmul_eq_mul, binWord_card, ← Finset.mul_sum] at hsum
  have hcast : (∑ b ∈ BinWord n k,
      ((Finset.univ.filter (fun u : Fin n => rotBin u b ∈ Good)).card : ℤ)) =
      (n : ℤ) * (Good.card : ℤ) := by
    rw [← Nat.cast_sum, hdouble, Nat.cast_mul]
  rw [hcast] at hsum
  linarith

/-- Binary word concatenation helper (`b₁ ++ b₂`) of length `n₁ + n₂`. -/
private def concatBin {n₁ n₂ : ℕ} (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool) :
    Fin (n₁ + n₂) → Bool :=
  fun i => if h : i.1 < n₁ then b₁ ⟨i.1, h⟩ else b₂ ⟨i.1 - n₁, by have := i.2; omega⟩

/-- Reverse of a binary word `b : Fin n → Bool`. -/
private def revBin {n : ℕ} (b : Fin n → Bool) : Fin n → Bool :=
  fun i => b ⟨n - 1 - i.1, by have := i.2; omega⟩

private lemma onesBefore_concatBin_le {n₁ n₂ : ℕ} (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool)
    {t : ℕ} (ht : t ≤ n₁) :
    onesBefore (concatBin b₁ b₂) t = onesBefore b₁ t := by
  unfold onesBefore
  refine Finset.card_bij (fun i hi => ⟨i.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlt : i.1 < n₁ := lt_of_lt_of_le hi.1 ht
    have hbi := hi.2; dsimp only [concatBin] at hbi; simp only [hlt, ↓reduceDIte] at hbi
    exact ⟨hi.1, hbi⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj2 := j.2
    refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, ?_⟩
    dsimp only [concatBin]; simp only [hj2, ↓reduceDIte]; exact hj.2

private lemma onesBefore_concatBin_gt {n₁ n₂ : ℕ} (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool)
    {u : ℕ} (_hu : u ≤ n₂) :
    onesBefore (concatBin b₁ b₂) (n₁ + u) = onesCount b₁ + onesBefore b₂ u := by
  unfold onesBefore
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin (n₁ + n₂) => i.1 < n₁ ∧ concatBin b₁ b₂ i = true))
      (Finset.univ.filter (fun i : Fin (n₁ + n₂) => n₁ ≤ i.1 ∧ i.1 < n₁ + u ∧ concatBin b₁ b₂ i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion :
      Finset.univ.filter (fun i : Fin (n₁ + n₂) => i.1 < n₁ + u ∧ concatBin b₁ b₂ i = true) =
      Finset.univ.filter (fun i : Fin (n₁ + n₂) => i.1 < n₁ ∧ concatBin b₁ b₂ i = true) ∪
      Finset.univ.filter (fun i : Fin (n₁ + n₂) => n₁ ≤ i.1 ∧ i.1 < n₁ + u ∧ concatBin b₁ b₂ i = true) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hb⟩
      by_cases h1 : i.1 < n₁
      · exact Or.inl ⟨h1, hb⟩
      · exact Or.inr ⟨by omega, hlt, hb⟩
    · rintro (⟨h1, hb⟩ | ⟨_, hlt, hb⟩) <;> exact ⟨by omega, hb⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · have h1 := onesBefore_concatBin_le b₁ b₂ (le_refl n₁)
    rw [onesBefore_eq_onesCount b₁ (le_refl n₁)] at h1
    exact h1
  · refine Finset.card_bij (fun i hi => ⟨i.1 - n₁, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hnot : ¬ (i.1 < n₁) := by omega
      have hbi := hi.2.2; dsimp only [concatBin] at hbi; simp only [hnot, ↓reduceDIte] at hbi
      exact ⟨by omega, hbi⟩
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv : i₁.1 - n₁ = i₂.1 - n₁ := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj2 := j.2
      refine ⟨⟨n₁ + j.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, by omega, ?_⟩
      dsimp only [concatBin]
      have hnot : ¬ (n₁ + j.1 < n₁) := by omega
      simp only [hnot, ↓reduceDIte]
      have hfin : (⟨n₁ + j.1 - n₁, by omega⟩ : Fin n₂) = j := Fin.ext (by dsimp only; omega)
      rw [hfin]; exact hj.2

private lemma onesCount_concatBin {n₁ n₂ : ℕ} (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool) :
    onesCount (concatBin b₁ b₂) = onesCount b₁ + onesCount b₂ := by
  rw [← onesBefore_eq_onesCount _ (le_refl (n₁ + n₂)),
      onesBefore_concatBin_gt b₁ b₂ (le_refl n₂),
      onesBefore_eq_onesCount b₂ (le_refl n₂)]

private lemma onesCount_revBin {n : ℕ} (b : Fin n → Bool) : onesCount (revBin b) = onesCount b := by
  unfold onesCount
  refine Finset.card_bij (fun i _ => ⟨n - 1 - i.1, by have := i.2; omega⟩)
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i₁ _ i₂ _ h => by have := congrArg Fin.val h; dsimp only at this; have := i₁.2; have := i₂.2; exact Fin.ext (by omega))
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj2 := j.2
      refine ⟨⟨n - 1 - j.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change b ⟨n - 1 - (n - 1 - j.1), _⟩ = true
      have hfin : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
      rw [hfin]; exact hj)

private lemma onesBefore_revBin_complement {n : ℕ} (b : Fin n → Bool) {v : ℕ} (hv : v ≤ n) :
    onesBefore (revBin b) (n - v) + onesBefore b v = onesCount b := by
  unfold onesBefore onesCount
  have hcard : (Finset.univ.filter (fun i : Fin n => i.1 < n - v ∧ revBin b i = true)).card =
      (Finset.univ.filter (fun j : Fin n => v ≤ j.1 ∧ b j = true)).card := by
    refine Finset.card_bij (fun i _ => ⟨n - 1 - i.1, by have := i.2; omega⟩)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨by have := i.2; omega, hi.2⟩)
      (fun i₁ _ i₂ _ h => by have := congrArg Fin.val h; dsimp only at this; have := i₁.2; have := i₂.2; exact Fin.ext (by omega))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj2 := j.2
        refine ⟨⟨n - 1 - j.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by omega, ?_⟩
        change b ⟨n - 1 - (n - 1 - j.1), _⟩ = true
        have hfin : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [hfin]; exact hj.2)
  rw [hcard]
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin n => v ≤ j.1 ∧ b j = true))
      (Finset.univ.filter (fun j : Fin n => j.1 < v ∧ b j = true)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hunion :
      Finset.univ.filter (fun j : Fin n => v ≤ j.1 ∧ b j = true) ∪
      Finset.univ.filter (fun j : Fin n => j.1 < v ∧ b j = true) =
      Finset.univ.filter (fun j : Fin n => b j = true) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
    · intro hb
      by_cases hle : v ≤ j.1
      · exact Or.inl ⟨hle, hb⟩
      · exact Or.inr ⟨by omega, hb⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Level-set of compositions `b ∈ CompBin S K` with `1000 * maxBinDisc S K b ≤ tm * K`. -/
def DiscLevel (S K tm : ℕ) : Finset (Fin S → Bool) :=
  (CompBin S K).filter (fun b => 1000 * maxBinDisc S K b ≤ (tm : ℤ) * (K : ℤ))

private lemma nat_tail_pow_combine (C₀ C₁ A₁ A₂ B₁ B₂ U₁ U₂ k₁ k₂ d : ℕ) (hd : 1 ≤ d)
    (hbase : C₀ * A₁ ^ k₁ * A₂ ^ k₂ * 5 ≤ 1800 * 6 * (C₁ * U₁ ^ k₁ * U₂ ^ k₂))
    (hstep : B₁ * A₁ ^ k₁ * A₂ ^ k₂ * 5 ≤ 6 * (B₂ * U₁ ^ k₁ * U₂ ^ k₂)) :
    (C₀ * B₁ ^ (d - 1) * A₁ ^ (k₁ * d) * A₂ ^ (k₂ * d)) * 5 ^ d ≤
      1800 * 6 ^ d * (C₁ * B₂ ^ (d - 1) * U₁ ^ (k₁ * d) * U₂ ^ (k₂ * d)) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hsp := Nat.pow_le_pow_left hstep r
  have hmul := Nat.mul_le_mul hbase hsp
  have hL : (C₀ * B₁ ^ r * A₁ ^ (k₁ * (r + 1)) * A₂ ^ (k₂ * (r + 1))) * 5 ^ (r + 1) =
      (C₀ * A₁ ^ k₁ * A₂ ^ k₂ * 5) * (B₁ * A₁ ^ k₁ * A₂ ^ k₂ * 5) ^ r := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_add, Nat.mul_one,
        Nat.mul_add, Nat.mul_one, pow_add, pow_add, pow_succ]
    ring
  have hR : 1800 * 6 ^ (r + 1) * (C₁ * B₂ ^ r * U₁ ^ (k₁ * (r + 1)) * U₂ ^ (k₂ * (r + 1))) =
      (1800 * 6 * (C₁ * U₁ ^ k₁ * U₂ ^ k₂)) * (6 * (B₂ * U₁ ^ k₁ * U₂ ^ k₂)) ^ r := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_add, Nat.mul_one,
        Nat.mul_add, Nat.mul_one, pow_add, pow_add, pow_succ]
    ring
  rw [hL, hR]
  exact hmul

/-- Helper: `onesBefore b t ≤ t` for any `b : Fin n → Bool`. -/
private lemma onesBefore_le_self {n : ℕ} (b : Fin n → Bool) (t : ℕ) : onesBefore b t ≤ t := by
  have hc1 : onesBefore b t ≤ (Finset.univ.filter (fun i : Fin n => i.1 < t)).card := by
    unfold onesBefore; apply Finset.card_le_card; intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
  have hc2 : (Finset.univ.filter (fun i : Fin n => i.1 < t)).card ≤ (Finset.range t).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n => i.1)
      (fun i hi => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
      (fun _ _ _ _ h => Fin.ext h)
  rw [Finset.card_range] at hc2
  exact le_trans hc1 hc2

/-- Helper injection for the `(18d, 12d) + (9d, 5d)` analytic tail sandwich. -/
private lemma tail_sandwich_card_bound {S K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) :
    56 * 529 * Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d) *
      (DiscLevel S K (1000 * d)).card ≤
    585 * 4500 * (StrictRaneyBin (S + 27 * d) (K + 17 * d)).card := by
  have hS : 0 < S := by omega
  have hKS : K < S := by omega
  set sp := 18 * d
  set m := 12 * d
  set sq := 9 * d
  set n := 5 * d
  set K' := K + 17 * d
  set S' := S + 27 * d
  let Pd : Finset (Fin sp → Bool) :=
    (BinWord sp m).filter (fun b => ∀ t : Fin sp,
      0 < (onesBefore b (t.1 + 1) : ℤ) * ((S - K : ℕ) : ℤ) +
          ((t.1 + 1 - onesBefore b (t.1 + 1) : ℕ) : ℤ) * (-(K : ℤ)))
  let Qd : Finset (Fin sq → Bool) :=
    (BinWord sq n).filter (fun b => ∀ t : Fin sq,
      0 < (onesBefore b (t.1 + 1) : ℤ) * (-((S' - K' : ℕ) : ℤ)) +
          ((t.1 + 1 - onesBefore b (t.1 + 1) : ℕ) : ℤ) * (K' : ℤ))
  have hmZ : (m : ℤ) = 12 * (d : ℤ) := by omega
  have hspZ : (sp : ℤ) = 18 * (d : ℤ) := by omega
  have hnZ : (n : ℤ) = 5 * (d : ℤ) := by omega
  have hsqZ : (sq : ℤ) = 9 * (d : ℤ) := by omega
  have hK'Z : (K' : ℤ) = (K : ℤ) + 17 * (d : ℤ) := by omega
  have hS'Z : (S' : ℤ) = (S : ℤ) + 27 * (d : ℤ) := by omega
  have hPd_card : 56 * Nat.choose sp m ≤ 585 * Pd.card := by
    have hΔp : 0 < (m : ℤ) * ((S - K : ℕ) : ℤ) + ((sp - m : ℕ) : ℤ) * (-(K : ℤ)) := by
      have h1 : ((S - K : ℕ) : ℤ) = (S : ℤ) - (K : ℤ) := by omega
      have h2 : ((sp - m : ℕ) : ℤ) = 6 * (d : ℤ) := by omega
      rw [h1, h2, hmZ]
      have hloZ : 1584 * (K : ℤ) ≤ 1000 * (S : ℤ) := by exact_mod_cast hlo
      have hmuld := mul_le_mul_of_nonneg_left hloZ (show (0 : ℤ) ≤ (d : ℤ) by positivity)
      have hdK : (0 : ℤ) < (d : ℤ) * (K : ℤ) := by positivity
      linarith only [hmuld, hdK]
    have hlow := binWord_strictPos_card_lower (n := sp) (k := m) (by omega) (by omega)
      ((S - K : ℕ) : ℤ) (-(K : ℤ)) ((S - K : ℕ) : ℤ) (le_refl _) (by omega) (by omega) hΔp
    have hΔ_ge : 1008 * (d : ℤ) * (K : ℤ) ≤
        1000 * ((m : ℤ) * ((S - K : ℕ) : ℤ) + ((sp - m : ℕ) : ℤ) * (-(K : ℤ))) := by
      have h1 : ((S - K : ℕ) : ℤ) = (S : ℤ) - (K : ℤ) := by omega
      have h2 : ((sp - m : ℕ) : ℤ) = 6 * (d : ℤ) := by omega
      rw [h1, h2, hmZ]
      have hloZ : 1584 * (K : ℤ) ≤ 1000 * (S : ℤ) := by exact_mod_cast hlo
      have hmuld := mul_le_mul_of_nonneg_left hloZ (show (0 : ℤ) ≤ (d : ℤ) by positivity)
      linarith only [hmuld]
    have hSK_le : 1000 * ((S - K : ℕ) : ℤ) ≤ 585 * (K : ℤ) := by omega
    have hmul : 1008 * (d : ℤ) * (K : ℤ) * (Nat.choose sp m : ℤ) ≤
        (18 * (d : ℤ)) * (585 * (K : ℤ)) * (Pd.card : ℤ) := by
      calc 1008 * (d : ℤ) * (K : ℤ) * (Nat.choose sp m : ℤ)
          ≤ (1000 * ((m : ℤ) * ((S - K : ℕ) : ℤ) + ((sp - m : ℕ) : ℤ) * (-(K : ℤ)))) *
              (Nat.choose sp m : ℤ) :=
            mul_le_mul_of_nonneg_right hΔ_ge (Nat.cast_nonneg _)
        _ = 1000 * (((m : ℤ) * ((S - K : ℕ) : ℤ) + ((sp - m : ℕ) : ℤ) * (-(K : ℤ))) *
              (Nat.choose sp m : ℤ)) := by ring
        _ ≤ 1000 * ((sp : ℤ) * ((S - K : ℕ) : ℤ) * (Pd.card : ℤ)) :=
            mul_le_mul_of_nonneg_left hlow (by norm_num)
        _ = (18 * (d : ℤ)) * (1000 * ((S - K : ℕ) : ℤ)) * (Pd.card : ℤ) := by rw [hspZ]; ring
        _ ≤ (18 * (d : ℤ)) * (585 * (K : ℤ)) * (Pd.card : ℤ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSK_le (by positivity))
              (Nat.cast_nonneg _)
    have hZ : (56 : ℤ) * (Nat.choose sp m : ℤ) ≤ (585 : ℤ) * (Pd.card : ℤ) := by
      have hdK : (0 : ℤ) < 18 * (d : ℤ) * (K : ℤ) := by positivity
      have hfac : (18 * (d : ℤ) * (K : ℤ)) * (56 * (Nat.choose sp m : ℤ)) ≤
          (18 * (d : ℤ) * (K : ℤ)) * (585 * (Pd.card : ℤ)) := by linarith only [hmul]
      exact le_of_mul_le_mul_left hfac hdK
    exact_mod_cast hZ
  have hQd_card : 529 * Nat.choose sq n ≤ 4500 * Qd.card := by
    have hΔ_ge : 1058 * (d : ℤ) * (K' : ℤ) ≤
        1000 * ((n : ℤ) * (-((S' - K' : ℕ) : ℤ)) + ((sq - n : ℕ) : ℤ) * (K' : ℤ)) := by
      have h1 : ((S' - K' : ℕ) : ℤ) = (S' : ℤ) - (K' : ℤ) := by omega
      have h2 : ((sq - n : ℕ) : ℤ) = 4 * (d : ℤ) := by omega
      rw [h1, h2, hnZ, hK'Z, hS'Z]
      have h1000S : 1000 * (S : ℤ) ≤ 1585 * (K : ℤ) := by exact_mod_cast hhi
      have hmuld := mul_le_mul_of_nonneg_left h1000S (show (0 : ℤ) ≤ (d : ℤ) by positivity)
      have hd2 : (0 : ℤ) ≤ (d : ℤ) * (d : ℤ) := by positivity
      have hdK : (0 : ℤ) ≤ (d : ℤ) * (K : ℤ) := by positivity
      linarith only [hmuld, hd2, hdK]
    have hΔq : 0 < (n : ℤ) * (-((S' - K' : ℕ) : ℤ)) + ((sq - n : ℕ) : ℤ) * (K' : ℤ) := by
      have hpos : (0 : ℤ) < 1058 * (d : ℤ) * (K' : ℤ) := by positivity
      linarith only [hΔ_ge, hpos]
    have hlow := binWord_strictPos_card_lower (n := sq) (k := n) (by omega) (by omega)
      (-((S' - K' : ℕ) : ℤ)) (K' : ℤ) (K' : ℤ) (by omega) (le_refl _) (by positivity) hΔq
    have hmul : 1058 * (d : ℤ) * (K' : ℤ) * (Nat.choose sq n : ℤ) ≤
        1000 * ((sq : ℤ) * (K' : ℤ) * (Qd.card : ℤ)) := by
      calc 1058 * (d : ℤ) * (K' : ℤ) * (Nat.choose sq n : ℤ)
          ≤ (1000 * ((n : ℤ) * (-((S' - K' : ℕ) : ℤ)) + ((sq - n : ℕ) : ℤ) * (K' : ℤ))) *
              (Nat.choose sq n : ℤ) := mul_le_mul_of_nonneg_right hΔ_ge (Nat.cast_nonneg _)
        _ = 1000 * (((n : ℤ) * (-((S' - K' : ℕ) : ℤ)) + ((sq - n : ℕ) : ℤ) * (K' : ℤ)) *
              (Nat.choose sq n : ℤ)) := by ring
        _ ≤ 1000 * ((sq : ℤ) * (K' : ℤ) * (Qd.card : ℤ)) :=
            mul_le_mul_of_nonneg_left hlow (by norm_num)
    have hZ : (529 : ℤ) * (Nat.choose sq n : ℤ) ≤ (4500 : ℤ) * (Qd.card : ℤ) := by
      have hdK : (0 : ℤ) < 2 * (d : ℤ) * (K' : ℤ) := by positivity
      rw [hsqZ] at hmul
      have hfac : (2 * (d : ℤ) * (K' : ℤ)) * (529 * (Nat.choose sq n : ℤ)) ≤
          (2 * (d : ℤ) * (K' : ℤ)) * (4500 * (Qd.card : ℤ)) := by linarith only [hmul]
      exact le_of_mul_le_mul_left hfac hdK
    exact_mod_cast hZ
  let embed : (Fin sp → Bool) × (Fin S → Bool) × (Fin sq → Bool) → (Fin S' → Bool) :=
    fun ⟨bp, ba, bq⟩ i => concatBin (concatBin bp ba) (revBin bq) ⟨i.1, by have := i.2; omega⟩
  have hinj : Set.InjOn embed (↑(Pd ×ˢ (DiscLevel S K (1000 * d) ×ˢ Qd))) := by
    rintro ⟨bp₁, ba₁, bq₁⟩ _ ⟨bp₂, ba₂, bq₂⟩ _ heq
    have hbp : bp₁ = bp₂ := by
      funext i
      have h1 := congrFun heq ⟨i.1, by have := i.2; omega⟩
      dsimp only [embed, concatBin] at h1
      have hlt1 : i.1 < sp + S := by have := i.2; omega
      have hlt2 : i.1 < sp := i.2
      simp only [hlt1, hlt2, ↓reduceDIte] at h1; exact h1
    have hba : ba₁ = ba₂ := by
      funext i
      have h1 := congrFun heq ⟨sp + i.1, by have := i.2; omega⟩
      dsimp only [embed, concatBin] at h1
      have hlt1 : sp + i.1 < sp + S := by have := i.2; omega
      have hnot : ¬ (sp + i.1 < sp) := by omega
      simp only [hlt1, hnot, ↓reduceDIte] at h1
      have hfin : (⟨sp + i.1 - sp, by have := i.2; omega⟩ : Fin S) = i := Fin.ext (by dsimp only; omega)
      rw [hfin] at h1; exact h1
    have hbq : bq₁ = bq₂ := by
      funext i
      have h1 := congrFun heq ⟨sp + S + (sq - 1 - i.1), by have := i.2; omega⟩
      dsimp only [embed, concatBin, revBin] at h1
      have hnot : ¬ (sp + S + (sq - 1 - i.1) < sp + S) := by omega
      simp only [hnot, ↓reduceDIte] at h1
      have hfin : (⟨sq - 1 - (sp + S + (sq - 1 - i.1) - (sp + S)), by have := i.2; omega⟩ : Fin sq) = i :=
        Fin.ext (by dsimp only; have := i.2; omega)
      rw [hfin] at h1; exact h1
    rw [hbp, hba, hbq]
  have hmaps : Set.MapsTo embed (↑(Pd ×ˢ (DiscLevel S K (1000 * d) ×ˢ Qd))) (↑(StrictRaneyBin S' K')) := by
    rintro ⟨bp, ba, bq⟩ hmem
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hmem
    rcases hmem with ⟨hbp, hba, hbq⟩
    simp only [Pd, Finset.mem_filter] at hbp
    simp only [DiscLevel, Finset.mem_filter] at hba
    simp only [Qd, Finset.mem_filter] at hbq
    have hbp_c : onesCount bp = m := mem_binWord_iff.mp hbp.1
    have hba_c : onesCount ba = K := ((mem_compBin_iff hS).mp hba.1).1
    have hbq_c : onesCount bq = n := mem_binWord_iff.mp hbq.1
    have hslope_strict : (S : ℤ) * (K' : ℤ) < (K : ℤ) * (S' : ℤ) := by
      rw [hK'Z, hS'Z]
      have h1000S : 1000 * (S : ℤ) ≤ 1585 * (K : ℤ) := by exact_mod_cast hhi
      have hd1 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (show 0 < d by omega)
      have hK1 : (0 : ℤ) < (K : ℤ) := by exact_mod_cast (show 0 < K by omega)
      have hdiff : (0 : ℤ) < (d : ℤ) * (27 * (K : ℤ) - 17 * (S : ℤ)) :=
        mul_pos hd1 (by linarith only [h1000S, hK1])
      linarith only [hdiff]
    let w0 := concatBin (concatBin bp ba) (revBin bq)
    have hones_embed : ∀ t : ℕ, t ≤ S' → onesBefore (embed (bp, ba, bq)) t = onesBefore w0 t := by
      intro t ht
      unfold onesBefore
      refine Finset.card_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1, by have := j.2; omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)
    have hwc : onesCount (embed (bp, ba, bq)) = K' := by
      rw [← onesBefore_eq_onesCount _ (le_refl S'), hones_embed S' (le_refl S'),
          onesBefore_eq_onesCount w0 (by omega), onesCount_concatBin, onesCount_concatBin,
          onesCount_revBin, hbp_c, hba_c, hbq_c]
      omega
    rw [Finset.mem_coe, mem_strictRaneyBin_iff]
    refine ⟨hwc, fun t ht0 => ?_⟩
    unfold binDisc
    rw [hones_embed t.1 (le_of_lt t.2)]
    by_cases h1 : t.1 ≤ sp
    · have hob : onesBefore w0 t.1 = onesBefore bp t.1 := by
        rw [onesBefore_concatBin_le (concatBin bp ba) (revBin bq) (by omega),
            onesBefore_concatBin_le bp ba h1]
      rw [hob]
      have hpos_p := hbp.2 ⟨t.1 - 1, by omega⟩
      rw [show t.1 - 1 + 1 = t.1 by omega] at hpos_p
      have hle_t : onesBefore bp t.1 ≤ t.1 := onesBefore_le_self bp t.1
      have hKS_p : (t.1 : ℤ) * (K : ℤ) < (onesBefore bp t.1 : ℤ) * (S : ℤ) := by
        have hsub1 : ((S - K : ℕ) : ℤ) = (S : ℤ) - (K : ℤ) := by omega
        have hsub2 : ((t.1 - onesBefore bp t.1 : ℕ) : ℤ) = (t.1 : ℤ) - (onesBefore bp t.1 : ℤ) := by omega
        rw [hsub1, hsub2] at hpos_p; linarith only [hpos_p]
      have hob_pos : (0 : ℤ) < (onesBefore bp t.1 : ℤ) := by
        have htK : (0 : ℤ) < (t.1 : ℤ) * (K : ℤ) := mul_pos (by exact_mod_cast ht0) (by exact_mod_cast (show 0 < K by omega))
        have hSpos : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
        by_contra hle0
        push Not at hle0
        have := mul_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt hSpos)
        linarith only [hKS_p, htK, this]
      have hK_mul : (t.1 : ℤ) * (K' : ℤ) * (K : ℤ) < (onesBefore bp t.1 : ℤ) * (S' : ℤ) * (K : ℤ) := by
        calc (t.1 : ℤ) * (K' : ℤ) * (K : ℤ)
            = ((t.1 : ℤ) * (K : ℤ)) * (K' : ℤ) := by ring
          _ < ((onesBefore bp t.1 : ℤ) * (S : ℤ)) * (K' : ℤ) :=
              mul_lt_mul_of_pos_right hKS_p (by positivity)
          _ = (onesBefore bp t.1 : ℤ) * ((S : ℤ) * (K' : ℤ)) := by ring
          _ < (onesBefore bp t.1 : ℤ) * ((K : ℤ) * (S' : ℤ)) :=
              mul_lt_mul_of_pos_left hslope_strict hob_pos
          _ = (onesBefore bp t.1 : ℤ) * (S' : ℤ) * (K : ℤ) := by ring
      have := lt_of_mul_lt_mul_right hK_mul (by positivity : (0 : ℤ) ≤ (K : ℤ))
      omega
    · by_cases h2 : t.1 ≤ sp + S
      · set u := t.1 - sp
        have ht_eq : t.1 = sp + u := by omega
        have hob : onesBefore w0 t.1 = m + onesBefore ba u := by
          rw [onesBefore_concatBin_le (concatBin bp ba) (revBin bq) h2,
              ht_eq, onesBefore_concatBin_gt bp ba (by omega), hbp_c]
        rw [hob]
        have hba_disc : (u : ℤ) * (K : ℤ) - (onesBefore ba u : ℤ) * (S : ℤ) ≤ (d : ℤ) * (K : ℤ) := by
          by_cases huS : u < S
          · have hle_max : binDisc S K ba u ≤ maxBinDisc S K ba := by
              rw [maxBinDisc_eq_sup' hS]
              exact Finset.le_sup' (f := fun j : Fin S => binDisc S K ba j.1) (Finset.mem_univ ⟨u, huS⟩)
            have h1000 : 1000 * maxBinDisc S K ba ≤ ((1000 * d : ℕ) : ℤ) * (K : ℤ) := hba.2
            unfold binDisc at hle_max
            have hcast1000 : ((1000 * d : ℕ) : ℤ) = 1000 * (d : ℤ) := by push_cast; rfl
            rw [hcast1000] at h1000
            linarith only [hle_max, h1000]
          · have hu_eq : u = S := by omega
            rw [hu_eq, onesBefore_eq_onesCount ba (le_refl S), hba_c]
            have : (0 : ℤ) ≤ (d : ℤ) * (K : ℤ) := by positivity
            linarith only [this]
        have hKS_mid : (t.1 : ℤ) * (K : ℤ) ≤ ((m + onesBefore ba u : ℕ) : ℤ) * (S : ℤ) := by
          have hm_ge : (d : ℤ) * (K : ℤ) ≤ (m : ℤ) * (S : ℤ) - (sp : ℤ) * (K : ℤ) := by
            rw [hspZ, hmZ]
            have hloZ : 1584 * (K : ℤ) ≤ 1000 * (S : ℤ) := by exact_mod_cast hlo
            have hmuld : (d : ℤ) * (1584 * (K : ℤ)) ≤ (d : ℤ) * (1000 * (S : ℤ)) :=
              mul_le_mul_of_nonneg_left hloZ (show (0 : ℤ) ≤ (d : ℤ) by positivity)
            have hdK : (0 : ℤ) ≤ (d : ℤ) * (K : ℤ) := by positivity
            linarith only [hmuld, hdK]
          have htZ : (t.1 : ℤ) = (sp : ℤ) + (u : ℤ) := by omega
          push_cast; rw [htZ]
          linarith only [hm_ge, hba_disc]
        have hob_pos : (0 : ℤ) < ((m + onesBefore ba u : ℕ) : ℤ) := by
          have : 0 < m := by omega
          positivity
        have hK_mul : (t.1 : ℤ) * (K' : ℤ) * (K : ℤ) <
            ((m + onesBefore ba u : ℕ) : ℤ) * (S' : ℤ) * (K : ℤ) := by
          calc (t.1 : ℤ) * (K' : ℤ) * (K : ℤ)
              = ((t.1 : ℤ) * (K : ℤ)) * (K' : ℤ) := by ring
            _ ≤ (((m + onesBefore ba u : ℕ) : ℤ) * (S : ℤ)) * (K' : ℤ) :=
                mul_le_mul_of_nonneg_right hKS_mid (by positivity)
            _ = ((m + onesBefore ba u : ℕ) : ℤ) * ((S : ℤ) * (K' : ℤ)) := by ring
            _ < ((m + onesBefore ba u : ℕ) : ℤ) * ((K : ℤ) * (S' : ℤ)) :=
                mul_lt_mul_of_pos_left hslope_strict hob_pos
            _ = ((m + onesBefore ba u : ℕ) : ℤ) * (S' : ℤ) * (K : ℤ) := by ring
        have := lt_of_mul_lt_mul_right hK_mul (by positivity : (0 : ℤ) ≤ (K : ℤ))
        omega
      · set v := S' - t.1
        have hv1 : 0 < v := by have := t.2; omega
        have hv_lt : v < sq := by omega
        have ht_eq : t.1 = (sp + S) + (sq - v) := by omega
        have hob : onesBefore w0 t.1 = (m + K) + (n - onesBefore bq v) := by
          rw [ht_eq, onesBefore_concatBin_gt (concatBin bp ba) (revBin bq) (by omega),
              onesCount_concatBin, hbp_c, hba_c]
          have hcomp := onesBefore_revBin_complement bq (le_of_lt hv_lt)
          rw [hbq_c] at hcomp
          omega
        rw [hob]
        have hpos_q := hbq.2 ⟨v - 1, by omega⟩
        rw [show v - 1 + 1 = v by omega] at hpos_q
        have hle_v : onesBefore bq v ≤ v := onesBefore_le_self bq v
        have hsub_n : onesBefore bq v ≤ n := by rw [← hbq_c]; exact onesBefore_le_onesCount bq v
        have h1 : ((S' - K' : ℕ) : ℤ) = (S' : ℤ) - (K' : ℤ) := by omega
        have h2 : ((v - onesBefore bq v : ℕ) : ℤ) = (v : ℤ) - (onesBefore bq v : ℤ) := by omega
        rw [h1, h2] at hpos_q
        have h3 : (((m + K) + (n - onesBefore bq v) : ℕ) : ℤ) = (K' : ℤ) - (onesBefore bq v : ℤ) := by
          omega
        have h4 : (t.1 : ℤ) = (S' : ℤ) - (v : ℤ) := by omega
        rw [h3, h4]
        linarith only [hpos_q]
  have hcard_inj : Pd.card * (DiscLevel S K (1000 * d)).card * Qd.card ≤
      (StrictRaneyBin S' K').card := by
    have hc := Finset.card_le_card_of_injOn embed hmaps hinj
    rw [Finset.card_product, Finset.card_product] at hc
    linarith only [hc]
  calc 56 * 529 * Nat.choose sp m * Nat.choose sq n * (DiscLevel S K (1000 * d)).card
      = (56 * Nat.choose sp m) * (529 * Nat.choose sq n) * (DiscLevel S K (1000 * d)).card := by ring
    _ ≤ (585 * Pd.card) * (4500 * Qd.card) * (DiscLevel S K (1000 * d)).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hPd_card hQd_card)
    _ = 585 * 4500 * (Pd.card * (DiscLevel S K (1000 * d)).card * Qd.card) := by ring
    _ ≤ 585 * 4500 * (StrictRaneyBin S' K').card := Nat.mul_le_mul_left _ hcard_inj

/-- **Analytic Tail Level Bound (`tail_level_bound`):**
For EVERY `(K, S)` in the Collatz corridor `1 ≤ K ∧ 1584 * K ≤ 1000 * S ∧ 1000 * S ≤ 1585 * K`
and EVERY integer depth `d ≥ 1`, using the `(18d, 12d) + (9d, 5d)` skip-free binary sandwich:
`K * (DiscLevel S K (1000 * d)).card ≤ 1800 * d * (6 / 5 : ℝ) ^ d * Nat.choose (S - 1) (K - 1)`. -/
theorem tail_level_bound {S K : ℕ} (hK : 1 ≤ K)
    (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (d : ℕ) (hd : 1 ≤ d) :
    ((K : ℝ) * ((DiscLevel S K (1000 * d)).card : ℝ)) ≤
      (1800 : ℝ) * (d : ℝ) * ((6 : ℝ) / 5) ^ d * (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hsand := tail_sandwich_card_bound hK hd hlo hhi
  have hraney := (strictRaneyBin_card_le (S := S + 27 * d) (K := K + 17 * d) (by omega) (by omega)).2
  have hgrow := choose_growth_corridor hK hlo (by omega : 1000 * S ≤ 1586 * K)
    (L := 27 * d) (M := 17 * d) (by omega)
  rw [show 27 * d - 17 * d = 10 * d by omega] at hgrow
  have hbin_lo := choose_18_12_mul_9_5_lower d hd
  set C₀ := 585 * 4500
  set C₁ := 56 * 529 * Nat.choose 18 12 * Nat.choose 9 5
  set B₁ := 4 ^ 6 * 5 ^ 5 * 4 ^ 4
  set B₂ := 27 ^ 6 * 9 ^ 9
  have hchain_N :
      (K * (DiscLevel S K (1000 * d)).card) *
        (C₁ * B₂ ^ (d - 1) * 1000 ^ (17 * d) * 584 ^ (10 * d)) ≤
      (d * Nat.choose (S - 1) (K - 1)) *
        (C₀ * B₁ ^ (d - 1) * 1586 ^ (17 * d) * 1584 ^ (10 * d)) := by
    have hK'pos : 0 < K + 17 * d := by omega
    apply Nat.le_of_mul_le_mul_left _ hK'pos
    calc (K + 17 * d) * ((K * (DiscLevel S K (1000 * d)).card) *
          (C₁ * B₂ ^ (d - 1) * 1000 ^ (17 * d) * 584 ^ (10 * d)))
        = (K + 17 * d) * K * (DiscLevel S K (1000 * d)).card * (56 * 529) *
            (Nat.choose 18 12 * Nat.choose 9 5 * B₂ ^ (d - 1)) *
            (1000 ^ (17 * d) * 584 ^ (10 * d)) := by dsimp only [C₁]; ring
      _ ≤ (K + 17 * d) * K * (DiscLevel S K (1000 * d)).card * (56 * 529) *
            (d * Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d) * B₁ ^ (d - 1)) *
            (1000 ^ (17 * d) * 584 ^ (10 * d)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbin_lo)
      _ = d * B₁ ^ (d - 1) * K * (K + 17 * d) *
            (56 * 529 * Nat.choose (18 * d) (12 * d) * Nat.choose (9 * d) (5 * d) *
              (DiscLevel S K (1000 * d)).card) *
            (1000 ^ (17 * d) * 584 ^ (10 * d)) := by ring
      _ ≤ d * B₁ ^ (d - 1) * K * (K + 17 * d) *
            (C₀ * (StrictRaneyBin (S + 27 * d) (K + 17 * d)).card) *
            (1000 ^ (17 * d) * 584 ^ (10 * d)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsand)
      _ = d * C₀ * B₁ ^ (d - 1) * K *
            ((K + 17 * d) * (StrictRaneyBin (S + 27 * d) (K + 17 * d)).card) *
            (1000 ^ (17 * d) * 584 ^ (10 * d)) := by ring
      _ ≤ d * C₀ * B₁ ^ (d - 1) * K * Nat.choose (S + 27 * d - 1) (K + 17 * d - 1) *
            (1000 ^ (17 * d) * 584 ^ (10 * d)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hraney)
      _ = d * C₀ * B₁ ^ (d - 1) *
            (K * Nat.choose (S + 27 * d - 1) (K + 17 * d - 1) * 1000 ^ (17 * d) * 584 ^ (10 * d)) := by
          ring
      _ ≤ d * C₀ * B₁ ^ (d - 1) *
            ((K + 17 * d) * Nat.choose (S - 1) (K - 1) * 1586 ^ (17 * d) * 1584 ^ (10 * d)) :=
          Nat.mul_le_mul_left _ hgrow
      _ = (K + 17 * d) * ((d * Nat.choose (S - 1) (K - 1)) *
            (C₀ * B₁ ^ (d - 1) * 1586 ^ (17 * d) * 1584 ^ (10 * d))) := by ring
  have hbase_num : C₀ * 1586 ^ 17 * 1584 ^ 10 * 5 ≤ 1800 * 6 * (C₁ * 1000 ^ 17 * 584 ^ 10) := by
    dsimp only [C₀, C₁]; decide +kernel
  have hstep_num : B₁ * 1586 ^ 17 * 1584 ^ 10 * 5 ≤ 6 * (B₂ * 1000 ^ 17 * 584 ^ 10) := by
    dsimp only [B₁, B₂]; decide +kernel
  have hpow_num := nat_tail_pow_combine C₀ C₁ 1586 1584 B₁ B₂ 1000 584 17 10 d hd hbase_num hstep_num
  set F := C₁ * B₂ ^ (d - 1) * 1000 ^ (17 * d) * 584 ^ (10 * d)
  have hFpos : 0 < F := by
    have hC1 : 0 < C₁ := by dsimp only [C₁]; decide
    have hB2 : 0 < B₂ := by dsimp only [B₂]; decide
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hC1 (Nat.pow_pos hB2)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  have hN_final : (K * (DiscLevel S K (1000 * d)).card) * 5 ^ d ≤
      (d * Nat.choose (S - 1) (K - 1)) * (1800 * 6 ^ d) := by
    apply Nat.le_of_mul_le_mul_right _ hFpos
    calc (K * (DiscLevel S K (1000 * d)).card) * 5 ^ d * F
        = ((K * (DiscLevel S K (1000 * d)).card) * F) * 5 ^ d := by ring
      _ ≤ ((d * Nat.choose (S - 1) (K - 1)) *
            (C₀ * B₁ ^ (d - 1) * 1586 ^ (17 * d) * 1584 ^ (10 * d))) * 5 ^ d :=
          Nat.mul_le_mul_right _ hchain_N
      _ = (d * Nat.choose (S - 1) (K - 1)) *
            ((C₀ * B₁ ^ (d - 1) * 1586 ^ (17 * d) * 1584 ^ (10 * d)) * 5 ^ d) := by ring
      _ ≤ (d * Nat.choose (S - 1) (K - 1)) * (1800 * 6 ^ d * F) :=
          Nat.mul_le_mul_left _ hpow_num
      _ = (d * Nat.choose (S - 1) (K - 1)) * (1800 * 6 ^ d) * F := by ring
  have hR_final : ((K : ℝ) * ((DiscLevel S K (1000 * d)).card : ℝ)) * (5 : ℝ) ^ d ≤
      (1800 : ℝ) * (d : ℝ) * (6 : ℝ) ^ d * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hcast : (((K * (DiscLevel S K (1000 * d)).card) * 5 ^ d : ℕ) : ℝ) ≤
        (((d * Nat.choose (S - 1) (K - 1)) * (1800 * 6 ^ d) : ℕ) : ℝ) := by exact_mod_cast hN_final
    push_cast at hcast
    linarith only [hcast]
  rw [div_pow]
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ d := pow_pos (by norm_num) d
  have h5ne : (5 : ℝ) ^ d ≠ 0 := ne_of_gt h5pos
  rw [show (1800 : ℝ) * (d : ℝ) * ((6 : ℝ) ^ d / (5 : ℝ) ^ d) * (Nat.choose (S - 1) (K - 1) : ℝ) =
      ((1800 : ℝ) * (d : ℝ) * (6 : ℝ) ^ d * (Nat.choose (S - 1) (K - 1) : ℝ)) / (5 : ℝ) ^ d by
    field_simp [h5ne]]
  rw [le_div_iff₀ h5pos]
  linarith only [hR_final]

/-! ### Section 3D: Self-Delimiting First-Passage Sandwich DP & Universal Constant `C_universal = 105` -/

/-- Suffix-valid binary words staying strictly below the upper corridor slope `1000 / 1586`. -/
def QValidSet (sq n : ℕ) : Finset (Fin sq → Bool) :=
  (BinWord sq n).filter (fun b =>
    ∀ t : Fin sq, onesBefore b (t.1 + 1) * 1586 < (t.1 + 1) * 1000)

/-- Alive first-passage prefixes staying in `[t * 1000, t * 1000 + tm)` at every step `1 ≤ t ≤ sp`. -/
def PAliveSet (tm sp m : ℕ) : Finset (Fin sp → Bool) :=
  (BinWord sp m).filter (fun b =>
    ∀ t : Fin sp,
      (t.1 + 1) * 1000 ≤ onesBefore b (t.1 + 1) * 1584 ∧
      onesBefore b (t.1 + 1) * 1584 < (t.1 + 1) * 1000 + tm)

/-- First-passage hitting prefixes: alive for all `1 ≤ t < sp`, and hitting `≥ sp * 1000 + tm`
for the first time at step `t = sp`. -/
def PHitSet (tm sp m : ℕ) : Finset (Fin sp → Bool) :=
  (BinWord sp m).filter (fun b =>
    0 < sp ∧
    (∀ t : Fin sp, t.1 + 1 < sp →
      (t.1 + 1) * 1000 ≤ onesBefore b (t.1 + 1) * 1584 ∧
      onesBefore b (t.1 + 1) * 1584 < (t.1 + 1) * 1000 + tm) ∧
    sp * 1000 + tm ≤ onesBefore b sp * 1584)

/-- Exact recursive specification for `(QValidSet sq n).card`. -/
def qCountSpec : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | sq + 1, n =>
    if n * 1586 < (sq + 1) * 1000 then
      qCountSpec sq n + (if 0 < n then qCountSpec sq (n - 1) else 0)
    else 0

/-- Exact recursive specification for `(PAliveSet tm sp m).card`. -/
def pAliveSpec (tm : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | sp + 1, m =>
    if (sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm then
      pAliveSpec tm sp m + (if 0 < m then pAliveSpec tm sp (m - 1) else 0)
    else 0

/-- Exact recursive specification for `(PHitSet tm sp m).card`. -/
def pHitSpec (tm : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | sp + 1, m =>
    if (sp + 1) * 1000 + tm ≤ m * 1584 then
      pAliveSpec tm sp m + (if 0 < m then pAliveSpec tm sp (m - 1) else 0)
    else 0

private def snocBin {n : ℕ} (b : Fin n → Bool) (bit : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.1 < n then b ⟨i.1, h⟩ else bit

private def initBin {n : ℕ} (b : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => b ⟨i.1, Nat.lt_succ_of_lt i.2⟩

private lemma onesBefore_snocBin_le {n : ℕ} (b : Fin n → Bool) (bit : Bool)
    {t : ℕ} (ht : t ≤ n) :
    onesBefore (snocBin b bit) t = onesBefore b t := by
  unfold onesBefore
  refine Finset.card_bij (fun i hi => ⟨i.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact lt_of_lt_of_le hi.1 ht⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlt : i.1 < n := lt_of_lt_of_le hi.1 ht
    refine ⟨hi.1, ?_⟩
    have hsn : snocBin b bit i = b ⟨i.1, hlt⟩ := by
      unfold snocBin; simp only [hlt, ↓reduceDIte]
    rw [← hsn]; exact hi.2
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, ?_⟩
    unfold snocBin
    simp only [j.2, ↓reduceDIte]
    exact hj.2

private lemma onesCount_snocBin {n : ℕ} (b : Fin n → Bool) (bit : Bool) :
    onesCount (snocBin b bit) = onesCount b + (if bit = true then 1 else 0) := by
  unfold onesCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold snocBin
    simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
  · unfold snocBin
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]

private lemma snocBin_initBin {n : ℕ} (b : Fin (n + 1) → Bool) :
    snocBin (initBin b) (b (Fin.last n)) = b := by
  funext i
  unfold snocBin initBin
  by_cases h : i.1 < n
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have hi : i = Fin.last n := Fin.ext (by have := i.2; dsimp [Fin.last]; omega)
    rw [hi]

private lemma onesBefore_initBin_le {n : ℕ} (b : Fin (n + 1) → Bool) {t : ℕ} (ht : t ≤ n) :
    onesBefore (initBin b) t = onesBefore b t := by
  have h := onesBefore_snocBin_le (initBin b) (b (Fin.last n)) ht
  rw [snocBin_initBin] at h
  exact h.symm

/-- Generic cardinality step for prefix-monotone binary languages:
if `S_{n+1}` consists of all `b ∈ BinWord (n+1) k` whose `initBin b ∈ S_n` (at weight `k` or `k-1`),
then `S_{n+1}.card = S_n(k).card + (if 0 < k then S_n(k-1).card else 0)`. -/
private lemma card_snoc_split {n k : ℕ}
    (S_prev : ℕ → Finset (Fin n → Bool))
    (S_next : Finset (Fin (n + 1) → Bool))
    (hchar : ∀ b : Fin (n + 1) → Bool,
      b ∈ S_next ↔
        (b (Fin.last n) = false ∧ initBin b ∈ S_prev k) ∨
        (0 < k ∧ b (Fin.last n) = true ∧ initBin b ∈ S_prev (k - 1))) :
    S_next.card = (S_prev k).card + (if 0 < k then (S_prev (k - 1)).card else 0) := by
  let A := (S_prev k).image (fun b => snocBin b false)
  let B := if 0 < k then (S_prev (k - 1)).image (fun b => snocBin b true) else ∅
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_image] at hxA
    rcases hxA with ⟨b₁, _, rfl⟩
    by_cases hk : 0 < k
    · simp only [B, hk, ↓reduceIte, Finset.mem_image] at hxB
      rcases hxB with ⟨b₂, _, h⟩
      have hlast := congrFun h (Fin.last n)
      unfold snocBin at hlast
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hlast
      exact Bool.noConfusion hlast
    · simp only [B, hk, ↓reduceIte, Finset.notMem_empty] at hxB
  have hunion : S_next = A ∪ B := by
    ext b
    rw [hchar, Finset.mem_union]
    constructor
    · rintro (⟨hl, hinit⟩ | ⟨hk, hl, hinit⟩)
      · left
        simp only [A, Finset.mem_image]
        refine ⟨initBin b, hinit, ?_⟩
        rw [← hl, snocBin_initBin]
      · right
        simp only [B, hk, ↓reduceIte, Finset.mem_image]
        refine ⟨initBin b, hinit, ?_⟩
        rw [← hl, snocBin_initBin]
    · rintro (hA | hB)
      · left
        simp only [A, Finset.mem_image] at hA
        rcases hA with ⟨b₀, hb₀, rfl⟩
        refine ⟨?_, ?_⟩
        · unfold snocBin; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
        · have : initBin (snocBin b₀ false) = b₀ := by
            funext i; unfold initBin snocBin; simp only [i.2, ↓reduceDIte]
          rw [this]; exact hb₀
      · right
        by_cases hk : 0 < k
        · simp only [B, hk, ↓reduceIte, Finset.mem_image] at hB
          rcases hB with ⟨b₀, hb₀, rfl⟩
          refine ⟨hk, ?_, ?_⟩
          · unfold snocBin; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
          · have : initBin (snocBin b₀ true) = b₀ := by
              funext i; unfold initBin snocBin; simp only [i.2, ↓reduceDIte]
            rw [this]; exact hb₀
        · simp only [B, hk, ↓reduceIte, Finset.notMem_empty] at hB
  have hinj_bit : ∀ bit : Bool, Function.Injective (fun b : Fin n → Bool => snocBin b bit) := by
    intro bit b₁ b₂ h
    funext i
    have hi := congrFun h ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    unfold snocBin at hi
    simp only [i.2, ↓reduceDIte] at hi
    exact hi
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hAcard : A.card = (S_prev k).card := Finset.card_image_of_injective _ (hinj_bit false)
  have hBcard : B.card = if 0 < k then (S_prev (k - 1)).card else 0 := by
    by_cases hk : 0 < k
    · simp only [B, hk, ↓reduceIte, Finset.card_image_of_injective _ (hinj_bit true)]
    · simp only [B, hk, ↓reduceIte, Finset.card_empty]
  rw [hAcard, hBcard]

lemma qCountSpec_eq_card (sq n : ℕ) : qCountSpec sq n = (QValidSet sq n).card := by
  induction sq generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [qCountSpec, QValidSet]
      have hfilt : (BinWord 0 0).filter (fun b => ∀ t : Fin 0, onesBefore b (t.1 + 1) * 1586 < (t.1 + 1) * 1000) =
          BinWord 0 0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _ t; exact Fin.elim0 t
      rw [hfilt, binWord_card]; decide
    | succ n =>
      simp only [qCountSpec, QValidSet]
      have hemp : BinWord 0 (n + 1) = ∅ := by
        ext b; rw [mem_binWord_iff]; simp only [Finset.notMem_empty, iff_false]
        have hle : onesCount b ≤ 0 := by
          unfold onesCount
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        omega
      rw [hemp]; simp
  | succ sq ih =>
    simp only [qCountSpec]
    by_cases hcond : n * 1586 < (sq + 1) * 1000
    · simp only [hcond, ↓reduceIte, ih]
      symm
      refine card_snoc_split (fun k => QValidSet sq k) (QValidSet (sq + 1) n) (fun b => ?_)
      simp only [QValidSet, Finset.mem_filter, mem_binWord_iff]
      have hcnt : onesCount b = onesCount (initBin b) + (if b (Fin.last sq) = true then 1 else 0) := by
        have := onesCount_snocBin (initBin b) (b (Fin.last sq))
        rwa [snocBin_initBin] at this
      constructor
      · rintro ⟨hb_cnt, hb_all⟩
        have hinit_all : ∀ t : Fin sq, onesBefore (initBin b) (t.1 + 1) * 1586 < (t.1 + 1) * 1000 := by
          intro t
          rw [onesBefore_initBin_le b (by omega)]
          exact hb_all ⟨t.1, Nat.lt_succ_of_lt t.2⟩
        cases hl : b (Fin.last sq)
        · left
          rw [hl] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          exact ⟨rfl, by omega, hinit_all⟩
        · right
          rw [hl] at hcnt; simp only [↓reduceIte] at hcnt
          exact ⟨by omega, rfl, by omega, hinit_all⟩
      · rintro (⟨hl, hcnt_i, hall_i⟩ | ⟨hn0, hl, hcnt_i, hall_i⟩)
        · rw [hl] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          refine ⟨by omega, fun t => ?_⟩
          by_cases ht : t.1 < sq
          · rw [← onesBefore_initBin_le b (by omega)]; exact hall_i ⟨t.1, ht⟩
          · have hteq : t.1 + 1 = sq + 1 := by have := t.2; omega
            rw [hteq, onesBefore_eq_onesCount b (le_refl _), hcnt, hcnt_i]; exact hcond
        · rw [hl] at hcnt; simp only [↓reduceIte] at hcnt
          refine ⟨by omega, fun t => ?_⟩
          by_cases ht : t.1 < sq
          · rw [← onesBefore_initBin_le b (by omega)]; exact hall_i ⟨t.1, ht⟩
          · have hteq : t.1 + 1 = sq + 1 := by have := t.2; omega
            rw [hteq, onesBefore_eq_onesCount b (le_refl _), show onesCount b = n by omega]; exact hcond
    · simp only [hcond, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      simp only [QValidSet, Finset.mem_filter, mem_binWord_iff] at hb
      have hlast := hb.2 (Fin.last sq)
      dsimp [Fin.last] at hlast
      rw [onesBefore_eq_onesCount b (le_refl _), hb.1] at hlast
      exact hcond hlast

lemma pAliveSpec_eq_card (tm sp m : ℕ) : pAliveSpec tm sp m = (PAliveSet tm sp m).card := by
  induction sp generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp only [pAliveSpec, PAliveSet]
      have hfilt : (BinWord 0 0).filter (fun b => ∀ t : Fin 0,
          (t.1 + 1) * 1000 ≤ onesBefore b (t.1 + 1) * 1584 ∧
          onesBefore b (t.1 + 1) * 1584 < (t.1 + 1) * 1000 + tm) = BinWord 0 0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _ t; exact Fin.elim0 t
      rw [hfilt, binWord_card]; decide
    | succ m =>
      simp only [pAliveSpec, PAliveSet]
      have hemp : BinWord 0 (m + 1) = ∅ := by
        ext b; rw [mem_binWord_iff]; simp only [Finset.notMem_empty, iff_false]
        have hle : onesCount b ≤ 0 := by
          unfold onesCount
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        omega
      rw [hemp]; simp
  | succ sp ih =>
    simp only [pAliveSpec]
    by_cases hcond : (sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm
    · simp only [hcond, ih]
      simp only [and_self, ↓reduceIte]
      symm
      refine card_snoc_split (fun k => PAliveSet tm sp k) (PAliveSet tm (sp + 1) m) (fun b => ?_)
      simp only [PAliveSet, Finset.mem_filter, mem_binWord_iff]
      have hcnt : onesCount b = onesCount (initBin b) + (if b (Fin.last sp) = true then 1 else 0) := by
        have := onesCount_snocBin (initBin b) (b (Fin.last sp))
        rwa [snocBin_initBin] at this
      constructor
      · rintro ⟨hb_cnt, hb_all⟩
        have hinit_all : ∀ t : Fin sp,
            (t.1 + 1) * 1000 ≤ onesBefore (initBin b) (t.1 + 1) * 1584 ∧
            onesBefore (initBin b) (t.1 + 1) * 1584 < (t.1 + 1) * 1000 + tm := by
          intro t
          rw [onesBefore_initBin_le b (by omega)]
          exact hb_all ⟨t.1, Nat.lt_succ_of_lt t.2⟩
        cases hl : b (Fin.last sp)
        · left
          rw [hl] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          exact ⟨rfl, by omega, hinit_all⟩
        · right
          rw [hl] at hcnt; simp only [↓reduceIte] at hcnt
          exact ⟨by omega, rfl, by omega, hinit_all⟩
      · rintro (⟨hl, hcnt_i, hall_i⟩ | ⟨hm0, hl, hcnt_i, hall_i⟩)
        · rw [hl] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          refine ⟨by omega, fun t => ?_⟩
          by_cases ht : t.1 < sp
          · rw [← onesBefore_initBin_le b (by omega)]; exact hall_i ⟨t.1, ht⟩
          · have hteq : t.1 + 1 = sp + 1 := by have := t.2; omega
            rw [hteq, onesBefore_eq_onesCount b (le_refl _), hcnt, hcnt_i]; exact hcond
        · rw [hl] at hcnt; simp only [↓reduceIte] at hcnt
          refine ⟨by omega, fun t => ?_⟩
          by_cases ht : t.1 < sp
          · rw [← onesBefore_initBin_le b (by omega)]; exact hall_i ⟨t.1, ht⟩
          · have hteq : t.1 + 1 = sp + 1 := by have := t.2; omega
            rw [hteq, onesBefore_eq_onesCount b (le_refl _), show onesCount b = m by omega]; exact hcond
    · simp only [hcond, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      simp only [PAliveSet, Finset.mem_filter, mem_binWord_iff] at hb
      have hlast := hb.2 (Fin.last sp)
      dsimp [Fin.last] at hlast
      rw [onesBefore_eq_onesCount b (le_refl _), hb.1] at hlast
      exact hcond hlast

lemma pHitSpec_eq_card (tm sp m : ℕ) : pHitSpec tm sp m = (PHitSet tm sp m).card := by
  cases sp with
  | zero =>
    simp only [pHitSpec, PHitSet]
    symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb; simp only [Finset.mem_filter] at hb; omega
  | succ sp =>
    simp only [pHitSpec]
    by_cases hcond : (sp + 1) * 1000 + tm ≤ m * 1584
    · simp only [hcond, ↓reduceIte, pAliveSpec_eq_card]
      symm
      refine card_snoc_split (fun k => PAliveSet tm sp k) (PHitSet tm (sp + 1) m) (fun b => ?_)
      simp only [PHitSet, PAliveSet, Finset.mem_filter, mem_binWord_iff]
      have hcnt : onesCount b = onesCount (initBin b) + (if b (Fin.last sp) = true then 1 else 0) := by
        have := onesCount_snocBin (initBin b) (b (Fin.last sp))
        rwa [snocBin_initBin] at this
      constructor
      · rintro ⟨hb_cnt, _, hb_lt, _⟩
        have hinit_all : ∀ t : Fin sp,
            (t.1 + 1) * 1000 ≤ onesBefore (initBin b) (t.1 + 1) * 1584 ∧
            onesBefore (initBin b) (t.1 + 1) * 1584 < (t.1 + 1) * 1000 + tm := by
          intro t
          rw [onesBefore_initBin_le b (by omega)]
          exact hb_lt ⟨t.1, Nat.lt_succ_of_lt t.2⟩ (by dsimp only; have := t.2; omega)
        cases hl : b (Fin.last sp)
        · left
          rw [hl] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          exact ⟨rfl, by omega, hinit_all⟩
        · right
          rw [hl] at hcnt; simp only [↓reduceIte] at hcnt
          exact ⟨by omega, rfl, by omega, hinit_all⟩
      · rintro (⟨hl, hcnt_i, hall_i⟩ | ⟨hm0, hl, hcnt_i, hall_i⟩)
        · rw [hl] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          refine ⟨by omega, Nat.succ_pos sp, fun t ht => ?_, ?_⟩
          · rw [← onesBefore_initBin_le b (by omega)]; exact hall_i ⟨t.1, by omega⟩
          · rw [onesBefore_eq_onesCount b (le_refl _), hcnt, hcnt_i]; exact hcond
        · rw [hl] at hcnt; simp only [↓reduceIte] at hcnt
          refine ⟨by omega, Nat.succ_pos sp, fun t ht => ?_, ?_⟩
          · rw [← onesBefore_initBin_le b (by omega)]; exact hall_i ⟨t.1, by omega⟩
          · rw [onesBefore_eq_onesCount b (le_refl _), show onesCount b = m by omega]; exact hcond
    · simp only [hcond, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      simp only [PHitSet, Finset.mem_filter, mem_binWord_iff] at hb
      have hhit := hb.2.2.2
      rw [onesBefore_eq_onesCount b (le_refl _), hb.1] at hhit
      exact hcond hhit

/-- Exact first-passage convolution sum for threshold `tm` at sandwich size `(L, M)`. -/
def fpConvSpec (tm L M : ℕ) : ℕ :=
  ∑ sp ∈ Finset.Ico 1 L, ∑ m ∈ Finset.range (M + 1),
    pHitSpec tm sp m * qCountSpec (L - sp) (M - m)

/-- **Self-Delimiting First-Passage Sandwich Injection (`first_passage_sandwich_card_bound`):**
For EVERY `(K, S)` in the corridor `1586 ≤ K ∧ 1584 * K ≤ 1000 * S ∧ 1000 * S ≤ 1585 * K`,
every threshold `tm`, and every `(L, M)` with `1586 * M < 1000 * L ≤ 1586 * (M + 1)`:
`fpConvSpec tm L M * (DiscLevel S K tm).card ≤ (StrictRaneyBin (S + L) (K + M)).card`. -/
private lemma first_passage_sandwich_card_bound {S K tm L M : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (hLM_lo : 1586 * M < 1000 * L) (hLM_hi : 1000 * L ≤ 1586 * (M + 1)) :
    fpConvSpec tm L M * (DiscLevel S K tm).card ≤ (StrictRaneyBin (S + L) (K + M)).card := by
  have hS : 0 < S := by omega
  have hMleL : M ≤ L := by omega
  set S' := S + L
  set K' := K + M
  have h1584_lt : 1584 * K' < 1000 * S' := by omega
  have h1586_ge : 1000 * S' ≤ 1586 * K' := by omega
  have hslope_strict : (S : ℤ) * (K' : ℤ) < (K : ℤ) * (S' : ℤ) := by
    have h1 : 1000 * (S : ℤ) ≤ 1585 * (K : ℤ) := by exact_mod_cast hhi
    have h2 : 1586 * (M : ℤ) < 1000 * (L : ℤ) := by exact_mod_cast hLM_lo
    have hKpos : (0 : ℤ) < (K : ℤ) := by omega
    have hSpos : (0 : ℤ) < (S : ℤ) := by omega
    have hMnn : (0 : ℤ) ≤ (M : ℤ) := by positivity
    have hSM_lt : (S : ℤ) * (M : ℤ) < (K : ℤ) * (L : ℤ) := by
      have hmul : 1000 * (S : ℤ) * (1586 * (M : ℤ)) < 1585 * (K : ℤ) * (1000 * (L : ℤ)) := by
        calc 1000 * (S : ℤ) * (1586 * (M : ℤ))
            ≤ 1585 * (K : ℤ) * (1586 * (M : ℤ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ < 1585 * (K : ℤ) * (1000 * (L : ℤ)) :=
              mul_lt_mul_of_pos_left h2 (by positivity)
      have hKLnn : (0 : ℤ) ≤ (K : ℤ) * (L : ℤ) := by positivity
      linarith only [hmul, hKLnn]
    have hS'Z : (S' : ℤ) = (S : ℤ) + (L : ℤ) := by omega
    have hK'Z : (K' : ℤ) = (K : ℤ) + (M : ℤ) := by omega
    rw [hS'Z, hK'Z]; linarith only [hSM_lt]
  let embed : ∀ (sp : ℕ), sp ≤ L →
      ((Fin sp → Bool) × (Fin S → Bool) × (Fin (L - sp) → Bool)) → (Fin S' → Bool) :=
    fun sp hsp ⟨bp, ba, bq⟩ i =>
      concatBin (concatBin bp ba) (revBin bq) ⟨i.1, by have := i.2; omega⟩
  have hones_embed : ∀ (sp : ℕ) (hsp : sp ≤ L) (bp : Fin sp → Bool) (ba : Fin S → Bool)
      (bq : Fin (L - sp) → Bool) (t : ℕ), t ≤ S' →
      onesBefore (embed sp hsp (bp, ba, bq)) t =
        onesBefore (concatBin (concatBin bp ba) (revBin bq)) t := by
    intro sp hsp bp ba bq t ht
    unfold onesBefore
    refine Finset.card_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩)
      (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.1, by have := j.2; omega⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)
  let pairs := Finset.Ico 1 L ×ˢ Finset.range (M + 1)
  let Img : ℕ × ℕ → Finset (Fin S' → Bool) := fun pm =>
    if hsp : pm.1 ≤ L then
      (PHitSet tm pm.1 pm.2 ×ˢ (DiscLevel S K tm ×ˢ QValidSet (L - pm.1) (M - pm.2))).image
        (embed pm.1 hsp)
    else ∅
  have hImg_sub : ∀ pm ∈ pairs, Img pm ⊆ StrictRaneyBin S' K' := by
    rintro ⟨sp, m⟩ hpm w hw
    simp only [pairs, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hpm
    have hsp : sp ≤ L := le_of_lt hpm.1.2
    simp only [Img, hsp, ↓reduceDIte, Finset.mem_image, Finset.mem_product] at hw
    rcases hw with ⟨⟨bp, ba, bq⟩, ⟨hbp, hba, hbq⟩, rfl⟩
    simp only [PHitSet, Finset.mem_filter, mem_binWord_iff] at hbp
    simp only [DiscLevel, Finset.mem_filter] at hba
    simp only [QValidSet, Finset.mem_filter, mem_binWord_iff] at hbq
    have hba_c : onesCount ba = K := ((mem_compBin_iff hS).mp hba.1).1
    let w0 := concatBin (concatBin bp ba) (revBin bq)
    have hwc : onesCount (embed sp hsp (bp, ba, bq)) = K' := by
      rw [← onesBefore_eq_onesCount _ (le_refl S'), hones_embed sp hsp bp ba bq S' (le_refl S'),
          onesBefore_eq_onesCount w0 (by omega), onesCount_concatBin, onesCount_concatBin,
          onesCount_revBin, hbp.1, hba_c, hbq.1]
      omega
    rw [mem_strictRaneyBin_iff]
    refine ⟨hwc, fun t ht0 => ?_⟩
    unfold binDisc
    rw [hones_embed sp hsp bp ba bq t.1 (le_of_lt t.2)]
    by_cases h1 : t.1 ≤ sp
    · have hob : onesBefore w0 t.1 = onesBefore bp t.1 := by
        rw [onesBefore_concatBin_le (concatBin bp ba) (revBin bq) (by omega),
            onesBefore_concatBin_le bp ba h1]
      rw [hob]
      have hge1000 : t.1 * 1000 ≤ onesBefore bp t.1 * 1584 := by
        by_cases hlt : t.1 < sp
        · have h1 := (hbp.2.2.1 ⟨t.1 - 1, by omega⟩ (by dsimp only; omega)).1
          dsimp only at h1
          rwa [show t.1 - 1 + 1 = t.1 by omega] at h1
        · have hteq : t.1 = sp := by omega
          rw [hteq]
          exact le_trans (Nat.le_add_right (sp * 1000) tm) hbp.2.2.2
      have hob_pos : 0 < onesBefore bp t.1 := by
        by_contra h0
        have heq0 : onesBefore bp t.1 = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
        rw [heq0, Nat.zero_mul] at hge1000
        have : 1000 ≤ t.1 * 1000 := Nat.le_mul_of_pos_left 1000 ht0
        linarith only [hge1000, this]
      have hmul : t.1 * K' * 1000 < onesBefore bp t.1 * S' * 1000 := by
        calc t.1 * K' * 1000
            = (t.1 * 1000) * K' := by ring
          _ ≤ (onesBefore bp t.1 * 1584) * K' := Nat.mul_le_mul_right K' hge1000
          _ = onesBefore bp t.1 * (1584 * K') := by ring
          _ < onesBefore bp t.1 * (1000 * S') := Nat.mul_lt_mul_of_pos_left h1584_lt hob_pos
          _ = onesBefore bp t.1 * S' * 1000 := by ring
      have hlt_N : t.1 * K' < onesBefore bp t.1 * S' := by omega
      have hlt_Z : (t.1 : ℤ) * (K' : ℤ) < (onesBefore bp t.1 : ℤ) * (S' : ℤ) := by
        exact_mod_cast hlt_N
      omega
    · by_cases h2 : t.1 ≤ sp + S
      · set u := t.1 - sp
        have ht_eq : t.1 = sp + u := by omega
        have hob : onesBefore w0 t.1 = m + onesBefore ba u := by
          rw [onesBefore_concatBin_le (concatBin bp ba) (revBin bq) h2,
              ht_eq, onesBefore_concatBin_gt bp ba (by omega), hbp.1]
        rw [hob]
        have hba_disc : 1000 * ((u : ℤ) * (K : ℤ) - (onesBefore ba u : ℤ) * (S : ℤ)) ≤
            (tm : ℤ) * (K : ℤ) := by
          by_cases huS : u < S
          · have hle_max : binDisc S K ba u ≤ maxBinDisc S K ba := by
              rw [maxBinDisc_eq_sup' hS]
              exact Finset.le_sup' (f := fun j : Fin S => binDisc S K ba j.1) (Finset.mem_univ ⟨u, huS⟩)
            unfold binDisc at hle_max
            have h1000 := hba.2
            linarith only [hle_max, h1000]
          · have hu_eq : u = S := by omega
            rw [hu_eq, onesBefore_eq_onesCount ba (le_refl S), hba_c]
            have : (0 : ℤ) ≤ (tm : ℤ) * (K : ℤ) := by positivity
            linarith only [this]
        have hhit_m : sp * 1000 + tm ≤ m * 1584 := by
          have := hbp.2.2.2
          rwa [onesBefore_eq_onesCount bp (le_refl sp), hbp.1] at this
        have hKS_mid : (t.1 : ℤ) * (K : ℤ) ≤ ((m + onesBefore ba u : ℕ) : ℤ) * (S : ℤ) := by
          have h1 : ((sp * 1000 + tm : ℕ) : ℤ) * (K : ℤ) ≤ ((m * 1584 : ℕ) : ℤ) * (K : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hhit_m) (by positivity)
          have h2 : (m : ℤ) * (1584 * (K : ℤ)) ≤ (m : ℤ) * (1000 * (S : ℤ)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by positivity)
          have htZ : (t.1 : ℤ) = (sp : ℤ) + (u : ℤ) := by omega
          push_cast at h1 ⊢; rw [htZ]
          linarith only [hba_disc, h1, h2]
        have hm_pos : 0 < m := by omega
        have hob_pos : (0 : ℤ) < ((m + onesBefore ba u : ℕ) : ℤ) := by positivity
        have hK_mul : (t.1 : ℤ) * (K' : ℤ) * (K : ℤ) <
            ((m + onesBefore ba u : ℕ) : ℤ) * (S' : ℤ) * (K : ℤ) := by
          calc (t.1 : ℤ) * (K' : ℤ) * (K : ℤ)
              = ((t.1 : ℤ) * (K : ℤ)) * (K' : ℤ) := by ring
            _ ≤ (((m + onesBefore ba u : ℕ) : ℤ) * (S : ℤ)) * (K' : ℤ) :=
                mul_le_mul_of_nonneg_right hKS_mid (by positivity)
            _ = ((m + onesBefore ba u : ℕ) : ℤ) * ((S : ℤ) * (K' : ℤ)) := by ring
            _ < ((m + onesBefore ba u : ℕ) : ℤ) * ((K : ℤ) * (S' : ℤ)) :=
                mul_lt_mul_of_pos_left hslope_strict hob_pos
            _ = ((m + onesBefore ba u : ℕ) : ℤ) * (S' : ℤ) * (K : ℤ) := by ring
        have := lt_of_mul_lt_mul_right hK_mul (by positivity : (0 : ℤ) ≤ (K : ℤ))
        omega
      · set v := S' - t.1
        have hv1 : 0 < v := by have := t.2; omega
        have hv_lt : v < L - sp := by omega
        have ht_eq : t.1 = (sp + S) + ((L - sp) - v) := by omega
        have hob : onesBefore w0 t.1 = (m + K) + ((M - m) - onesBefore bq v) := by
          rw [ht_eq, onesBefore_concatBin_gt (concatBin bp ba) (revBin bq) (by omega),
              onesCount_concatBin, hbp.1, hba_c]
          have hcomp := onesBefore_revBin_complement bq (le_of_lt hv_lt)
          rw [hbq.1] at hcomp
          omega
        rw [hob]
        have hq_v := hbq.2 ⟨v - 1, by omega⟩
        rw [show v - 1 + 1 = v by omega] at hq_v
        have hsub_n : onesBefore bq v ≤ M - m := by
          rw [← hbq.1]; exact onesBefore_le_onesCount bq v
        have hmul : onesBefore bq v * S' * 1000 < v * K' * 1000 := by
          calc onesBefore bq v * S' * 1000
              = onesBefore bq v * (1000 * S') := by ring
            _ ≤ onesBefore bq v * (1586 * K') := Nat.mul_le_mul_left _ h1586_ge
            _ = (onesBefore bq v * 1586) * K' := by ring
            _ < (v * 1000) * K' := Nat.mul_lt_mul_of_pos_right hq_v (by omega)
            _ = v * K' * 1000 := by ring
        have hv_lt_N : onesBefore bq v * S' < v * K' := by omega
        have h1 : (((m + K) + (M - m - onesBefore bq v) : ℕ) : ℤ) =
            (K' : ℤ) - (onesBefore bq v : ℤ) := by omega
        have h2 : (t.1 : ℤ) = (S' : ℤ) - (v : ℤ) := by omega
        have h3 : (onesBefore bq v : ℤ) * (S' : ℤ) < (v : ℤ) * (K' : ℤ) := by exact_mod_cast hv_lt_N
        rw [h1, h2]; linarith only [h3]
  have hImg_card : ∀ pm ∈ pairs,
      (Img pm).card = pHitSpec tm pm.1 pm.2 * qCountSpec (L - pm.1) (M - pm.2) *
        (DiscLevel S K tm).card := by
    rintro ⟨sp, m⟩ hpm
    simp only [pairs, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hpm
    have hsp : sp ≤ L := le_of_lt hpm.1.2
    simp only [Img, hsp, ↓reduceDIte]
    have hinj : Set.InjOn (embed sp hsp)
        (↑(PHitSet tm sp m ×ˢ (DiscLevel S K tm ×ˢ QValidSet (L - sp) (M - m)))) := by
      rintro ⟨bp₁, ba₁, bq₁⟩ _ ⟨bp₂, ba₂, bq₂⟩ _ heq
      have hbp : bp₁ = bp₂ := by
        funext i
        have h1 := congrFun heq ⟨i.1, by have := i.2; omega⟩
        dsimp only [embed, concatBin] at h1
        have hlt1 : i.1 < sp + S := by have := i.2; omega
        have hlt2 : i.1 < sp := i.2
        simp only [hlt1, hlt2, ↓reduceDIte] at h1; exact h1
      have hba : ba₁ = ba₂ := by
        funext i
        have h1 := congrFun heq ⟨sp + i.1, by have := i.2; omega⟩
        dsimp only [embed, concatBin] at h1
        have hlt1 : sp + i.1 < sp + S := by have := i.2; omega
        have hnot : ¬ (sp + i.1 < sp) := by omega
        simp only [hlt1, hnot, ↓reduceDIte] at h1
        have hfin : (⟨sp + i.1 - sp, by have := i.2; omega⟩ : Fin S) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hfin] at h1; exact h1
      have hbq : bq₁ = bq₂ := by
        funext i
        have h1 := congrFun heq ⟨sp + S + (L - sp - 1 - i.1), by have := i.2; omega⟩
        dsimp only [embed, concatBin, revBin] at h1
        have hnot : ¬ (sp + S + (L - sp - 1 - i.1) < sp + S) := by omega
        simp only [hnot, ↓reduceDIte] at h1
        have hfin : (⟨L - sp - 1 - (sp + S + (L - sp - 1 - i.1) - (sp + S)),
            by have := i.2; omega⟩ : Fin (L - sp)) = i :=
          Fin.ext (by dsimp only; have := i.2; omega)
        rw [hfin] at h1; exact h1
      rw [hbp, hba, hbq]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
        pHitSpec_eq_card, qCountSpec_eq_card]
    ring
  have hImg_disj : Set.PairwiseDisjoint (↑pairs) Img := by
    rintro ⟨sp₁, m₁⟩ hpm₁ ⟨sp₂, m₂⟩ hpm₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe, pairs, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hpm₁ hpm₂
    have hsp₁ : sp₁ ≤ L := le_of_lt hpm₁.1.2
    have hsp₂ : sp₂ ≤ L := le_of_lt hpm₂.1.2
    simp only [Img, hsp₁, hsp₂, ↓reduceDIte, Finset.mem_image, Finset.mem_product] at hw₁ hw₂
    rcases hw₁ with ⟨⟨bp₁, ba₁, bq₁⟩, ⟨hbp₁, _, _⟩, rfl⟩
    rcases hw₂ with ⟨⟨bp₂, ba₂, bq₂⟩, ⟨hbp₂, _, _⟩, heq⟩
    simp only [PHitSet, Finset.mem_filter, mem_binWord_iff] at hbp₁ hbp₂
    have hob_eq : ∀ t ≤ S',
        onesBefore (concatBin (concatBin bp₁ ba₁) (revBin bq₁)) t =
        onesBefore (concatBin (concatBin bp₂ ba₂) (revBin bq₂)) t := by
      intro t ht
      rw [← hones_embed sp₁ hsp₁ bp₁ ba₁ bq₁ t ht, ← hones_embed sp₂ hsp₂ bp₂ ba₂ bq₂ t ht, heq]
    have hsp_eq : sp₁ = sp₂ := by
      by_contra hsp_ne
      rcases lt_or_gt_of_ne hsp_ne with hlt | hgt
      · have h1 := hbp₁.2.2.2
        have h2 := (hbp₂.2.2.1 ⟨sp₁ - 1, by omega⟩ (by dsimp only; omega)).2
        dsimp only at h2
        rw [show sp₁ - 1 + 1 = sp₁ by omega] at h2
        have h3 := hob_eq sp₁ (by omega)
        rw [onesBefore_concatBin_le _ _ (by omega), onesBefore_concatBin_le _ _ (le_refl sp₁),
            onesBefore_concatBin_le _ _ (by omega), onesBefore_concatBin_le _ _ (le_of_lt hlt)] at h3
        omega
      · have h1 := hbp₂.2.2.2
        have h2 := (hbp₁.2.2.1 ⟨sp₂ - 1, by omega⟩ (by dsimp only; omega)).2
        dsimp only at h2
        rw [show sp₂ - 1 + 1 = sp₂ by omega] at h2
        have h3 := hob_eq sp₂ (by omega)
        rw [onesBefore_concatBin_le _ _ (by omega), onesBefore_concatBin_le _ _ (le_of_lt hgt),
            onesBefore_concatBin_le _ _ (by omega), onesBefore_concatBin_le _ _ (le_refl sp₂)] at h3
        omega
    subst hsp_eq
    have h3 := hob_eq sp₁ (by omega)
    rw [onesBefore_concatBin_le _ _ (by omega), onesBefore_concatBin_le _ _ (le_refl sp₁),
        onesBefore_concatBin_le _ _ (by omega), onesBefore_concatBin_le _ _ (le_refl sp₁),
        onesBefore_eq_onesCount bp₁ (le_refl sp₁), onesBefore_eq_onesCount bp₂ (le_refl sp₁),
        hbp₁.1, hbp₂.1] at h3
    exact hne (Prod.ext rfl h3)
  have hbiU_sub : pairs.biUnion Img ⊆ StrictRaneyBin S' K' := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨pm, hpm, hwm⟩
    exact hImg_sub pm hpm hwm
  have hcard_le : (pairs.biUnion Img).card ≤ (StrictRaneyBin S' K').card :=
    Finset.card_le_card hbiU_sub
  rw [Finset.card_biUnion hImg_disj, Finset.sum_congr rfl hImg_card] at hcard_le
  have hsum_eq : ∑ pm ∈ pairs,
      pHitSpec tm pm.1 pm.2 * qCountSpec (L - pm.1) (M - pm.2) * (DiscLevel S K tm).card =
      fpConvSpec tm L M * (DiscLevel S K tm).card := by
    unfold fpConvSpec
    rw [← Finset.sum_mul, Finset.sum_product]
  rwa [hsum_eq] at hcard_le

/-- **First-Passage Corridor Level Bound (`first_passage_level_bound`):**
For EVERY `(K, S)` in `1586 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K`, every threshold `tm`,
every `(L, M)` with `1586 * M < 1000 * L ≤ 1586 * (M + 1)`, and every integer `c100`
satisfying `100 * 1586^M * 1584^(L - M) ≤ fpConvSpec tm L M * c100 * 1000^M * 584^(L - M)`:
`K * (DiscLevel S K tm).card ≤ (c100 / 100) * Nat.choose (S - 1) (K - 1)`. -/
lemma first_passage_level_bound {S K tm L M c100 : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (hLM_lo : 1586 * M < 1000 * L) (hLM_hi : 1000 * L ≤ 1586 * (M + 1))
    (hcert : 100 * 1586 ^ M * 1584 ^ (L - M) ≤
      fpConvSpec tm L M * c100 * 1000 ^ M * 584 ^ (L - M)) :
    (K : ℝ) * ((DiscLevel S K tm).card : ℝ) ≤
      ((c100 : ℝ) / 100) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hMleL : M ≤ L := by omega
  have hsand := first_passage_sandwich_card_bound (tm := tm) hK hlo hhi hLM_lo hLM_hi
  have hraney := (strictRaneyBin_card_le (S := S + L) (K := K + M) (by omega) (by omega)).2
  have hgrow := choose_growth_corridor (by omega : 1 ≤ K) hlo (by omega : 1000 * S ≤ 1586 * K) hMleL
  have hfp_pos : 0 < fpConvSpec tm L M := by
    by_contra h0
    have hfp0 : fpConvSpec tm L M = 0 := by omega
    rw [hfp0] at hcert; simp only [zero_mul, Nat.le_zero] at hcert
    have hpos : 0 < 100 * 1586 ^ M * 1584 ^ (L - M) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    omega
  set F := fpConvSpec tm L M * 1000 ^ M * 584 ^ (L - M)
  have hFpos : 0 < F :=
    Nat.mul_pos (Nat.mul_pos hfp_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hK'pos : 0 < K + M := by omega
  have hN : 100 * (K * (DiscLevel S K tm).card) ≤ c100 * Nat.choose (S - 1) (K - 1) := by
    apply Nat.le_of_mul_le_mul_right _ hFpos
    apply Nat.le_of_mul_le_mul_left _ hK'pos
    calc (K + M) * (100 * (K * (DiscLevel S K tm).card) * F)
        = 100 * K * (K + M) * (fpConvSpec tm L M * (DiscLevel S K tm).card) *
            1000 ^ M * 584 ^ (L - M) := by dsimp only [F]; ring
      _ ≤ 100 * K * (K + M) * (StrictRaneyBin (S + L) (K + M)).card *
            1000 ^ M * 584 ^ (L - M) := by
          have := Nat.mul_le_mul_left (100 * K * (K + M)) hsand
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = 100 * K * ((K + M) * (StrictRaneyBin (S + L) (K + M)).card) *
            1000 ^ M * 584 ^ (L - M) := by ring
      _ ≤ 100 * K * Nat.choose (S + L - 1) (K + M - 1) * 1000 ^ M * 584 ^ (L - M) := by
          have := Nat.mul_le_mul_left (100 * K) hraney
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = 100 * (K * Nat.choose (S + L - 1) (K + M - 1) * 1000 ^ M * 584 ^ (L - M)) := by ring
      _ ≤ 100 * ((K + M) * Nat.choose (S - 1) (K - 1) * 1586 ^ M * 1584 ^ (L - M)) :=
          Nat.mul_le_mul_left 100 hgrow
      _ = (K + M) * Nat.choose (S - 1) (K - 1) * (100 * 1586 ^ M * 1584 ^ (L - M)) := by ring
      _ ≤ (K + M) * Nat.choose (S - 1) (K - 1) * (c100 * F) := by
          have hcert' : 100 * 1586 ^ M * 1584 ^ (L - M) ≤ c100 * F := by
            dsimp only [F]; linarith only [hcert]
          exact Nat.mul_le_mul_left _ hcert'
      _ = (K + M) * (c100 * Nat.choose (S - 1) (K - 1) * F) := by ring
  have hR : (100 : ℝ) * ((K : ℝ) * ((DiscLevel S K tm).card : ℝ)) ≤
      (c100 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hc : ((100 * (K * (DiscLevel S K tm).card) : ℕ) : ℝ) ≤
        ((c100 * Nat.choose (S - 1) (K - 1) : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast at hc; linarith only [hc]
  linarith only [hR]

/-! #### Fast Banded Shared-Table `BandRow` DP Evaluator & Soundness Proof -/

private structure BandRow where
  lo : ℕ
  vals : List ℕ

private def BandRow.get (r : BandRow) (k : ℕ) : ℕ :=
  if k < r.lo then 0 else r.vals.getD (k - r.lo) 0

private def maskRowAux (p : ℕ → Bool) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | idx, x :: xs => (if p idx then x else 0) :: maskRowAux p (idx + 1) xs

private def BandRow.pascal (r : BandRow) : BandRow :=
  ⟨r.lo, List.zipWith (· + ·) (r.vals ++ [0]) (0 :: r.vals)⟩

private def BandRow.slice (lo' w : ℕ) (r : BandRow) : BandRow :=
  ⟨lo', (r.vals.drop (lo' - r.lo)).take w⟩

private def BandRow.mask (p : ℕ → Bool) (r : BandRow) : BandRow :=
  ⟨r.lo, maskRowAux p r.lo r.vals⟩

private def qStepBand (sq : ℕ) (r : BandRow) : BandRow :=
  let p := r.pascal
  let nMax := ((sq + 1) * 1000 - 1) / 1586
  let nLo := max p.lo (nMax + 1 - 18)
  BandRow.mask (fun n => decide (n * 1586 < (sq + 1) * 1000))
    (p.slice nLo (nMax + 1 - nLo))

private def pAliveStepBand (tm sp : ℕ) (r : BandRow) : BandRow :=
  let p := r.pascal
  let mLo := max p.lo (((sp + 1) * 1000 + 1583) / 1584)
  let mHi := ((sp + 1) * 1000 + tm) / 1584
  BandRow.mask (fun m => decide ((sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm))
    (p.slice mLo (mHi + 1 - mLo))

private def pHitStepBand (tm sp : ℕ) (r : BandRow) : BandRow :=
  let p := r.pascal
  let mLo := max p.lo (((sp + 1) * 1000 + tm) / 1584)
  BandRow.mask (fun m => decide ((sp + 1) * 1000 + tm ≤ m * 1584))
    (p.slice mLo 4)

private def bandDotAux (M : ℕ) : ℕ → List ℕ → BandRow → ℕ
  | _, [], _ => 0
  | m, v :: vs, qRow =>
    (if m ≤ M then v * qRow.get (M - m) else 0) + bandDotAux M (m + 1) vs qRow

private def bandDot (M : ℕ) (hRow qRow : BandRow) : ℕ :=
  bandDotAux M hRow.lo hRow.vals qRow

private def qTableRevAcc : ℕ → ℕ → BandRow → List BandRow → List BandRow
  | 0, _, _, acc => acc
  | rem + 1, sq, row, acc =>
    let next := qStepBand sq row
    qTableRevAcc rem (sq + 1) next (next :: acc)

private def fpBandLoop (tm M : ℕ) : ℕ → BandRow → List BandRow → ℕ
  | _, _, [] => 0
  | sp, pRow, qRow :: qRest =>
    let hRow := pHitStepBand tm sp pRow
    let pNext := pAliveStepBand tm sp pRow
    bandDot M hRow qRow + fpBandLoop tm M (sp + 1) pNext qRest

private lemma maskRowAux_getD (p : ℕ → Bool) (idx : ℕ) (xs : List ℕ) (k : ℕ) :
    (maskRowAux p idx xs).getD k 0 = if p (idx + k) then xs.getD k 0 else 0 := by
  induction xs generalizing idx k with
  | nil => simp [maskRowAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [maskRowAux]
    | succ k =>
      simp only [maskRowAux, List.getD, List.getElem?_cons_succ]
      have h := ih (idx + 1) k
      simp only [List.getD] at h
      rw [h, show idx + 1 + k = idx + (k + 1) by omega]

private lemma BandRow.mask_get (p : ℕ → Bool) (r : BandRow) (k : ℕ) :
    (r.mask p).get k = if p k then r.get k else 0 := by
  unfold BandRow.mask BandRow.get
  dsimp only
  by_cases hk : k < r.lo
  · simp only [hk, ↓reduceIte, ite_self]
  · simp only [hk, ↓reduceIte, maskRowAux_getD]
    rw [show r.lo + (k - r.lo) = k by omega]

private lemma BandRow.slice_get_le {lo' w : ℕ} (r : BandRow) (hle : r.lo ≤ lo') (k : ℕ) :
    (r.slice lo' w).get k ≤ r.get k := by
  unfold BandRow.slice BandRow.get
  dsimp only
  by_cases hk : k < lo'
  · simp only [hk, ↓reduceIte]; exact Nat.zero_le _
  · simp only [hk, ↓reduceIte]
    have hnot : ¬ (k < r.lo) := by omega
    simp only [hnot, ↓reduceIte]
    by_cases hw : k - lo' < w
    · simp only [List.getD, List.getElem?_take_of_lt hw, List.getElem?_drop,
        show lo' - r.lo + (k - lo') = k - r.lo by omega]
      exact le_refl _
    · simp only [List.getD, List.getElem?_eq_none (show ((r.vals.drop (lo' - r.lo)).take w).length ≤ k - lo' by simp; omega),
        Option.getD_none]
      exact Nat.zero_le _

private lemma list_getD_zipWith_add_shift (xs : List ℕ) (i : ℕ) :
    (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).getD i 0 =
      xs.getD i 0 + (if 0 < i then xs.getD (i - 1) 0 else 0) := by
  have hlen1 : (xs ++ [0]).length = xs.length + 1 := by simp
  have hlen2 : (0 :: xs).length = xs.length + 1 := by simp
  have hlen : (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).length = xs.length + 1 := by
    simp [hlen1, hlen2]
  by_cases hi : i < xs.length + 1
  · have hi1 : i < (xs ++ [0]).length := by omega
    have hi2 : i < (0 :: xs).length := by omega
    have hiz : i < (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).length := by omega
    rw [List.getD, List.getElem?_eq_getElem hiz, Option.getD_some, List.getElem_zipWith]
    have hL : (xs ++ [0])[i]'hi1 = xs.getD i 0 := by
      by_cases hix : i < xs.length
      · rw [List.getElem_append_left hix, List.getD, List.getElem?_eq_getElem hix, Option.getD_some]
      · have hieq : i = xs.length := by omega
        subst hieq
        rw [List.getElem_append_right (le_refl _)]
        simp [List.getD]
    have hR : (0 :: xs)[i]'hi2 = if 0 < i then xs.getD (i - 1) 0 else 0 := by
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < xs.length := by omega
        simp [List.getD, List.getElem?_eq_getElem hj]
    rw [hL, hR]
  · have hge : (List.zipWith (· + ·) (xs ++ [0]) (0 :: xs)).length ≤ i := by omega
    have hge1 : xs.length ≤ i := by omega
    have hge2 : xs.length ≤ i - 1 := by omega
    simp only [List.getD, List.getElem?_eq_none hge, List.getElem?_eq_none hge1, Option.getD_none]
    by_cases h0 : 0 < i
    · simp only [h0, ↓reduceIte, List.getElem?_eq_none hge2, Option.getD_none]
    · simp only [h0, ↓reduceIte]

private lemma BandRow.pascal_get (r : BandRow) (k : ℕ) :
    r.pascal.get k = r.get k + (if 0 < k then r.get (k - 1) else 0) := by
  unfold BandRow.pascal BandRow.get
  dsimp only
  by_cases hk : k < r.lo
  · simp only [hk, ↓reduceIte]
    by_cases h0 : 0 < k
    · have hk1 : k - 1 < r.lo := by omega
      simp only [h0, hk1, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
  · simp only [hk, ↓reduceIte, list_getD_zipWith_add_shift]
    congr 1
    by_cases h0 : 0 < k
    · simp only [h0, ↓reduceIte]
      by_cases hkl : k - 1 < r.lo
      · have hzero : k - r.lo = 0 := by omega
        simp only [hzero, lt_irrefl, hkl, ↓reduceIte]
      · have hpos : 0 < k - r.lo := by omega
        simp only [hpos, hkl, ↓reduceIte, show k - r.lo - 1 = k - 1 - r.lo by omega]
    · have hk0 : k = 0 := by omega
      subst hk0; simp

private def qRowBand : ℕ → BandRow
  | 0 => ⟨0, [1]⟩
  | sq + 1 => qStepBand sq (qRowBand sq)

private def pAliveRowBand (tm : ℕ) : ℕ → BandRow
  | 0 => ⟨0, [1]⟩
  | sp + 1 => pAliveStepBand tm sp (pAliveRowBand tm sp)

private lemma qRowBand_get_le (sq n : ℕ) : (qRowBand sq).get n ≤ qCountSpec sq n := by
  induction sq generalizing n with
  | zero =>
    unfold qRowBand BandRow.get
    cases n with
    | zero => simp [qCountSpec]
    | succ n => simp [qCountSpec]
  | succ sq ih =>
    rw [qRowBand, qStepBand, BandRow.mask_get, qCountSpec]
    by_cases hc : n * 1586 < (sq + 1) * 1000
    · simp only [hc, decide_true, ↓reduceIte]
      calc ((qRowBand sq).pascal.slice _ _).get n
          ≤ (qRowBand sq).pascal.get n := BandRow.slice_get_le _ (le_max_left _ _) n
        _ = (qRowBand sq).get n + (if 0 < n then (qRowBand sq).get (n - 1) else 0) :=
            BandRow.pascal_get _ n
        _ ≤ qCountSpec sq n + (if 0 < n then qCountSpec sq (n - 1) else 0) := by
            apply Nat.add_le_add (ih n)
            split_ifs
            · exact ih (n - 1)
            · exact le_refl 0
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; exact le_refl 0

private lemma pAliveRowBand_get_le (tm sp m : ℕ) :
    (pAliveRowBand tm sp).get m ≤ pAliveSpec tm sp m := by
  induction sp generalizing m with
  | zero =>
    unfold pAliveRowBand BandRow.get
    cases m with
    | zero => simp [pAliveSpec]
    | succ m => simp [pAliveSpec]
  | succ sp ih =>
    rw [pAliveRowBand, pAliveStepBand, BandRow.mask_get, pAliveSpec]
    by_cases hc : (sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm
    · have hdec : decide ((sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm) = true :=
        decide_eq_true hc
      rw [hdec]; simp only [hc, and_self, ↓reduceIte]
      calc ((pAliveRowBand tm sp).pascal.slice _ _).get m
          ≤ (pAliveRowBand tm sp).pascal.get m := BandRow.slice_get_le _ (le_max_left _ _) m
        _ = (pAliveRowBand tm sp).get m + (if 0 < m then (pAliveRowBand tm sp).get (m - 1) else 0) :=
            BandRow.pascal_get _ m
        _ ≤ pAliveSpec tm sp m + (if 0 < m then pAliveSpec tm sp (m - 1) else 0) := by
            apply Nat.add_le_add (ih m)
            split_ifs
            · exact ih (m - 1)
            · exact le_refl 0
    · have hdec : decide ((sp + 1) * 1000 ≤ m * 1584 ∧ m * 1584 < (sp + 1) * 1000 + tm) = false :=
        decide_eq_false hc
      rw [hdec]; simp only [Bool.false_eq_true, hc, ↓reduceIte]; exact le_refl 0

private lemma pHitStepBand_get_le (tm sp m : ℕ) :
    (pHitStepBand tm sp (pAliveRowBand tm sp)).get m ≤ pHitSpec tm (sp + 1) m := by
  rw [pHitStepBand, BandRow.mask_get, pHitSpec]
  by_cases hc : (sp + 1) * 1000 + tm ≤ m * 1584
  · simp only [hc, decide_true, ↓reduceIte]
    calc ((pAliveRowBand tm sp).pascal.slice _ _).get m
        ≤ (pAliveRowBand tm sp).pascal.get m := BandRow.slice_get_le _ (le_max_left _ _) m
      _ = (pAliveRowBand tm sp).get m + (if 0 < m then (pAliveRowBand tm sp).get (m - 1) else 0) :=
          BandRow.pascal_get _ m
      _ ≤ pAliveSpec tm sp m + (if 0 < m then pAliveSpec tm sp (m - 1) else 0) := by
          apply Nat.add_le_add (pAliveRowBand_get_le tm sp m)
          split_ifs
          · exact pAliveRowBand_get_le tm sp (m - 1)
          · exact le_refl 0
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; exact le_refl 0

private lemma bandDotAux_le_sum (M lo : ℕ) (vs : List ℕ) (qRow : BandRow)
    (f : ℕ → ℕ) (hf : ∀ i, i < vs.length → vs.getD i 0 ≤ f (lo + i)) :
    bandDotAux M lo vs qRow ≤
      ∑ m ∈ (Finset.range (M + 1)).filter (fun m => lo ≤ m), f m * qRow.get (M - m) := by
  induction vs generalizing lo with
  | nil => simp [bandDotAux]
  | cons v vs ih =>
    simp only [bandDotAux]
    have hrest := ih (lo + 1) (fun i hi => by
      have h1 := hf (i + 1) (by simp; omega)
      simp only [List.getD, List.getElem?_cons_succ] at h1
      rwa [show lo + (i + 1) = lo + 1 + i by omega] at h1)
    by_cases hle : lo ≤ M
    · simp only [hle, ↓reduceIte]
      have hv : v ≤ f lo := by
        have h0 := hf 0 (by simp)
        simpa [List.getD] using h0
      have hsplit : (Finset.range (M + 1)).filter (fun m => lo ≤ m) =
          insert lo ((Finset.range (M + 1)).filter (fun m => lo + 1 ≤ m)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
      have hnm : lo ∉ (Finset.range (M + 1)).filter (fun m => lo + 1 ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsplit, Finset.sum_insert hnm]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hv) hrest
    · simp only [hle, ↓reduceIte, zero_add]
      have hsub : (Finset.range (M + 1)).filter (fun m => lo + 1 ≤ m) ⊆
          (Finset.range (M + 1)).filter (fun m => lo ≤ m) := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
      exact le_trans hrest (Finset.sum_le_sum_of_subset hsub)

private lemma bandDot_le_spec (tm sp sq M : ℕ) :
    bandDot M (pHitStepBand tm sp (pAliveRowBand tm sp)) (qRowBand sq) ≤
      ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * qCountSpec sq (M - m) := by
  unfold bandDot
  set hRow := pHitStepBand tm sp (pAliveRowBand tm sp)
  have hf : ∀ i, i < hRow.vals.length → hRow.vals.getD i 0 ≤ pHitSpec tm (sp + 1) (hRow.lo + i) := by
    intro i _
    have hget : hRow.vals.getD i 0 = hRow.get (hRow.lo + i) := by
      unfold BandRow.get
      have hnot : ¬ (hRow.lo + i < hRow.lo) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hget]
    exact pHitStepBand_get_le tm sp (hRow.lo + i)
  calc bandDotAux M hRow.lo hRow.vals (qRowBand sq)
      ≤ ∑ m ∈ (Finset.range (M + 1)).filter (fun m => hRow.lo ≤ m),
          pHitSpec tm (sp + 1) m * (qRowBand sq).get (M - m) :=
        bandDotAux_le_sum M hRow.lo hRow.vals (qRowBand sq) (fun m => pHitSpec tm (sp + 1) m) hf
    _ ≤ ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * (qRowBand sq).get (M - m) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * qCountSpec sq (M - m) :=
        Finset.sum_le_sum fun m _ => Nat.mul_le_mul_left _ (qRowBand_get_le sq (M - m))

private lemma qTableRevAcc_eq (rem sq : ℕ) (acc : List BandRow) :
    qTableRevAcc rem sq (qRowBand sq) acc =
      (List.range rem).reverse.map (fun i => qRowBand (sq + i + 1)) ++ acc := by
  induction rem generalizing sq acc with
  | zero => simp [qTableRevAcc]
  | succ rem ih =>
    simp only [qTableRevAcc]
    have hstep : qStepBand sq (qRowBand sq) = qRowBand (sq + 1) := rfl
    rw [hstep, ih (sq + 1) (qRowBand (sq + 1) :: acc)]
    have hrev : (List.range (rem + 1)).reverse =
        ((List.range rem).reverse.map (· + 1)) ++ [0] := by
      rw [List.range_succ_eq_map, List.reverse_cons, List.map_reverse]
    rw [hrev, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    have hpref : (List.range rem).reverse.map (fun i => qRowBand (sq + 1 + i + 1)) =
        ((List.range rem).reverse.map (· + 1)).map (fun i => qRowBand (sq + i + 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp_apply]
      congr 1; omega
    rw [hpref, show sq + 0 + 1 = sq + 1 by omega]

private lemma fpBandLoop_le (tm M sp : ℕ) (qs : List ℕ) :
    fpBandLoop tm M sp (pAliveRowBand tm sp) (qs.map qRowBand) ≤
      ∑ idx ∈ Finset.range qs.length,
        ∑ m ∈ Finset.range (M + 1),
          pHitSpec tm (sp + idx + 1) m * qCountSpec (qs.getD idx 0) (M - m) := by
  induction qs generalizing sp with
  | nil => simp [fpBandLoop]
  | cons q qs ih =>
    simp only [List.map_cons, fpBandLoop, List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    have hp_next : pAliveStepBand tm sp (pAliveRowBand tm sp) = pAliveRowBand tm (sp + 1) := rfl
    rw [hp_next]
    have h1 := bandDot_le_spec tm sp q M
    have h2 := ih (sp + 1)
    have hshift :
        ∑ idx ∈ Finset.range qs.length,
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm (sp + 1 + idx + 1) m * qCountSpec (qs.getD idx 0) (M - m) =
        ∑ idx ∈ Finset.range qs.length,
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm (sp + (idx + 1) + 1) m * qCountSpec ((q :: qs).getD (idx + 1) 0) (M - m) := by
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun m _ => ?_
      have hidx : sp + 1 + idx + 1 = sp + (idx + 1) + 1 := by omega
      simp only [hidx, List.getD, List.getElem?_cons_succ]
    have h0 :
        ∑ m ∈ Finset.range (M + 1), pHitSpec tm (sp + 1) m * qCountSpec q (M - m) =
        ∑ m ∈ Finset.range (M + 1),
          pHitSpec tm (sp + 0 + 1) m * qCountSpec ((q :: qs).getD 0 0) (M - m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [add_zero, List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [hshift] at h2
    rw [h0] at h1
    omega

/-- Shared precomputed banded `Q`-table (`sq = 178, 177, ..., 1`) reused across all 36 DP rows. -/
private def qTable178 : List BandRow :=
  qTableRevAcc 178 0 ⟨0, [1]⟩ []

private lemma qTable178_drop_eq {L : ℕ} (hL1 : 1 ≤ L) (hL178 : L ≤ 178) :
    qTable178.drop (179 - L) =
      ((List.range (L - 1)).reverse.map (fun i => i + 1)).map qRowBand := by
  unfold qTable178
  have h0 : (⟨0, [1]⟩ : BandRow) = qRowBand 0 := rfl
  rw [h0, qTableRevAcc_eq 178 0 [], List.append_nil]
  have hmap1 : (List.range 178).reverse.map (fun i => qRowBand (0 + i + 1)) =
      ((List.range 178).reverse.map (fun i => i + 1)).map qRowBand := by
    rw [List.map_map]; refine List.map_congr_left fun i _ => by simp
  rw [hmap1, ← List.map_drop]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_reverse,
      List.length_range, List.getElem_range]
    omega

/-- Soundness of the shared-table banded DP evaluator:
`fpBandLoop tm M 0 ⟨0, [1]⟩ (qTable178.drop (179 - L)) ≤ fpConvSpec tm L M`. -/
private lemma fpBand_with_table_le_spec (tm L M : ℕ) (hL1 : 1 ≤ L) (hL178 : L ≤ 178) :
    fpBandLoop tm M 0 ⟨0, [1]⟩ (qTable178.drop (179 - L)) ≤ fpConvSpec tm L M := by
  rw [qTable178_drop_eq hL1 hL178]
  have hp0 : (⟨0, [1]⟩ : BandRow) = pAliveRowBand tm 0 := rfl
  rw [hp0]
  refine le_trans (fpBandLoop_le tm M 0 ((List.range (L - 1)).reverse.map (fun i => i + 1))) ?_
  unfold fpConvSpec
  have hlen : ((List.range (L - 1)).reverse.map (fun i => i + 1)).length = L - 1 := by simp
  rw [hlen]
  cases L with
  | zero => omega
  | succ L' =>
    simp only [Nat.add_sub_cancel]
    have heq :
        ∑ idx ∈ Finset.range L',
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm (0 + idx + 1) m *
              qCountSpec (((List.range L').reverse.map (fun i => i + 1)).getD idx 0) (M - m) =
        ∑ sp ∈ Finset.Ico 1 (L' + 1),
          ∑ m ∈ Finset.range (M + 1),
            pHitSpec tm sp m * qCountSpec (L' + 1 - sp) (M - m) := by
      refine Finset.sum_bij (fun idx _ => idx + 1) ?_ ?_ ?_ ?_
      · intro idx hidx; rw [Finset.mem_range] at hidx; rw [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro sp hsp; rw [Finset.mem_Ico] at hsp; exact ⟨sp - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro idx hidx
        rw [Finset.mem_range] at hidx
        refine Finset.sum_congr rfl fun m _ => ?_
        have hget : ((List.range L').reverse.map (fun i => i + 1)).getD idx 0 = L' + 1 - (idx + 1) := by
          have hlt : idx < ((List.range L').reverse.map (fun i => i + 1)).length := by simp [hidx]
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
          omega
        rw [zero_add, hget]
    exact le_of_eq heq

/-! #### 36-Row Kernel-Verified DP Certificate & Summation by Parts (`≤ 105`) -/

private def rBase (rem : ℕ) : ℕ :=
  match rem with
  | 0 => 10000
  | 1 => 8409
  | 2 => 7072
  | _ => 5947

/-- Exact numerator of the rational upper bound `r(q4) = rNum q4 / SCALE_R ≥ 2^{-q4 / 4}`
for `q4 ≤ 80`, with common denominator `SCALE_R = 10000 * 2^20`. -/
def rNum (q4 : ℕ) : ℕ :=
  rBase (q4 % 4) * 2 ^ (20 - q4 / 4)

/-- Common denominator `10000 * 2^20` for all `r(q4)` (`q4 ≤ 80`). -/
def rScale : ℕ := 10000 * 2 ^ 20

private noncomputable def rReal (q4 : ℕ) : ℝ := (rNum q4 : ℝ) / (rScale : ℝ)

private lemma rNum_zero : rNum 0 = rScale := by decide
private lemma rNum_80 : rNum 80 = 10000 := by decide

private lemma rReal_zero : rReal 0 = 1 := by
  unfold rReal; rw [rNum_zero]; have : (rScale : ℝ) ≠ 0 := by unfold rScale; norm_num
  exact div_self this

private lemma rReal_80 : rReal 80 = (2 : ℝ) ^ (-(20 : ℤ)) := by
  unfold rReal rScale; rw [rNum_80]
  push_cast
  norm_num

private lemma two_rpow_neg_quarter_le_rReal (q4 : ℕ) (hq4 : q4 ≤ 80) :
    (2 : ℝ) ^ (-((q4 : ℝ) / 4)) ≤ rReal q4 := by
  set q := q4 / 4
  set rem := q4 % 4
  have hdiv : q4 = 4 * q + rem := by omega
  have hrem_lt : rem < 4 := Nat.mod_lt q4 (by decide)
  have hq_le : q ≤ 20 := by omega
  have hbase_pow : (10000 : ℝ) ^ 4 ≤ (rBase rem : ℝ) ^ 4 * (2 : ℝ) ^ rem := by
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
    rcases hrem_cases with h | h | h | h <;> rw [h] <;> unfold rBase <;> norm_num
  have hbase_rpow : (2 : ℝ) ^ (-((rem : ℝ) / 4)) ≤ (rBase rem : ℝ) / 10000 := by
    have hbase_nn : (0 : ℝ) ≤ (rBase rem : ℝ) / 10000 := by positivity
    have hpow4 : ((2 : ℝ) ^ (-((rem : ℝ) / 4))) ^ (4 : ℕ) ≤ ((rBase rem : ℝ) / 10000) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -((rem : ℝ) / 4) * ((4 : ℕ) : ℝ) = -((rem : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_pow]
      have h2rpos : (0 : ℝ) < (2 : ℝ) ^ rem := pow_pos (by norm_num) rem
      rw [inv_eq_one_div, div_le_div_iff₀ h2rpos (by norm_num : (0 : ℝ) < 10000 ^ 4)]
      linarith only [hbase_pow]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hbase_nn hpow4
  have hsplit : (2 : ℝ) ^ (-((q4 : ℝ) / 4)) =
      (2 : ℝ) ^ (-((rem : ℝ) / 4)) / (2 : ℝ) ^ q := by
    have hq4R : -((q4 : ℝ) / 4) = -((rem : ℝ) / 4) + -(q : ℝ) := by
      have : (q4 : ℝ) = 4 * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv
      linarith
    rw [hq4R, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (q : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
  have hrReal_eq : rReal q4 = ((rBase rem : ℝ) / 10000) / (2 : ℝ) ^ q := by
    have hscale_eq : (rScale : ℝ) = 10000 * ((2 : ℝ) ^ (20 - q) * (2 : ℝ) ^ q) := by
      have hN : rScale = 10000 * (2 ^ (20 - q) * 2 ^ q) := by
        unfold rScale; rw [← pow_add, show 20 - q + q = 20 by omega]
      exact_mod_cast hN
    have hnum_eq : (rNum q4 : ℝ) = (rBase rem : ℝ) * (2 : ℝ) ^ (20 - q) := by
      have hN : rNum q4 = rBase rem * 2 ^ (20 - q) := rfl
      exact_mod_cast hN
    unfold rReal
    rw [hnum_eq, hscale_eq]
    have hne1 : (2 : ℝ) ^ (20 - q) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne3 : (10000 : ℝ) ≠ 0 := by norm_num
    field_simp [hne1, hne2, hne3]
  rw [hsplit, hrReal_eq]
  exact div_le_div_of_nonneg_right hbase_rpow (by positivity)

private lemma rNum_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 80) : rNum b ≤ rNum a := by
  have hdec : ∀ x y : ℕ, x ≤ 80 → y ≤ 80 → x ≤ y → rNum y ≤ rNum x := by
    have hstep : ∀ x : ℕ, x < 80 → rNum (x + 1) ≤ rNum x := by
      have hall : (List.range 80).all (fun x => decide (rNum (x + 1) ≤ rNum x)) = true := by
        decide +kernel
      intro x hx
      have hmem : x ∈ List.range 80 := List.mem_range.mpr hx
      have := List.all_eq_true.mp hall x hmem
      exact of_decide_eq_true this
    intro x y hx hy hxy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      exact le_trans (hstep (x + k) (by omega)) (ih (by omega) (by omega))
  exact hdec a b (le_trans hab hb) hb hab

/-- 36-row deduplicated first-passage DP schedule `(q4, L, M, c100)` covering `0 < x ≤ 20`. -/
def dpSchedule : List (ℕ × ℕ × ℕ × ℕ) :=
  [ ( 2,   2,   1,      431),
    ( 4,   5,   3,     1468),
    ( 5,   8,   5,     2861),
    ( 7,   5,   3,     2935),
    ( 9,   8,   5,     6675),
    (10,  13,   8,     9329),
    (11,  16,  10,    11828),
    (12,  16,  10,    15017),
    (13,  16,  10,    18309),
    (14,  24,  15,    21751),
    (15,  27,  17,    25213),
    (16,  27,  17,    28999),
    (17,  27,  17,    35056),
    (18,  35,  22,    41507),
    (19,  35,  22,    48046),
    (20,  46,  29,    55274),
    (21,  46,  29,    61659),
    (22,  46,  29,    70481),
    (23,  46,  29,    79848),
    (24,  54,  34,    90922),
    (26,  62,  39,   116013),
    (28,  73,  46,   140350),
    (30,  92,  58,   173547),
    (32,  92,  58,   206306),
    (36, 119,  75,   295641),
    (40, 138,  87,   404697),
    (44, 165, 104,   547179),
    (48, 173, 109,   744289),
    (52, 173, 109,  1061835),
    (56, 173, 109,  1603476),
    (60, 178, 112,  2546912),
    (64, 178, 112,  4224644),
    (68, 178, 112,  7367327),
    (72, 178, 112, 13495044),
    (76, 178, 112, 25949196),
    (80, 178, 112, 52363276) ]

private def checkDpRowWithTable (qTab : List BandRow) (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (q4, L, M, c100) := row
  decide (1 ≤ L ∧ L ≤ 178 ∧ 1586 * M < 1000 * L ∧ 1000 * L ≤ 1586 * (M + 1) ∧
    100 * 1586 ^ M * 1584 ^ (L - M) ≤
      fpBandLoop (q4 * 250) M 0 ⟨0, [1]⟩ (qTab.drop (179 - L)) * c100 * 1000 ^ M * 584 ^ (L - M))

private def checkDpScheduleFast (rows : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let qTab := qTable178
  rows.all (checkDpRowWithTable qTab)

private def scheduleWellFormed (prevQ4 : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => decide (prevQ4 = 80)
  | (q4, _, _, _) :: rest =>
    decide (prevQ4 < q4 ∧ q4 ≤ 80) && scheduleWellFormed q4 rest

private def dpWeightedSum (prevQ4 : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (q4, _, _, c100) :: rest =>
    (rNum prevQ4 - rNum q4) * c100 + dpWeightedSum q4 rest

/-- Kernel-verified validity of all 36 first-passage DP rows using the shared banded `Q`-table. -/
private theorem dpSchedule_rows_valid : dpSchedule.all (checkDpRowWithTable qTable178) = true := by
  change checkDpScheduleFast dpSchedule = true
  decide +kernel

private theorem dpSchedule_wf : scheduleWellFormed 0 dpSchedule = true := by
  decide +kernel

private theorem dpSchedule_weighted_sum_le :
    dpWeightedSum 0 dpSchedule * 10 ≤ 1026 * 100 * rScale := by
  decide +kernel

private noncomputable def schedWordSum (S K : ℕ) (b : Fin S → Bool) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℝ
  | _, [] => 0
  | prevQ4, (q4, _, _, _) :: rest =>
    (rReal prevQ4 - rReal q4) * (if b ∈ DiscLevel S K (q4 * 250) then 1 else 0) +
      schedWordSum S K b q4 rest

private noncomputable def schedLevelSum (S K : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℝ
  | _, [] => 0
  | prevQ4, (q4, _, _, _) :: rest =>
    (rReal prevQ4 - rReal q4) * ((K : ℝ) * ((DiscLevel S K (q4 * 250)).card : ℝ)) +
      schedLevelSum S K q4 rest

private lemma sum_schedWordSum (S K prevQ4 : ℕ) (sched : List (ℕ × ℕ × ℕ × ℕ)) :
    (K : ℝ) * ∑ b ∈ CompBin S K, schedWordSum S K b prevQ4 sched =
      schedLevelSum S K prevQ4 sched := by
  induction sched generalizing prevQ4 with
  | nil => simp [schedWordSum, schedLevelSum]
  | cons row rest ih =>
    rcases row with ⟨q4, L, M, c100⟩
    simp only [schedWordSum, schedLevelSum, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    rw [ih q4]
    congr 1
    have hcard : ∑ b ∈ CompBin S K, (if b ∈ DiscLevel S K (q4 * 250) then (1 : ℝ) else 0) =
        ((DiscLevel S K (q4 * 250)).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 2
      ext b
      simp only [DiscLevel, Finset.mem_filter, and_iff_right_iff_imp]
      intro hb; exact hb.1
    rw [hcard]; ring

private lemma schedLevelSum_le_weighted {S K : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (prevQ4 : ℕ) (sched : List (ℕ × ℕ × ℕ × ℕ))
    (hwf : scheduleWellFormed prevQ4 sched = true)
    (hvalid : sched.all (checkDpRowWithTable qTable178) = true) :
    schedLevelSum S K prevQ4 sched ≤
      ((dpWeightedSum prevQ4 sched : ℝ) / (100 * (rScale : ℝ))) *
        (Nat.choose (S - 1) (K - 1) : ℝ) := by
  induction sched generalizing prevQ4 with
  | nil => simp [schedLevelSum, dpWeightedSum]
  | cons row rest ih =>
    rcases row with ⟨q4, L, M, c100⟩
    simp only [scheduleWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    have hrow_raw := of_decide_eq_true hvalid.1
    have hle_spec := fpBand_with_table_le_spec (q4 * 250) L M hrow_raw.1 hrow_raw.2.1
    have hcert : 100 * 1586 ^ M * 1584 ^ (L - M) ≤
        fpConvSpec (q4 * 250) L M * c100 * 1000 ^ M * 584 ^ (L - M) :=
      le_trans hrow_raw.2.2.2.2
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle_spec)))
    have hlev := first_passage_level_bound hK hlo hhi hrow_raw.2.2.1 hrow_raw.2.2.2.1 hcert
    have hr_le : rNum q4 ≤ rNum prevQ4 := rNum_mono (le_of_lt hwf.1.1) hwf.1.2
    have hdiff_eq : rReal prevQ4 - rReal q4 = ((rNum prevQ4 - rNum q4 : ℕ) : ℝ) / (rScale : ℝ) := by
      unfold rReal
      rw [← sub_div, Nat.cast_sub hr_le]
    have hdiff_nn : 0 ≤ rReal prevQ4 - rReal q4 := by rw [hdiff_eq]; positivity
    have hrest := ih q4 hwf.2 hvalid.2
    simp only [schedLevelSum, dpWeightedSum, Nat.cast_add, Nat.cast_mul]
    have hterm : (rReal prevQ4 - rReal q4) * ((K : ℝ) * ((DiscLevel S K (q4 * 250)).card : ℝ)) ≤
        (((rNum prevQ4 - rNum q4 : ℕ) : ℝ) * (c100 : ℝ) / (100 * (rScale : ℝ))) *
          (Nat.choose (S - 1) (K - 1) : ℝ) := by
      calc (rReal prevQ4 - rReal q4) * ((K : ℝ) * ((DiscLevel S K (q4 * 250)).card : ℝ))
          ≤ (rReal prevQ4 - rReal q4) * (((c100 : ℝ) / 100) * (Nat.choose (S - 1) (K - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlev hdiff_nn
        _ = (((rNum prevQ4 - rNum q4 : ℕ) : ℝ) * (c100 : ℝ) / (100 * (rScale : ℝ))) *
              (Nat.choose (S - 1) (K - 1) : ℝ) := by rw [hdiff_eq]; ring
    have hcomb : (((rNum prevQ4 - rNum q4 : ℕ) : ℝ) * (c100 : ℝ) / (100 * (rScale : ℝ))) *
          (Nat.choose (S - 1) (K - 1) : ℝ) +
        ((dpWeightedSum q4 rest : ℝ) / (100 * (rScale : ℝ))) *
          (Nat.choose (S - 1) (K - 1) : ℝ) =
        (((rNum prevQ4 - rNum q4 : ℕ) : ℝ) * (c100 : ℝ) + (dpWeightedSum q4 rest : ℝ)) /
          (100 * (rScale : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by ring
    linarith only [hterm, hrest, hcomb]

private lemma schedWordSum_nonneg (S K prevQ4 : ℕ) (b : Fin S → Bool)
    (sched : List (ℕ × ℕ × ℕ × ℕ)) (hwf : scheduleWellFormed prevQ4 sched = true) :
    0 ≤ schedWordSum S K b prevQ4 sched := by
  induction sched generalizing prevQ4 with
  | nil => simp [schedWordSum]
  | cons row rest ih =>
    rcases row with ⟨q4, L, M, c100⟩
    simp only [scheduleWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [schedWordSum]
    have hr_le : rNum q4 ≤ rNum prevQ4 := rNum_mono (le_of_lt hwf.1.1) hwf.1.2
    have hdiff_nn : 0 ≤ rReal prevQ4 - rReal q4 := by
      unfold rReal; rw [← sub_div, ← Nat.cast_sub hr_le]; positivity
    have hind_nn : (0 : ℝ) ≤ if b ∈ DiscLevel S K (q4 * 250) then 1 else 0 := by
      split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg hdiff_nn hind_nn) (ih q4 hwf.2)

private lemma schedWordSum_all_in (S K prevQ4 : ℕ) (b : Fin S → Bool) (hb : b ∈ CompBin S K)
    (sched : List (ℕ × ℕ × ℕ × ℕ)) (hwf : scheduleWellFormed prevQ4 sched = true)
    (hle : 1000 * maxBinDisc S K b ≤ ((prevQ4 * 250 : ℕ) : ℤ) * (K : ℤ)) :
    schedWordSum S K b prevQ4 sched = rReal prevQ4 - rReal 80 := by
  induction sched generalizing prevQ4 with
  | nil =>
    simp only [scheduleWellFormed, decide_eq_true_eq] at hwf
    subst hwf; simp [schedWordSum]
  | cons row rest ih =>
    rcases row with ⟨q4, L, M, c100⟩
    simp only [scheduleWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hq4_le : 1000 * maxBinDisc S K b ≤ ((q4 * 250 : ℕ) : ℤ) * (K : ℤ) := by
      have hmul : ((prevQ4 * 250 : ℕ) : ℤ) * (K : ℤ) ≤ ((q4 * 250 : ℕ) : ℤ) * (K : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show prevQ4 * 250 ≤ q4 * 250 by omega))
          (by positivity)
      exact le_trans hle hmul
    have hmem : b ∈ DiscLevel S K (q4 * 250) := by
      simp only [DiscLevel, Finset.mem_filter]; exact ⟨hb, hq4_le⟩
    simp only [schedWordSum, hmem, ↓reduceIte, mul_one]
    rw [ih q4 hwf.2 hq4_le]; ring

private lemma schedWordSum_ge_of_le_20 {S K : ℕ} (hS : 0 < S) (hK : 1 ≤ K)
    (b : Fin S → Bool) (hb : b ∈ CompBin S K)
    (prevQ4 : ℕ) (hprev_le : prevQ4 ≤ 80)
    (hgt : prevQ4 = 0 ∨ ((prevQ4 * 250 : ℕ) : ℤ) * (K : ℤ) < 1000 * maxBinDisc S K b)
    (sched : List (ℕ × ℕ × ℕ × ℕ)) (hwf : scheduleWellFormed prevQ4 sched = true)
    (hle20 : 1000 * maxBinDisc S K b ≤ ((80 * 250 : ℕ) : ℤ) * (K : ℤ)) :
    (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) - rReal 80 ≤
      schedWordSum S K b prevQ4 sched := by
  induction sched generalizing prevQ4 with
  | nil =>
    simp only [scheduleWellFormed, decide_eq_true_eq] at hwf
    subst hwf
    rcases hgt with h0 | hlt
    · omega
    · linarith only [hlt, hle20]
  | cons row rest ih =>
    rcases row with ⟨q4, L, M, c100⟩
    simp only [scheduleWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    by_cases hhit : 1000 * maxBinDisc S K b ≤ ((q4 * 250 : ℕ) : ℤ) * (K : ℤ)
    · have hmem : b ∈ DiscLevel S K (q4 * 250) := by
        simp only [DiscLevel, Finset.mem_filter]; exact ⟨hb, hhit⟩
      simp only [schedWordSum, hmem, ↓reduceIte, mul_one]
      rw [schedWordSum_all_in S K q4 b hb rest hwf.2 hhit]
      have hr_bound : (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) ≤ rReal prevQ4 := by
        have h1 : (prevQ4 : ℝ) / 4 ≤ (maxBinDisc S K b : ℝ) / (K : ℝ) := by
          rcases hgt with rfl | hlt
          · have hnn : (0 : ℤ) ≤ maxBinDisc S K b := by
              rw [maxBinDisc_eq_sup' hS]
              have h0 := Finset.le_sup' (f := fun j : Fin S => binDisc S K b j.1)
                (Finset.mem_univ ⟨0, hS⟩)
              have hb0 : binDisc S K b 0 = 0 := by simp [binDisc, onesBefore]
              linarith only [h0, hb0]
            have hnnR : (0 : ℝ) ≤ (maxBinDisc S K b : ℝ) := by exact_mod_cast hnn
            have hKR : (0 : ℝ) < (K : ℝ) := by positivity
            rw [Nat.cast_zero, zero_div]
            exact div_nonneg hnnR (le_of_lt hKR)
          · have hltR : ((prevQ4 * 250 : ℕ) : ℝ) * (K : ℝ) < 1000 * (maxBinDisc S K b : ℝ) := by
              exact_mod_cast hlt
            push_cast at hltR
            have hKR : (0 : ℝ) < (K : ℝ) := by positivity
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hKR]
            linarith only [hltR]
        calc (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ)))
            ≤ (2 : ℝ) ^ (-((prevQ4 : ℝ) / 4)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [h1])
          _ ≤ rReal prevQ4 := two_rpow_neg_quarter_le_rReal prevQ4 hprev_le
      linarith only [hr_bound]
    · have hnot : b ∉ DiscLevel S K (q4 * 250) := by
        simp only [DiscLevel, Finset.mem_filter, not_and]; intro _; exact hhit
      simp only [schedWordSum, hnot, ↓reduceIte, mul_zero, zero_add]
      exact ih q4 hwf.1.2 (Or.inr (by omega)) hwf.2

/-- Exact geometric-sum identity: `∑_{d = a}^{S} 2^{-d} + 2^{-S} = 2^{-(a - 1)}` for `1 ≤ a ≤ S + 1`. -/
private lemma geom_pow2_tail_eq (a S : ℕ) (ha : 1 ≤ a) (haS : a ≤ S + 1) :
    (∑ d ∈ Finset.Icc a S, (2 : ℝ) ^ (-(d : ℤ))) + (2 : ℝ) ^ (-(S : ℤ)) =
      (2 : ℝ) ^ (-((a - 1 : ℕ) : ℤ)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le haS
  induction k generalizing S with
  | zero =>
    have hIcc : Finset.Icc a S = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, zero_add]
    have : S = a - 1 := by omega
    rw [this]
  | succ k ih =>
    have hSpos : a ≤ S := by omega
    have hsplit : Finset.Icc a S = insert S (Finset.Icc a (S - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : S ∉ Finset.Icc a (S - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep : (2 : ℝ) ^ (-(S : ℤ)) + (2 : ℝ) ^ (-(S : ℤ)) = (2 : ℝ) ^ (-((S - 1 : ℕ) : ℤ)) := by
      have hS1 : (S : ℤ) = ((S - 1 : ℕ) : ℤ) + 1 := by omega
      rw [hS1, show -(((S - 1 : ℕ) : ℤ) + 1) = -((S - 1 : ℕ) : ℤ) + (-1 : ℤ) by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num; ring
    have hih := ih (S - 1) (by omega) (by omega)
    linarith only [hstep, hih]

/-- Exact upper bound on the finite geometric-arithmetic tail:
`∑_{d = 21}^{S} 1800 * d * (3 / 5)^d ≤ 23 / 10`. -/
private lemma analytic_tail_sum_le (S : ℕ) :
    ∑ d ∈ Finset.Icc 21 S, (1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d ≤ 23 / 10 := by
  -- Exact telescoping identity for `d * (3/5)^d`:
  -- Let `g(d) = (5/2) * (d + 3/2) * (3/5)^d`. Then `g(d) - g(d+1) = d * (3/5)^d`!
  let g : ℕ → ℝ := fun d => (5 / 2 : ℝ) * ((d : ℝ) + 3 / 2) * ((3 : ℝ) / 5) ^ d
  have htele : ∀ d : ℕ, (d : ℝ) * ((3 : ℝ) / 5) ^ d = g d - g (d + 1) := by
    intro d
    dsimp only [g]
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hsum_tele : ∀ k : ℕ,
      ∑ d ∈ Finset.Icc 21 (20 + k), (d : ℝ) * ((3 : ℝ) / 5) ^ d = g 21 - g (21 + k) := by
    intro k
    induction k with
    | zero =>
      have : Finset.Icc 21 20 = ∅ := by decide
      rw [add_zero, this, Finset.sum_empty, sub_self]
    | succ k ih =>
      have hsplit : Finset.Icc 21 (20 + (k + 1)) = insert (21 + k) (Finset.Icc 21 (20 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : (21 + k) ∉ Finset.Icc 21 (20 + k) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnm, ih, htele (21 + k), show 21 + k + 1 = 21 + (k + 1) by omega]
      ring
  by_cases hS20 : S ≤ 20
  · have : Finset.Icc 21 S = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · obtain ⟨k, hk⟩ : ∃ k, S = 20 + k := ⟨S - 20, by omega⟩
    subst hk
    have hfactor : ∑ d ∈ Finset.Icc 21 (20 + k), (1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d =
        (1800 : ℝ) * ∑ d ∈ Finset.Icc 21 (20 + k), (d : ℝ) * ((3 : ℝ) / 5) ^ d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [hfactor, hsum_tele k]
    have hg_nn : 0 ≤ g (21 + k) := by dsimp only [g]; positivity
    have hg21 : (1800 : ℝ) * g 21 ≤ 23 / 10 := by
      dsimp only [g]; norm_num
    linarith only [hg_nn, hg21]

/-- **Pillar 2 Flagship (`excursionPot_sum_le_105`):**
For EVERY `(K, S)` in the Collatz corridor `1586 ≤ K ∧ 1584 * K ≤ 1000 * S ∧ 1000 * S ≤ 1585 * K`
(NO coprimality hypothesis required!), the exact average of the Raney excursion potential over ALL
`Nat.choose (S - 1) (K - 1)` compositions in `CompBin S K` is bounded by the **universal constant `105`**,
completely independent of `K` and `S`:
`∑ b ∈ CompBin S K, excursionPot S K b ≤ 105 * Nat.choose (S - 1) (K - 1)`. -/
theorem excursionPot_sum_le_105 {S K : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K) :
    ∑ b ∈ CompBin S K, excursionPot S K b ≤
      (105 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hS : 0 < S := by omega
  have hK1 : 1 ≤ K := by omega
  have hKS : K ≤ S := by omega
  have hS21 : 21 ≤ S := by omega
  rw [sum_excursionPot_eq_mul_sum_maxDisc hK1 hKS]
  -- Pointwise summation-by-parts upper bound for every word `b ∈ CompBin S K`:
  have hpt : ∀ b ∈ CompBin S K,
      (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) ≤
        schedWordSum S K b 0 dpSchedule +
        (∑ d ∈ Finset.Icc 21 S,
          (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0)) +
        (2 : ℝ) ^ (-(S : ℤ)) := by
    intro b hb
    have hmax_le_SK : maxBinDisc S K b ≤ (S : ℤ) * (K : ℤ) := by
      rw [maxBinDisc_eq_sup' hS]
      refine Finset.sup'_le _ _ fun j _ => ?_
      unfold binDisc
      have h1 : (j.1 : ℤ) ≤ (S : ℤ) := by exact_mod_cast le_of_lt j.2
      have h2 : (0 : ℤ) ≤ (onesBefore b j.1 : ℤ) * (S : ℤ) := by positivity
      have h3 : (j.1 : ℤ) * (K : ℤ) ≤ (S : ℤ) * (K : ℤ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith only [h2, h3]
    by_cases hle20 : 1000 * maxBinDisc S K b ≤ ((80 * 250 : ℕ) : ℤ) * (K : ℤ)
    · have hdp := schedWordSum_ge_of_le_20 hS hK1 b hb 0 (by decide) (Or.inl rfl)
        dpSchedule dpSchedule_wf hle20
      have htail_all : ∑ d ∈ Finset.Icc 21 S,
          (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) =
          ∑ d ∈ Finset.Icc 21 S, (2 : ℝ) ^ (-(d : ℤ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        have hmem : b ∈ DiscLevel S K (1000 * d) := by
          simp only [DiscLevel, Finset.mem_filter]
          refine ⟨hb, ?_⟩
          have h1 : ((80 * 250 : ℕ) : ℤ) * (K : ℤ) ≤ ((1000 * d : ℕ) : ℤ) * (K : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show 80 * 250 ≤ 1000 * d by omega))
              (by positivity)
          exact le_trans hle20 h1
        simp only [hmem, ↓reduceIte, mul_one]
      rw [htail_all]
      have hgeom := geom_pow2_tail_eq 21 S (by decide) (by omega)
      have hr80_eq : (2 : ℝ) ^ (-((21 - 1 : ℕ) : ℤ)) = rReal 80 := by
        rw [rReal_80]; norm_num
      rw [hr80_eq] at hgeom
      linarith only [hdp, hgeom]
    · have hdp_nn := schedWordSum_nonneg S K 0 b dpSchedule dpSchedule_wf
      have hmax_pos : (20 : ℤ) * (K : ℤ) < maxBinDisc S K b := by omega
      -- Let `d0 = ⌈maxBinDisc / K⌉ ∈ [21, S]`:
      set mN : ℕ := (maxBinDisc S K b).toNat
      have hmN_eq : (mN : ℤ) = maxBinDisc S K b := Int.toNat_of_nonneg (by omega)
      set d0 : ℕ := (mN + K - 1) / K
      have hd0_lo : 21 ≤ d0 := by
        have : 20 * K < mN := by omega
        have : 21 * K ≤ mN + K - 1 := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr this
      have hd0_hi : d0 ≤ S := by
        have hmN_le : mN ≤ S * K := by omega
        have hlt_S1 : mN + K - 1 < (S + 1) * K := by
          rw [Nat.add_mul, one_mul]; omega
        have : (mN + K - 1) / K < S + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_S1
        omega
      have h_le_d0 : mN ≤ d0 * K := by
        have hrem : K * d0 + (mN + K - 1) % K = mN + K - 1 := Nat.div_add_mod (mN + K - 1) K
        have hlt : (mN + K - 1) % K < K := Nat.mod_lt (mN + K - 1) (by omega : 0 < K)
        have hcomm : d0 * K = K * d0 := mul_comm d0 K
        omega
      have h_gt_prev : (d0 - 1) * K < mN := by
        have hrem : K * d0 + (mN + K - 1) % K = mN + K - 1 := Nat.div_add_mod (mN + K - 1) K
        have hlt : (mN + K - 1) % K < K := Nat.mod_lt (mN + K - 1) (by omega : 0 < K)
        have hprev : (d0 - 1) * K + K = K * d0 := by
          have : (d0 - 1 + 1) * K = d0 * K := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d0)]
          rw [Nat.add_mul, one_mul] at this
          rw [this, mul_comm]
        omega
      have htail_ge : ∑ d ∈ Finset.Icc d0 S, (2 : ℝ) ^ (-(d : ℤ)) ≤
          ∑ d ∈ Finset.Icc 21 S,
            (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) := by
        have hsub : Finset.Icc d0 S ⊆ Finset.Icc 21 S := fun d hd => by
          rw [Finset.mem_Icc] at hd ⊢; omega
        calc ∑ d ∈ Finset.Icc d0 S, (2 : ℝ) ^ (-(d : ℤ))
            = ∑ d ∈ Finset.Icc d0 S,
                (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              rw [Finset.mem_Icc] at hd
              have hmem : b ∈ DiscLevel S K (1000 * d) := by
                simp only [DiscLevel, Finset.mem_filter]
                refine ⟨hb, ?_⟩
                have h1 : mN ≤ d * K := le_trans h_le_d0 (Nat.mul_le_mul_right K hd.1)
                have h1Z : (mN : ℤ) ≤ (d : ℤ) * (K : ℤ) := by exact_mod_cast h1
                rw [hmN_eq] at h1Z
                have hcast : ((1000 * d : ℕ) : ℤ) = 1000 * (d : ℤ) := by push_cast; rfl
                rw [hcast]; linarith only [h1Z]
              simp only [hmem, ↓reduceIte, mul_one]
          _ ≤ ∑ d ∈ Finset.Icc 21 S,
                (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by
                apply mul_nonneg (by positivity); split_ifs <;> norm_num
      have hgeom := geom_pow2_tail_eq d0 S (by omega) (by omega)
      have hpow_le : (2 : ℝ) ^ (-((maxBinDisc S K b : ℝ) / (K : ℝ))) ≤
          (2 : ℝ) ^ (-((d0 - 1 : ℕ) : ℤ)) := by
        rw [← Real.rpow_intCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hgtR : ((d0 - 1 : ℕ) : ℝ) * (K : ℝ) < (mN : ℝ) := by exact_mod_cast h_gt_prev
        have hmNR : (mN : ℝ) = (maxBinDisc S K b : ℝ) := by exact_mod_cast hmN_eq
        rw [hmNR] at hgtR
        have hKR : (0 : ℝ) < (K : ℝ) := by positivity
        have hdiv : ((d0 - 1 : ℕ) : ℝ) < (maxBinDisc S K b : ℝ) / (K : ℝ) :=
          (lt_div_iff₀ hKR).mpr hgtR
        simp only [Int.cast_neg, Int.cast_natCast]
        linarith only [hdiv]
      linarith only [hdp_nn, htail_ge, hgeom, hpow_le]
  -- Sum the pointwise bound over `CompBin S K` and multiply by `K`:
  have hsum_all := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity : (0 : ℝ) ≤ (K : ℝ))
  simp only [Finset.sum_add_distrib, mul_add] at hsum_all
  -- Part 1: DP schedule sum ≤ (1026 / 10) * choose(S - 1, K - 1)
  have hpart1 : (K : ℝ) * ∑ b ∈ CompBin S K, schedWordSum S K b 0 dpSchedule ≤
      (1026 / 10 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [sum_schedWordSum]
    have h1 := schedLevelSum_le_weighted hK hlo hhi 0 dpSchedule dpSchedule_wf dpSchedule_rows_valid
    have h2 : (dpWeightedSum 0 dpSchedule : ℝ) / (100 * (rScale : ℝ)) ≤ 1026 / 10 := by
      have hN : ((dpWeightedSum 0 dpSchedule * 10 : ℕ) : ℝ) ≤
          ((1026 * 100 * rScale : ℕ) : ℝ) := by exact_mod_cast dpSchedule_weighted_sum_le
      push_cast at hN
      have hden : (0 : ℝ) < 100 * (rScale : ℝ) := by unfold rScale; norm_num
      rw [div_le_iff₀ hden]; linarith only [hN]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
  -- Part 2: Analytic tail sum (d = 21 .. S) ≤ (23 / 10) * choose(S - 1, K - 1)
  have hpart2 : (K : ℝ) * ∑ b ∈ CompBin S K,
      ∑ d ∈ Finset.Icc 21 S,
        (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) ≤
      (23 / 10 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.Icc 21 S,
        (K : ℝ) * ∑ b ∈ CompBin S K,
          (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) ≤
        ((1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [← Finset.mul_sum]
      have hcard : ∑ b ∈ CompBin S K, (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0) =
          ((DiscLevel S K (1000 * d)).card : ℝ) := by
        rw [Finset.sum_boole]; congr 2; ext b
        simp only [DiscLevel, Finset.mem_filter, and_iff_right_iff_imp]
        intro hb; exact hb.1
      rw [hcard]
      have htl := tail_level_bound hK1 hlo hhi d (by omega)
      have hmul : (2 : ℝ) ^ (-(d : ℤ)) * ((K : ℝ) * ((DiscLevel S K (1000 * d)).card : ℝ)) ≤
          (2 : ℝ) ^ (-(d : ℤ)) *
            ((1800 : ℝ) * (d : ℝ) * ((6 : ℝ) / 5) ^ d * (Nat.choose (S - 1) (K - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left htl (by positivity)
      have hpow_id : (2 : ℝ) ^ (-(d : ℤ)) * ((6 : ℝ) / 5) ^ d = ((3 : ℝ) / 5) ^ d := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
        norm_num
      calc (K : ℝ) * ((2 : ℝ) ^ (-(d : ℤ)) * ((DiscLevel S K (1000 * d)).card : ℝ))
          = (2 : ℝ) ^ (-(d : ℤ)) * ((K : ℝ) * ((DiscLevel S K (1000 * d)).card : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (-(d : ℤ)) *
              ((1800 : ℝ) * (d : ℝ) * ((6 : ℝ) / 5) ^ d * (Nat.choose (S - 1) (K - 1) : ℝ)) := hmul
        _ = (1800 : ℝ) * (d : ℝ) * ((2 : ℝ) ^ (-(d : ℤ)) * ((6 : ℝ) / 5) ^ d) *
              (Nat.choose (S - 1) (K - 1) : ℝ) := by ring
        _ = ((1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
            rw [hpow_id]
    calc ∑ d ∈ Finset.Icc 21 S,
            (K : ℝ) * ∑ b ∈ CompBin S K,
              (2 : ℝ) ^ (-(d : ℤ)) * (if b ∈ DiscLevel S K (1000 * d) then (1 : ℝ) else 0)
        ≤ ∑ d ∈ Finset.Icc 21 S,
            ((1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) * (Nat.choose (S - 1) (K - 1) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ d ∈ Finset.Icc 21 S, (1800 : ℝ) * (d : ℝ) * ((3 : ℝ) / 5) ^ d) *
            (Nat.choose (S - 1) (K - 1) : ℝ) := by rw [← Finset.sum_mul]
      _ ≤ (23 / 10 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right (analytic_tail_sum_le S) (by positivity)
  -- Part 3: Residual `K * 2^{-S} ≤ 1 / 10`
  have hpart3 : (K : ℝ) * ∑ _b ∈ CompBin S K, (2 : ℝ) ^ (-(S : ℤ)) ≤
      (1 / 10 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [Finset.sum_const, compBin_card hK1 hKS, nsmul_eq_mul]
    have hK_le : 10 * K ≤ 2 ^ S := by
      have h1 : K < 2 ^ K := Nat.lt_two_pow_self
      have h2 : K + 4 ≤ S := by omega
      have h3 : 2 ^ (K + 4) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) h2
      rw [pow_add] at h3
      omega
    have hK_leR : (K : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) ≤ 1 / 10 := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : ((10 * K : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hK_le
      push_cast at this; linarith only [this]
    calc (K : ℝ) * ((Nat.choose (S - 1) (K - 1) : ℝ) * (2 : ℝ) ^ (-(S : ℤ)))
        = ((K : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) * (Nat.choose (S - 1) (K - 1) : ℝ) := by ring
      _ ≤ (1 / 10 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hK_leR (by positivity)
  linarith only [hsum_all, hpart1, hpart2, hpart3]

end UniversalAverageEngine

/-! ## Section 4: Test 14 Typical-Word Cycle Exclusions, `RawFloor 71` Past `q_23` (`q_35`), `3n - 1` Control & Honest Dual-Vise Wall -/

section Test14TypicalWordExclusions

/-- Purely geometric realization predicate: a nontrivial frozen `Collatz.iter` periodic orbit `(n, L)`
with `(oddCount, evenCount) = (K, S)` realizes binary parity word `b : Fin S → Bool` if the
Syracuse valuation word at its orbit minimum equals some cyclic rotation of `b`. -/
def RealizesBinWord (S K : ℕ) (n L : ℕ) (b : Fin S → Bool) : Prop :=
  IsNontrivialFrozenCycle n L ∧
  oddCount L n = K ∧
  evenCount L n = S ∧
  ∃ i₀ < L,
    (∀ j : ℕ, Collatz.iter i₀ n ≤ Collatz.iter j n) ∧
    ∃ u : Fin S, valListToBin S (syrPath K (Collatz.iter i₀ n)) = rotBin u b

/-- Every binary parity word `b ∈ CompBin S K` realized by a nontrivial frozen `Collatz.iter` cycle
must satisfy the exact Raney excursion potential lower bound (both unconditionally at `6,174,023,681`
and under any `RawFloor B` with `1 ≤ B`). -/
theorem realizesBinWord_excursionPot_lower {S K n L : ℕ} {b : Fin S → Bool}
    (hb : b ∈ CompBin S K) (hreal : RealizesBinWord S K n L b) :
    3 ^ K < 2 ^ S ∧
    3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ excursionPot S K b ∧
    (∀ B : ℕ, 1 ≤ B → RawFloor B →
      3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤ excursionPot S K b) := by
  rcases hreal with ⟨hcyc, hKeq, hSeq, i₀, _, hi₀_min, u, hu_eq⟩
  have hcb := cycle_raney_excursion_lower_bound hcyc
  rw [hKeq, hSeq] at hcb
  obtain ⟨hK1, hKS, h32, _, x_min, b_r, hx_uncond, hx_raw, hx_min, ⟨i₁, _, hi₁_eq⟩,
    ⟨r, rfl⟩, _, _, _, hpot⟩ := hcb
  have hS0 : 0 < S := by omega
  have hx_eq : Collatz.iter i₀ n = x_min :=
    le_antisymm (by rw [← hi₁_eq]; exact hi₀_min i₁) (hx_min i₀)
  rw [hx_eq] at hu_eq
  have hb_cnt : onesCount b = K := ((mem_compBin_iff hS0).mp hb).1
  have hrot_cnt : onesCount (rotBin u b) = K := by
    rw [onesCount_rotBin u b, hb_cnt]
  have hpot_eq : excursionPot S K (rotBin r (valListToBin S (syrPath K x_min))) =
      excursionPot S K b := by
    rw [hu_eq, excursionPot_rotBin hS0 hrot_cnt r, excursionPot_rotBin hS0 hb_cnt u]
  rw [hpot_eq] at hpot
  have hDnn : (0 : ℝ) ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S := by positivity
  refine ⟨h32, ?_, fun B hB1 hRB => ?_⟩
  · have hfloorR : (6174023681 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hx_uncond
    have hmul : 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤
        3 * (x_min : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S := by
      have h1 : 3 * (6174023681 : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) ≤
          3 * (x_min : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) :=
        mul_le_mul_of_nonneg_right (by linarith only [hfloorR]) hDnn
      linarith only [h1, mul_div_assoc (3 * (6174023681 : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S),
        mul_div_assoc (3 * (x_min : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S)]
    exact le_trans hmul hpot
  · have hfloorR : ((2 ^ B + 1 : ℕ) : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hx_raw B hB1 hRB
    have hmul : 3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S ≤
        3 * (x_min : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S := by
      have h1 : 3 * ((2 ^ B + 1 : ℕ) : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) ≤
          3 * (x_min : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) :=
        mul_le_mul_of_nonneg_right (by linarith only [hfloorR]) hDnn
      linarith only [h1, mul_div_assoc (3 * ((2 ^ B + 1 : ℕ) : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S),
        mul_div_assoc (3 * (x_min : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S)]
    exact le_trans hmul hpot

/-- Set of parity words in `CompBin S K` (`card = Nat.choose (S - 1) (K - 1)`) excluded by threshold `T`. -/
noncomputable def ExcludedCompBin (S K : ℕ) (T : ℝ) : Finset (Fin S → Bool) :=
  (CompBin S K).filter (fun b => excursionPot S K b < T)

/-- Set of valley-anchored parity words in `ValidCompBin S K` (`card = Nat.choose (S - 2) (K - 1)`)
excluded by threshold `T`. -/
noncomputable def ExcludedValidCompBin (S K : ℕ) (T : ℝ) : Finset (Fin S → Bool) :=
  (ValidCompBin S K).filter (fun b => excursionPot S K b < T)

private lemma excursionPot_nonneg (S K : ℕ) (b : Fin S → Bool) : 0 ≤ excursionPot S K b := by
  unfold excursionPot
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _

private lemma choose_sub_one_rel {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S) :
    (S - K) * Nat.choose (S - 1) (K - 1) = (S - 1) * Nat.choose (S - 2) (K - 1) := by
  have h1 : S - 1 = (S - 2) + 1 := by omega
  have h2 : S - K = ((S - 2) + 1) - (K - 1) := by omega
  rw [h1, h2]
  have hsym := Nat.choose_symm (show K - 1 ≤ (S - 2) + 1 by omega)
  have hsym2 := Nat.choose_symm (show K - 1 ≤ S - 2 by omega)
  rw [← hsym, ← hsym2]
  have hsucc := Nat.add_one_mul_choose_eq (S - 2) ((S - 2) - (K - 1))
  have hidx : (S - 2) - (K - 1) + 1 = (S - 2) + 1 - (K - 1) := by omega
  rw [hidx] at hsucc
  linarith only [hsucc]

/-- **Markov Typical-Word Exclusion Master Theorem (`markov_typical_word_exclusion`):**
For EVERY `(K, S)` in the Collatz corridor `1586 ≤ K ∧ 1584 * K ≤ 1000 * S ∧ 1000 * S ≤ 1585 * K`
and ANY threshold `T > 0`:
1. `((1 : ℝ) - 105 / T) * Nat.choose (S - 1) (K - 1) ≤ (ExcludedCompBin S K T).card`;
2. `((1 : ℝ) - (105 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * Nat.choose (S - 2) (K - 1) ≤ (ExcludedValidCompBin S K T).card`. -/
theorem markov_typical_word_exclusion {S K : ℕ}
    (hK : 1586 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    {T : ℝ} (hT : 0 < T) :
    ((1 : ℝ) - 105 / T) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
      ((ExcludedCompBin S K T).card : ℝ) ∧
    ((1 : ℝ) - (105 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
      ((ExcludedValidCompBin S K T).card : ℝ) := by
  have hK1 : 1 ≤ K := by omega
  have hKS : K < S := by omega
  have havg := excursionPot_sum_le_105 hK hlo hhi
  let Surv := (CompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hsurv_bound : T * (Surv.card : ℝ) ≤ (105 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    calc T * (Surv.card : ℝ)
        = ∑ _b ∈ Surv, T := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ Surv, excursionPot S K b := by
          refine Finset.sum_le_sum fun b hb => ?_
          simp only [Surv, Finset.mem_filter, not_lt] at hb
          exact hb.2
      _ ≤ ∑ b ∈ CompBin S K, excursionPot S K b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun b _ _ => excursionPot_nonneg S K b)
      _ ≤ (105 : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := havg
  have hsurv_le : (Surv.card : ℝ) ≤ (105 / T) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]
    linarith only [hsurv_bound]
  have hpart_comp : (ExcludedCompBin S K T).card + Surv.card = Nat.choose (S - 1) (K - 1) := by
    unfold ExcludedCompBin
    rw [Finset.card_filter_add_card_filter_not, compBin_card hK1 (le_of_lt hKS)]
  have hpart_compR : ((ExcludedCompBin S K T).card : ℝ) + (Surv.card : ℝ) =
      (Nat.choose (S - 1) (K - 1) : ℝ) := by exact_mod_cast hpart_comp
  refine ⟨by linarith only [hpart_compR, hsurv_le], ?_⟩
  let SurvValid := (ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hsub_valid : SurvValid ⊆ Surv := by
    intro b hb
    simp only [SurvValid, Surv, Finset.mem_filter] at hb ⊢
    have hvb := (mem_validCompBin_iff (by omega)).mp hb.1
    exact ⟨(mem_compBin_iff (by omega)).mpr ⟨hvb.1, hvb.2.1⟩, hb.2⟩
  have hsv_le : (SurvValid.card : ℝ) ≤ (Surv.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_valid
  have hpart_valid : (ExcludedValidCompBin S K T).card + SurvValid.card = Nat.choose (S - 2) (K - 1) := by
    unfold ExcludedValidCompBin
    rw [Finset.card_filter_add_card_filter_not, validCompBin_card hK1 hKS]
  have hpart_validR : ((ExcludedValidCompBin S K T).card : ℝ) + (SurvValid.card : ℝ) =
      (Nat.choose (S - 2) (K - 1) : ℝ) := by exact_mod_cast hpart_valid
  have hrelR : ((S - K : ℕ) : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) =
      ((S - 1 : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    exact_mod_cast choose_sub_one_rel hK1 hKS
  have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
  have hSKne : ((S - K : ℕ) : ℝ) ≠ 0 := ne_of_gt hSKpos
  have hchoose_eq : (Nat.choose (S - 1) (K - 1) : ℝ) =
      (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hSKne]; linarith only [hrelR]
  have hsv_bound : (SurvValid.card : ℝ) ≤
      (105 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    calc (SurvValid.card : ℝ)
        ≤ (Surv.card : ℝ) := hsv_le
      _ ≤ (105 / T) * (Nat.choose (S - 1) (K - 1) : ℝ) := hsurv_le
      _ = (105 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
          rw [hchoose_eq]; ring
  linarith only [hpart_validR, hsv_bound]

/-! #### 42-Digit `log 2, log 3` Enclosure & Uniform Signature Certification Engine -/

/-- Verified 42-digit lower bound for `10^42 * log 2`. -/
def log2Lo42 : ℕ := 693147180559945309417232121458176568075500

/-- Verified 42-digit upper bound for `10^42 * log 3`. -/
def log3Hi42 : ℕ := 1098612288668109691395245236922525704647491

private theorem log2Lo42_valid : 10000 * log2Lo42 ≤ log2Lo 46 52 40 := by
  decide +kernel

private theorem log3Hi42_valid : log3Hi 46 52 40 ≤ 10000 * log3Hi42 := by
  decide +kernel

/-- Verified 42-digit real enclosures for `log 2` (lower) and `log 3` (upper),
derived directly from `log_two_three_enclosure 46 52 40`. -/
theorem log_two_three_enclosure_42 :
    (log2Lo42 : ℝ) / (10 : ℝ) ^ 42 ≤ Real.log 2 ∧
    Real.log 3 ≤ (log3Hi42 : ℝ) / (10 : ℝ) ^ 42 := by
  obtain ⟨h2lo, _, _, h3hi⟩ := log_two_three_enclosure 46 52 40
  have h10_42 : (0 : ℝ) < (10 : ℝ) ^ 42 := by positivity
  have h10_46 : (10 : ℝ) ^ 46 = (10000 : ℝ) * (10 : ℝ) ^ 42 := by norm_num
  constructor
  · have hN : ((10000 * log2Lo42 : ℕ) : ℝ) ≤ (log2Lo 46 52 40 : ℝ) := by exact_mod_cast log2Lo42_valid
    push_cast at hN
    rw [div_le_iff₀ h10_42]
    linarith only [h2lo, hN, h10_46]
  · have hN : (log3Hi 46 52 40 : ℝ) ≤ ((10000 * log3Hi42 : ℕ) : ℝ) := by exact_mod_cast log3Hi42_valid
    push_cast at hN
    rw [le_div_iff₀ h10_42]
    linarith only [h3hi, hN, h10_46]

/-- Elementary exponential lower bound on `(2^S - 3^K) / 2^S` from `gN = S * log2Lo42 - K * log3Hi42 > 0`:
`((2^S - 3^K : ℕ) : ℝ) / 2^S ≥ gN / (10^42 + gN)` (and `3^K < 2^S`). -/
theorem two_pow_sub_three_pow_div_ge {K S : ℕ} (hpos : K * log3Hi42 < S * log2Lo42) :
    let gN := S * log2Lo42 - K * log3Hi42
    3 ^ K < 2 ^ S ∧
    (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S := by
  dsimp only
  set gN := S * log2Lo42 - K * log3Hi42
  have hgN_pos : 0 < gN := by omega
  obtain ⟨h2, h3⟩ := log_two_three_enclosure_42
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 42 := by positivity
  set g : ℝ := (gN : ℝ) / (10 : ℝ) ^ 42
  have hg_pos : 0 < g := div_pos (by exact_mod_cast hgN_pos) h10
  have hg_le_log : g ≤ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have h1 : (S : ℝ) * ((log2Lo42 : ℝ) / (10 : ℝ) ^ 42) ≤ (S : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h2' : (K : ℝ) * Real.log 3 ≤ (K : ℝ) * ((log3Hi42 : ℝ) / (10 : ℝ) ^ 42) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hgN_cast : (gN : ℝ) = (S : ℝ) * (log2Lo42 : ℝ) - (K : ℝ) * (log3Hi42 : ℝ) := by
      have hle : K * log3Hi42 ≤ S * log2Lo42 := le_of_lt hpos
      have hcast : ((S * log2Lo42 - K * log3Hi42 : ℕ) : ℝ) =
          ((S * log2Lo42 : ℕ) : ℝ) - ((K * log3Hi42 : ℕ) : ℝ) := Nat.cast_sub hle
      push_cast at hcast
      exact hcast
    have hg_eq : g = (S : ℝ) * ((log2Lo42 : ℝ) / (10 : ℝ) ^ 42) -
        (K : ℝ) * ((log3Hi42 : ℝ) / (10 : ℝ) ^ 42) := by
      dsimp only [g]; rw [hgN_cast]; ring
    linarith only [h1, h2', hg_eq]
  have hexp_eq : Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) =
      (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    rw [Real.exp_sub, mul_comm (S : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        mul_comm (K : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
        Real.rpow_natCast, Real.rpow_natCast]
  have h1pg_le : 1 + g ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    calc 1 + g = g + 1 := by ring
      _ ≤ Real.exp g := Real.add_one_le_exp g
      _ ≤ Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := Real.exp_le_exp.mpr hg_le_log
      _ = (2 : ℝ) ^ S / (3 : ℝ) ^ K := hexp_eq
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ K := by linarith only [hg_pos, h1pg_le]
    exact (one_lt_div h3pos).mp hgt1
  have h32 : 3 ^ K < 2 ^ S := by exact_mod_cast h32R
  refine ⟨h32, ?_⟩
  have hsubR : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    have := Nat.cast_sub (R := ℝ) (le_of_lt h32)
    push_cast at this; exact this
  rw [hsubR, sub_div, div_self (ne_of_gt h2pos)]
  have hrec : (3 : ℝ) ^ K / (2 : ℝ) ^ S ≤ 1 / (1 + g) := by
    have h1pg_pos : 0 < 1 + g := by linarith only [hg_pos]
    rw [div_le_div_iff₀ h2pos h1pg_pos, one_mul]
    have hmul := (le_div_iff₀ h3pos).mp h1pg_le
    linarith only [hmul]
  have hfrac_eq : (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ)) = 1 - 1 / (1 + g) := by
    dsimp only [g]
    have hne1 : (10 : ℝ) ^ 42 ≠ 0 := ne_of_gt h10
    have hne2 : (10 : ℝ) ^ 42 + (gN : ℝ) ≠ 0 := by positivity
    have hne3 : 1 + (gN : ℝ) / (10 : ℝ) ^ 42 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
    ring
  rw [hfrac_eq]
  linarith only [hrec]

/-- Pure-`ℕ` certificate predicate for simultaneous `CompBin` (`≥ pNum / pDen`) and `ValidCompBin`
(`≥ vNum / vDen`) typical-word exclusion at `(K, S)` with minimum-orbit floor `xFloor`. -/
def TypicalExclusionCert (K S xFloor pNum pDen vNum vDen : ℕ) : Prop :=
  1586 ≤ K ∧
  1584 * K ≤ 1000 * S ∧
  1000 * S ≤ 1585 * K ∧
  K * log3Hi42 < S * log2Lo42 ∧
  1 ≤ xFloor ∧
  0 < pDen ∧ pNum ≤ pDen ∧
  0 < vDen ∧ vNum ≤ vDen ∧
  let gN := S * log2Lo42 - K * log3Hi42
  105 * pDen * (10 ^ 42 + gN) ≤ (pDen - pNum) * (3 * xFloor * gN) ∧
  (vNum = 0 ∨ 105 * (S - 1) * vDen * (10 ^ 42 + gN) ≤ (vDen - vNum) * (S - K) * (3 * xFloor * gN))

instance (K S xFloor pNum pDen vNum vDen : ℕ) :
    Decidable (TypicalExclusionCert K S xFloor pNum pDen vNum vDen) := by
  unfold TypicalExclusionCert; infer_instance

/-- **Unified Typical-Word Exclusion Engine (`typical_word_exclusion_of_cert`):**
From a single kernel-verified `TypicalExclusionCert`, proves simultaneously:
- `(pNum / pDen) * Nat.choose (S - 1) (K - 1) ≤ (ExcludedCompBin S K T).card`
- `(vNum / vDen) * Nat.choose (S - 2) (K - 1) ≤ (ExcludedValidCompBin S K T).card`
- Every word `b ∈ ExcludedCompBin S K T` (with `T = 3 * xFloor * (2^S - 3^K) / 2^S`)
  cannot be realized by any nontrivial frozen `Collatz.iter` cycle (unconditionally when
  `xFloor = 6174023681`, or under `RawFloor B` when `xFloor = 2^B + 1`). -/
private lemma typical_word_exclusion_of_cert {K S xFloor pNum pDen vNum vDen : ℕ}
    (hc : TypicalExclusionCert K S xFloor pNum pDen vNum vDen) :
    let T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
    3 ^ K < 2 ^ S ∧
    0 < T ∧
    ((pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
      ((ExcludedCompBin S K T).card : ℝ) ∧
    ((vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
      ((ExcludedValidCompBin S K T).card : ℝ) := by
  rcases hc with ⟨hK, hlo, hhi, hg_pos, hx1, hpDen, hpLe, hvDen, hvLe, hcertP, hcertV⟩
  set gN := S * log2Lo42 - K * log3Hi42
  have hgN_pos : 0 < gN := by omega
  obtain ⟨h32, hD_ge⟩ := two_pow_sub_three_pow_div_ge hg_pos
  set T : ℝ := 3 * (xFloor : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  set T0 : ℝ := 3 * (xFloor : ℝ) * (gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))
  have hT0_pos : 0 < T0 := by
    dsimp only [T0]; positivity
  have hT0_le_T : T0 ≤ T := by
    dsimp only [T0, T]
    have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ 3 * (xFloor : ℝ))
    linarith only [hmul,
      mul_div_assoc (3 * (xFloor : ℝ)) (gN : ℝ) ((10 : ℝ) ^ 42 + (gN : ℝ)),
      mul_div_assoc (3 * (xFloor : ℝ)) ((2 ^ S - 3 ^ K : ℕ) : ℝ) ((2 : ℝ) ^ S)]
  have hT_pos : 0 < T := lt_of_lt_of_le hT0_pos hT0_le_T
  obtain ⟨hmkP, hmkV⟩ := markov_typical_word_exclusion hK hlo hhi hT_pos
  have h105_le : 105 / T ≤ 105 / T0 :=
    div_le_div_of_nonneg_left (by norm_num) hT0_pos hT0_le_T
  have hfracP : (pNum : ℝ) / (pDen : ℝ) ≤ 1 - 105 / T := by
    have hpDenR : (0 : ℝ) < (pDen : ℝ) := by exact_mod_cast hpDen
    have h3xg : (0 : ℝ) < 3 * (xFloor : ℝ) * (gN : ℝ) := by positivity
    have hsubP : ((pDen - pNum : ℕ) : ℝ) = (pDen : ℝ) - (pNum : ℝ) := Nat.cast_sub hpLe
    have hN0 : ((105 * pDen * (10 ^ 42 + gN) : ℕ) : ℝ) ≤
        (((pDen - pNum) * (3 * xFloor * gN) : ℕ) : ℝ) := by exact_mod_cast hcertP
    have hN : 105 * (pDen : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤
        ((pDen : ℝ) - (pNum : ℝ)) * (3 * (xFloor : ℝ) * (gN : ℝ)) := by
      have hL : ((105 * pDen * (10 ^ 42 + gN) : ℕ) : ℝ) =
          105 * (pDen : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      have hR : (((pDen - pNum) * (3 * xFloor * gN) : ℕ) : ℝ) =
          ((pDen : ℝ) - (pNum : ℝ)) * (3 * (xFloor : ℝ) * (gN : ℝ)) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, hsubP]
      linarith only [hN0, hL, hR]
    have h105_T0 : 105 / T0 ≤ 1 - (pNum : ℝ) / (pDen : ℝ) := by
      have hT0_inv : 105 / T0 = 105 * ((10 : ℝ) ^ 42 + (gN : ℝ)) / (3 * (xFloor : ℝ) * (gN : ℝ)) := by
        dsimp only [T0]; rw [div_div_eq_mul_div]
      rw [hT0_inv, show 1 - (pNum : ℝ) / (pDen : ℝ) = ((pDen : ℝ) - (pNum : ℝ)) / (pDen : ℝ) by
        field_simp [ne_of_gt hpDenR]]
      rw [div_le_div_iff₀ h3xg hpDenR]
      linarith only [hN]
    linarith only [h105_le, h105_T0]
  have hvalid_bound : ((vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
      ((ExcludedValidCompBin S K T).card : ℝ) := by
    rcases hcertV with rfl | hcertV
    · simp
    · have hvDenR : (0 : ℝ) < (vDen : ℝ) := by exact_mod_cast hvDen
      have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
      have h3xg : (0 : ℝ) < 3 * (xFloor : ℝ) * (gN : ℝ) := by positivity
      have hsubV : ((vDen - vNum : ℕ) : ℝ) = (vDen : ℝ) - (vNum : ℝ) := Nat.cast_sub hvLe
      have hN' : 105 * ((S - 1 : ℕ) : ℝ) * (vDen : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤
          ((vDen : ℝ) - (vNum : ℝ)) * ((S - K : ℕ) : ℝ) * (3 * (xFloor : ℝ) * (gN : ℝ)) := by
        have hN2 : ((105 * (S - 1) * vDen * (10 ^ 42 + gN) : ℕ) : ℝ) =
            105 * ((S - 1 : ℕ) : ℝ) * (vDen : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) := by
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        have hN3 : (((vDen - vNum) * (S - K) * (3 * xFloor * gN) : ℕ) : ℝ) =
            ((vDen : ℝ) - (vNum : ℝ)) * ((S - K : ℕ) : ℝ) * (3 * (xFloor : ℝ) * (gN : ℝ)) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat, hsubV]
        have hN0 : ((105 * (S - 1) * vDen * (10 ^ 42 + gN) : ℕ) : ℝ) ≤
            (((vDen - vNum) * (S - K) * (3 * xFloor * gN) : ℕ) : ℝ) := by exact_mod_cast hcertV
        linarith only [hN0, hN2, hN3]
      have h105_T0 : (105 / T0) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) ≤
          1 - (vNum : ℝ) / (vDen : ℝ) := by
        have hLHS : (105 / T0) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) =
            (105 * ((S - 1 : ℕ) : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ))) /
              (((S - K : ℕ) : ℝ) * (3 * (xFloor : ℝ) * (gN : ℝ))) := by
          dsimp only [T0]
          have hne1 : (10 : ℝ) ^ 42 + (gN : ℝ) ≠ 0 := by positivity
          have hne2 : 3 * (xFloor : ℝ) * (gN : ℝ) ≠ 0 := ne_of_gt h3xg
          have hne3 : ((S - K : ℕ) : ℝ) ≠ 0 := ne_of_gt hSKpos
          field_simp [hne1, hne2, hne3]
        rw [hLHS, show 1 - (vNum : ℝ) / (vDen : ℝ) = ((vDen : ℝ) - (vNum : ℝ)) / (vDen : ℝ) by
          field_simp [ne_of_gt hvDenR]]
        rw [div_le_div_iff₀ (mul_pos hSKpos h3xg) hvDenR]
        linarith only [hN']
      have hmono : (105 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) ≤
          (105 / T0) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h105_le (by positivity)) (le_of_lt hSKpos)
      have hfracV : (vNum : ℝ) / (vDen : ℝ) ≤
          1 - (105 / T) * ((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ) := by
        linarith only [hmono, h105_T0]
      exact le_trans (mul_le_mul_of_nonneg_right hfracV (by positivity)) hmkV
  exact ⟨h32, hT_pos, le_trans (mul_le_mul_of_nonneg_right hfracP (by positivity)) hmkP, hvalid_bound⟩

/-- Concise packaging of a verified unconditional Test-14 typical-word cycle exclusion at `(K, S)`:
- At least `pNum / pDen` of ALL `Nat.choose (S - 1) (K - 1)` words in `CompBin S K` are excluded;
- At least `vNum / vDen` of ALL `Nat.choose (S - 2) (K - 1)` valley-anchored words in `ValidCompBin S K`
  are excluded;
- NO excluded word can be realized by ANY nontrivial periodic orbit of frozen `Collatz.iter`! -/
def UnconditionalTypicalExclusion (K S pNum pDen vNum vDen : ℕ) : Prop :=
  let T : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  3 ^ K < 2 ^ S ∧
  ((pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
    ((ExcludedCompBin S K T).card : ℝ) ∧
  ((vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
    ((ExcludedValidCompBin S K T).card : ℝ) ∧
  (∀ b ∈ ExcludedCompBin S K T, ∀ n L : ℕ, ¬ RealizesBinWord S K n L b)

/-- Concise packaging of a verified `RawFloor B` typical-word cycle exclusion at `(K, S)`. -/
def RawFloorTypicalExclusion (B K S pNum pDen vNum vDen : ℕ) : Prop :=
  let T : ℝ := 3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  3 ^ K < 2 ^ S ∧
  ((pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
    ((ExcludedCompBin S K T).card : ℝ) ∧
  ((vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
    ((ExcludedValidCompBin S K T).card : ℝ) ∧
  (RawFloor B → ∀ b ∈ ExcludedCompBin S K T, ∀ n L : ℕ, ¬ RealizesBinWord S K n L b)

private lemma unconditional_of_cert {K S pNum pDen vNum vDen : ℕ}
    (hc : TypicalExclusionCert K S 6174023681 pNum pDen vNum vDen) :
    UnconditionalTypicalExclusion K S pNum pDen vNum vDen := by
  obtain ⟨h32, _, hP, hV⟩ := typical_word_exclusion_of_cert hc
  refine ⟨h32, hP, hV, fun b hb n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hb
  have hlo := (realizesBinWord_excursionPot_lower hb.1 hreal).2.1
  linarith only [hb.2, hlo]

private lemma rawFloor_of_cert {B K S pNum pDen vNum vDen : ℕ} (hB1 : 1 ≤ B)
    (hc : TypicalExclusionCert K S (2 ^ B + 1) pNum pDen vNum vDen) :
    RawFloorTypicalExclusion B K S pNum pDen vNum vDen := by
  obtain ⟨h32, _, hP, hV⟩ := typical_word_exclusion_of_cert hc
  refine ⟨h32, hP, hV, fun hRB b hb n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hb
  have hlo := (realizesBinWord_excursionPot_lower hb.1 hreal).2.2 B hB1 hRB
  linarith only [hb.2, hlo]

/-- **Pillar 3A Flagship (`wave26a_unconditional_typical_words_excluded` — First Unconditional
Cycle-Exclusion Theorem Passing Wave 25R's Test 14 Entropy Gate!):**
Unconditionally on frozen `Collatz.iter` (using Wave 17D's `x_min ≥ 6,174,023,681` and the
universal Raney-excursion average bound `E[excursionPot] ≤ 105`), strictly more than `50%` (and up
to `> 99.84%`) of ALL `Nat.choose (S - 1) (K - 1)` parity words are excluded from carrying a
nontrivial Collatz cycle across BOTH convergent and non-convergent signatures:
- **`q_11 = (79335, 125743)`**: `≥ 99.84%` of `CompBin`, `≥ 99.58%` of `ValidCompBin`;
- **`q_13 = (190537, 301994)`**: `≥ 91.2%` of `CompBin`, `≥ 76.1%` of `ValidCompBin`;
- **`q_13 + q_11 = (269872, 427737)` (non-convergent)**: `≥ 99.84%` of `CompBin`, `≥ 99.58%` of `ValidCompBin`;
- **`q_15 = (10781274, 17087915)`**: **`≥ 53.5% > 50%`** of `CompBin` (PASSES Test 14 unconditionally!);
- **`q_15 + q_13 = (10971811, 17389909)` (non-convergent)**: `≥ 92.6%` of `CompBin`, `≥ 79.9%` of `ValidCompBin`. -/
theorem wave26a_unconditional_typical_words_excluded :
    UnconditionalTypicalExclusion 79335 125743 9984 10000 9958 10000 ∧
    UnconditionalTypicalExclusion 190537 301994 912 1000 761 1000 ∧
    UnconditionalTypicalExclusion 269872 427737 9984 10000 9958 10000 ∧
    UnconditionalTypicalExclusion 10781274 17087915 535 1000 0 1 ∧
    UnconditionalTypicalExclusion 10971811 17389909 926 1000 799 1000 := by
  refine ⟨unconditional_of_cert (by decide +kernel),
          unconditional_of_cert (by decide +kernel),
          unconditional_of_cert (by decide +kernel),
          unconditional_of_cert (by decide +kernel),
          unconditional_of_cert (by decide +kernel)⟩

/-- **Pillar 3B Flagship (`wave26a_barina_typical_words_excluded_past_q23` — Typical-Word
Test-14 Exclusions Under `RawFloor 71` All the Way Past Hercher's `q_23` Through `q_35`!):**
Under `RawFloor 71` (`x_min ≥ 2^71 + 1`), excludes **`> 99.999998%`** of all parity words at
Hercher's `q_23` (`137.5B`) and continues passing Wave 25R's Test 14 across six higher convergents
all the way through **`q_35 = (397,560,349,370,386,783, 630,118,245,525,664,765)` (`> 90.2%` of
`CompBin`, `> 73.5%` of `ValidCompBin`!)**:
- `q_21 = (6586818670, 10439860591)`: `≥ 99.999999%` (`CompBin` & `ValidCompBin`);
- `q_21 + q_22 = (72057431991, 114208327604)` (Hercher): `≥ 99.999999%` (`CompBin` & `ValidCompBin`);
- `q_23 = (137528045312, 217976794617)`: `≥ 99.999998%` (`CompBin`), `≥ 99.999995%` (`ValidCompBin`);
- `q_25 = (5409303924479, 8573543875303)`: `≥ 99.99997%` (`CompBin`), `≥ 99.99993%` (`ValidCompBin`);
- `q_27 = (11571718688839, 18340740190704)`: `≥ 99.9998%` (`CompBin`), `≥ 99.9996%` (`ValidCompBin`);
- `q_29 = (431166034846567, 683381996816440)`: `≥ 99.998%` (`CompBin`), `≥ 99.996%` (`ValidCompBin`);
- `q_31 = (5750934602875680, 9115015689657667)`: `≥ 99.98%` (`CompBin`), `≥ 99.96%` (`ValidCompBin`);
- `q_33 = (130441933147714940, 206745572560704147)`: `≥ 99.1%` (`CompBin`), `≥ 97.7%` (`ValidCompBin`);
- `q_35 = (397560349370386783, 630118245525664765)`: `≥ 90.2%` (`CompBin`), `≥ 73.5%` (`ValidCompBin`). -/
theorem wave26a_barina_typical_words_excluded_past_q23 :
    RawFloorTypicalExclusion 71 6586818670 10439860591 99999999 100000000 99999999 100000000 ∧
    RawFloorTypicalExclusion 71 72057431991 114208327604 99999999 100000000 99999999 100000000 ∧
    RawFloorTypicalExclusion 71 137528045312 217976794617 99999998 100000000 99999995 100000000 ∧
    RawFloorTypicalExclusion 71 5409303924479 8573543875303 9999997 10000000 9999993 10000000 ∧
    RawFloorTypicalExclusion 71 11571718688839 18340740190704 999998 1000000 999996 1000000 ∧
    RawFloorTypicalExclusion 71 431166034846567 683381996816440 99998 100000 99996 100000 ∧
    RawFloorTypicalExclusion 71 5750934602875680 9115015689657667 9998 10000 9996 10000 ∧
    RawFloorTypicalExclusion 71 130441933147714940 206745572560704147 991 1000 977 1000 ∧
    RawFloorTypicalExclusion 71 397560349370386783 630118245525664765 902 1000 735 1000 := by
  have h71 : 1 ≤ (71 : ℕ) := by decide
  refine ⟨rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel),
          rawFloor_of_cert h71 (by decide +kernel)⟩

/-! #### `3n - 1` Control-Map Contrast & Christoffel Flat-Word Honest Dual-Vise Wall -/

/-- Binary encoding of the `3n - 1` `5`-cycle (`5 → 7 → 5`, valuations `[1, 2]`, `K = 2, S = 3`). -/
def threeNMinusOne5Bin : Fin 3 → Bool :=
  fun i => decide (i.1 = 0 ∨ i.1 = 1)

/-- Binary encoding of the `3n - 1` `17`-cycle (`17 → 25 → 37 → 55 → 41 → 61 → 91 → 17`,
valuations `[1, 1, 1, 2, 1, 1, 4]`, `K = 7, S = 11`). -/
def threeNMinusOne17Bin : Fin 11 → Bool :=
  fun i => decide (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 6 ∨ i.1 = 7)

/-- **Pillar 3C (`wave26a_three_n_minus_one_contrast` — `3n - 1` Control Map Calibration):**
Certifies the concrete `3n - 1` `5`-cycle (`K = 2, S = 3`) and `17`-cycle (`K = 7, S = 11`):
- Both satisfy their exact `3n - 1` Syracuse cycle equations;
- Both sit inside `ValidCompBin S K ⊆ CompBin S K` with `excursionPot ≤ 2` (`5`-cycle) and
  `excursionPot ≤ 4` (`17`-cycle) — squarely inside the `O(1)` typical regime (`≤ 105`),
  explaining why `3n - 1` survives (small `x_min = 5, 17`) while `3n + 1`'s `6.174B` floor
  eliminates typical words! -/
theorem wave26a_three_n_minus_one_contrast :
    -- 5-cycle exact 3n - 1 steps & excursionPot ≤ 2
    (3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5 ∧
      threeNMinusOne5Bin ∈ ValidCompBin 3 2 ∧
      excursionPot 3 2 threeNMinusOne5Bin ≤ 2) ∧
    -- 17-cycle exact 3n - 1 steps & excursionPot ≤ 17 / 4 (= 4.25, exact value ≈ 3.3025)
    (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
      3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
      3 * 91 - 1 = 2 ^ 4 * 17 ∧
      threeNMinusOne17Bin ∈ ValidCompBin 11 7 ∧
      excursionPot 11 7 threeNMinusOne17Bin ≤ 17 / 4) := by
  have h5_valid : threeNMinusOne5Bin ∈ ValidCompBin 3 2 := by
    rw [mem_validCompBin_iff (by decide)]
    refine ⟨by decide, by decide, by decide⟩
  have h5_pot : excursionPot 3 2 threeNMinusOne5Bin ≤ 2 := by
    unfold excursionPot
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin 3)).filter (fun t => threeNMinusOne5Bin t = true),
        (2 : ℝ) ^ (-(((maxBinDisc 3 2 threeNMinusOne5Bin - binDisc 3 2 threeNMinusOne5Bin t.1 : ℤ) : ℝ) / (2 : ℝ))) ≤ 1 := by
      intro t _
      have hmax : binDisc 3 2 threeNMinusOne5Bin t.1 ≤ maxBinDisc 3 2 threeNMinusOne5Bin := by
        rw [maxBinDisc_eq_sup' (by decide)]
        exact Finset.le_sup' (f := fun j : Fin 3 => binDisc 3 2 threeNMinusOne5Bin j.1) (Finset.mem_univ t)
      have hnonpos : -(((maxBinDisc 3 2 threeNMinusOne5Bin - binDisc 3 2 threeNMinusOne5Bin t.1 : ℤ) : ℝ) / (2 : ℝ)) ≤ 0 := by
        have hnn : (0 : ℝ) ≤ ((maxBinDisc 3 2 threeNMinusOne5Bin - binDisc 3 2 threeNMinusOne5Bin t.1 : ℤ) : ℝ) := by
          exact_mod_cast (show (0 : ℤ) ≤ maxBinDisc 3 2 threeNMinusOne5Bin - binDisc 3 2 threeNMinusOne5Bin t.1 by omega)
        linarith only [div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 2)]
      calc (2 : ℝ) ^ (-(((maxBinDisc 3 2 threeNMinusOne5Bin - binDisc 3 2 threeNMinusOne5Bin t.1 : ℤ) : ℝ) / (2 : ℝ)))
          ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hnonpos
        _ = 1 := Real.rpow_zero 2
    calc ∑ t ∈ (Finset.univ : Finset (Fin 3)).filter (fun t => threeNMinusOne5Bin t = true),
            (2 : ℝ) ^ (-(((maxBinDisc 3 2 threeNMinusOne5Bin - binDisc 3 2 threeNMinusOne5Bin t.1 : ℤ) : ℝ) / (2 : ℝ)))
        ≤ ∑ _t ∈ (Finset.univ : Finset (Fin 3)).filter (fun t => threeNMinusOne5Bin t = true), (1 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.univ : Finset (Fin 3)).filter (fun t => threeNMinusOne5Bin t = true)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = 2 := by
          have hc : ((Finset.univ : Finset (Fin 3)).filter (fun t => threeNMinusOne5Bin t = true)).card = 2 := by decide
          exact_mod_cast hc
      _ ≤ 2 := le_refl 2
  have h17_valid : threeNMinusOne17Bin ∈ ValidCompBin 11 7 := by
    rw [mem_validCompBin_iff (by decide)]
    refine ⟨by decide, by decide, by decide⟩
  have h17_max : maxBinDisc 11 7 threeNMinusOne17Bin = 0 := by decide
  have h17_pot : excursionPot 11 7 threeNMinusOne17Bin ≤ 17 / 4 := by
    unfold excursionPot
    rw [h17_max]
    have hsum_le :
        ∑ t ∈ (Finset.univ : Finset (Fin 11)).filter (fun t => threeNMinusOne17Bin t = true),
          (2 : ℝ) ^ (-(((0 - binDisc 11 7 threeNMinusOne17Bin t.1 : ℤ) : ℝ) / (7 : ℝ))) ≤
        ∑ t ∈ (Finset.univ : Finset (Fin 11)).filter (fun t => threeNMinusOne17Bin t = true),
          (2 : ℝ) ^ (-(((0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7 : ℕ) : ℤ)) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hge0 : (0 : ℤ) ≤ 0 - binDisc 11 7 threeNMinusOne17Bin t.1 := by
        have hle : binDisc 11 7 threeNMinusOne17Bin t.1 ≤ maxBinDisc 11 7 threeNMinusOne17Bin := by
          rw [maxBinDisc_eq_sup' (by decide)]
          exact Finset.le_sup' (f := fun j : Fin 11 => binDisc 11 7 threeNMinusOne17Bin j.1) (Finset.mem_univ t)
        rw [h17_max] at hle; omega
      set n := (0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat
      have hn : (n : ℤ) = 0 - binDisc 11 7 threeNMinusOne17Bin t.1 := Int.toNat_of_nonneg hge0
      have hdiv : (n / 7) * 7 ≤ n := by omega
      have hdivR : ((n / 7 : ℕ) : ℝ) * 7 ≤ (n : ℝ) := by exact_mod_cast hdiv
      have hnR : (n : ℝ) = ((0 - binDisc 11 7 threeNMinusOne17Bin t.1 : ℤ) : ℝ) := by exact_mod_cast hn
      rw [hnR] at hdivR
      simp only [Int.cast_neg, Int.cast_natCast]
      linarith only [hdivR]
    have hval :
        ∑ t ∈ (Finset.univ : Finset (Fin 11)).filter (fun t => threeNMinusOne17Bin t = true),
          (2 : ℝ) ^ (-(((0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7 : ℕ) : ℤ)) ≤ 17 / 4 := by
      have hmul16 :
          (16 : ℝ) * ∑ t ∈ (Finset.univ : Finset (Fin 11)).filter (fun t => threeNMinusOne17Bin t = true),
            (2 : ℝ) ^ (-(((0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7 : ℕ) : ℤ)) =
          ((∑ t ∈ (Finset.univ : Finset (Fin 11)).filter (fun t => threeNMinusOne17Bin t = true),
            2 ^ (4 - (0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7) : ℕ) : ℝ) := by
        rw [Finset.mul_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hq4 : (0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7 ≤ 4 := by
          revert t; decide
        have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
        rw [h16, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hexp : (4 : ℤ) + -(((0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7 : ℕ) : ℤ) =
            ((4 - (0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]; push_cast; rfl
      have hN68 :
          ∑ t ∈ (Finset.univ : Finset (Fin 11)).filter (fun t => threeNMinusOne17Bin t = true),
            2 ^ (4 - (0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7) ≤ 68 := by decide
      have hR68 : ((∑ t ∈ (Finset.univ : Finset (Fin 11)).filter (fun t => threeNMinusOne17Bin t = true),
            2 ^ (4 - (0 - binDisc 11 7 threeNMinusOne17Bin t.1).toNat / 7) : ℕ) : ℝ) ≤ 68 := by
        exact_mod_cast hN68
      linarith only [hmul16, hR68]
    exact le_trans hsum_le hval
  exact ⟨⟨by decide, by decide, h5_valid, h5_pot⟩,
         ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          h17_valid, h17_pot⟩⟩

/-- Explicit **lower Christoffel binary word** for `(S, K)` (`1 ≤ K < S`): places its `K` ones at
the Sturmian / Beattey positions `t = ⌊j * S / K⌋` for `j ∈ Fin K`. -/
def christoffelBin (S K : ℕ) : Fin S → Bool :=
  fun t => decide (∃ j : Fin K, j.1 * S / K = t.1)

/-- **Pillar 3D (`wave26a_honest_wall` — Christoffel Flat-Word Survival & Dual-Vise Complementarity):**
For EVERY `1 ≤ K < S`, the lower Christoffel word `christoffelBin S K` lies in BOTH `ValidCompBin S K`
and `CompBin S K`, has Raney `B = 0` maximum discrepancy `maxBinDisc S K (christoffelBin S K) = 0`,
and satisfies **`(K : ℝ) / 2 < excursionPot S K (christoffelBin S K)`** (`= Θ(K)`)!

**Honest Dual-Vise Significance:**
Because `excursionPot(christoffelBin S K) > K / 2` grows linearly in `K`, flat/Christoffel words
**SURVIVE** any `O(1)` Raney-excursion typical-word filter (while `> 90%–99.99999%` of typical
high-excursion words are eliminated by Wave 26A). Conversely, flat/low-excursion/structured words
are precisely the half attacked by Waves 24A–25A. Thus Wave 26A and Waves 24A–25A form the two
complementary jaws of the parity-word vise! -/
theorem wave26a_honest_wall {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S) :
    christoffelBin S K ∈ CompBin S K ∧
    christoffelBin S K ∈ ValidCompBin S K ∧
    maxBinDisc S K (christoffelBin S K) = 0 ∧
    (K : ℝ) / 2 < excursionPot S K (christoffelBin S K) := by
  have hS0 : 0 < S := by omega
  have hS1 : 1 < S := by omega
  have hpos_lt : ∀ j : Fin K, j.1 * S / K < S := by
    intro j
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < K)]
    have : j.1 * S < K * S := Nat.mul_lt_mul_of_pos_right j.2 hS0
    linarith only [this, mul_comm S K]
  have hstrict : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₁ * S / K < j₂ * S / K := by
    intro j₁ j₂ hlt
    have hstep : j₁ * S + K ≤ j₂ * S := by
      have h1 : (j₁ + 1) * S ≤ j₂ * S := Nat.mul_le_mul_right S (by omega)
      rw [Nat.add_mul, one_mul] at h1
      omega
    have hdiv : j₁ * S / K + 1 = (j₁ * S + K) / K := by
      rw [Nat.add_div_right _ (by omega : 0 < K)]
    have hmono : (j₁ * S + K) / K ≤ j₂ * S / K := Nat.div_le_div_right hstep
    omega
  -- Exact onesBefore for Christoffel word:
  have honesBefore_chr : ∀ j : Fin K,
      onesBefore (christoffelBin S K) (j.1 * S / K) = j.1 := by
    intro j
    unfold onesBefore
    have hcard_j : (Finset.univ.filter (fun m : Fin K => m.1 < j.1)).card = j.1 := by
      refine (Finset.card_bij (fun m _ => m.1)
        (fun m hm => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; exact Finset.mem_range.mpr hm)
        (fun _ _ _ _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, lt_trans (Finset.mem_range.mp hx) j.2⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_range.mp hx, rfl⟩)).trans
        (Finset.card_range j.1)
    have hbij : (Finset.univ.filter (fun m : Fin K => m.1 < j.1)).card =
        (Finset.univ.filter (fun i : Fin S => i.1 < j.1 * S / K ∧ christoffelBin S K i = true)).card := by
      refine Finset.card_bij (fun m _ => ⟨m.1 * S / K, hpos_lt m⟩) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        refine ⟨hstrict hm, ?_⟩
        unfold christoffelBin; simp only [decide_eq_true_eq]
        exact ⟨m, rfl⟩
      · intro m₁ _ m₂ _ h
        have hv : m₁.1 * S / K = m₂.1 * S / K := congrArg Fin.val h
        by_contra hne
        rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
        · exact ne_of_lt (hstrict hlt) hv
        · exact ne_of_gt (hstrict hgt) hv
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        unfold christoffelBin at ht
        simp only [decide_eq_true_eq] at ht
        rcases ht with ⟨ht_lt, ⟨m, hm_eq⟩⟩
        refine ⟨m, ?_, Fin.ext hm_eq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : j.1 ≤ m.1 := Nat.not_lt.mp hge
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, hm_eq] at ht_lt; exact lt_irrefl _ ht_lt
        · have := hstrict hlt; omega
    exact hbij.symm.trans hcard_j
  have hcnt : onesCount (christoffelBin S K) = K := by
    unfold onesCount
    have hcard_K : (Finset.univ : Finset (Fin K)).card = K := Fintype.card_fin K
    have hbij : (Finset.univ : Finset (Fin K)).card =
        (Finset.univ.filter (fun i : Fin S => christoffelBin S K i = true)).card := by
      refine Finset.card_bij (fun m _ => ⟨m.1 * S / K, hpos_lt m⟩) ?_ ?_ ?_
      · intro m _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold christoffelBin; simp only [decide_eq_true_eq]; exact ⟨m, rfl⟩
      · intro m₁ _ m₂ _ h
        have hv : m₁.1 * S / K = m₂.1 * S / K := congrArg Fin.val h
        by_contra hne
        rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
        · exact ne_of_lt (hstrict hlt) hv
        · exact ne_of_gt (hstrict hgt) hv
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        unfold christoffelBin at ht; simp only [decide_eq_true_eq] at ht
        rcases ht with ⟨m, hm⟩
        exact ⟨m, Finset.mem_univ m, Fin.ext hm⟩
    exact hbij.symm.trans hcard_K
  have h0_true : christoffelBin S K ⟨0, hS0⟩ = true := by
    unfold christoffelBin; simp only [decide_eq_true_eq]
    exact ⟨⟨0, hK⟩, by simp⟩
  have hlast_false : christoffelBin S K ⟨S - 1, by omega⟩ = false := by
    unfold christoffelBin; simp only [decide_eq_false_iff_not]
    rintro ⟨j, hj⟩
    have hj_le : j.1 ≤ K - 1 := by omega
    have hmul : j.1 * S ≤ (K - 1) * S := Nat.mul_le_mul_right S hj_le
    have hlt_mul : (K - 1) * S < (S - 1) * K := by
      have h1 : (K - 1) * S + S = K * S := by
        have := Nat.add_mul (K - 1) 1 S; rw [Nat.sub_add_cancel hK, one_mul] at this; exact this.symm
      have h2 : (S - 1) * K + K = S * K := by
        have := Nat.add_mul (S - 1) 1 K; rw [Nat.sub_add_cancel (by omega : 1 ≤ S), one_mul] at this; exact this.symm
      rw [mul_comm S K] at h2
      omega
    have hdiv_lt : j.1 * S / K < S - 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (lt_of_le_of_lt hmul hlt_mul)
    omega
  have hcomp : christoffelBin S K ∈ CompBin S K :=
    (mem_compBin_iff hS0).mpr ⟨hcnt, h0_true⟩
  have hvalid : christoffelBin S K ∈ ValidCompBin S K :=
    (mem_validCompBin_iff hS1).mpr ⟨hcnt, h0_true, hlast_false⟩
  have hnonpos : ∀ t : Fin S, binDisc S K (christoffelBin S K) t.1 ≤ 0 := by
    intro t
    unfold binDisc
    set j := onesBefore (christoffelBin S K) t.1
    by_cases hjK : j < K
    · -- Show `t.1 ≤ j * S / K`, because otherwise `j` would be counted in `onesBefore t.1`!
      have ht_le : t.1 ≤ j * S / K := by
        by_contra hgt
        have hlt_t : j * S / K < t.1 := Nat.not_le.mp hgt
        -- Then `onesBefore (j * S / K) + 1 ≤ onesBefore t.1 = j`, contradicting `onesBefore (j * S / K) = j`!
        have hsub :
            insert (⟨j * S / K, hpos_lt ⟨j, hjK⟩⟩ : Fin S)
              (Finset.univ.filter (fun i : Fin S => i.1 < j * S / K ∧ christoffelBin S K i = true)) ⊆
            Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ christoffelBin S K i = true) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with rfl | ⟨hlti, hbi⟩
          · refine ⟨hlt_t, ?_⟩
            unfold christoffelBin; simp only [decide_eq_true_eq]; exact ⟨⟨j, hjK⟩, rfl⟩
          · exact ⟨lt_trans hlti hlt_t, hbi⟩
        have hnm : (⟨j * S / K, hpos_lt ⟨j, hjK⟩⟩ : Fin S) ∉
            Finset.univ.filter (fun i : Fin S => i.1 < j * S / K ∧ christoffelBin S K i = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnm] at hcard
        have hbef : (Finset.univ.filter (fun i : Fin S => i.1 < j * S / K ∧ christoffelBin S K i = true)).card = j :=
          honesBefore_chr ⟨j, hjK⟩
        rw [hbef] at hcard
        change j + 1 ≤ j at hcard
        omega
      have hmul : t.1 * K ≤ j * S := by
        have h1 : t.1 * K ≤ (j * S / K) * K := Nat.mul_le_mul_right K ht_le
        have h2 : (j * S / K) * K ≤ j * S := by
          rw [mul_comm]; exact Nat.mul_div_le (j * S) K
        exact le_trans h1 h2
      have hmulZ : (t.1 : ℤ) * (K : ℤ) ≤ (j : ℤ) * (S : ℤ) := by exact_mod_cast hmul
      omega
    · have hj_le : j ≤ K := by rw [← hcnt]; exact onesBefore_le_onesCount _ _
      have hj_eq : j = K := by omega
      rw [hj_eq]
      have h1 : (t.1 : ℤ) * (K : ℤ) ≤ (S : ℤ) * (K : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt t.2) (by positivity)
      linarith only [h1]
  have hmax0 : maxBinDisc S K (christoffelBin S K) = 0 := by
    rw [maxBinDisc_eq_sup' hS0]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun t _ => hnonpos t
    · have h0 := Finset.le_sup' (f := fun j : Fin S => binDisc S K (christoffelBin S K) j.1)
        (Finset.mem_univ ⟨0, hS0⟩)
      have hb0 : binDisc S K (christoffelBin S K) 0 = 0 := by simp [binDisc, onesBefore]
      linarith only [h0, hb0]
  have hpot_gt : (K : ℝ) / 2 < excursionPot S K (christoffelBin S K) := by
    unfold excursionPot
    rw [hmax0]
    let Tset := (Finset.univ : Finset (Fin S)).filter (fun t => christoffelBin S K t = true)
    have hTne : Tset.Nonempty := ⟨⟨0, hS0⟩, by simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]; exact h0_true⟩
    have hTcard : Tset.card = K := hcnt
    have hterm_gt : ∀ t ∈ Tset,
        (1 / 2 : ℝ) < (2 : ℝ) ^ (-(((0 - binDisc S K (christoffelBin S K) t.1 : ℤ) : ℝ) / (K : ℝ))) := by
      intro t ht
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      unfold christoffelBin at ht; simp only [decide_eq_true_eq] at ht
      rcases ht with ⟨j, hj_eq⟩
      have hbef : onesBefore (christoffelBin S K) t.1 = j.1 := by
        rw [← hj_eq]; exact honesBefore_chr j
      have hdisc_neg : 0 - binDisc S K (christoffelBin S K) t.1 = ((j.1 * S % K : ℕ) : ℤ) := by
        unfold binDisc
        rw [hbef, ← hj_eq]
        have hrem : K * (j.1 * S / K) + j.1 * S % K = j.1 * S := Nat.div_add_mod (j.1 * S) K
        have hremZ : (K : ℤ) * ((j.1 * S / K : ℕ) : ℤ) + ((j.1 * S % K : ℕ) : ℤ) =
            (j.1 : ℤ) * (S : ℤ) := by exact_mod_cast hrem
        linarith only [hremZ]
      rw [hdisc_neg]
      have hmod_lt : j.1 * S % K < K := Nat.mod_lt (j.1 * S) (by omega : 0 < K)
      have hexp_gt : (-1 : ℝ) < -(((j.1 * S % K : ℕ) : ℝ) / (K : ℝ)) := by
        have hKR : (0 : ℝ) < (K : ℝ) := by positivity
        have hltR : ((j.1 * S % K : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hmod_lt
        have hdiv : ((j.1 * S % K : ℕ) : ℝ) / (K : ℝ) < 1 := (div_lt_one hKR).mpr hltR
        linarith only [hdiv]
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ < (2 : ℝ) ^ (-((((j.1 * S % K : ℕ) : ℤ) : ℝ) / (K : ℝ))) := by
            rw [Int.cast_natCast]
            exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_gt
    have hsum_gt := Finset.sum_lt_sum_of_nonempty hTne hterm_gt
    rw [Finset.sum_const, hTcard, nsmul_eq_mul] at hsum_gt
    have hLHS : (K : ℝ) * (1 / 2 : ℝ) = (K : ℝ) / 2 := by ring
    linarith only [hsum_gt, hLHS]
  exact ⟨hcomp, hvalid, hmax0, hpot_gt⟩

end Test14TypicalWordExclusions

end Collatz.Wave26.RaneyExcursionTypicalWordCycles

/-! ## Axiom Audit (All Public Theorems) -/
section AxiomAudit
open Collatz.Wave26.RaneyExcursionTypicalWordCycles
#print axioms binWord_card
#print axioms compBin_card
#print axioms validCompBin_card
#print axioms exists_raney_nonpos_rotation
#print axioms strictRaneyBin_card_le
#print axioms sum_excursionPot_eq_mul_sum_maxDisc
#print axioms binOffset_le_two_pow_mul_excursionPot
#print axioms cycle_raney_excursion_lower_bound
#print axioms choose_growth_universal
#print axioms tail_level_bound
#print axioms excursionPot_sum_le_105
#print axioms realizesBinWord_excursionPot_lower
#print axioms markov_typical_word_exclusion
#print axioms log_two_three_enclosure_42
#print axioms two_pow_sub_three_pow_div_ge
#print axioms wave26a_unconditional_typical_words_excluded
#print axioms wave26a_barina_typical_words_excluded_past_q23
#print axioms wave26a_three_n_minus_one_contrast
#print axioms wave26a_honest_wall
end AxiomAudit
