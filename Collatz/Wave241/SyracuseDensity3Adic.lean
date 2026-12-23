import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Theory.ValuationsAndOrders
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Module 1: Discrete 3-Adic Syracuse Density `h_m`, Exact Transport Kernel,
# Lemma 2.1 (`L¹ → L∞` Smoothing), and Lemma 2.2 (`rbo^{1/2}` Tightness)

Fully kernel-verified with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical

/-! ## Section 1: Positive-Valuation Words, `wordSum`, `wordC`, `wordRbo`, `wordWeight` -/

/-- Sum of positive valuations `S(u) = ∑_{i=0}^{d-1} (u i + 1)` for `u : Fin d → ℕ`. -/
def wordSum {d : ℕ} (u : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, (u i + 1)

/-- Suffix valuation sum `e_i(u) = ∑_{j > i} (u j + 1) = S(u) - S_{i+1}(u)`. -/
def suffixSum {d : ℕ} (u : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), (u j + 1)

/-- Prefix valuation sum `S_{i+1}(u) = ∑_{j ≤ i} (u j + 1)`. -/
def prefixSum {d : ℕ} (u : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≤ i), (u j + 1)

/-- Integer Syracuse numerator `C(u) = ∑_{i=0}^{d-1} 3^i * 2^{S(u) - S_{i+1}(u)}`. -/
def wordC {d : ℕ} (u : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, 3 ^ i.val * 2 ^ suffixSum u i

/-- Real backward offset `rbo(u) = C(u) / 2^{S(u)} = ∑_{i=0}^{d-1} 3^i / 2^{S_{i+1}(u)}`. -/
noncomputable def wordRbo {d : ℕ} (u : Fin d → ℕ) : ℝ :=
  (wordC u : ℝ) * ((2 : ℝ)⁻¹ ^ wordSum u)

/-- Geometric(1/2) weight of a single coordinate `a : ℕ` (representing valuation `a + 1 ≥ 1`). -/
noncomputable def geomWeight (a : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (a + 1)

/-- Product Geometric(1/2)^d weight `2^{-S(u)}` of a word `u : Fin d → ℕ`. -/
noncomputable def wordWeight {d : ℕ} (u : Fin d → ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ wordSum u

/-- Prefix of a concatenated word `w : Fin (d + m) → ℕ`. -/
def wordPrefix (d m : ℕ) (w : Fin (d + m) → ℕ) : Fin d → ℕ :=
  fun i => w (Fin.castAdd m i)

/-- Suffix of a concatenated word `w : Fin (d + m) → ℕ`. -/
def wordSuffix (d m : ℕ) (w : Fin (d + m) → ℕ) : Fin m → ℕ :=
  fun j => w (Fin.natAdd d j)

/-- Concatenation equivalence `(Fin d → ℕ) × (Fin m → ℕ) ≃ (Fin (d + m) → ℕ)`. -/
def wordAppendEquiv (d m : ℕ) : (Fin d → ℕ) × (Fin m → ℕ) ≃ (Fin (d + m) → ℕ) where
  toFun p := Fin.append p.1 p.2
  invFun w := (wordPrefix d m w, wordSuffix d m w)
  left_inv p := by
    ext i
    · simp [wordPrefix, Fin.append_left]
    · simp [wordSuffix, Fin.append_right]
  right_inv w := by
    ext k
    refine Fin.addCases ?_ ?_ k
    · intro i; simp [wordPrefix, Fin.append_left]
    · intro j; simp [wordSuffix, Fin.append_right]

/-- `Fin.snoc` equivalence `(Fin d → ℕ) × ℕ ≃ (Fin (d + 1) → ℕ)`. -/
def wordSnocEquiv (d : ℕ) : (Fin d → ℕ) × ℕ ≃ (Fin (d + 1) → ℕ) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last d))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv w := by
    simp [Fin.snoc_init_self]

theorem geomWeight_nonneg (a : ℕ) : 0 ≤ geomWeight a := by
  unfold geomWeight; positivity

theorem wordWeight_nonneg {d : ℕ} (u : Fin d → ℕ) : 0 ≤ wordWeight u := by
  unfold wordWeight; positivity

theorem wordWeight_pos {d : ℕ} (u : Fin d → ℕ) : 0 < wordWeight u := by
  unfold wordWeight; positivity

theorem wordRbo_nonneg {d : ℕ} (u : Fin d → ℕ) : 0 ≤ wordRbo u := by
  unfold wordRbo; positivity

theorem wordSum_ge_len {d : ℕ} (u : Fin d → ℕ) : d ≤ wordSum u := by
  unfold wordSum
  calc d = ∑ _i : Fin d, 1 := by simp
    _ ≤ ∑ i : Fin d, (u i + 1) := Finset.sum_le_sum (fun i _ => by omega)

theorem prefixSum_add_suffixSum {d : ℕ} (u : Fin d → ℕ) (i : Fin d) :
    prefixSum u i + suffixSum u i = wordSum u := by
  unfold prefixSum suffixSum wordSum
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin d => j ≤ i))
      (Finset.univ.filter (fun j : Fin d => i < j)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; exact not_lt_of_ge h1 h2
  have hunion : Finset.univ.filter (fun j : Fin d => j ≤ i) ∪
      Finset.univ.filter (fun j : Fin d => i < j) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt j i
  rw [← Finset.sum_union hdisj, hunion]

theorem wordRbo_eq_sum {d : ℕ} (u : Fin d → ℕ) :
    wordRbo u = ∑ i : Fin d, (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum u i := by
  unfold wordRbo wordC
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [← prefixSum_add_suffixSum u i, pow_add, mul_assoc]
  congr 1
  rw [mul_left_comm, ← mul_pow]
  norm_num

theorem wordSum_zero (u : Fin 0 → ℕ) : wordSum u = 0 := by
  simp [wordSum]

theorem wordC_zero (u : Fin 0 → ℕ) : wordC u = 0 := by
  simp [wordC]

theorem wordSum_cons {d : ℕ} (a : ℕ) (u : Fin d → ℕ) :
    wordSum (Fin.cons a u) = (a + 1) + wordSum u := by
  simp [wordSum, Fin.sum_univ_succ]

theorem wordWeight_cons {d : ℕ} (a : ℕ) (u : Fin d → ℕ) :
    wordWeight (Fin.cons a u) = geomWeight a * wordWeight u := by
  simp [wordWeight, geomWeight, wordSum_cons, pow_add]

theorem suffixSum_cons_zero {d : ℕ} (a : ℕ) (u : Fin d → ℕ) :
    suffixSum (Fin.cons a u) 0 = wordSum u := by
  unfold suffixSum wordSum
  have h0 : ¬ ((0 : Fin (d + 1)) < 0) := lt_irrefl _
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj : (0 : Fin (d + 1)) < j.succ := Fin.succ_pos j
  simp [hj]

theorem suffixSum_cons_succ {d : ℕ} (a : ℕ) (u : Fin d → ℕ) (i : Fin d) :
    suffixSum (Fin.cons a u) i.succ = suffixSum u i := by
  unfold suffixSum
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  have h0 : ¬ (i.succ < 0) := Fin.not_lt_zero _
  simp only [h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Fin.succ_lt_succ_iff]

theorem wordC_cons {d : ℕ} (a : ℕ) (u : Fin d → ℕ) :
    wordC (Fin.cons a u) = 2 ^ wordSum u + 3 * wordC u := by
  unfold wordC
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, suffixSum_cons_zero, Fin.val_succ,
    suffixSum_cons_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pow_succ']; ring

theorem wordSum_snoc {d : ℕ} (u : Fin d → ℕ) (a : ℕ) :
    wordSum (Fin.snoc u a) = wordSum u + (a + 1) := by
  simp [wordSum, Fin.sum_univ_castSucc]

theorem wordWeight_snoc {d : ℕ} (u : Fin d → ℕ) (a : ℕ) :
    wordWeight (Fin.snoc u a) = wordWeight u * geomWeight a := by
  simp [wordWeight, geomWeight, wordSum_snoc, pow_add]

theorem suffixSum_snoc_last {d : ℕ} (u : Fin d → ℕ) (a : ℕ) :
    suffixSum (Fin.snoc u a) (Fin.last d) = 0 := by
  unfold suffixSum
  have hempty : Finset.univ.filter (fun j : Fin (d + 1) => Fin.last d < j) = ∅ := by
    ext j; simp [Fin.le_last]
  rw [hempty, Finset.sum_empty]

theorem suffixSum_snoc_castSucc {d : ℕ} (u : Fin d → ℕ) (a : ℕ) (i : Fin d) :
    suffixSum (Fin.snoc u a) i.castSucc = suffixSum u i + (a + 1) := by
  unfold suffixSum
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_last, ↓reduceIte, Fin.snoc_last]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc]

theorem wordC_snoc {d : ℕ} (u : Fin d → ℕ) (a : ℕ) :
    wordC (Fin.snoc u a) = 2 ^ (a + 1) * wordC u + 3 ^ d := by
  unfold wordC
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, suffixSum_snoc_castSucc, Fin.val_last, suffixSum_snoc_last,
    pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pow_add]; ring

theorem wordSum_append {d m : ℕ} (u : Fin d → ℕ) (v : Fin m → ℕ) :
    wordSum (Fin.append u v) = wordSum u + wordSum v := by
  unfold wordSum
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem wordWeight_append {d m : ℕ} (u : Fin d → ℕ) (v : Fin m → ℕ) :
    wordWeight (Fin.append u v) = wordWeight u * wordWeight v := by
  simp [wordWeight, wordSum_append, pow_add]

theorem suffixSum_append_left {d m : ℕ} (u : Fin d → ℕ) (v : Fin m → ℕ) (i : Fin d) :
    suffixSum (Fin.append u v) (Fin.castAdd m i) = suffixSum u i + wordSum v := by
  unfold suffixSum wordSum
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hlt : Fin.castAdd m i < Fin.castAdd m j ↔ i < j := by
      simp only [Fin.lt_def, Fin.val_castAdd]
    simp only [hlt, Fin.append_left]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hlt : Fin.castAdd m i < Fin.natAdd d j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp only [hlt, ↓reduceIte, Fin.append_right]

theorem suffixSum_append_right {d m : ℕ} (u : Fin d → ℕ) (v : Fin m → ℕ) (j : Fin m) :
    suffixSum (Fin.append u v) (Fin.natAdd d j) = suffixSum v j := by
  unfold suffixSum
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  have hleft : ∑ i : Fin d, (if Fin.natAdd d j < Fin.castAdd m i then Fin.append u v (Fin.castAdd m i) + 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hnlt : ¬ (Fin.natAdd d j < Fin.castAdd m i) := by
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
    simp only [hnlt, ↓reduceIte]
  rw [hleft, zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hlt : Fin.natAdd d j < Fin.natAdd d k ↔ j < k := by
    simp only [Fin.lt_def, Fin.val_natAdd]
    omega
  simp only [hlt, Fin.append_right]

theorem wordC_append {d m : ℕ} (u : Fin d → ℕ) (v : Fin m → ℕ) :
    wordC (Fin.append u v) = 2 ^ wordSum v * wordC u + 3 ^ d * wordC v := by
  unfold wordC
  rw [Fin.sum_univ_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.val_castAdd, suffixSum_append_left, pow_add]; ring
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Fin.val_natAdd, suffixSum_append_right, pow_add]; ring

theorem wordRbo_append {d m : ℕ} (u : Fin d → ℕ) (v : Fin m → ℕ) :
    wordRbo (Fin.append u v) = wordRbo u + ((3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ wordSum u) * wordRbo v := by
  unfold wordRbo
  rw [wordC_append, wordSum_append, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, pow_add]
  have hcancel : (2 : ℝ) ^ wordSum v * (2 : ℝ)⁻¹ ^ wordSum v = 1 := by
    rw [← mul_pow]; norm_num
  calc ((2 : ℝ) ^ wordSum v * (wordC u : ℝ) + (3 : ℝ) ^ d * (wordC v : ℝ)) *
        ((2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ)⁻¹ ^ wordSum v)
      = ((2 : ℝ) ^ wordSum v * (2 : ℝ)⁻¹ ^ wordSum v) * ((wordC u : ℝ) * (2 : ℝ)⁻¹ ^ wordSum u) +
        ((3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ wordSum u) * ((wordC v : ℝ) * (2 : ℝ)⁻¹ ^ wordSum v) := by ring
    _ = (wordC u : ℝ) * (2 : ℝ)⁻¹ ^ wordSum u +
        ((3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ wordSum u) * ((wordC v : ℝ) * (2 : ℝ)⁻¹ ^ wordSum v) := by
          rw [hcancel, one_mul]

/-! ## Section 2: `wordC` Parity, Mod-3 Nonvanishing, and Injectivity (`Lemma 2.1(1)`) -/

theorem wordC_odd {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℕ) : wordC u % 2 = 1 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [← Fin.snoc_init_self u, wordC_snoc]
  have h3 : 3 ^ d' % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h2 : 2 ^ (u (Fin.last d') + 1) % 2 = 0 := by rw [pow_succ]; omega
  rw [Nat.add_mod, Nat.mul_mod, h2, zero_mul, Nat.zero_mod, zero_add, h3]

theorem wordC_not_dvd_three {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℕ) : ¬ 3 ∣ wordC u := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [← Fin.cons_self_tail u, wordC_cons]
  intro h
  have h2 : 3 ∣ 2 ^ wordSum (Fin.tail u) := (Nat.dvd_add_left (Nat.dvd_mul_right 3 _)).mp h
  have hcop : Nat.Coprime 3 (2 ^ wordSum (Fin.tail u)) :=
    (by decide : Nat.Coprime 3 2).pow_right _
  have := hcop.eq_one_of_dvd h2
  omega

private theorem pow_two_mul_odd_inj {p q x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ p * x = 2 ^ q * y) : p = q ∧ x = y := by
  have hle : ∀ a b u v : ℕ, u % 2 = 1 → v % 2 = 1 → 2 ^ a * u = 2 ^ b * v → a ≤ b → a = b := by
    intro a b u v hu _ heq hab
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    have hpow : 2 ^ a * (2 ^ (b - a) * v) = 2 ^ a * u := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab, heq]
    have hcancel : 2 ^ (b - a) * v = u := Nat.eq_of_mul_eq_mul_left (by positivity) hpow
    have h2 : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
    have h2u : 2 ∣ u := hcancel ▸ dvd_mul_of_dvd_left h2 v
    omega
  have hpq : p = q := by
    rcases le_total p q with h1 | h2
    · exact hle p q x y hx hy h h1
    · exact (hle q p y x hy hx h.symm h2).symm
  subst hpq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

/-- Lemma 2.1(1): `(wordSum u, wordC u)` uniquely determines `u : Fin d → ℕ`. -/
theorem wordC_injective {d : ℕ} {u v : Fin d → ℕ}
    (hS : wordSum u = wordSum v) (hC : wordC u = wordC v) : u = v := by
  induction d with
  | zero => exact Subsingleton.elim u v
  | succ d ih =>
    cases d with
    | zero =>
      ext i
      fin_cases i
      simp only [wordSum, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hS
      exact Nat.succ.inj hS
    | succ d' =>
      rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v] at hS hC ⊢
      rw [wordSum_snoc, wordSum_snoc] at hS
      rw [wordC_snoc, wordC_snoc] at hC
      have hC' : 2 ^ (u (Fin.last (d' + 1)) + 1) * wordC (Fin.init u) =
          2 ^ (v (Fin.last (d' + 1)) + 1) * wordC (Fin.init v) := by omega
      have ⟨hp, hc⟩ := pow_two_mul_odd_inj
        (wordC_odd (by omega) (Fin.init u)) (wordC_odd (by omega) (Fin.init v)) hC'
      have hlast : u (Fin.last (d' + 1)) = v (Fin.last (d' + 1)) := by omega
      have hinitS : wordSum (Fin.init u) = wordSum (Fin.init v) := by omega
      have hinit : Fin.init u = Fin.init v := ih hinitS hc
      rw [hinit, hlast]

/-! ## Section 3: Summability, Normalization, and Exact MGF of `wordWeight` -/

private theorem summable_prod_mul {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

theorem summable_geomWeight_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun a : ℕ => geomWeight a * t ^ (a + 1)) := by
  have hrew : (fun a : ℕ => geomWeight a * t ^ (a + 1)) = fun a => (t / 2) * (t / 2) ^ a := by
    ext a; unfold geomWeight; rw [pow_succ', pow_succ']; ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _

theorem tsum_geomWeight_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    ∑' a : ℕ, geomWeight a * t ^ (a + 1) = t / (2 - t) := by
  have hrew : (fun a : ℕ => geomWeight a * t ^ (a + 1)) = fun a => (t / 2) * (t / 2) ^ a := by
    ext a; unfold geomWeight; rw [pow_succ', pow_succ']; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have hne : (2 : ℝ) - t ≠ 0 := by linarith
  field_simp

theorem summable_geomWeight : Summable geomWeight := by
  simpa using summable_geomWeight_mul_pow (t := 1) (by norm_num) (by norm_num)

theorem tsum_geomWeight : ∑' a : ℕ, geomWeight a = 1 := by
  have h := tsum_geomWeight_mul_pow (t := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem summable_wordWeight_mul_pow {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun u : Fin d → ℕ => wordWeight u * t ^ wordSum u) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) => ℕ))
    rw [← e.summable_iff]
    have hfun : ((fun u => wordWeight u * t ^ wordSum u) ∘ ⇑e) =
        fun p : ℕ × (Fin d → ℕ) =>
          (geomWeight p.1 * t ^ (p.1 + 1)) * (wordWeight p.2 * t ^ wordSum p.2) := by
      ext ⟨a, u⟩
      show wordWeight (Fin.cons a u) * t ^ wordSum (Fin.cons a u) = _
      rw [wordWeight_cons, wordSum_cons, pow_add]; ring
    rw [hfun]
    exact summable_prod_mul (fun a => geomWeight a * t ^ (a + 1)) (fun u => wordWeight u * t ^ wordSum u)
      (summable_geomWeight_mul_pow ht0 ht2) ih
      (fun a => mul_nonneg (geomWeight_nonneg a) (pow_nonneg ht0 _))
      (fun u => mul_nonneg (wordWeight_nonneg u) (pow_nonneg ht0 _))

/-- Exact MGF for `wordSum` under `Geom(1/2)^d`: `E[t^{S(u)}] = (t / (2 - t))^d` for `0 ≤ t < 2`. -/
theorem wordWeight_mgf {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    ∑' u : Fin d → ℕ, wordWeight u * t ^ wordSum u = (t / (2 - t)) ^ d := by
  induction d with
  | zero =>
    rw [tsum_fintype]
    simp [wordWeight, wordSum_zero]
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) => ℕ))
    rw [← e.tsum_eq]
    have hfun : (fun p : ℕ × (Fin d → ℕ) => wordWeight (e p) * t ^ wordSum (e p)) =
        fun p => (geomWeight p.1 * t ^ (p.1 + 1)) * (wordWeight p.2 * t ^ wordSum p.2) := by
      ext ⟨a, u⟩
      show wordWeight (Fin.cons a u) * t ^ wordSum (Fin.cons a u) = _
      rw [wordWeight_cons, wordSum_cons, pow_add]; ring
    have hprod : Summable (fun p : ℕ × (Fin d → ℕ) =>
        (geomWeight p.1 * t ^ (p.1 + 1)) * (wordWeight p.2 * t ^ wordSum p.2)) :=
      summable_prod_mul (fun a => geomWeight a * t ^ (a + 1)) (fun u => wordWeight u * t ^ wordSum u)
        (summable_geomWeight_mul_pow ht0 ht2)
        (summable_wordWeight_mul_pow ht0 ht2)
        (fun a => mul_nonneg (geomWeight_nonneg a) (pow_nonneg ht0 _))
        (fun u => mul_nonneg (wordWeight_nonneg u) (pow_nonneg ht0 _))
    rw [hfun, ← (summable_geomWeight_mul_pow ht0 ht2).tsum_mul_tsum
      (summable_wordWeight_mul_pow ht0 ht2) hprod]
    rw [tsum_geomWeight_mul_pow ht0 ht2, ih, pow_succ']

theorem summable_wordWeight (d : ℕ) : Summable (wordWeight (d := d)) := by
  simpa using summable_wordWeight_mul_pow (d := d) (t := 1) (by norm_num) (by norm_num)

theorem tsum_wordWeight (d : ℕ) : ∑' u : Fin d → ℕ, wordWeight u = 1 := by
  have h := wordWeight_mgf (d := d) (t := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem summable_wordWeight_ite (d : ℕ) (P : (Fin d → ℕ) → Prop) [DecidablePred P] :
    Summable (fun u : Fin d → ℕ => if P u then wordWeight u else 0) :=
  Summable.of_nonneg_of_le
    (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
    (fun u => by split_ifs; exact le_rfl; exact wordWeight_nonneg u)
    (summable_wordWeight d)

/-! ## Section 4: 3-Adic Syracuse Map `wordY`, Density `h_m`, Martingale, and Positive Kernel -/

theorem three_pow_eq_zero_zmod (m : ℕ) : (3 : ZMod (3 ^ m)) ^ m = 0 := by
  calc (3 : ZMod (3 ^ m)) ^ m
      = ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by push_cast; rfl
    _ = 0 := ZMod.natCast_self (3 ^ m)

/-- Inverse of `2` modulo `3^m` via `Collatz.Theory.syrInvTwo`. -/
theorem two_mul_syrInvTwo_zmod (m : ℕ) :
    (2 : ZMod (3 ^ m)) * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) = 1 := by
  have ho : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; simp
  have hnat : 2 * Collatz.Theory.syrInvTwo m = 3 ^ m + 1 := by
    unfold Collatz.Theory.syrInvTwo; omega
  have hcast := congrArg (fun k : ℕ => (k : ZMod (3 ^ m))) hnat
  push_cast at hcast
  rw [three_pow_eq_zero_zmod, zero_add] at hcast
  exact hcast

theorem pow_two_mul_pow_syrInvTwo_zmod (m k : ℕ) :
    (2 : ZMod (3 ^ m)) ^ k * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ k = 1 := by
  rw [← mul_pow, two_mul_syrInvTwo_zmod, one_pow]

/-- Exact level-`m` 3-adic Syracuse residue `Y_m(u) = C(u) * 2^{-S(u)} mod 3^m`. -/
def wordY (m : ℕ) (u : Fin m → ℕ) : ZMod (3 ^ m) :=
  (wordC u : ZMod (3 ^ m)) * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ wordSum u

theorem wordY_eq_iff (m : ℕ) (u : Fin m → ℕ) (x : ZMod (3 ^ m)) :
    wordY m u = x ↔ (wordC u : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m)) ^ wordSum u * x := by
  constructor
  · intro h
    rw [← h, wordY]
    calc (wordC u : ZMod (3 ^ m))
        = (wordC u : ZMod (3 ^ m)) * 1 := (mul_one _).symm
      _ = (wordC u : ZMod (3 ^ m)) *
            ((2 : ZMod (3 ^ m)) ^ wordSum u * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ wordSum u) := by
            rw [pow_two_mul_pow_syrInvTwo_zmod]
      _ = (2 : ZMod (3 ^ m)) ^ wordSum u *
            ((wordC u : ZMod (3 ^ m)) * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ wordSum u) := by ring
  · intro h
    unfold wordY
    rw [h]
    calc (2 : ZMod (3 ^ m)) ^ wordSum u * x *
            (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ wordSum u
        = ((2 : ZMod (3 ^ m)) ^ wordSum u *
            (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ wordSum u) * x := by ring
      _ = 1 * x := by rw [pow_two_mul_pow_syrInvTwo_zmod]
      _ = x := one_mul x

/-- Tao's level-`m` 3-adic Syracuse density `h_m(y) = 3^m P(Y_m(u) = y)`. -/
noncomputable def h_m (m : ℕ) (y : ZMod (3 ^ m)) : ℝ :=
  (3 : ℝ) ^ m * ∑' u : Fin m → ℕ, if wordY m u = y then wordWeight u else 0

/-- Restricted density `h_{d+m}^G(x) = 3^{d+m} P(u ∈ G, Y_{d+m}(u ++ v) = x)`. -/
noncomputable def h_res (d m : ℕ) (G : (Fin d → ℕ) → Prop) (x : ZMod (3 ^ (d + m))) : ℝ :=
  (3 : ℝ) ^ (d + m) * ∑' w : Fin (d + m) → ℕ,
    if G (wordPrefix d m w) ∧ wordY (d + m) w = x then wordWeight w else 0

/-- Transport congruence `C(u) + 3^d * z₀ ≡ 2^{S(u)} * x (mod 3^{d+m})`. -/
def transportHits (d m : ℕ) (x : ZMod (3 ^ (d + m))) (z₀ : ZMod (3 ^ m)) (u : Fin d → ℕ) : Prop :=
  (wordC u : ZMod (3 ^ (d + m))) + (3 : ZMod (3 ^ (d + m))) ^ d * (z₀.val : ZMod (3 ^ (d + m))) =
    (2 : ZMod (3 ^ (d + m))) ^ wordSum u * x

/-- Transport kernel `W_{d,m}^G(x → z₀) = 3^d ∑_{u ∈ G, transportHits} 2^{-S(u)}`. -/
noncomputable def W_kernel (d m : ℕ) (G : (Fin d → ℕ) → Prop)
    (x : ZMod (3 ^ (d + m))) (z₀ : ZMod (3 ^ m)) : ℝ :=
  (3 : ℝ) ^ d * ∑' u : Fin d → ℕ,
    if G u ∧ transportHits d m x z₀ u then wordWeight u else 0

/-- L¹ oscillation seminorm `‖h_n - h_m‖_{L¹(ℤ₃)} = 3⁻ⁿ ∑_{a : ZMod (3^n)} |h_n(a) - h_m(a mod 3^m)|`. -/
noncomputable def oscL1 (m n : ℕ) : ℝ :=
  ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)|

/-- Tao (2022), *Forum of Mathematics, Pi* 10, e12, Proposition 1.14 (exponent `A = 3`):
for all `1 ≤ m ≤ n`, `‖h_n - h_m‖_{L¹(ℤ₃)} ≤ C / m³`. -/
def TaoProp114 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n → oscL1 m n ≤ C / (m : ℝ) ^ 3

theorem h_m_nonneg (m : ℕ) (y : ZMod (3 ^ m)) : 0 ≤ h_m m y := by
  unfold h_m
  refine mul_nonneg (by positivity) (tsum_nonneg (fun u => ?_))
  split_ifs; exact wordWeight_nonneg u; exact le_rfl

theorem h_res_nonneg (d m : ℕ) (G : (Fin d → ℕ) → Prop) (x : ZMod (3 ^ (d + m))) :
    0 ≤ h_res d m G x := by
  unfold h_res
  refine mul_nonneg (by positivity) (tsum_nonneg (fun w => ?_))
  split_ifs; exact wordWeight_nonneg w; exact le_rfl

theorem h_res_le_h_m (d m : ℕ) (G : (Fin d → ℕ) → Prop) (x : ZMod (3 ^ (d + m))) :
    h_res d m G x ≤ h_m (d + m) x := by
  unfold h_res h_m
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Summable.tsum_le_tsum (fun w => ?_)
    (summable_wordWeight_ite _ _) (summable_wordWeight_ite _ _)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 h1.2
  · exact wordWeight_nonneg w
  · exact le_rfl

theorem W_kernel_nonneg (d m : ℕ) (G : (Fin d → ℕ) → Prop)
    (x : ZMod (3 ^ (d + m))) (z₀ : ZMod (3 ^ m)) : 0 ≤ W_kernel d m G x z₀ := by
  unfold W_kernel
  refine mul_nonneg (by positivity) (tsum_nonneg (fun u => ?_))
  split_ifs; exact wordWeight_nonneg u; exact le_rfl

theorem h_m_zero_mod_three {m : ℕ} (hm : 1 ≤ m) {y : ZMod (3 ^ m)} (h3 : 3 ∣ y.val) :
    h_m m y = 0 := by
  unfold h_m
  have hzero : ∀ u : Fin m → ℕ, wordY m u ≠ y := by
    intro u heq
    rw [wordY_eq_iff] at heq
    have hdvd3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    let f : ZMod (3 ^ m) →+* ZMod 3 := ZMod.castHom hdvd3 (ZMod 3)
    have hmap := congrArg f heq
    simp only [map_natCast, map_mul, map_pow, map_ofNat] at hmap
    have hy0 : f y = 0 := by
      have : (y.val : ZMod (3 ^ m)) = y := ZMod.natCast_zmod_val y
      rw [← this, map_natCast, ZMod.natCast_eq_zero_iff]
      exact h3
    rw [hy0, mul_zero] at hmap
    exact wordC_not_dvd_three hm u ((ZMod.natCast_eq_zero_iff (wordC u) 3).mp hmap)
  have hfn : (fun u : Fin m → ℕ => if wordY m u = y then wordWeight u else 0) = fun _ => 0 := by
    ext u; exact ite_eq_right (hzero u)
  rw [hfn, tsum_zero, mul_zero]

theorem h_res_zero_mod_three {d m : ℕ} (hdm : 1 ≤ d + m) (G : (Fin d → ℕ) → Prop)
    {x : ZMod (3 ^ (d + m))} (h3 : 3 ∣ x.val) : h_res d m G x = 0 :=
  le_antisymm ((h_res_le_h_m d m G x).trans (h_m_zero_mod_three hdm h3).le) (h_res_nonneg d m G x)

theorem h_m_sum_eq (m : ℕ) :
    ∑ y : ZMod (3 ^ m), h_m m y = (3 : ℝ) ^ m := by
  unfold h_m
  rw [← Finset.mul_sum]
  have hswap : (∑ y : ZMod (3 ^ m), ∑' u : Fin m → ℕ, if wordY m u = y then wordWeight u else 0) =
      ∑' u : Fin m → ℕ, ∑ y : ZMod (3 ^ m), if wordY m u = y then wordWeight u else 0 :=
    (Summable.tsum_finsetSum (f := fun y u => if wordY m u = y then wordWeight u else 0)
      (fun y _ => summable_wordWeight_ite m _)).symm
  rw [hswap]
  have hpart : ∀ u : Fin m → ℕ,
      (∑ y : ZMod (3 ^ m), if wordY m u = y then wordWeight u else 0) = wordWeight u := by
    intro u; simp
  simp_rw [hpart]
  rw [tsum_wordWeight, mul_one]

theorem h_res_sum_eq (d m : ℕ) (G : (Fin d → ℕ) → Prop) :
    ((3 : ℝ) ^ (d + m))⁻¹ * ∑ x : ZMod (3 ^ (d + m)), h_res d m G x =
      ∑' u : Fin d → ℕ, if G u then wordWeight u else 0 := by
  unfold h_res
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hswap : (∑ x : ZMod (3 ^ (d + m)), ∑' w : Fin (d + m) → ℕ,
        if G (wordPrefix d m w) ∧ wordY (d + m) w = x then wordWeight w else 0) =
      ∑' w : Fin (d + m) → ℕ, ∑ x : ZMod (3 ^ (d + m)),
        if G (wordPrefix d m w) ∧ wordY (d + m) w = x then wordWeight w else 0 :=
    (Summable.tsum_finsetSum
      (f := fun x w => if G (wordPrefix d m w) ∧ wordY (d + m) w = x then wordWeight w else 0)
      (fun x _ => summable_wordWeight_ite (d + m) _)).symm
  rw [hswap]
  have hpart : ∀ w : Fin (d + m) → ℕ,
      (∑ x : ZMod (3 ^ (d + m)), if G (wordPrefix d m w) ∧ wordY (d + m) w = x then wordWeight w else 0) =
        if G (wordPrefix d m w) then wordWeight w else 0 := by
    intro w
    by_cases hG : G (wordPrefix d m w) <;> simp [hG]
  simp_rw [hpart]
  rw [← (wordAppendEquiv d m).tsum_eq]
  have hfun : (fun p : (Fin d → ℕ) × (Fin m → ℕ) =>
        if G (wordPrefix d m (wordAppendEquiv d m p)) then wordWeight (wordAppendEquiv d m p) else 0) =
      fun p => (if G p.1 then wordWeight p.1 else 0) * wordWeight p.2 := by
    ext ⟨u, v⟩
    change (if G (wordPrefix d m (Fin.append u v)) then wordWeight (Fin.append u v) else 0) = _
    have hpre : wordPrefix d m (Fin.append u v) = u := by
      ext i; simp [wordPrefix, Fin.append_left]
    rw [hpre, wordWeight_append]
    split_ifs <;> ring
  have hprod := summable_prod_mul (fun u => if G u then wordWeight u else 0) (wordWeight (d := m))
    (summable_wordWeight_ite d G) (summable_wordWeight m)
    (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
    wordWeight_nonneg
  rw [hfun, ← (summable_wordWeight_ite d G).tsum_mul_tsum (summable_wordWeight m) hprod,
    tsum_wordWeight, mul_one]

/-- Projection homomorphism `ZMod (3^n) →+* ZMod (3^m)` for `m ≤ n`. -/
def proj3 {m n : ℕ} (h : m ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ m))

theorem proj3_eq_cast {m n : ℕ} (h : m ≤ n) (x : ZMod (3 ^ n)) :
    proj3 h x = ZMod.cast x := by
  unfold proj3
  exact ZMod.castHom_apply x

theorem cast_wordY_snoc (m : ℕ) (u : Fin m → ℕ) (a : ℕ) :
    (ZMod.cast (wordY (m + 1) (Fin.snoc u a)) : ZMod (3 ^ m)) = wordY m u := by
  rw [← proj3_eq_cast (Nat.le_succ m)]
  symm
  rw [wordY_eq_iff]
  have h1 : (wordC (Fin.snoc u a) : ZMod (3 ^ (m + 1))) =
      (2 : ZMod (3 ^ (m + 1))) ^ wordSum (Fin.snoc u a) * wordY (m + 1) (Fin.snoc u a) :=
    (wordY_eq_iff (m + 1) (Fin.snoc u a) _).mp rfl
  have h2 := congrArg (proj3 (Nat.le_succ m)) h1
  simp only [map_natCast, map_mul, map_pow, map_ofNat] at h2
  rw [wordC_snoc, wordSum_snoc] at h2
  push_cast at h2
  rw [three_pow_eq_zero_zmod, add_zero, pow_add (2 : ZMod (3 ^ m)) (wordSum u) (a + 1)] at h2
  have h3 := congrArg (fun z => (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ (a + 1) * z) h2
  have hc : (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ (a + 1) * (2 : ZMod (3 ^ m)) ^ (a + 1) = 1 := by
    rw [mul_comm, pow_two_mul_pow_syrInvTwo_zmod]
  calc (wordC u : ZMod (3 ^ m))
      = ((Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ (a + 1) * (2 : ZMod (3 ^ m)) ^ (a + 1)) *
          (wordC u : ZMod (3 ^ m)) := by rw [hc, one_mul]
    _ = (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ (a + 1) *
          ((2 : ZMod (3 ^ m)) ^ (a + 1) * (wordC u : ZMod (3 ^ m))) := by ring
    _ = (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ (a + 1) *
          ((2 : ZMod (3 ^ m)) ^ wordSum u * (2 : ZMod (3 ^ m)) ^ (a + 1) *
            proj3 (Nat.le_succ m) (wordY (m + 1) (Fin.snoc u a))) := h3
    _ = ((Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ (a + 1) * (2 : ZMod (3 ^ m)) ^ (a + 1)) *
          ((2 : ZMod (3 ^ m)) ^ wordSum u * proj3 (Nat.le_succ m) (wordY (m + 1) (Fin.snoc u a))) := by ring
    _ = (2 : ZMod (3 ^ m)) ^ wordSum u * proj3 (Nat.le_succ m) (wordY (m + 1) (Fin.snoc u a)) := by
          rw [hc, one_mul]

/-- Exact 3-adic martingale law: average over fibers of `proj3 : ZMod (3^{m+1}) → ZMod (3^m)`. -/
theorem h_m_martingale_fiber (m : ℕ) (y : ZMod (3 ^ m)) :
    (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y),
      h_m (m + 1) x) / 3 = h_m m y := by
  unfold h_m
  rw [← Finset.mul_sum]
  have hswap : (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y),
        ∑' w : Fin (m + 1) → ℕ, if wordY (m + 1) w = x then wordWeight w else 0) =
      ∑' w : Fin (m + 1) → ℕ,
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y),
          if wordY (m + 1) w = x then wordWeight w else 0 :=
    (Summable.tsum_finsetSum
      (f := fun x w => if wordY (m + 1) w = x then wordWeight w else 0)
      (fun x _ => summable_wordWeight_ite (m + 1) _)).symm
  rw [hswap]
  have hpart : ∀ w : Fin (m + 1) → ℕ,
      (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y),
        if wordY (m + 1) w = x then wordWeight w else 0) =
      if (ZMod.cast (wordY (m + 1) w) : ZMod (3 ^ m)) = y then wordWeight w else 0 := by
    intro w
    by_cases h : (ZMod.cast (wordY (m + 1) w) : ZMod (3 ^ m)) = y
    · rw [ite_eq_left h, Finset.sum_eq_single (wordY (m + 1) w)]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hxy : (ZMod.cast x : ZMod (3 ^ m)) = y := (Finset.mem_filter.mp hx).2
      have hne : wordY (m + 1) w ≠ x := fun heq => h (heq ▸ hxy)
      simp [hne]
  simp_rw [hpart]
  rw [← (wordSnocEquiv m).tsum_eq]
  have hfun : (fun p : (Fin m → ℕ) × ℕ =>
      if (ZMod.cast (wordY (m + 1) (wordSnocEquiv m p)) : ZMod (3 ^ m)) = y then
        wordWeight (wordSnocEquiv m p) else 0) =
      fun p => (if wordY m p.1 = y then wordWeight p.1 else 0) * geomWeight p.2 := by
    ext ⟨u, a⟩
    change (if (ZMod.cast (wordY (m + 1) (Fin.snoc u a)) : ZMod (3 ^ m)) = y then
      wordWeight (Fin.snoc u a) else 0) = _
    rw [cast_wordY_snoc, wordWeight_snoc]
    split_ifs <;> ring
  have hprod := summable_prod_mul (fun u => if wordY m u = y then wordWeight u else 0) geomWeight
    (summable_wordWeight_ite m (fun u => wordY m u = y)) summable_geomWeight
    (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
    geomWeight_nonneg
  rw [hfun, ← (summable_wordWeight_ite m (fun u => wordY m u = y)).tsum_mul_tsum summable_geomWeight hprod,
    tsum_geomWeight, mul_one, pow_succ]
  ring

/-- Explicit 3-term 3-adic martingale law:
`(h_{m+1}(y) + h_{m+1}(y + 3^m) + h_{m+1}(y + 2 * 3^m)) / 3 = h_m(y)`. -/
theorem h_m_martingale (m : ℕ) (y : ZMod (3 ^ m)) :
    (h_m (m + 1) (y.val : ZMod (3 ^ (m + 1))) +
     h_m (m + 1) ((y.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
     h_m (m + 1) ((y.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) / 3 = h_m m y := by
  have hlt : y.val < 3 ^ m := ZMod.val_lt y
  have h3m : 0 < 3 ^ m := by positivity
  have hfib : Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => (ZMod.cast x : ZMod (3 ^ m)) = y) =
      {(y.val : ZMod (3 ^ (m + 1))),
       ((y.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))),
       ((y.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hval : x.val % 3 ^ m = y.val := by
        have hc : (x.val : ZMod (3 ^ m)) = y := by
          rw [← proj3_eq_cast (Nat.le_succ m), ← ZMod.natCast_zmod_val x, map_natCast] at hx
          exact hx
        have := congrArg ZMod.val hc
        rwa [ZMod.val_natCast] at this
      have hxlt : x.val < 3 ^ m * 3 := by
        have h1 : x.val < 3 ^ (m + 1) := ZMod.val_lt x
        have h2 : 3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
        omega
      have hdiv : x.val / 3 ^ m < 3 := Nat.div_lt_of_lt_mul (by linarith)
      have hrec : x.val = y.val + (x.val / 3 ^ m) * 3 ^ m := by
        have hdm := Nat.mod_add_div x.val (3 ^ m)
        rw [hval] at hdm
        linarith
      have hxeq : x = (x.val : ZMod (3 ^ (m + 1))) := (ZMod.natCast_zmod_val x).symm
      interval_cases q : x.val / 3 ^ m
      · left; rw [hxeq, hrec]; simp
      · right; left; rw [hxeq, hrec]; simp
      · right; right; rw [hxeq, hrec]
    · rintro (rfl | rfl | rfl)
      · rw [← proj3_eq_cast (Nat.le_succ m), map_natCast, ZMod.natCast_zmod_val]
      · rw [← proj3_eq_cast (Nat.le_succ m), map_natCast]
        push_cast; rw [three_pow_eq_zero_zmod, add_zero, ZMod.natCast_zmod_val]
      · rw [← proj3_eq_cast (Nat.le_succ m), map_natCast]
        push_cast; rw [three_pow_eq_zero_zmod, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
  have hne01 : (y.val : ZMod (3 ^ (m + 1))) ≠ ((y.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hne02 : (y.val : ZMod (3 ^ (m + 1))) ≠ ((y.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hne12 : ((y.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) ≠
      ((y.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [← h_m_martingale_fiber m y, hfib]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne12), Finset.sum_singleton]
  ring

/-- Multi-step martingale lower bound: if `h_n(x) ≥ c` on every lift of `y` (`m ≤ n`), then `h_m(y) ≥ c`. -/
theorem h_m_ge_of_lifts {m n : ℕ} (hmn : m ≤ n) {y : ZMod (3 ^ m)} {c : ℝ}
    (hlift : ∀ x : ZMod (3 ^ n), (ZMod.cast x : ZMod (3 ^ m)) = y → c ≤ h_m n x) :
    c ≤ h_m m y := by
  induction n, hmn using Nat.le_induction generalizing y with
  | base =>
    exact hlift y (by simp [ZMod.cast_id])
  | succ n hmn ih =>
    apply ih
    intro x hx
    rw [← h_m_martingale n x]
    have hx' : (x.val : ZMod (3 ^ m)) = y := by
      rw [← proj3_eq_cast hmn, ← ZMod.natCast_zmod_val x, map_natCast] at hx
      exact hx
    have h3 : (3 : ZMod (3 ^ m)) ^ n = 0 := by
      have : ((3 ^ n : ℕ) : ZMod (3 ^ m)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 3 hmn)
      simpa using this
    have h0 : c ≤ h_m (n + 1) (x.val : ZMod (3 ^ (n + 1))) := by
      apply hlift
      rw [← proj3_eq_cast (Nat.le_succ_of_le hmn), map_natCast, hx']
    have h1 : c ≤ h_m (n + 1) ((x.val + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
      apply hlift
      rw [← proj3_eq_cast (Nat.le_succ_of_le hmn), map_natCast]
      push_cast; rw [h3, add_zero, hx']
    have h2 : c ≤ h_m (n + 1) ((x.val + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
      apply hlift
      rw [← proj3_eq_cast (Nat.le_succ_of_le hmn), map_natCast]
      push_cast; rw [h3, mul_zero, add_zero, hx']
    linarith

/-- Positive single-step kernel lower bound:
for `m ≥ 1`, `k ≥ 1`, and `(2^k * y.val) % 3 = 1`,
`h_m m y ≥ 3 * 2⁻ᵏ * h_m (m - 1) ((2^k * y.val - 1) / 3)`. -/
theorem h_m_positive_kernel_lower {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (y : ZMod (3 ^ m)) (hmod : (2 ^ k * y.val) % 3 = 1) :
    3 * (2 : ℝ)⁻¹ ^ k * h_m (m - 1) (((2 ^ k * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1))) ≤
      h_m m y := by
  cases m with
  | zero => omega
  | succ m' =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [Nat.add_sub_cancel]
      set z : ZMod (3 ^ m') := (((2 ^ (k' + 1) * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m'))
      have h3z : 1 + 3 * ((2 ^ (k' + 1) * y.val - 1) / 3) = 2 ^ (k' + 1) * y.val := by omega
      have hstep : ∀ v : Fin m' → ℕ,
          wordY m' v = z → wordY (m' + 1) (Fin.cons k' v) = y := by
        intro v hv
        rw [wordY_eq_iff] at hv ⊢
        rw [wordC_cons, wordSum_cons]
        have hmod_nat : wordC v ≡ 2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3) [MOD 3 ^ m'] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa [z] using hv
        have hmod_mul3 : 3 * wordC v ≡ 3 * (2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3))
            [MOD 3 ^ (m' + 1)] := by
          simpa only [← pow_succ'] using Nat.ModEq.mul_left' 3 hmod_nat
        have hmod_add : 2 ^ wordSum v + 3 * wordC v ≡
            2 ^ wordSum v + 3 * (2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3)) [MOD 3 ^ (m' + 1)] :=
          Nat.ModEq.add_left _ hmod_mul3
        have hrhs_eq : 2 ^ wordSum v + 3 * (2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3)) =
            2 ^ (k' + 1 + wordSum v) * y.val := by
          calc 2 ^ wordSum v + 3 * (2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3))
              = 2 ^ wordSum v * (1 + 3 * ((2 ^ (k' + 1) * y.val - 1) / 3)) := by ring
            _ = 2 ^ wordSum v * (2 ^ (k' + 1) * y.val) := by rw [h3z]
            _ = 2 ^ (k' + 1 + wordSum v) * y.val := by rw [pow_add]; ring
        rw [hrhs_eq, ← ZMod.natCast_eq_natCast_iff] at hmod_add
        simpa [ZMod.natCast_zmod_val] using hmod_add
      unfold h_m
      let e := Fin.consEquiv (fun _ : Fin (m' + 1) => ℕ)
      rw [← e.tsum_eq]
      have hsum_all : Summable (fun p : ℕ × (Fin m' → ℕ) =>
          if wordY (m' + 1) (e p) = y then wordWeight (e p) else 0) :=
        (e.summable_iff).mpr (summable_wordWeight_ite (m' + 1) (fun u => wordY (m' + 1) u = y))
      have hsum_slice : Summable (fun p : ℕ × (Fin m' → ℕ) =>
          if p.1 = k' ∧ wordY m' p.2 = z then wordWeight (e p) else 0) := by
        refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hsum_all
        · split_ifs; exact wordWeight_nonneg _; exact le_rfl
        · split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have : e p = Fin.cons k' p.2 := by
              rcases p with ⟨a, v⟩
              have ha : a = k' := h1.1
              change Fin.cons (α := fun _ => ℕ) a v = Fin.cons (α := fun _ => ℕ) k' v
              rw [ha]
            exact h2 (this ▸ hstep p.2 h1.2)
          · exact wordWeight_nonneg _
          · exact le_rfl
      have hle : (∑' p : ℕ × (Fin m' → ℕ),
            if p.1 = k' ∧ wordY m' p.2 = z then wordWeight (e p) else 0) ≤
          (∑' p : ℕ × (Fin m' → ℕ),
            if wordY (m' + 1) (e p) = y then wordWeight (e p) else 0) := by
        refine Summable.tsum_le_tsum (fun p => ?_) hsum_slice hsum_all
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have : e p = Fin.cons k' p.2 := by
            rcases p with ⟨a, v⟩
            have ha : a = k' := h1.1
            change Fin.cons (α := fun _ => ℕ) a v = Fin.cons (α := fun _ => ℕ) k' v
            rw [ha]
          exact h2 (this ▸ hstep p.2 h1.2)
        · exact wordWeight_nonneg _
        · exact le_rfl
      have hslice_eq : (∑' p : ℕ × (Fin m' → ℕ),
            if p.1 = k' ∧ wordY m' p.2 = z then wordWeight (e p) else 0) =
          (2 : ℝ)⁻¹ ^ (k' + 1) * ∑' v : Fin m' → ℕ, if wordY m' v = z then wordWeight v else 0 := by
        have hfun : (fun p : ℕ × (Fin m' → ℕ) =>
              if p.1 = k' ∧ wordY m' p.2 = z then wordWeight (e p) else 0) =
            fun p => (if p.1 = k' then geomWeight p.1 else 0) *
              (if wordY m' p.2 = z then wordWeight p.2 else 0) := by
          ext ⟨a, v⟩
          change (if a = k' ∧ wordY m' v = z then wordWeight (Fin.cons a v) else 0) = _
          rw [wordWeight_cons]
          by_cases ha : a = k' <;> by_cases hv : wordY m' v = z <;> simp [ha, hv]
        have hs1 : Summable (fun a : ℕ => if a = k' then geomWeight a else 0) :=
          summable_of_ne_finset_zero (s := {k'}) (fun a ha => by simp at ha; simp [ha])
        have hs2 : Summable (fun v : Fin m' → ℕ => if wordY m' v = z then wordWeight v else 0) :=
          summable_wordWeight_ite m' (fun v => wordY m' v = z)
        have hprod := summable_prod_mul (fun a => if a = k' then geomWeight a else 0)
          (fun v => if wordY m' v = z then wordWeight v else 0) hs1 hs2
          (fun a => by split_ifs; exact geomWeight_nonneg a; exact le_rfl)
          (fun v => by split_ifs; exact wordWeight_nonneg v; exact le_rfl)
        rw [hfun, ← hs1.tsum_mul_tsum hs2 hprod]
        have h1 : (∑' a : ℕ, if a = k' then geomWeight a else 0) = (2 : ℝ)⁻¹ ^ (k' + 1) := by
          rw [tsum_ite_eq]; rfl
        rw [h1]
      calc 3 * (2 : ℝ)⁻¹ ^ (k' + 1) *
            ((3 : ℝ) ^ m' * ∑' v : Fin m' → ℕ, if wordY m' v = z then wordWeight v else 0)
          = (3 : ℝ) ^ (m' + 1) *
            ((2 : ℝ)⁻¹ ^ (k' + 1) * ∑' v : Fin m' → ℕ, if wordY m' v = z then wordWeight v else 0) := by
              rw [pow_succ']; ring
        _ = (3 : ℝ) ^ (m' + 1) * ∑' p : ℕ × (Fin m' → ℕ),
              if p.1 = k' ∧ wordY m' p.2 = z then wordWeight (e p) else 0 := by rw [hslice_eq]
        _ ≤ (3 : ℝ) ^ (m' + 1) * ∑' p : ℕ × (Fin m' → ℕ),
              if wordY (m' + 1) (e p) = y then wordWeight (e p) else 0 :=
            mul_le_mul_of_nonneg_left hle (by positivity)

/-! ## Section 5: Exact Transport Factorization & Telescoping Identities -/

theorem wordY_append_eq_iff (d m : ℕ) (u : Fin d → ℕ) (v : Fin m → ℕ)
    (x : ZMod (3 ^ (d + m))) :
    wordY (d + m) (Fin.append u v) = x ↔ transportHits d m x (wordY m v) u := by
  rw [wordY_eq_iff, wordC_append, wordSum_append]
  unfold transportHits
  have hlift : ((3 : ZMod (3 ^ (d + m))) ^ d * (wordC v : ZMod (3 ^ (d + m)))) =
      (2 : ZMod (3 ^ (d + m))) ^ wordSum v *
        ((3 : ZMod (3 ^ (d + m))) ^ d * ((wordY m v).val : ZMod (3 ^ (d + m)))) := by
    have hv : wordC v ≡ 2 ^ wordSum v * (wordY m v).val [MOD 3 ^ m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have := (wordY_eq_iff m v (wordY m v)).mp rfl
      simpa [ZMod.natCast_zmod_val] using this
    have hmul : 3 ^ d * wordC v ≡ 3 ^ d * (2 ^ wordSum v * (wordY m v).val) [MOD 3 ^ (d + m)] := by
      rw [pow_add]
      exact Nat.ModEq.mul_left' (3 ^ d) hv
    rw [← ZMod.natCast_eq_natCast_iff] at hmul
    push_cast at hmul
    rw [hmul]; ring
  push_cast
  rw [hlift, pow_add (2 : ZMod (3 ^ (d + m)))]
  constructor
  · intro h
    have h1 : (2 : ZMod (3 ^ (d + m))) ^ wordSum v *
        ((wordC u : ZMod (3 ^ (d + m))) +
          (3 : ZMod (3 ^ (d + m))) ^ d * ((wordY m v).val : ZMod (3 ^ (d + m)))) =
        (2 : ZMod (3 ^ (d + m))) ^ wordSum v * ((2 : ZMod (3 ^ (d + m))) ^ wordSum u * x) := by
      calc _ = (2 : ZMod (3 ^ (d + m))) ^ wordSum v * (wordC u : ZMod (3 ^ (d + m))) +
              (2 : ZMod (3 ^ (d + m))) ^ wordSum v *
                ((3 : ZMod (3 ^ (d + m))) ^ d * ((wordY m v).val : ZMod (3 ^ (d + m)))) := by ring
        _ = (2 : ZMod (3 ^ (d + m))) ^ wordSum u * (2 : ZMod (3 ^ (d + m))) ^ wordSum v * x := h
        _ = _ := by ring
    have h2 := congrArg (fun z =>
      (Collatz.Theory.syrInvTwo (d + m) : ZMod (3 ^ (d + m))) ^ wordSum v * z) h1
    have hc : (Collatz.Theory.syrInvTwo (d + m) : ZMod (3 ^ (d + m))) ^ wordSum v *
        (2 : ZMod (3 ^ (d + m))) ^ wordSum v = 1 := by
      rw [mul_comm, pow_two_mul_pow_syrInvTwo_zmod]
    simpa only [← mul_assoc, hc, one_mul] using h2
  · intro h
    calc (2 : ZMod (3 ^ (d + m))) ^ wordSum v * (wordC u : ZMod (3 ^ (d + m))) +
          (2 : ZMod (3 ^ (d + m))) ^ wordSum v *
            ((3 : ZMod (3 ^ (d + m))) ^ d * ((wordY m v).val : ZMod (3 ^ (d + m))))
        = (2 : ZMod (3 ^ (d + m))) ^ wordSum v *
            ((wordC u : ZMod (3 ^ (d + m))) +
              (3 : ZMod (3 ^ (d + m))) ^ d * ((wordY m v).val : ZMod (3 ^ (d + m)))) := by ring
      _ = (2 : ZMod (3 ^ (d + m))) ^ wordSum v *
            ((2 : ZMod (3 ^ (d + m))) ^ wordSum u * x) := by rw [h]
      _ = (2 : ZMod (3 ^ (d + m))) ^ wordSum u * (2 : ZMod (3 ^ (d + m))) ^ wordSum v * x := by ring

private theorem tsum_prod_split {α β ι : Type*} [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ)
    (hf : ∀ z, Summable (f z)) (hg : ∀ z, Summable (g z))
    (hf0 : ∀ z a, 0 ≤ f z a) (hg0 : ∀ z b, 0 ≤ g z b) :
    (∑' p : α × β, ∑ z : ι, f z p.1 * g z p.2) =
      ∑ z : ι, (∑' a : α, f z a) * (∑' b : β, g z b) := by
  have hsum : ∀ z : ι, Summable (fun p : α × β => f z p.1 * g z p.2) := fun z =>
    Summable.mul_of_nonneg (hf z) (hg z) (hf0 z) (hg0 z)
  rw [Summable.tsum_finsetSum (f := fun z (p : α × β) => f z p.1 * g z p.2) (fun z _ => hsum z)]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Summable.tsum_prod (hsum z)]
  simp_rw [tsum_mul_left, tsum_mul_right]

/-- Exact transport representation of `h_{d+m}^G(x)` via `W_kernel`. -/
theorem h_res_eq_sum_W_kernel (d m : ℕ) (G : (Fin d → ℕ) → Prop) (x : ZMod (3 ^ (d + m))) :
    h_res d m G x = ∑ z₀ : ZMod (3 ^ m), W_kernel d m G x z₀ * h_m m z₀ := by
  unfold h_res W_kernel h_m
  rw [← (wordAppendEquiv d m).tsum_eq]
  have hfun : (fun p : (Fin d → ℕ) × (Fin m → ℕ) =>
        if G (wordPrefix d m (wordAppendEquiv d m p)) ∧
           wordY (d + m) (wordAppendEquiv d m p) = x
        then wordWeight (wordAppendEquiv d m p) else 0) =
      fun p => ∑ z₀ : ZMod (3 ^ m),
        (if G p.1 ∧ transportHits d m x z₀ p.1 then wordWeight p.1 else 0) *
        (if wordY m p.2 = z₀ then wordWeight p.2 else 0) := by
    ext ⟨u, v⟩
    change (if G (wordPrefix d m (Fin.append u v)) ∧ wordY (d + m) (Fin.append u v) = x
      then wordWeight (Fin.append u v) else 0) = _
    have hpre : wordPrefix d m (Fin.append u v) = u := by
      ext i; simp [wordPrefix, Fin.append_left]
    rw [hpre, wordWeight_append, Finset.sum_eq_single (wordY m v)]
    · by_cases hG : G u
      · by_cases hH : transportHits d m x (wordY m v) u
        · have hY : wordY (d + m) (Fin.append u v) = x := (wordY_append_eq_iff d m u v x).mpr hH
          rw [ite_eq_left ⟨hG, hY⟩, ite_eq_left ⟨hG, hH⟩, ite_eq_left rfl]
        · have hY : ¬ (wordY (d + m) (Fin.append u v) = x) :=
            fun h => hH ((wordY_append_eq_iff d m u v x).mp h)
          rw [ite_eq_right (fun h => hY h.2), ite_eq_right (fun h => hH h.2), zero_mul]
      · rw [ite_eq_right (fun h => hG h.1), ite_eq_right (fun h => hG h.1), zero_mul]
    · intro z₀ _ hne
      rw [ite_eq_right hne.symm, mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
  rw [hfun, tsum_prod_split
    (fun z₀ u => if G u ∧ transportHits d m x z₀ u then wordWeight u else 0)
    (fun z₀ v => if wordY m v = z₀ then wordWeight v else 0)
    (fun z₀ => summable_wordWeight_ite d _)
    (fun z₀ => summable_wordWeight_ite m _)
    (fun z₀ u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
    (fun z₀ v => by split_ifs; exact wordWeight_nonneg v; exact le_rfl)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z₀ _ => ?_)
  rw [pow_add, mul_mul_mul_comm]

private theorem nat_modeq_cancel_mul_left {c m a b : ℕ} (hc : 0 < c)
    (h : c * a ≡ c * b [MOD c * m]) : a ≡ b [MOD m] := by
  rw [Nat.ModEq] at h ⊢
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left hc h

/-- Lifting `W_kernel` from fine modulus `3^{d+m₂}` to coarse modulus `3^{d+m₁}` (`m₁ ≤ m₂`). -/
theorem W_kernel_coarse_eq_sum_fiber {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (G : (Fin d → ℕ) → Prop)
    (x : ZMod (3 ^ (d + m₂))) (z₁ : ZMod (3 ^ m₁)) :
    W_kernel d m₁ G (ZMod.cast x) z₁ =
      ∑ z₂ ∈ Finset.univ.filter (fun z₂ : ZMod (3 ^ m₂) => (ZMod.cast z₂ : ZMod (3 ^ m₁)) = z₁),
        W_kernel d m₂ G x z₂ := by
  unfold W_kernel
  rw [← Finset.mul_sum]
  have hswap : (∑ z₂ ∈ Finset.univ.filter (fun z₂ : ZMod (3 ^ m₂) => (ZMod.cast z₂ : ZMod (3 ^ m₁)) = z₁),
        ∑' u : Fin d → ℕ, if G u ∧ transportHits d m₂ x z₂ u then wordWeight u else 0) =
      ∑' u : Fin d → ℕ,
        ∑ z₂ ∈ Finset.univ.filter (fun z₂ : ZMod (3 ^ m₂) => (ZMod.cast z₂ : ZMod (3 ^ m₁)) = z₁),
          if G u ∧ transportHits d m₂ x z₂ u then wordWeight u else 0 :=
    (Summable.tsum_finsetSum
      (f := fun z₂ u => if G u ∧ transportHits d m₂ x z₂ u then wordWeight u else 0)
      (fun z₂ _ => summable_wordWeight_ite d _)).symm
  rw [hswap]
  congr 1
  refine tsum_congr (fun u => ?_)
  have hunique : ∀ z₂ z₂' : ZMod (3 ^ m₂),
      transportHits d m₂ x z₂ u → transportHits d m₂ x z₂' u → z₂ = z₂' := by
    intro z₂ z₂' h1 h2
    unfold transportHits at h1 h2
    have hdiff : ((3 ^ d * z₂.val : ℕ) : ZMod (3 ^ (d + m₂))) =
        ((3 ^ d * z₂'.val : ℕ) : ZMod (3 ^ (d + m₂))) := by
      have : (3 : ZMod (3 ^ (d + m₂))) ^ d * (z₂.val : ZMod (3 ^ (d + m₂))) =
          (3 : ZMod (3 ^ (d + m₂))) ^ d * (z₂'.val : ZMod (3 ^ (d + m₂))) := by
        linear_combination h1 - h2
      simpa using this
    rw [ZMod.natCast_eq_natCast_iff] at hdiff
    have hmod : z₂.val ≡ z₂'.val [MOD 3 ^ m₂] := by
      rw [pow_add] at hdiff
      exact nat_modeq_cancel_mul_left (by positivity : 0 < 3 ^ d) hdiff
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
    exact hmod
  have hproj : ∀ z₂ : ZMod (3 ^ m₂),
      transportHits d m₂ x z₂ u → transportHits d m₁ (ZMod.cast x) (ZMod.cast z₂) u := by
    intro z₂ hz₂
    unfold transportHits at hz₂ ⊢
    have hmap := congrArg (proj3 (Nat.add_le_add_left hm d)) hz₂
    simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat] at hmap
    rw [proj3_eq_cast (Nat.add_le_add_left hm d)] at hmap
    have hzcast : ((ZMod.cast z₂ : ZMod (3 ^ m₁)).val : ZMod (3 ^ (d + m₁))) *
        (3 : ZMod (3 ^ (d + m₁))) ^ d =
        (z₂.val : ZMod (3 ^ (d + m₁))) * (3 : ZMod (3 ^ (d + m₁))) ^ d := by
      have hmz : (ZMod.cast z₂ : ZMod (3 ^ m₁)).val ≡ z₂.val [MOD 3 ^ m₁] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← proj3_eq_cast hm]
        conv_lhs => rw [← ZMod.natCast_zmod_val z₂]
        rw [map_natCast]
      have hm3 : 3 ^ d * (ZMod.cast z₂ : ZMod (3 ^ m₁)).val ≡ 3 ^ d * z₂.val [MOD 3 ^ (d + m₁)] := by
        rw [pow_add]; exact Nat.ModEq.mul_left' _ hmz
      rw [← ZMod.natCast_eq_natCast_iff] at hm3
      push_cast at hm3
      linear_combination hm3
    linear_combination hmap + hzcast
  by_cases hG : G u
  · by_cases h1 : transportHits d m₁ (ZMod.cast x) z₁ u
    · set r : ℕ := ((2 : ZMod (3 ^ (d + m₂))) ^ wordSum u * x - (wordC u : ZMod (3 ^ (d + m₂)))).val
      have hdr : 3 ^ d ∣ r := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hvaleq : (r : ZMod (3 ^ (d + m₂))) =
            (2 : ZMod (3 ^ (d + m₂))) ^ wordSum u * x - (wordC u : ZMod (3 ^ (d + m₂))) :=
          ZMod.natCast_zmod_val _
        have hmap := congrArg (proj3 (Nat.le_add_right d m₂)) hvaleq
        simp only [map_natCast, map_sub, map_mul, map_pow, map_ofNat] at hmap
        rw [hmap]
        have hmap1 := congrArg (proj3 (Nat.le_add_right d m₁)) h1
        simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat] at hmap1
        rw [three_pow_eq_zero_zmod, zero_mul, add_zero] at hmap1
        have hcx : proj3 (Nat.le_add_right d m₁) (ZMod.cast x) = proj3 (Nat.le_add_right d m₂) x := by
          rw [← proj3_eq_cast (Nat.add_le_add_left hm d)]
          unfold proj3
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
        rw [hcx] at hmap1
        linear_combination -hmap1
      have hrlt : r < 3 ^ d * 3 ^ m₂ := by
        have hlt1 : r < 3 ^ (d + m₂) := ZMod.val_lt _
        have hpow : 3 ^ (d + m₂) = 3 ^ d * 3 ^ m₂ := pow_add 3 d m₂
        omega
      have hqlt : r / 3 ^ d < 3 ^ m₂ := Nat.div_lt_of_lt_mul (by linarith)
      set z₂ : ZMod (3 ^ m₂) := ((r / 3 ^ d : ℕ) : ZMod (3 ^ m₂))
      have hz₂_val : z₂.val = r / 3 ^ d := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqlt]
      have hz₂_hits : transportHits d m₂ x z₂ u := by
        unfold transportHits
        rw [hz₂_val]
        have hmul : 3 ^ d * (r / 3 ^ d) = r := Nat.mul_div_cancel' hdr
        have hcast : (3 : ZMod (3 ^ (d + m₂))) ^ d * ((r / 3 ^ d : ℕ) : ZMod (3 ^ (d + m₂))) =
            (r : ZMod (3 ^ (d + m₂))) := by
          calc (3 : ZMod (3 ^ (d + m₂))) ^ d * ((r / 3 ^ d : ℕ) : ZMod (3 ^ (d + m₂)))
              = ((3 ^ d * (r / 3 ^ d) : ℕ) : ZMod (3 ^ (d + m₂))) := by push_cast; rfl
            _ = (r : ZMod (3 ^ (d + m₂))) := by rw [hmul]
        rw [hcast, ZMod.natCast_zmod_val]
        ring
      have hz₂_cast : (ZMod.cast z₂ : ZMod (3 ^ m₁)) = z₁ := by
        have h1' := hproj z₂ hz₂_hits
        unfold transportHits at h1 h1'
        have hdiff : ((3 ^ d * (ZMod.cast z₂ : ZMod (3 ^ m₁)).val : ℕ) : ZMod (3 ^ (d + m₁))) =
            ((3 ^ d * z₁.val : ℕ) : ZMod (3 ^ (d + m₁))) := by
          have : (3 : ZMod (3 ^ (d + m₁))) ^ d * ((ZMod.cast z₂ : ZMod (3 ^ m₁)).val : ZMod (3 ^ (d + m₁))) =
              (3 : ZMod (3 ^ (d + m₁))) ^ d * (z₁.val : ZMod (3 ^ (d + m₁))) := by
            linear_combination h1' - h1
          simpa using this
        rw [ZMod.natCast_eq_natCast_iff, pow_add] at hdiff
        have hmod : (ZMod.cast z₂ : ZMod (3 ^ m₁)).val ≡ z₁.val [MOD 3 ^ m₁] :=
          nat_modeq_cancel_mul_left (by positivity : 0 < 3 ^ d) hdiff
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
        exact hmod
      rw [ite_eq_left ⟨hG, h1⟩, Finset.sum_eq_single z₂]
      · rw [ite_eq_left ⟨hG, hz₂_hits⟩]
      · intro b _ hne
        exact ite_eq_right (fun hb => hne (hunique b z₂ hb.2 hz₂_hits))
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₂_cast⟩)
    · rw [ite_eq_right (fun h => h1 h.2)]
      symm
      refine Finset.sum_eq_zero (fun z₂ hz₂ => ?_)
      have hcz : (ZMod.cast z₂ : ZMod (3 ^ m₁)) = z₁ := (Finset.mem_filter.mp hz₂).2
      exact ite_eq_right (fun h2 => h1 (hcz ▸ hproj z₂ h2.2))
  · simp [hG]

/-- Term (I) telescoping identity:
`h_{d+m₂}^G(x) - h_{d+m₁}^G(x mod 3^{d+m₁}) = ∑_{z₂} W_{d,m₂}^G(x → z₂) * (h_{m₂}(z₂) - h_{m₁}(z₂ mod 3^{m₁}))`. -/
theorem h_res_sub_coarse_eq {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (G : (Fin d → ℕ) → Prop)
    (x : ZMod (3 ^ (d + m₂))) :
    h_res d m₂ G x - h_res d m₁ G (ZMod.cast x) =
      ∑ z₂ : ZMod (3 ^ m₂), W_kernel d m₂ G x z₂ * (h_m m₂ z₂ - h_m m₁ (ZMod.cast z₂)) := by
  rw [h_res_eq_sum_W_kernel d m₂ G x, h_res_eq_sum_W_kernel d m₁ G (ZMod.cast x)]
  have hcoarse : ∑ z₁ : ZMod (3 ^ m₁), W_kernel d m₁ G (ZMod.cast x) z₁ * h_m m₁ z₁ =
      ∑ z₂ : ZMod (3 ^ m₂), W_kernel d m₂ G x z₂ * h_m m₁ (ZMod.cast z₂) := by
    simp_rw [W_kernel_coarse_eq_sum_fiber hm G x, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z₂ : ZMod (3 ^ m₂) => (ZMod.cast z₂ : ZMod (3 ^ m₁)))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun z₁ _ => ?_)
    refine Finset.sum_congr rfl (fun z₂ hz₂ => ?_)
    rw [(Finset.mem_filter.mp hz₂).2]
  rw [hcoarse, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z₂ _ => by ring)

/-- Concatenated good-word predicate `G ‖ V` on `Fin (d + ℓ) → ℕ`. -/
def concatPred {d ℓ : ℕ} (G : (Fin d → ℕ) → Prop) (V : (Fin ℓ → ℕ) → Prop) :
    (Fin (d + ℓ) → ℕ) → Prop :=
  fun w => G (wordPrefix d ℓ w) ∧ V (wordSuffix d ℓ w)

private theorem zmod_cast_wordY_iff {N₁ N₂ : ℕ} (h : N₁ = N₂) (c s : ℕ) (x : ZMod (3 ^ N₂)) :
    (c : ZMod (3 ^ N₁)) = (2 : ZMod (3 ^ N₁)) ^ s * cast (by rw [h]) x ↔
    (c : ZMod (3 ^ N₂)) = (2 : ZMod (3 ^ N₂)) ^ s * x := by
  subst h; rfl

/-- Term (II) pruning identity:
`h_{d+(ℓ+r)}^G(x) - h_{(d+ℓ)+r}^{G‖V}(x) = ∑_{z₂} W_{d,ℓ+r}^G(x → z₂) * h_{ℓ+r}^{¬V}(z₂)`. -/
theorem h_res_sub_concat_eq (d ℓ r : ℕ) (G : (Fin d → ℕ) → Prop) (V : (Fin ℓ → ℕ) → Prop)
    (x : ZMod (3 ^ (d + (ℓ + r)))) :
    h_res d (ℓ + r) G x -
      h_res (d + ℓ) r (concatPred G V) (cast (by rw [add_assoc]) x) =
      ∑ z₂ : ZMod (3 ^ (ℓ + r)), W_kernel d (ℓ + r) G x z₂ * h_res ℓ r (fun s => ¬ V s) z₂ := by
  have hassoc : d + ℓ + r = d + (ℓ + r) := add_assoc d ℓ r
  have h2 : h_res (d + ℓ) r (concatPred G V) (cast (by rw [add_assoc]) x) =
      (3 : ℝ) ^ (d + (ℓ + r)) * ∑' w : Fin (d + (ℓ + r)) → ℕ,
        if G (wordPrefix d (ℓ + r) w) ∧ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) ∧
           wordY (d + (ℓ + r)) w = x
        then wordWeight w else 0 := by
    let e : (Fin (d + ℓ + r) → ℕ) ≃ (Fin (d + (ℓ + r)) → ℕ) :=
      Equiv.piCongrLeft' (fun _ => ℕ) (finCongr hassoc)
    unfold h_res
    rw [show (3 : ℝ) ^ (d + ℓ + r) = (3 : ℝ) ^ (d + (ℓ + r)) by rw [hassoc]]
    congr 1
    rw [← e.symm.tsum_eq]
    refine tsum_congr (fun w => ?_)
    have he_apply : ∀ k : Fin (d + ℓ + r), e.symm w k = w (finCongr hassoc k) := fun k => by
      simp [e, Equiv.piCongrLeft']
    have hS : wordSum (e.symm w) = wordSum w := by
      unfold wordSum
      rw [← Equiv.sum_comp (finCongr hassoc)]
      refine Finset.sum_congr rfl (fun k _ => by rw [he_apply])
    have hW : wordWeight (e.symm w) = wordWeight w := by simp [wordWeight, hS]
    have hsuf : ∀ i : Fin (d + ℓ + r), suffixSum (e.symm w) i = suffixSum w (finCongr hassoc i) := by
      intro i
      unfold suffixSum
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (finCongr hassoc)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hlt : i < j ↔ finCongr hassoc i < finCongr hassoc j := Iff.rfl
      simp only [hlt, he_apply]
    have hC : wordC (e.symm w) = wordC w := by
      unfold wordC
      rw [← Equiv.sum_comp (finCongr hassoc)]
      refine Finset.sum_congr rfl (fun i _ => by simp [hsuf])
    have hY : wordY (d + ℓ + r) (e.symm w) = cast (by rw [hassoc]) x ↔
        wordY (d + (ℓ + r)) w = x := by
      rw [wordY_eq_iff, wordY_eq_iff, hC, hS]
      exact zmod_cast_wordY_iff hassoc (wordC w) (wordSum w) x
    have hGV : concatPred G V (wordPrefix (d + ℓ) r (e.symm w)) ↔
        G (wordPrefix d (ℓ + r) w) ∧ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) := by
      unfold concatPred
      have hp1 : wordPrefix d ℓ (wordPrefix (d + ℓ) r (e.symm w)) = wordPrefix d (ℓ + r) w := by
        ext i; simp [wordPrefix, he_apply, Fin.castAdd, finCongr]
      have hp2 : wordSuffix d ℓ (wordPrefix (d + ℓ) r (e.symm w)) =
          wordPrefix ℓ r (wordSuffix d (ℓ + r) w) := by
        ext j; simp [wordPrefix, wordSuffix, he_apply, Fin.castAdd, Fin.natAdd, finCongr]
      rw [hp1, hp2]
    rw [hW]
    by_cases h1 : concatPred G V (wordPrefix (d + ℓ) r (e.symm w)) ∧
        wordY (d + ℓ + r) (e.symm w) = cast (by rw [add_assoc]) x
    · have h1' : G (wordPrefix d (ℓ + r) w) ∧ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) ∧
          wordY (d + (ℓ + r)) w = x := by
        have ⟨ha, hb⟩ := hGV.mp h1.1
        exact ⟨ha, hb, hY.mp h1.2⟩
      rw [ite_eq_left h1, ite_eq_left h1']
    · have h1' : ¬ (G (wordPrefix d (ℓ + r) w) ∧ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) ∧
          wordY (d + (ℓ + r)) w = x) := by
        intro ⟨ha, hb, hc⟩
        exact h1 ⟨hGV.mpr ⟨ha, hb⟩, hY.mpr hc⟩
      rw [ite_eq_right h1, ite_eq_right h1']
  rw [h2]
  unfold h_res W_kernel
  rw [← mul_sub]
  have htsub : (∑' w : Fin (d + (ℓ + r)) → ℕ,
        if G (wordPrefix d (ℓ + r) w) ∧ wordY (d + (ℓ + r)) w = x then wordWeight w else 0) -
      (∑' w : Fin (d + (ℓ + r)) → ℕ,
        if G (wordPrefix d (ℓ + r) w) ∧ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) ∧
           wordY (d + (ℓ + r)) w = x then wordWeight w else 0) =
      ∑' w : Fin (d + (ℓ + r)) → ℕ,
        ((if G (wordPrefix d (ℓ + r) w) ∧ wordY (d + (ℓ + r)) w = x then wordWeight w else 0) -
         (if G (wordPrefix d (ℓ + r) w) ∧ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) ∧
             wordY (d + (ℓ + r)) w = x then wordWeight w else 0)) :=
    (Summable.tsum_sub (summable_wordWeight_ite (d + (ℓ + r)) _)
      (summable_wordWeight_ite (d + (ℓ + r)) _)).symm
  rw [htsub]
  have hsub : ∀ w : Fin (d + (ℓ + r)) → ℕ,
      (if G (wordPrefix d (ℓ + r) w) ∧ wordY (d + (ℓ + r)) w = x then wordWeight w else 0) -
      (if G (wordPrefix d (ℓ + r) w) ∧ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) ∧
          wordY (d + (ℓ + r)) w = x then wordWeight w else 0) =
      if G (wordPrefix d (ℓ + r) w) ∧ ¬ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) ∧
         wordY (d + (ℓ + r)) w = x then wordWeight w else 0 := by
    intro w
    by_cases hG : G (wordPrefix d (ℓ + r) w) <;>
    by_cases hV : V (wordPrefix ℓ r (wordSuffix d (ℓ + r) w)) <;>
    by_cases hY : wordY (d + (ℓ + r)) w = x <;> simp [hG, hV, hY]
  simp_rw [hsub]
  rw [← (wordAppendEquiv d (ℓ + r)).tsum_eq]
  have hfun : (fun p : (Fin d → ℕ) × (Fin (ℓ + r) → ℕ) =>
        if G (wordPrefix d (ℓ + r) (wordAppendEquiv d (ℓ + r) p)) ∧
           ¬ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) (wordAppendEquiv d (ℓ + r) p))) ∧
           wordY (d + (ℓ + r)) (wordAppendEquiv d (ℓ + r) p) = x
        then wordWeight (wordAppendEquiv d (ℓ + r) p) else 0) =
      fun p => ∑ z₂ : ZMod (3 ^ (ℓ + r)),
        (if G p.1 ∧ transportHits d (ℓ + r) x z₂ p.1 then wordWeight p.1 else 0) *
        (if ¬ V (wordPrefix ℓ r p.2) ∧ wordY (ℓ + r) p.2 = z₂ then wordWeight p.2 else 0) := by
    ext ⟨u, v⟩
    change (if G (wordPrefix d (ℓ + r) (Fin.append u v)) ∧
        ¬ V (wordPrefix ℓ r (wordSuffix d (ℓ + r) (Fin.append u v))) ∧
        wordY (d + (ℓ + r)) (Fin.append u v) = x then wordWeight (Fin.append u v) else 0) = _
    have hpre : wordPrefix d (ℓ + r) (Fin.append u v) = u := by
      ext i; simp [wordPrefix, Fin.append_left]
    have hsuf : wordSuffix d (ℓ + r) (Fin.append u v) = v := by
      ext j; simp [wordSuffix, Fin.append_right]
    rw [hpre, hsuf, wordWeight_append, Finset.sum_eq_single (wordY (ℓ + r) v)]
    · by_cases hG : G u
      · by_cases hV : V (wordPrefix ℓ r v)
        · rw [ite_eq_right (fun h => h.2.1 hV)]
          have h2' : ¬ (¬ V (wordPrefix ℓ r v) ∧ wordY (ℓ + r) v = wordY (ℓ + r) v) := fun h => h.1 hV
          rw [ite_eq_right h2', mul_zero]
        · by_cases hH : transportHits d (ℓ + r) x (wordY (ℓ + r) v) u
          · have hY := (wordY_append_eq_iff d (ℓ + r) u v x).mpr hH
            rw [ite_eq_left ⟨hG, hV, hY⟩, ite_eq_left ⟨hG, hH⟩, ite_eq_left ⟨hV, rfl⟩]
          · have hY : ¬ (wordY (d + (ℓ + r)) (Fin.append u v) = x) :=
              fun h => hH ((wordY_append_eq_iff d (ℓ + r) u v x).mp h)
            rw [ite_eq_right (fun h => hY h.2.2), ite_eq_right (fun h => hH h.2), zero_mul]
      · rw [ite_eq_right (fun h => hG h.1), ite_eq_right (fun h => hG h.1), zero_mul]
    · intro z₂ _ hne
      have h2' : ¬ (¬ V (wordPrefix ℓ r v) ∧ wordY (ℓ + r) v = z₂) := fun h => hne h.2.symm
      rw [ite_eq_right h2', mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
  rw [hfun, tsum_prod_split
    (fun z₂ u => if G u ∧ transportHits d (ℓ + r) x z₂ u then wordWeight u else 0)
    (fun z₂ v => if ¬ V (wordPrefix ℓ r v) ∧ wordY (ℓ + r) v = z₂ then wordWeight v else 0)
    (fun z₂ => summable_wordWeight_ite d _)
    (fun z₂ => summable_wordWeight_ite (ℓ + r) _)
    (fun z₂ u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
    (fun z₂ v => by split_ifs; exact wordWeight_nonneg v; exact le_rfl)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z₂ _ => ?_)
  rw [pow_add, mul_mul_mul_comm]
  congr 2
  refine tsum_congr (fun v => ?_)
  by_cases h : ¬ V (wordPrefix ℓ r v) ∧ wordY (ℓ + r) v = z₂
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## Section 6: Lemma 2.1 (`L¹ → L∞` Smoothing of Good-Word Transport) -/

private theorem card_mod_eq_le (N q r : ℕ) :
    ((Finset.range (N + 1)).filter (fun c => c % q = r)).card ≤ N / q + 1 := by
  have hinj : Set.InjOn (fun c => c / q)
      (((Finset.range (N + 1)).filter (fun c => c % q = r) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hdiv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    dsimp only at hdiv
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.div_add_mod b q
    rw [ha.2] at h1; rw [hb.2] at h2; rw [hdiv] at h1
    omega
  have hmaps : Set.MapsTo (fun c => c / q)
      (((Finset.range (N + 1)).filter (fun c => c % q = r) : Finset ℕ) : Set ℕ)
      ((Finset.range (N / q + 1) : Finset ℕ) : Set ℕ) := by
    intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hc ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hc.1))
  calc ((Finset.range (N + 1)).filter (fun c => c % q = r)).card
      ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N / q + 1 := Finset.card_range _

/-- Lemma 2.1 (pointwise kernel bound):
for good prefixes `G ⊆ {u : A_min ≤ S(u) ≤ A_max, rbo(u) ≤ B}` with `3^{d+m} ≤ 2^{A_min}`,
`W_{d,m}^G(x → z₀) ≤ (2 + (A_max - A_min + 1) * B) * 3^{-m}`. -/
theorem lemma_2_1_transport_smoothing {d m A_min A_max : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hA : A_min ≤ A_max) (h32 : 3 ^ (d + m) ≤ 2 ^ A_min)
    (G : (Fin d → ℕ) → Prop)
    (hG : ∀ u, G u → A_min ≤ wordSum u ∧ wordSum u ≤ A_max ∧ wordRbo u ≤ B)
    (x : ZMod (3 ^ (d + m))) (z₀ : ZMod (3 ^ m)) :
    W_kernel d m G x z₀ ≤ (2 + ((A_max - A_min + 1 : ℕ) : ℝ) * B) * (3 : ℝ)⁻¹ ^ m := by
  let box : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range (A_max + 1))
  have hmem_box : ∀ u : Fin d → ℕ, G u → u ∈ box := by
    intro u hu
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hle : u i + 1 ≤ wordSum u := by
      unfold wordSum
      exact Finset.single_le_sum (f := fun j : Fin d => u j + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hmax := (hG u hu).2.1
    omega
  unfold W_kernel
  rw [tsum_eq_sum (s := box) (fun u hu => ite_eq_right (fun h => hu (hmem_box u h.1)))]
  have hgroup : (∑ u ∈ box, if G u ∧ transportHits d m x z₀ u then wordWeight u else 0) =
      ∑ A ∈ Finset.Icc A_min A_max,
        ∑ u ∈ box.filter (fun u => wordSum u = A ∧ G u ∧ transportHits d m x z₀ u),
          (2 : ℝ)⁻¹ ^ A := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := wordSum) (t := Finset.Icc A_min A_max)
      (fun u hu => by
        have hGu := (Finset.mem_filter.mp hu).2.1
        exact Finset.mem_Icc.mpr ⟨(hG u hGu).1, (hG u hGu).2.1⟩)]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    have hfilt : (box.filter (fun u => G u ∧ transportHits d m x z₀ u)).filter (fun u => wordSum u = A) =
        box.filter (fun u => wordSum u = A ∧ G u ∧ transportHits d m x z₀ u) := by
      ext u; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    unfold wordWeight
    rw [(Finset.mem_filter.mp hu).2.1]
  rw [hgroup, Finset.mul_sum]
  have hslice : ∀ A ∈ Finset.Icc A_min A_max,
      (3 : ℝ) ^ d *
        (∑ _u ∈ box.filter (fun u => wordSum u = A ∧ G u ∧ transportHits d m x z₀ u),
          (2 : ℝ)⁻¹ ^ A) ≤
      B * (3 : ℝ)⁻¹ ^ m + (3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ A := by
    intro A _
    rw [Finset.sum_const, nsmul_eq_mul]
    let S_A := box.filter (fun u => wordSum u = A ∧ G u ∧ transportHits d m x z₀ u)
    let N_A : ℕ := Nat.floor (B * (2 : ℝ) ^ A)
    let q : ℕ := 3 ^ (d + m)
    let r_A : ℕ := ((2 : ZMod (3 ^ (d + m))) ^ A * x - (3 : ZMod (3 ^ (d + m))) ^ d * (z₀.val : ZMod (3 ^ (d + m)))).val
    have hinj : Set.InjOn wordC (S_A : Set (Fin d → ℕ)) := by
      intro u hu v hv hC
      simp only [S_A, Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
      exact wordC_injective (hu.2.1.trans hv.2.1.symm) hC
    have hmaps : Set.MapsTo wordC (S_A : Set (Fin d → ℕ))
        (((Finset.range (N_A + 1)).filter (fun c => c % q = r_A) : Finset ℕ) : Set ℕ) := by
      intro u hu
      simp only [S_A, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hu ⊢
      obtain ⟨_, hSA, hGu, htr⟩ := hu
      constructor
      · have hrbo : wordRbo u ≤ B := (hG u hGu).2.2
        have hCle : (wordC u : ℝ) ≤ B * (2 : ℝ) ^ A := by
          unfold wordRbo at hrbo
          rw [hSA] at hrbo
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ A := by positivity
          have h1 := mul_le_mul_of_nonneg_right hrbo h2pos.le
          have hc : (2 : ℝ)⁻¹ ^ A * (2 : ℝ) ^ A = 1 := by rw [← mul_pow]; norm_num
          linarith [show (wordC u : ℝ) * (2 : ℝ)⁻¹ ^ A * (2 : ℝ) ^ A = (wordC u : ℝ) by
            rw [mul_assoc, hc, mul_one]]
        exact Nat.lt_succ_of_le (Nat.le_floor hCle)
      · unfold transportHits at htr
        rw [hSA] at htr
        have hzeq : (wordC u : ZMod (3 ^ (d + m))) =
            (2 : ZMod (3 ^ (d + m))) ^ A * x - (3 : ZMod (3 ^ (d + m))) ^ d * (z₀.val : ZMod (3 ^ (d + m))) := by
          linear_combination htr
        have := congrArg ZMod.val hzeq
        rwa [ZMod.val_natCast] at this
    have hcard : S_A.card ≤ N_A / q + 1 :=
      (Finset.card_le_card_of_injOn wordC hmaps hinj).trans (card_mod_eq_le N_A q r_A)
    have hcard_real : (S_A.card : ℝ) ≤ B * (2 : ℝ) ^ A / (3 : ℝ) ^ (d + m) + 1 := by
      have h1 : (S_A.card : ℝ) ≤ ((N_A / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ((N_A / q : ℕ) : ℝ) ≤ (N_A : ℝ) / (q : ℝ) := Nat.cast_div_le
      have h3 : (N_A : ℝ) ≤ B * (2 : ℝ) ^ A := Nat.floor_le (by positivity)
      have h4 : (N_A : ℝ) / (q : ℝ) ≤ B * (2 : ℝ) ^ A / (q : ℝ) :=
        div_le_div_of_nonneg_right h3 (by positivity)
      have hqcast : (q : ℝ) = (3 : ℝ) ^ (d + m) := by simp [q]
      rw [hqcast] at h2 h4
      push_cast at h1
      linarith
    have h3c : (3 : ℝ) ^ d * (B * (2 : ℝ) ^ A / (3 : ℝ) ^ (d + m) * (2 : ℝ)⁻¹ ^ A) =
        B * (3 : ℝ)⁻¹ ^ m := by
      rw [pow_add, inv_pow, inv_pow]
      have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
      have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
      have h2A : (2 : ℝ) ^ A ≠ 0 := by positivity
      field_simp
    calc (3 : ℝ) ^ d * ((S_A.card : ℝ) * (2 : ℝ)⁻¹ ^ A)
        ≤ (3 : ℝ) ^ d * ((B * (2 : ℝ) ^ A / (3 : ℝ) ^ (d + m) + 1) * (2 : ℝ)⁻¹ ^ A) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_real (by positivity)) (by positivity)
      _ = (3 : ℝ) ^ d * (B * (2 : ℝ) ^ A / (3 : ℝ) ^ (d + m) * (2 : ℝ)⁻¹ ^ A) +
          (3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ A := by ring
      _ = B * (3 : ℝ)⁻¹ ^ m + (3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ A := by rw [h3c]
  have hsum_le : (∑ A ∈ Finset.Icc A_min A_max,
        (3 : ℝ) ^ d * ∑ _u ∈ box.filter (fun u => wordSum u = A ∧ G u ∧ transportHits d m x z₀ u),
          (2 : ℝ)⁻¹ ^ A) ≤
      ∑ A ∈ Finset.Icc A_min A_max, (B * (3 : ℝ)⁻¹ ^ m + (3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ A) :=
    Finset.sum_le_sum hslice
  have hgeom : ∑ A ∈ Finset.Icc A_min A_max, (2 : ℝ)⁻¹ ^ A ≤ 2 * (2 : ℝ)⁻¹ ^ A_min := by
    have hsub : ∑ A ∈ Finset.Icc A_min A_max, (2 : ℝ)⁻¹ ^ A =
        (2 : ℝ)⁻¹ ^ A_min * ∑ k ∈ Finset.range (A_max - A_min + 1), (2 : ℝ)⁻¹ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun A _ => A - A_min)
        (fun A hA => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hA; omega))
        (fun A₁ hA₁ A₂ hA₂ heq => by rw [Finset.mem_Icc] at hA₁ hA₂; omega)
        (fun k hk => ⟨A_min + k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by omega⟩)
        (fun A hA => by
          rw [Finset.mem_Icc] at hA
          rw [← pow_add, Nat.add_sub_of_le hA.1])
    rw [hsub, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hle2 : ((2 : ℝ)⁻¹ ^ (A_max - A_min + 1) - 1) / ((2 : ℝ)⁻¹ - 1) ≤ 2 := by
      have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (A_max - A_min + 1) := by positivity
      have heq : ((2 : ℝ)⁻¹ ^ (A_max - A_min + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
          2 * (1 - (2 : ℝ)⁻¹ ^ (A_max - A_min + 1)) := by ring
      rw [heq]; linarith
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ A_min by positivity]
  have h32_real : (3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ A_min ≤ (3 : ℝ)⁻¹ ^ m := by
    have h1 : (3 : ℝ) ^ d * (3 : ℝ) ^ m ≤ (2 : ℝ) ^ A_min := by
      rw [← pow_add]; exact_mod_cast h32
    rw [inv_pow, inv_pow]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ A_min := by positivity
    have h3mpos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ h2pos]
    calc (3 : ℝ) ^ d = ((3 : ℝ) ^ d * (3 : ℝ) ^ m) * ((3 : ℝ) ^ m)⁻¹ := by field_simp
      _ ≤ (2 : ℝ) ^ A_min * ((3 : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((3 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ A_min := mul_comm _ _
  calc (∑ A ∈ Finset.Icc A_min A_max,
          (3 : ℝ) ^ d * ∑ _u ∈ box.filter (fun u => wordSum u = A ∧ G u ∧ transportHits d m x z₀ u),
            (2 : ℝ)⁻¹ ^ A)
      ≤ ∑ A ∈ Finset.Icc A_min A_max, (B * (3 : ℝ)⁻¹ ^ m + (3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ A) := hsum_le
    _ = ((Finset.Icc A_min A_max).card : ℝ) * (B * (3 : ℝ)⁻¹ ^ m) +
        (3 : ℝ) ^ d * ∑ A ∈ Finset.Icc A_min A_max, (2 : ℝ)⁻¹ ^ A := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ = ((A_max - A_min + 1 : ℕ) : ℝ) * B * (3 : ℝ)⁻¹ ^ m +
        (3 : ℝ) ^ d * ∑ A ∈ Finset.Icc A_min A_max, (2 : ℝ)⁻¹ ^ A := by
          rw [Nat.card_Icc, show A_max + 1 - A_min = A_max - A_min + 1 by omega]; ring
    _ ≤ ((A_max - A_min + 1 : ℕ) : ℝ) * B * (3 : ℝ)⁻¹ ^ m +
        (3 : ℝ) ^ d * (2 * (2 : ℝ)⁻¹ ^ A_min) := by gcongr
    _ ≤ ((A_max - A_min + 1 : ℕ) : ℝ) * B * (3 : ℝ)⁻¹ ^ m +
        2 * (3 : ℝ)⁻¹ ^ m := by nlinarith
    _ = (2 + ((A_max - A_min + 1 : ℕ) : ℝ) * B) * (3 : ℝ)⁻¹ ^ m := by ring

/-- Lemma 2.1 (`L¹ → L∞` operator bound):
`|∑_{z₀} W_{d,m}^G(x → z₀) * f z₀| ≤ (2 + (A_max - A_min + 1) * B) * (3⁻ᵐ ∑ |f z₀|)`. -/
theorem lemma_2_1_L1_to_Linf {d m A_min A_max : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hA : A_min ≤ A_max) (h32 : 3 ^ (d + m) ≤ 2 ^ A_min)
    (G : (Fin d → ℕ) → Prop)
    (hG : ∀ u, G u → A_min ≤ wordSum u ∧ wordSum u ≤ A_max ∧ wordRbo u ≤ B)
    (x : ZMod (3 ^ (d + m))) (f : ZMod (3 ^ m) → ℝ) :
    |∑ z₀ : ZMod (3 ^ m), W_kernel d m G x z₀ * f z₀| ≤
      (2 + ((A_max - A_min + 1 : ℕ) : ℝ) * B) *
        (((3 : ℝ) ^ m)⁻¹ * ∑ z₀ : ZMod (3 ^ m), |f z₀|) := by
  calc |∑ z₀ : ZMod (3 ^ m), W_kernel d m G x z₀ * f z₀|
      ≤ ∑ z₀ : ZMod (3 ^ m), |W_kernel d m G x z₀ * f z₀| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z₀ : ZMod (3 ^ m), W_kernel d m G x z₀ * |f z₀| := by
        refine Finset.sum_congr rfl (fun z₀ _ => ?_)
        rw [abs_mul, abs_of_nonneg (W_kernel_nonneg d m G x z₀)]
    _ ≤ ∑ z₀ : ZMod (3 ^ m),
          ((2 + ((A_max - A_min + 1 : ℕ) : ℝ) * B) * (3 : ℝ)⁻¹ ^ m) * |f z₀| := by
        refine Finset.sum_le_sum (fun z₀ _ => ?_)
        exact mul_le_mul_of_nonneg_right
          (lemma_2_1_transport_smoothing hB hA h32 G hG x z₀) (abs_nonneg _)
    _ = (2 + ((A_max - A_min + 1 : ℕ) : ℝ) * B) *
          (((3 : ℝ) ^ m)⁻¹ * ∑ z₀ : ZMod (3 ^ m), |f z₀|) := by
        rw [← Finset.mul_sum, inv_pow]; ring

/-! ## Section 7: Lemma 2.2 (Uniform `1/2`-Moment Tightness of `wordRbo`) -/

private theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

private theorem sqrt_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private theorem sqrt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (sqrt_add_le_aux ha0 hs0).trans
      (add_le_add le_rfl (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem tsum_prefix_sqrt_factor {d : ℕ} (i : Fin d) :
    Summable (fun u : Fin d → ℕ => wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i) ∧
    ∑' u : Fin d → ℕ, wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i =
      ((2 * Real.sqrt 2 - 1)⁻¹) ^ (i.val + 1) := by
  have hsplit : (i.val + 1) + (d - (i.val + 1)) = d := Nat.add_sub_of_le i.isLt
  let eqv := (wordAppendEquiv (i.val + 1) (d - (i.val + 1))).trans
    (Equiv.piCongrLeft' (fun _ => ℕ) (finCongr hsplit))
  have hprefix_eq : ∀ p : (Fin (i.val + 1) → ℕ) × (Fin (d - (i.val + 1)) → ℕ),
      prefixSum (eqv p) i = wordSum p.1 := by
    intro ⟨u, v⟩
    unfold prefixSum wordSum
    rw [Finset.sum_filter, ← Equiv.sum_comp (finCongr hsplit), Fin.sum_univ_add]
    have hright : ∑ j : Fin (d - (i.val + 1)),
        (if finCongr hsplit (Fin.natAdd (i.val + 1) j) ≤ i then
          eqv (u, v) (finCongr hsplit (Fin.natAdd (i.val + 1) j)) + 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hnle : ¬ (finCongr hsplit (Fin.natAdd (i.val + 1) j) ≤ i) := by
        change ¬ ((i.val + 1) + j.val ≤ i.val)
        omega
      exact ite_eq_right hnle
    rw [hright, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hle : finCongr hsplit (Fin.castAdd (d - (i.val + 1)) k) ≤ i := by
      change k.val ≤ i.val
      exact Nat.le_of_lt_succ k.isLt
    have happ : eqv (u, v) (finCongr hsplit (Fin.castAdd (d - (i.val + 1)) k)) = u k := by
      change Fin.append u v ((finCongr hsplit).symm (finCongr hsplit (Fin.castAdd (d - (i.val + 1)) k))) = u k
      rw [Equiv.symm_apply_apply, Fin.append_left]
    rw [ite_eq_left hle, happ]
  have hweight_eq : ∀ p : (Fin (i.val + 1) → ℕ) × (Fin (d - (i.val + 1)) → ℕ),
      wordWeight (eqv p) = wordWeight p.1 * wordWeight p.2 := by
    intro ⟨u, v⟩
    have hS : wordSum (eqv (u, v)) = wordSum (Fin.append u v) := by
      unfold wordSum
      rw [← Equiv.sum_comp (finCongr hsplit)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      change Fin.append u v ((finCongr hsplit).symm (finCongr hsplit k)) + 1 = Fin.append u v k + 1
      rw [Equiv.symm_apply_apply]
    rw [wordWeight, hS, ← wordWeight, wordWeight_append]
  have ht0 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have ht2 : (Real.sqrt 2)⁻¹ < 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hmgf_sum := summable_wordWeight_mul_pow (d := i.val + 1) ht0 ht2
  have hmgf_val := wordWeight_mgf (d := i.val + 1) ht0 ht2
  have hprod_sum : Summable (fun p : (Fin (i.val + 1) → ℕ) × (Fin (d - (i.val + 1)) → ℕ) =>
      (wordWeight p.1 * (Real.sqrt 2)⁻¹ ^ wordSum p.1) * wordWeight p.2) :=
    summable_prod_mul (fun u => wordWeight u * (Real.sqrt 2)⁻¹ ^ wordSum u)
      (wordWeight (d := d - (i.val + 1))) hmgf_sum (summable_wordWeight _)
      (fun u => mul_nonneg (wordWeight_nonneg u) (pow_nonneg ht0 _))
      wordWeight_nonneg
  have hfun : (fun p : (Fin (i.val + 1) → ℕ) × (Fin (d - (i.val + 1)) → ℕ) =>
        wordWeight (eqv p) * (Real.sqrt 2)⁻¹ ^ prefixSum (eqv p) i) =
      fun p => (wordWeight p.1 * (Real.sqrt 2)⁻¹ ^ wordSum p.1) * wordWeight p.2 := by
    ext p; rw [hweight_eq, hprefix_eq]; ring
  have hbase : (Real.sqrt 2)⁻¹ / (2 - (Real.sqrt 2)⁻¹) = (2 * Real.sqrt 2 - 1)⁻¹ := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hden1 : 2 - (Real.sqrt 2)⁻¹ ≠ 0 := by linarith
    have hden2 : 2 * Real.sqrt 2 - 1 ≠ 0 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    field_simp
  have hsum_eqv : Summable (fun u : Fin d → ℕ => wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i) := by
    rw [← eqv.summable_iff]
    change Summable (fun p => wordWeight (eqv p) * (Real.sqrt 2)⁻¹ ^ prefixSum (eqv p) i)
    rw [hfun]
    exact hprod_sum
  refine ⟨hsum_eqv, ?_⟩
  rw [← eqv.tsum_eq, hfun, ← hmgf_sum.tsum_mul_tsum (summable_wordWeight _) hprod_sum,
    hmgf_val, tsum_wordWeight, mul_one, hbase]

/-- Lemma 2.2 (uniform `1/2`-moment tightness of `wordRbo`):
for every `d : ℕ`, `E[wordRbo(u)^{1/2}] ≤ (2√2 - 1 - √3)⁻¹`. -/
theorem lemma_2_2_rbo_half_moment (d : ℕ) :
    Summable (fun u : Fin d → ℕ => wordWeight u * Real.sqrt (wordRbo u)) ∧
    ∑' u : Fin d → ℕ, wordWeight u * Real.sqrt (wordRbo u) ≤
      (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := by
  have hpoint : ∀ u : Fin d → ℕ,
      wordWeight u * Real.sqrt (wordRbo u) ≤
        ∑ i : Fin d, (Real.sqrt 3) ^ i.val *
          (wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i) := by
    intro u
    rw [wordRbo_eq_sum]
    have hsq := sqrt_sum_le Finset.univ
      (fun i : Fin d => (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum u i)
      (fun i _ => by positivity)
    have hterm : ∀ i : Fin d,
        Real.sqrt ((3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum u i) =
          (Real.sqrt 3) ^ i.val * (Real.sqrt 2)⁻¹ ^ prefixSum u i := by
      intro i
      rw [Real.sqrt_mul (by positivity), sqrt_pow_eq (by positivity),
        sqrt_pow_eq (by positivity), Real.sqrt_inv]
    simp_rw [hterm] at hsq
    calc wordWeight u * Real.sqrt (∑ i : Fin d, (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum u i)
        ≤ wordWeight u * ∑ i : Fin d, (Real.sqrt 3) ^ i.val * (Real.sqrt 2)⁻¹ ^ prefixSum u i :=
          mul_le_mul_of_nonneg_left hsq (wordWeight_nonneg u)
      _ = ∑ i : Fin d, (Real.sqrt 3) ^ i.val *
            (wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsum_each : ∀ i : Fin d,
      Summable (fun u : Fin d → ℕ =>
        (Real.sqrt 3) ^ i.val * (wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i)) := fun i =>
    (tsum_prefix_sqrt_factor i).1.mul_left _
  have hsum_rhs : Summable (fun u : Fin d → ℕ =>
      ∑ i : Fin d, (Real.sqrt 3) ^ i.val * (wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i)) :=
    summable_sum (fun i _ => hsum_each i)
  have hsum_lhs : Summable (fun u : Fin d → ℕ => wordWeight u * Real.sqrt (wordRbo u)) :=
    Summable.of_nonneg_of_le (fun u => mul_nonneg (wordWeight_nonneg u) (Real.sqrt_nonneg _))
      hpoint hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  have hle1 : (∑' u : Fin d → ℕ, wordWeight u * Real.sqrt (wordRbo u)) ≤
      ∑ i : Fin d, (Real.sqrt 3) ^ i.val * ((2 * Real.sqrt 2 - 1)⁻¹) ^ (i.val + 1) := by
    calc (∑' u : Fin d → ℕ, wordWeight u * Real.sqrt (wordRbo u))
        ≤ ∑' u : Fin d → ℕ, ∑ i : Fin d,
            (Real.sqrt 3) ^ i.val * (wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i) :=
          Summable.tsum_le_tsum hpoint hsum_lhs hsum_rhs
      _ = ∑ i : Fin d, ∑' u : Fin d → ℕ,
            (Real.sqrt 3) ^ i.val * (wordWeight u * (Real.sqrt 2)⁻¹ ^ prefixSum u i) :=
          Summable.tsum_finsetSum (fun i _ => hsum_each i)
      _ = ∑ i : Fin d, (Real.sqrt 3) ^ i.val * ((2 * Real.sqrt 2 - 1)⁻¹) ^ (i.val + 1) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [tsum_mul_left, (tsum_prefix_sqrt_factor i).2]
  have hden_pos : 0 < 2 * Real.sqrt 2 - 1 - Real.sqrt 3 := by
    have h1 : Real.sqrt 2 > 1.41 := by rw [gt_iff_lt, Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : Real.sqrt 3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h2s2_pos : 0 < 2 * Real.sqrt 2 - 1 := by linarith [Real.sqrt_nonneg 3]
  set r : ℝ := Real.sqrt 3 * (2 * Real.sqrt 2 - 1)⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := by
    rw [show r = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) by ring, div_lt_one h2s2_pos]
    linarith
  have hgeom : (∑ i : Fin d, (Real.sqrt 3) ^ i.val * ((2 * Real.sqrt 2 - 1)⁻¹) ^ (i.val + 1)) =
      (2 * Real.sqrt 2 - 1)⁻¹ * ∑ k ∈ Finset.range d, r ^ k := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (Real.sqrt 3) ^ k * ((2 * Real.sqrt 2 - 1)⁻¹) ^ (k + 1))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_succ', show r ^ k = (Real.sqrt 3) ^ k * ((2 * Real.sqrt 2 - 1)⁻¹) ^ k by
      rw [← mul_pow]]
    ring
  have hgeom_le : (2 * Real.sqrt 2 - 1)⁻¹ * ∑ k ∈ Finset.range d, r ^ k ≤
      (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hr_lt1)]
    have h1mr : 0 < 1 - r := by linarith
    have hrne : r - 1 ≠ 0 := by linarith
    have h1ne : 1 - r ≠ 0 := by linarith
    have hbound : (r ^ d - 1) / (r - 1) ≤ (1 - r)⁻¹ := by
      have hrn : 0 ≤ r ^ d := by positivity
      have heq : (r ^ d - 1) / (r - 1) = (1 - r ^ d) / (1 - r) := by
        field_simp; ring
      rw [heq, div_eq_mul_inv]
      nlinarith [inv_pos.mpr h1mr]
    have hsimp : (2 * Real.sqrt 2 - 1)⁻¹ * (1 - r)⁻¹ = (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := by
      dsimp only [r]
      have hne1 : 2 * Real.sqrt 2 - 1 ≠ 0 := ne_of_gt h2s2_pos
      have hne2 : 2 * Real.sqrt 2 - 1 - Real.sqrt 3 ≠ 0 := ne_of_gt hden_pos
      field_simp
    calc (2 * Real.sqrt 2 - 1)⁻¹ * ((r ^ d - 1) / (r - 1))
        ≤ (2 * Real.sqrt 2 - 1)⁻¹ * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := hsimp
  exact hle1.trans (hgeom ▸ hgeom_le)

/-- Markov tail bound from Lemma 2.2: `P(rbo(u) > B₀) ≤ (√B₀)⁻¹ * (2√2 - 1 - √3)⁻¹`. -/
theorem prob_rbo_gt_le (d : ℕ) {B₀ : ℝ} (hB₀ : 0 < B₀) :
    (∑' u : Fin d → ℕ, if B₀ < wordRbo u then wordWeight u else 0) ≤
      (Real.sqrt B₀)⁻¹ * (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := by
  have hsqB : 0 < Real.sqrt B₀ := Real.sqrt_pos.mpr hB₀
  have hmarkov : ∀ u : Fin d → ℕ,
      (if B₀ < wordRbo u then wordWeight u else 0) ≤
        (Real.sqrt B₀)⁻¹ * (wordWeight u * Real.sqrt (wordRbo u)) := by
    intro u
    split_ifs with h
    · have hle : Real.sqrt B₀ ≤ Real.sqrt (wordRbo u) := Real.sqrt_le_sqrt h.le
      calc wordWeight u
          = (Real.sqrt B₀)⁻¹ * (wordWeight u * Real.sqrt B₀) := by field_simp
        _ ≤ (Real.sqrt B₀)⁻¹ * (wordWeight u * Real.sqrt (wordRbo u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle (wordWeight_nonneg u)) (by positivity)
    · exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg u) (Real.sqrt_nonneg _))
  have ⟨hsum, hbound⟩ := lemma_2_2_rbo_half_moment d
  calc (∑' u : Fin d → ℕ, if B₀ < wordRbo u then wordWeight u else 0)
      ≤ ∑' u : Fin d → ℕ, (Real.sqrt B₀)⁻¹ * (wordWeight u * Real.sqrt (wordRbo u)) :=
        Summable.tsum_le_tsum hmarkov (summable_wordWeight_ite d _) (hsum.mul_left _)
    _ = (Real.sqrt B₀)⁻¹ * ∑' u : Fin d → ℕ, wordWeight u * Real.sqrt (wordRbo u) :=
        tsum_mul_left
    _ ≤ (Real.sqrt B₀)⁻¹ * (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ :=
        mul_le_mul_of_nonneg_left hbound (by positivity)

end Syracuse3Adic

#print axioms Syracuse3Adic.h_m_zero_mod_three
#print axioms Syracuse3Adic.h_m_martingale
#print axioms Syracuse3Adic.h_m_positive_kernel_lower
#print axioms Syracuse3Adic.wordC_injective
#print axioms Syracuse3Adic.h_res_sub_coarse_eq
#print axioms Syracuse3Adic.h_res_sub_concat_eq
#print axioms Syracuse3Adic.lemma_2_1_transport_smoothing
#print axioms Syracuse3Adic.lemma_2_1_L1_to_Linf
#print axioms Syracuse3Adic.lemma_2_2_rbo_half_moment
#print axioms Syracuse3Adic.prob_rbo_gt_le
