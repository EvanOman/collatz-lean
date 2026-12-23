import Collatz.Wave241.SyracuseDensity3Adic

/-!
# Module 2: Growing-Block Telescoping & Uniform Ternary Unit-Atom Floor (`Theorem 2A`)

Proves unconditionally from `TaoProp114`:
1. `prob_not_inWindow_le` (exact rational Chernoff bound without `exp`/`log`),
2. `lemma_2_3_growing_block_telescoping`: `∃ p₀ ≥ 1, ∃ z₀, ¬ 3 ∣ z₀.val ∧ ∀ N ≥ p₀, ∀ x ≡ z₀ [MOD 3^{p₀}], 1 ≤ h_m N x`,
3. `primitive_root_two_mod_pow_three`: `∀ y, ¬ 3 ∣ y → ∃ k ∈ [1, 2 * 3^{p₀}], 2^k * y ≡ 1 + 3 * z₀ [MOD 3^{p₀+1}]`,
4. `theorem_2A_uniform_unit_atom_floor`: `TaoProp114 → ∃ β > 0, ∀ m ≥ 1, ∀ y, ¬ 3 ∣ y.val → β ≤ h_m m y`.

Fully kernel-verified with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical

/-! ## Section 1: Elementary Rational Chernoff Bounds for `wordSum` -/

/-- Typical valuation sum window `1.8 ℓ ≤ S(v) ≤ 2.2 ℓ`, written in cleared integers. -/
def inWindow (ℓ : ℕ) (v : Fin ℓ → ℕ) : Prop :=
  9 * ℓ ≤ 5 * wordSum v ∧ 5 * wordSum v ≤ 11 * ℓ

theorem prob_upper_tail_le (ℓ : ℕ) :
    (∑' v : Fin ℓ → ℕ, if 11 * ℓ < 5 * wordSum v then wordWeight v else 0) ≤
      3 * (24 / 25 : ℝ) ^ (ℓ / 5) := by
  have ht0 : (0 : ℝ) ≤ 12 / 11 := by norm_num
  have ht2 : (12 / 11 : ℝ) < 2 := by norm_num
  have ht1 : (1 : ℝ) ≤ 12 / 11 := by norm_num
  have hmarkov : ∀ v : Fin ℓ → ℕ,
      (if 11 * ℓ < 5 * wordSum v then wordWeight v else 0) ≤
        ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ * (wordWeight v * (12 / 11 : ℝ) ^ wordSum v) := by
    intro v
    split_ifs with h
    · have hle : 11 * (ℓ / 5) ≤ wordSum v := by omega
      have hpow : (12 / 11 : ℝ) ^ (11 * (ℓ / 5)) ≤ (12 / 11 : ℝ) ^ wordSum v :=
        pow_le_pow_right₀ ht1 hle
      have hpos : (0 : ℝ) < (12 / 11 : ℝ) ^ (11 * (ℓ / 5)) := by positivity
      calc wordWeight v
          = ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ *
              (wordWeight v * (12 / 11 : ℝ) ^ (11 * (ℓ / 5))) := by field_simp
        _ ≤ ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ * (wordWeight v * (12 / 11 : ℝ) ^ wordSum v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (wordWeight_nonneg v)) (by positivity)
    · exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg v) (by positivity))
  have hsum := summable_wordWeight_mul_pow (d := ℓ) ht0 ht2
  have hmgf := wordWeight_mgf (d := ℓ) ht0 ht2
  have hbase : (12 / 11 : ℝ) / (2 - 12 / 11) = 6 / 5 := by norm_num
  rw [hbase] at hmgf
  have htsum_le : (∑' v : Fin ℓ → ℕ, if 11 * ℓ < 5 * wordSum v then wordWeight v else 0) ≤
      ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ * (6 / 5 : ℝ) ^ ℓ := by
    calc (∑' v : Fin ℓ → ℕ, if 11 * ℓ < 5 * wordSum v then wordWeight v else 0)
        ≤ ∑' v : Fin ℓ → ℕ,
            ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ * (wordWeight v * (12 / 11 : ℝ) ^ wordSum v) :=
          Summable.tsum_le_tsum hmarkov (summable_wordWeight_ite ℓ _) (hsum.mul_left _)
      _ = ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ *
            ∑' v : Fin ℓ → ℕ, wordWeight v * (12 / 11 : ℝ) ^ wordSum v := tsum_mul_left
      _ = ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ * (6 / 5 : ℝ) ^ ℓ := by rw [hmgf]
  have hℓle : ℓ ≤ 5 * (ℓ / 5) + 4 := by omega
  have h65_le : (6 / 5 : ℝ) ^ ℓ ≤ (6 / 5 : ℝ) ^ 4 * ((6 / 5 : ℝ) ^ 5) ^ (ℓ / 5) := by
    calc (6 / 5 : ℝ) ^ ℓ ≤ (6 / 5 : ℝ) ^ (5 * (ℓ / 5) + 4) :=
          pow_le_pow_right₀ (by norm_num) hℓle
      _ = (6 / 5 : ℝ) ^ 4 * ((6 / 5 : ℝ) ^ 5) ^ (ℓ / 5) := by rw [pow_add, pow_mul]; ring
  have hratio : ((12 / 11 : ℝ) ^ 11)⁻¹ * (6 / 5 : ℝ) ^ 5 ≤ 24 / 25 := by norm_num
  have hconst : (6 / 5 : ℝ) ^ 4 ≤ 3 := by norm_num
  calc (∑' v : Fin ℓ → ℕ, if 11 * ℓ < 5 * wordSum v then wordWeight v else 0)
      ≤ ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ * (6 / 5 : ℝ) ^ ℓ := htsum_le
    _ ≤ ((12 / 11 : ℝ) ^ (11 * (ℓ / 5)))⁻¹ * ((6 / 5 : ℝ) ^ 4 * ((6 / 5 : ℝ) ^ 5) ^ (ℓ / 5)) :=
        mul_le_mul_of_nonneg_left h65_le (by positivity)
    _ = (6 / 5 : ℝ) ^ 4 * (((12 / 11 : ℝ) ^ 11)⁻¹ * (6 / 5 : ℝ) ^ 5) ^ (ℓ / 5) := by
        rw [pow_mul, ← inv_pow, mul_left_comm, ← mul_pow]
    _ ≤ 3 * (24 / 25 : ℝ) ^ (ℓ / 5) :=
        mul_le_mul hconst (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (by norm_num)

theorem prob_lower_tail_le (ℓ : ℕ) :
    (∑' v : Fin ℓ → ℕ, if 5 * wordSum v < 9 * ℓ then wordWeight v else 0) ≤
      3 * (24 / 25 : ℝ) ^ (ℓ / 5) := by
  have ht0 : (0 : ℝ) ≤ 8 / 9 := by norm_num
  have ht2 : (8 / 9 : ℝ) < 2 := by norm_num
  have ht1 : (8 / 9 : ℝ) ≤ 1 := by norm_num
  have hmarkov : ∀ v : Fin ℓ → ℕ,
      (if 5 * wordSum v < 9 * ℓ then wordWeight v else 0) ≤
        ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ * (wordWeight v * (8 / 9 : ℝ) ^ wordSum v) := by
    intro v
    split_ifs with h
    · have hle : wordSum v ≤ 9 * (ℓ / 5 + 1) := by omega
      have hpow : (8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)) ≤ (8 / 9 : ℝ) ^ wordSum v :=
        pow_le_pow_of_le_one (by positivity) ht1 hle
      have hpos : (0 : ℝ) < (8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)) := by positivity
      calc wordWeight v
          = ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ *
              (wordWeight v * (8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1))) := by field_simp
        _ ≤ ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ * (wordWeight v * (8 / 9 : ℝ) ^ wordSum v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (wordWeight_nonneg v)) (by positivity)
    · exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg v) (by positivity))
  have hsum := summable_wordWeight_mul_pow (d := ℓ) ht0 ht2
  have hmgf := wordWeight_mgf (d := ℓ) ht0 ht2
  have hbase : (8 / 9 : ℝ) / (2 - 8 / 9) = 4 / 5 := by norm_num
  rw [hbase] at hmgf
  have htsum_le : (∑' v : Fin ℓ → ℕ, if 5 * wordSum v < 9 * ℓ then wordWeight v else 0) ≤
      ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ * (4 / 5 : ℝ) ^ ℓ := by
    calc (∑' v : Fin ℓ → ℕ, if 5 * wordSum v < 9 * ℓ then wordWeight v else 0)
        ≤ ∑' v : Fin ℓ → ℕ,
            ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ * (wordWeight v * (8 / 9 : ℝ) ^ wordSum v) :=
          Summable.tsum_le_tsum hmarkov (summable_wordWeight_ite ℓ _) (hsum.mul_left _)
      _ = ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ *
            ∑' v : Fin ℓ → ℕ, wordWeight v * (8 / 9 : ℝ) ^ wordSum v := tsum_mul_left
      _ = ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ * (4 / 5 : ℝ) ^ ℓ := by rw [hmgf]
  have h45_le : (4 / 5 : ℝ) ^ ℓ ≤ ((4 / 5 : ℝ) ^ 5) ^ (ℓ / 5) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hratio : ((8 / 9 : ℝ) ^ 9)⁻¹ * (4 / 5 : ℝ) ^ 5 ≤ 24 / 25 := by norm_num
  have hconst : ((8 / 9 : ℝ) ^ 9)⁻¹ ≤ 3 := by norm_num
  calc (∑' v : Fin ℓ → ℕ, if 5 * wordSum v < 9 * ℓ then wordWeight v else 0)
      ≤ ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ * (4 / 5 : ℝ) ^ ℓ := htsum_le
    _ ≤ ((8 / 9 : ℝ) ^ (9 * (ℓ / 5 + 1)))⁻¹ * ((4 / 5 : ℝ) ^ 5) ^ (ℓ / 5) :=
        mul_le_mul_of_nonneg_left h45_le (by positivity)
    _ = ((8 / 9 : ℝ) ^ 9)⁻¹ * (((8 / 9 : ℝ) ^ 9)⁻¹ * (4 / 5 : ℝ) ^ 5) ^ (ℓ / 5) := by
        rw [mul_add, mul_one, pow_add, mul_inv, pow_mul, ← inv_pow, mul_right_comm, ← mul_pow]
        ring
    _ ≤ 3 * (24 / 25 : ℝ) ^ (ℓ / 5) :=
        mul_le_mul hconst (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (by norm_num)

theorem prob_not_inWindow_le (ℓ : ℕ) :
    (∑' v : Fin ℓ → ℕ, if ¬ inWindow ℓ v then wordWeight v else 0) ≤
      6 * (24 / 25 : ℝ) ^ (ℓ / 5) := by
  have hle : ∀ v : Fin ℓ → ℕ,
      (if ¬ inWindow ℓ v then wordWeight v else 0) ≤
        (if 5 * wordSum v < 9 * ℓ then wordWeight v else 0) +
        (if 11 * ℓ < 5 * wordSum v then wordWeight v else 0) := by
    intro v
    unfold inWindow
    by_cases h1 : 5 * wordSum v < 9 * ℓ <;> by_cases h2 : 11 * ℓ < 5 * wordSum v
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left h2]; linarith [wordWeight_nonneg v]
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right h2]; linarith
    · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]; linarith
    · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]; linarith
  have hs1 := summable_wordWeight_ite ℓ (fun v => 5 * wordSum v < 9 * ℓ)
  have hs2 := summable_wordWeight_ite ℓ (fun v => 11 * ℓ < 5 * wordSum v)
  calc (∑' v : Fin ℓ → ℕ, if ¬ inWindow ℓ v then wordWeight v else 0)
      ≤ ∑' v : Fin ℓ → ℕ,
          ((if 5 * wordSum v < 9 * ℓ then wordWeight v else 0) +
           (if 11 * ℓ < 5 * wordSum v then wordWeight v else 0)) :=
        Summable.tsum_le_tsum hle (summable_wordWeight_ite ℓ _) (hs1.add hs2)
    _ = (∑' v : Fin ℓ → ℕ, if 5 * wordSum v < 9 * ℓ then wordWeight v else 0) +
        (∑' v : Fin ℓ → ℕ, if 11 * ℓ < 5 * wordSum v then wordWeight v else 0) :=
        Summable.tsum_add hs1 hs2
    _ ≤ 3 * (24 / 25 : ℝ) ^ (ℓ / 5) + 3 * (24 / 25 : ℝ) ^ (ℓ / 5) :=
        add_le_add (prob_lower_tail_le ℓ) (prob_upper_tail_le ℓ)
    _ = 6 * (24 / 25 : ℝ) ^ (ℓ / 5) := by ring

/-! ## Section 2: Growing-Block Geometry & Nested Good Prefix Sets -/

/-- Exponentially growing prefix lengths `L_{k+1} = L_k + ⌊L_k / 20⌋`. -/
def L_seq (L₁ : ℕ) : ℕ → ℕ
  | 0 => L₁
  | k + 1 => L_seq L₁ k + L_seq L₁ k / 20

def ell_seq (L₁ k : ℕ) : ℕ := L_seq L₁ k / 20
def r_seq (L₁ k : ℕ) : ℕ := L_seq L₁ k / 20
def m_seq (L₁ k : ℕ) : ℕ := ell_seq L₁ k + r_seq L₁ (k + 1)
def Amin_seq (L₁ k : ℕ) : ℕ := (9 * L_seq L₁ k + 4) / 5
def Amax_seq (L₁ k : ℕ) : ℕ := (11 * L_seq L₁ k) / 5

theorem L_seq_succ (L₁ k : ℕ) : L_seq L₁ (k + 1) = L_seq L₁ k + ell_seq L₁ k := rfl

theorem L_seq_ge_base {L₁ : ℕ} (k : ℕ) : L₁ ≤ L_seq L₁ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [L_seq]; omega

theorem L_seq_ge_add {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ) : L₁ + 100 * k ≤ L_seq L₁ k := by
  induction k with
  | zero => simp [L_seq]
  | succ k ih =>
    have hge : 2000 ≤ L_seq L₁ k := hL.trans (L_seq_ge_base k)
    rw [L_seq]
    omega

theorem r_seq_pos {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ) : 1 ≤ r_seq L₁ k := by
  have hge : 2000 ≤ L_seq L₁ k := hL.trans (L_seq_ge_base k)
  unfold r_seq; omega

theorem r_seq_le_m_seq (L₁ k : ℕ) : r_seq L₁ k ≤ m_seq L₁ k := by
  unfold r_seq m_seq ell_seq; omega

theorem L_seq_le_25_r_seq {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ) :
    L_seq L₁ k ≤ 25 * r_seq L₁ k := by
  have hge : 2000 ≤ L_seq L₁ k := hL.trans (L_seq_ge_base k)
  unfold r_seq; omega

theorem L_seq_geom {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ) :
    (L₁ : ℝ) * (26 / 25 : ℝ) ^ k ≤ (L_seq L₁ k : ℝ) := by
  induction k with
  | zero => simp [L_seq]
  | succ k ih =>
    have hge : 2000 ≤ L_seq L₁ k := hL.trans (L_seq_ge_base k)
    have hstep_nat : 26 * L_seq L₁ k ≤ 25 * L_seq L₁ (k + 1) := by
      rw [L_seq]; omega
    have hstep : (26 / 25 : ℝ) * (L_seq L₁ k : ℝ) ≤ (L_seq L₁ (k + 1) : ℝ) := by
      have : (26 : ℝ) * (L_seq L₁ k : ℝ) ≤ 25 * (L_seq L₁ (k + 1) : ℝ) := by exact_mod_cast hstep_nat
      linarith
    calc (L₁ : ℝ) * (26 / 25 : ℝ) ^ (k + 1)
        = (26 / 25 : ℝ) * ((L₁ : ℝ) * (26 / 25 : ℝ) ^ k) := by rw [pow_succ]; ring
      _ ≤ (26 / 25 : ℝ) * (L_seq L₁ k : ℝ) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ (L_seq L₁ (k + 1) : ℝ) := hstep

theorem eight_m_seq_le (L₁ k : ℕ) : 8 * m_seq L₁ k ≤ L_seq L₁ k := by
  unfold m_seq ell_seq r_seq
  rw [L_seq]
  omega

theorem three_pow_le_two_pow_Amin (L₁ k : ℕ) :
    3 ^ (L_seq L₁ k + m_seq L₁ k) ≤ 2 ^ Amin_seq L₁ k := by
  have h8 : 8 * (L_seq L₁ k + m_seq L₁ k) ≤ 9 * L_seq L₁ k := by
    have := eight_m_seq_le L₁ k; omega
  have h10 : 16 * (L_seq L₁ k + m_seq L₁ k) ≤ 10 * Amin_seq L₁ k := by
    unfold Amin_seq; omega
  have h310 : 3 ^ 10 ≤ 2 ^ 16 := by decide
  have hpow10 : (3 ^ (L_seq L₁ k + m_seq L₁ k)) ^ 10 ≤ (2 ^ Amin_seq L₁ k) ^ 10 := by
    calc (3 ^ (L_seq L₁ k + m_seq L₁ k)) ^ 10
        = (3 ^ 10) ^ (L_seq L₁ k + m_seq L₁ k) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 ^ 16) ^ (L_seq L₁ k + m_seq L₁ k) := Nat.pow_le_pow_left h310 _
      _ = 2 ^ (16 * (L_seq L₁ k + m_seq L₁ k)) := by rw [← pow_mul]
      _ ≤ 2 ^ (10 * Amin_seq L₁ k) := Nat.pow_le_pow_right (by decide) h10
      _ = (2 ^ Amin_seq L₁ k) ^ 10 := by rw [mul_comm, pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp hpow10

theorem wordRbo_universal_le {ℓ : ℕ} (v : Fin ℓ → ℕ) :
    wordRbo v ≤ (3 / 2 : ℝ) ^ ℓ := by
  rw [wordRbo_eq_sum]
  have hterm : ∀ i : Fin ℓ,
      (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum v i ≤ (2 : ℝ)⁻¹ * (3 / 2 : ℝ) ^ i.val := by
    intro i
    have hpre : i.val + 1 ≤ prefixSum v i := by
      unfold prefixSum
      have hcard : (Finset.univ.filter (fun j : Fin ℓ => j ≤ i)).card = i.val + 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin ℓ => j ≤ i)) =
            (Finset.range (i.val + 1)).attach.image
              (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) i.isLt⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj
            refine ⟨j.val, Nat.lt_succ_of_le hj, rfl⟩
          · rintro ⟨k, hk, hkj⟩
            have hval : j.val = k := by simpa using congrArg Fin.val hkj.symm
            exact Nat.le_of_lt_succ (hval ▸ hk)
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
          Finset.card_attach, Finset.card_range]
      calc i.val + 1 = ∑ _j ∈ Finset.univ.filter (fun j : Fin ℓ => j ≤ i), 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j ≤ i), (v j + 1) :=
            Finset.sum_le_sum (fun _ _ => by omega)
    have hpow : (2 : ℝ)⁻¹ ^ prefixSum v i ≤ (2 : ℝ)⁻¹ ^ (i.val + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hpre
    calc (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum v i
        ≤ (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ (i.val + 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ)⁻¹ * (3 / 2 : ℝ) ^ i.val := by
          rw [pow_succ, div_eq_mul_inv, mul_pow]; ring
  calc ∑ i : Fin ℓ, (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum v i
      ≤ ∑ i : Fin ℓ, (2 : ℝ)⁻¹ * (3 / 2 : ℝ) ^ i.val := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, (3 / 2 : ℝ) ^ k := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    _ = (3 / 2 : ℝ) ^ ℓ - 1 := by
        rw [geom_sum_eq (by norm_num : (3 / 2 : ℝ) ≠ 1)]; ring
    _ ≤ (3 / 2 : ℝ) ^ ℓ := by linarith

/-- Contraction bound for appending a step block of length `L / 20` onto a word with `5 * S(u) ≥ 9 * L`. -/
theorem rbo_tail_step_le {L : ℕ} {u : Fin L → ℕ} (hu : 9 * L ≤ 5 * wordSum u)
    (v : Fin (L / 20) → ℕ) :
    ((3 : ℝ) ^ L * (2 : ℝ)⁻¹ ^ wordSum u) * wordRbo v ≤ (9 / 10 : ℝ) ^ L := by
  have h1 : ((3 : ℝ) ^ L * (2 : ℝ)⁻¹ ^ wordSum u) * wordRbo v ≤
      ((3 : ℝ) ^ L * (2 : ℝ)⁻¹ ^ wordSum u) * (3 / 2 : ℝ) ^ (L / 20) :=
    mul_le_mul_of_nonneg_left (wordRbo_universal_le v) (by positivity)
  have h2 : (((3 : ℝ) ^ L * (2 : ℝ)⁻¹ ^ wordSum u) * (3 / 2 : ℝ) ^ (L / 20)) ^ 20 ≤
      ((9 / 10 : ℝ) ^ L) ^ 20 := by
    have h20S : 36 * L ≤ 20 * wordSum u := by omega
    have h20div : 20 * (L / 20) ≤ L := by omega
    have hpow2 : (2 : ℝ)⁻¹ ^ (20 * wordSum u) ≤ (2 : ℝ)⁻¹ ^ (36 * L) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) h20S
    have hpow32 : (3 / 2 : ℝ) ^ (20 * (L / 20)) ≤ (3 / 2 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) h20div
    have hnum : (3 : ℝ) ^ 20 * (2 : ℝ)⁻¹ ^ 36 * (3 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ 20 := by norm_num
    calc (((3 : ℝ) ^ L * (2 : ℝ)⁻¹ ^ wordSum u) * (3 / 2 : ℝ) ^ (L / 20)) ^ 20
        = (3 : ℝ) ^ (20 * L) * (2 : ℝ)⁻¹ ^ (20 * wordSum u) * (3 / 2 : ℝ) ^ (20 * (L / 20)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1; congr 1
          · rw [mul_comm]
          · rw [mul_comm]
          · rw [mul_comm]
      _ ≤ (3 : ℝ) ^ (20 * L) * (2 : ℝ)⁻¹ ^ (36 * L) * (3 / 2 : ℝ) ^ L := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hpow32 (by positivity) (by positivity)
      _ = ((3 : ℝ) ^ 20 * (2 : ℝ)⁻¹ ^ 36 * (3 / 2 : ℝ)) ^ L := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ ((9 / 10 : ℝ) ^ 20) ^ L := pow_le_pow_left₀ (by positivity) hnum L
      _ = ((9 / 10 : ℝ) ^ L) ^ 20 := by rw [← pow_mul, mul_comm, pow_mul]
  exact h1.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp h2)

/-- Nested good prefix sets `G_k ⊆ (Fin (L_seq L₁ k) → ℕ)` with `B₀ = 10⁶`. -/
def goodG (L₁ : ℕ) : (k : ℕ) → (Fin (L_seq L₁ k) → ℕ) → Prop
  | 0 => fun u => inWindow L₁ u ∧ wordRbo u ≤ (10 ^ 6 : ℝ)
  | k + 1 => concatPred (goodG L₁ k) (inWindow (ell_seq L₁ k))

theorem goodG_inWindow {L₁ : ℕ} (k : ℕ) (u : Fin (L_seq L₁ k) → ℕ) (hu : goodG L₁ k u) :
    inWindow (L_seq L₁ k) u := by
  induction k with
  | zero => exact hu.1
  | succ k ih =>
    have hpre := ih (wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u) hu.1
    have hsuf := hu.2
    have hrecon : Fin.append (wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u)
        (wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u) = u :=
      (wordAppendEquiv (L_seq L₁ k) (ell_seq L₁ k)).right_inv u
    have hsum : wordSum u = wordSum (wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u) +
        wordSum (wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u) := by
      conv_lhs => rw [← hrecon]
      exact wordSum_append _ _
    unfold inWindow at hpre hsuf ⊢
    have hLs : L_seq L₁ (k + 1) = L_seq L₁ k + ell_seq L₁ k := rfl
    have heq_suf : wordSuffix (L_seq L₁ k) (L_seq L₁ k / 20) u =
        wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u := rfl
    rw [heq_suf] at hsuf
    rw [hsum]
    omega

theorem goodG_rbo_sum_le {L₁ : ℕ} (k : ℕ) (u : Fin (L_seq L₁ k) → ℕ) (hu : goodG L₁ k u) :
    wordRbo u ≤ (10 ^ 6 : ℝ) + ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ L_seq L₁ j := by
  induction k with
  | zero => simp [hu.2]
  | succ k ih =>
    set p := wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u
    set s := wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u
    have hrecon : Fin.append p s = u := (wordAppendEquiv (L_seq L₁ k) (ell_seq L₁ k)).right_inv u
    have hrbo : wordRbo u = wordRbo p + ((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum p) * wordRbo s := by
      conv_lhs => rw [← hrecon]
      exact wordRbo_append p s
    have hih := ih p hu.1
    have hwin := (goodG_inWindow k p hu.1).1
    have hstep := rbo_tail_step_le hwin s
    have hstep' : ((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum p) * wordRbo s ≤ (9 / 10 : ℝ) ^ L_seq L₁ k := hstep
    rw [hrbo, Finset.sum_range_succ]
    linarith

theorem goodG_bounds {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ) (u : Fin (L_seq L₁ k) → ℕ)
    (hu : goodG L₁ k u) :
    Amin_seq L₁ k ≤ wordSum u ∧ wordSum u ≤ Amax_seq L₁ k ∧ wordRbo u ≤ (10 ^ 6 + 1 : ℝ) := by
  have hwin := goodG_inWindow k u hu
  unfold inWindow at hwin
  refine ⟨by unfold Amin_seq; omega, by unfold Amax_seq; omega, ?_⟩
  have hsum_le : ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ L_seq L₁ j ≤ 1 := by
    have hterm : ∀ j ∈ Finset.range k, (9 / 10 : ℝ) ^ L_seq L₁ j ≤ (9 / 10 : ℝ) ^ (2000 + j) := by
      intro j _
      have hge : 2000 + j ≤ L_seq L₁ j := by
        have := L_seq_ge_add hL j; omega
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hge
    have hgeom : ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ (2000 + j) ≤ 10 * (9 / 10 : ℝ) ^ 2000 := by
      have hpull : ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ (2000 + j) =
          (9 / 10 : ℝ) ^ 2000 * ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => pow_add _ _ _)
      rw [hpull, geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
      have hle10 : ((9 / 10 : ℝ) ^ k - 1) / ((9 / 10 : ℝ) - 1) ≤ 10 := by
        have hpos : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ k := by positivity
        have heq : ((9 / 10 : ℝ) ^ k - 1) / ((9 / 10 : ℝ) - 1) = 10 * (1 - (9 / 10 : ℝ) ^ k) := by ring
        rw [heq]; linarith
      calc (9 / 10 : ℝ) ^ 2000 * (((9 / 10 : ℝ) ^ k - 1) / (9 / 10 - 1))
          ≤ (9 / 10 : ℝ) ^ 2000 * 10 := mul_le_mul_of_nonneg_left hle10 (by positivity)
        _ = 10 * (9 / 10 : ℝ) ^ 2000 := mul_comm _ _
    have h10 : 10 * (9 / 10 : ℝ) ^ 2000 ≤ 1 := by
      have h5 : (9 / 10 : ℝ) ^ 5 ≤ 6 / 10 := by norm_num
      have h25 : (9 / 10 : ℝ) ^ 25 ≤ 1 / 10 := by
        calc (9 / 10 : ℝ) ^ 25 = ((9 / 10 : ℝ) ^ 5) ^ 5 := by rw [← pow_mul]
          _ ≤ (6 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h5 5
          _ ≤ 1 / 10 := by norm_num
      calc 10 * (9 / 10 : ℝ) ^ 2000
          ≤ 10 * (9 / 10 : ℝ) ^ 25 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) (by norm_num)
        _ ≤ 10 * (1 / 10) := by linarith
        _ = 1 := by norm_num
    exact (Finset.sum_le_sum hterm).trans (hgeom.trans h10)
  linarith [goodG_rbo_sum_le k u hu]

/-! ## Section 3: Base Cylinder Pigeonhole & Growing-Block Telescoping (`Lemma 2.3`) -/

private theorem tsum_ite_congr_dec {α : Type*} {P : α → Prop} {d₁ d₂ : DecidablePred P} (f : α → ℝ) :
    (∑' a, @ite ℝ (P a) (d₁ a) (f a) 0) = (∑' a, @ite ℝ (P a) (d₂ a) (f a) 0) :=
  tsum_congr (fun a => by by_cases h : P a <;> simp [h])

theorem prob_goodG_zero_ge {L₁ : ℕ} (hL : 2000 ≤ L₁) :
    (98 / 100 : ℝ) ≤ ∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0 := by
  have hcomp : ∀ u : Fin L₁ → ℕ,
      wordWeight u ≤ (if goodG L₁ 0 u then wordWeight u else 0) +
        (if ¬ inWindow L₁ u then wordWeight u else 0) +
        (if (10 ^ 6 : ℝ) < wordRbo u then wordWeight u else 0) := by
    intro u
    unfold goodG
    by_cases h1 : inWindow L₁ u <;> by_cases h2 : wordRbo u ≤ (10 ^ 6 : ℝ)
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right (not_not.mpr h1), ite_eq_right (not_lt.mpr h2)]
      linarith
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (not_not.mpr h1), ite_eq_left (lt_of_not_ge h2)]
      linarith
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_left h1]
      split_ifs <;> linarith [wordWeight_nonneg u]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_left h1, ite_eq_left (lt_of_not_ge h2)]
      linarith [wordWeight_nonneg u]
  have hsG : Summable (fun u : Fin L₁ → ℕ => if goodG L₁ 0 u then wordWeight u else 0) :=
    @summable_wordWeight_ite L₁ (goodG L₁ 0) (fun u => propDecidable _)
  have hsW : Summable (fun u : Fin L₁ → ℕ => if ¬ inWindow L₁ u then wordWeight u else 0) :=
    @summable_wordWeight_ite L₁ (fun u => ¬ inWindow L₁ u) (fun u => instDecidableNot)
  have hsR : Summable (fun u : Fin L₁ → ℕ => if (10 ^ 6 : ℝ) < wordRbo u then wordWeight u else 0) :=
    @summable_wordWeight_ite L₁ (fun u => (10 ^ 6 : ℝ) < wordRbo u) (fun u => propDecidable _)
  have h1 : (1 : ℝ) ≤ (∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0) +
      (∑' u : Fin L₁ → ℕ, if ¬ inWindow L₁ u then wordWeight u else 0) +
      (∑' u : Fin L₁ → ℕ, if (10 ^ 6 : ℝ) < wordRbo u then wordWeight u else 0) := by
    rw [← tsum_wordWeight L₁]
    calc (∑' u : Fin L₁ → ℕ, wordWeight u)
        ≤ ∑' u : Fin L₁ → ℕ,
            (((if goodG L₁ 0 u then wordWeight u else 0) +
              (if ¬ inWindow L₁ u then wordWeight u else 0)) +
              (if (10 ^ 6 : ℝ) < wordRbo u then wordWeight u else 0)) :=
          Summable.tsum_le_tsum hcomp (summable_wordWeight L₁) ((hsG.add hsW).add hsR)
      _ = (∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0) +
          (∑' u : Fin L₁ → ℕ, if ¬ inWindow L₁ u then wordWeight u else 0) +
          (∑' u : Fin L₁ → ℕ, if (10 ^ 6 : ℝ) < wordRbo u then wordWeight u else 0) := by
          rw [Summable.tsum_add (hsG.add hsW) hsR, Summable.tsum_add hsG hsW]
  have hW_le : (∑' u : Fin L₁ → ℕ, if ¬ inWindow L₁ u then wordWeight u else 0) ≤ 6 / 1000 := by
    have hpow : (24 / 25 : ℝ) ^ (L₁ / 5) ≤ 1 / 1000 := by
      have h5 : (24 / 25 : ℝ) ^ 5 ≤ 82 / 100 := by norm_num
      have h20 : (24 / 25 : ℝ) ^ 20 ≤ 1 / 2 := by
        calc (24 / 25 : ℝ) ^ 20 = ((24 / 25 : ℝ) ^ 5) ^ 4 := by rw [← pow_mul]
          _ ≤ (82 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h5 4
          _ ≤ 1 / 2 := by norm_num
      have h200 : (24 / 25 : ℝ) ^ 200 ≤ (1 / 2 : ℝ) ^ 10 := by
        calc (24 / 25 : ℝ) ^ 200 = ((24 / 25 : ℝ) ^ 20) ^ 10 := by rw [← pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) h20 10
      have hge : 200 ≤ L₁ / 5 := by omega
      calc (24 / 25 : ℝ) ^ (L₁ / 5) ≤ (24 / 25 : ℝ) ^ 200 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hge
        _ ≤ (1 / 2 : ℝ) ^ 10 := h200
        _ ≤ 1 / 1000 := by norm_num
    linarith [prob_not_inWindow_le L₁]
  have hR_le : (∑' u : Fin L₁ → ℕ, if (10 ^ 6 : ℝ) < wordRbo u then wordWeight u else 0) ≤ 11 / 1000 := by
    have hsq106 : Real.sqrt (10 ^ 6 : ℝ) = 1000 := by
      rw [show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hden : (1 / 11 : ℝ) ≤ 2 * Real.sqrt 2 - 1 - Real.sqrt 3 := by
      have h2 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h3 : Real.sqrt 3 < (1.733 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hinv : (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ ≤ 11 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hmark := prob_rbo_gt_le L₁ (B₀ := 10 ^ 6) (by norm_num)
    rw [hsq106] at hmark
    linarith
  have hG_eq : (∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0) =
      ∑' u : Fin L₁ → ℕ, @ite ℝ (goodG L₁ 0 u) (propDecidable _) (wordWeight u) 0 :=
    tsum_ite_congr_dec wordWeight
  have h1' : (1 : ℝ) ≤
      (∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0) + (6 / 1000 : ℝ) + (11 / 1000 : ℝ) := by
    have hW' : (∑' u : Fin L₁ → ℕ, @ite ℝ (¬ inWindow L₁ u) instDecidableNot (wordWeight u) 0) ≤ 6 / 1000 :=
      (tsum_ite_congr_dec wordWeight).trans_le hW_le
    have hR' : (∑' u : Fin L₁ → ℕ, @ite ℝ ((10 ^ 6 : ℝ) < wordRbo u) (propDecidable _) (wordWeight u) 0) ≤ 11 / 1000 :=
      (tsum_ite_congr_dec wordWeight).trans_le hR_le
    have hG' : (∑' u : Fin L₁ → ℕ, @ite ℝ (goodG L₁ 0 u) (propDecidable _) (wordWeight u) 0) =
        ∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0 :=
      tsum_ite_congr_dec wordWeight
    have hsum_le : ((∑' u : Fin L₁ → ℕ, @ite ℝ (goodG L₁ 0 u) (propDecidable _) (wordWeight u) 0) +
        (∑' u : Fin L₁ → ℕ, @ite ℝ (¬ inWindow L₁ u) instDecidableNot (wordWeight u) 0)) +
        (∑' u : Fin L₁ → ℕ, @ite ℝ ((10 ^ 6 : ℝ) < wordRbo u) (propDecidable _) (wordWeight u) 0) ≤
        (∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0) + 6 / 1000 + 11 / 1000 := by
      rw [hG']; linarith
    have h1_eq : (1 : ℝ) ≤
        ((∑' u : Fin L₁ → ℕ, @ite ℝ (goodG L₁ 0 u) (propDecidable _) (wordWeight u) 0) +
         (∑' u : Fin L₁ → ℕ, @ite ℝ (¬ inWindow L₁ u) instDecidableNot (wordWeight u) 0)) +
         (∑' u : Fin L₁ → ℕ, @ite ℝ ((10 ^ 6 : ℝ) < wordRbo u) (propDecidable _) (wordWeight u) 0) := by
      convert h1 using 2
    exact h1_eq.trans hsum_le
  linarith

private theorem card_units_zmod_pow_three {p : ℕ} (hp : 1 ≤ p) :
    (Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val)).card = 2 * 3 ^ (p - 1) := by
  have hpow : 3 ^ p = 3 * 3 ^ (p - 1) := by
    cases p with
    | zero => omega
    | succ p' => rw [Nat.add_sub_cancel, pow_succ']
  have hdvd_card : (Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val)).card = 3 ^ (p - 1) := by
    have hbij : Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val) =
        (Finset.range (3 ^ (p - 1))).image (fun k => ((3 * k : ℕ) : ZMod (3 ^ p))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h3
        refine ⟨x.val / 3, ?_, ?_⟩
        · have hxlt : x.val < 3 * 3 ^ (p - 1) := hpow ▸ ZMod.val_lt x
          omega
        · rw [Nat.mul_div_cancel' h3, ZMod.natCast_zmod_val]
      · rintro ⟨k, hk, rfl⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact dvd_mul_right 3 k
    rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have htot : (Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val)).card +
      (Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val)).card = 3 ^ p := by
    have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val))
        (Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
    have hunion : Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val) ∪
        Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  omega

theorem exists_base_cylinder {L₁ : ℕ} (hL : 2000 ≤ L₁) :
    ∃ z₀ : ZMod (3 ^ (L₁ + r_seq L₁ 0)),
      ¬ 3 ∣ z₀.val ∧ (147 / 100 : ℝ) ≤ h_res L₁ (r_seq L₁ 0) (goodG L₁ 0) z₀ := by
  set p₀ := L₁ + r_seq L₁ 0
  have hp₀ : 1 ≤ p₀ := by omega
  set U := Finset.univ.filter (fun x : ZMod (3 ^ p₀) => ¬ 3 ∣ x.val)
  have hUcard : U.card = 2 * 3 ^ (p₀ - 1) := card_units_zmod_pow_three hp₀
  have hsum_all : (98 / 100 : ℝ) * (3 : ℝ) ^ p₀ ≤
      ∑ x : ZMod (3 ^ p₀), h_res L₁ (r_seq L₁ 0) (goodG L₁ 0) x := by
    have h1 := h_res_sum_eq L₁ (r_seq L₁ 0) (goodG L₁ 0)
    have h2 := prob_goodG_zero_ge hL
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ p₀ := by positivity
    have h3eq : ∑ x : ZMod (3 ^ p₀), h_res L₁ (r_seq L₁ 0) (goodG L₁ 0) x =
        (3 : ℝ) ^ p₀ * ∑' u : Fin L₁ → ℕ, if goodG L₁ 0 u then wordWeight u else 0 := by
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h3pos), one_mul]
    rw [h3eq]
    nlinarith
  have hsum_U : ∑ x ∈ U, h_res L₁ (r_seq L₁ 0) (goodG L₁ 0) x =
      ∑ x : ZMod (3 ^ p₀), h_res L₁ (r_seq L₁ 0) (goodG L₁ 0) x := by
    refine Finset.sum_subset (Finset.subset_univ U) (fun x _ hx => ?_)
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    exact h_res_zero_mod_three hp₀ (goodG L₁ 0) hx
  by_contra hall
  push Not at hall
  have hlt : ∑ x ∈ U, h_res L₁ (r_seq L₁ 0) (goodG L₁ 0) x < (U.card : ℝ) * (147 / 100 : ℝ) := by
    have hne : U.Nonempty := by
      rw [← Finset.card_pos, hUcard]; positivity
    calc ∑ x ∈ U, h_res L₁ (r_seq L₁ 0) (goodG L₁ 0) x
        < ∑ _x ∈ U, (147 / 100 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne (fun x hx => hall x (Finset.mem_filter.mp hx).2)
      _ = (U.card : ℝ) * (147 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpow : (3 : ℝ) ^ p₀ = 3 * (3 : ℝ) ^ (p₀ - 1) := by
    have : p₀ = (p₀ - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hUcast : (U.card : ℝ) = 2 * (3 : ℝ) ^ (p₀ - 1) := by exact_mod_cast hUcard
  rw [hsum_U] at hlt
  rw [hUcast] at hlt
  rw [hpow] at hsum_all
  linarith

private theorem bernoulli_decay_bound (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (24 / 25 : ℝ) ^ n ≤ 48 * (49 / 50 : ℝ) ^ n := by
  have hbern : 1 + (n : ℝ) * (1 / 48 : ℝ) ≤ (1 + (1 / 48 : ℝ)) ^ n :=
    one_add_mul_le_pow (by norm_num) n
  have hle : ((n + 1 : ℕ) : ℝ) ≤ 48 * (49 / 48 : ℝ) ^ n := by
    push_cast
    have h49 : (1 : ℝ) + 1 / 48 = 49 / 48 := by norm_num
    rw [h49] at hbern
    linarith
  calc ((n + 1 : ℕ) : ℝ) * (24 / 25 : ℝ) ^ n
      ≤ (48 * (49 / 48 : ℝ) ^ n) * (24 / 25 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 48 * ((49 / 48 : ℝ) * (24 / 25 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = 48 * (49 / 50 : ℝ) ^ n := by norm_num

private theorem zmod_cast_val_eq {N₁ N₂ : ℕ} (h : N₁ = N₂) (x : ZMod (3 ^ N₁)) :
    (cast (by rw [h]) x : ZMod (3 ^ N₂)).val = x.val := by
  subst h; rfl

private theorem zmod_cast_cast_eq {N₁ N₂ : ℕ} (h₁ : N₁ = N₂) (h₂ : N₂ = N₁) (x : ZMod (3 ^ N₁)) :
    (cast (by rw [h₂]) (cast (by rw [h₁]) x : ZMod (3 ^ N₂)) : ZMod (3 ^ N₁)) = x := by
  subst h₁; rfl

/-- One-step telescoping bound in Lemma 2.3 (Term I + Term II). -/
theorem telescoping_step_bound {C : ℝ} (hC : 0 ≤ C)
    (h_tao : ∀ m n : ℕ, 1 ≤ m → m ≤ n → oscL1 m n ≤ C / (m : ℝ) ^ 3)
    {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ)
    (x : ZMod (3 ^ (L_seq L₁ (k + 1) + r_seq L₁ (k + 1)))) :
    let x' : ZMod (3 ^ (L_seq L₁ k + m_seq L₁ k)) := cast (by rw [L_seq_succ, m_seq, add_assoc]) x
    h_res (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) (ZMod.cast x') -
      h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG L₁ (k + 1)) x ≤
      ((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k +
      ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ k := by
  intro x'
  have hcast_back : (cast (by rw [m_seq, add_assoc]) x' :
      ZMod (3 ^ (L_seq L₁ k + ell_seq L₁ k + r_seq L₁ (k + 1)))) = x :=
    zmod_cast_cast_eq (by rw [L_seq_succ, m_seq, add_assoc]) (by rw [L_seq_succ, m_seq, add_assoc]) x
  have hdecomp : h_res (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) (ZMod.cast x') -
      h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG L₁ (k + 1)) x =
      -(h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
        h_res (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) (ZMod.cast x')) +
      (h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
        h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG L₁ (k + 1)) x) := by ring
  rw [hdecomp]
  have hLk_ge : 2000 ≤ L_seq L₁ k := hL.trans (L_seq_ge_base k)
  have hA : Amin_seq L₁ k ≤ Amax_seq L₁ k := by unfold Amin_seq Amax_seq; omega
  have h32 : 3 ^ (L_seq L₁ k + m_seq L₁ k) ≤ 2 ^ Amin_seq L₁ k := three_pow_le_two_pow_Amin L₁ k
  have hG : ∀ u, goodG L₁ k u → Amin_seq L₁ k ≤ wordSum u ∧ wordSum u ≤ Amax_seq L₁ k ∧
      wordRbo u ≤ (10 ^ 6 + 1 : ℝ) := fun u hu => goodG_bounds hL k u hu
  have hcoeff : 2 + ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) * (10 ^ 6 + 1 : ℝ) ≤
      (10 ^ 6 + 3 : ℝ) * (L_seq L₁ k : ℝ) := by
    have hdiff : Amax_seq L₁ k - Amin_seq L₁ k + 1 ≤ L_seq L₁ k := by
      unfold Amax_seq Amin_seq; omega
    have hdiff_r : ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) ≤ (L_seq L₁ k : ℝ) := by
      exact_mod_cast hdiff
    have hLk_r : (1 : ℝ) ≤ (L_seq L₁ k : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_seq L₁ k)
    nlinarith
  -- Term (I) bound
  have hI : -(h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
        h_res (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) (ZMod.cast x')) ≤
      ((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by
    have h1 := h_res_sub_coarse_eq (r_seq_le_m_seq L₁ k) (goodG L₁ k) x'
    have h2 := lemma_2_1_L1_to_Linf (by norm_num : (0 : ℝ) ≤ 10 ^ 6 + 1) hA h32 (goodG L₁ k) hG x'
      (fun z₂ => h_m (m_seq L₁ k) z₂ - h_m (r_seq L₁ k) (ZMod.cast z₂))
    have hosc : ((3 : ℝ) ^ m_seq L₁ k)⁻¹ *
        ∑ z₂ : ZMod (3 ^ m_seq L₁ k), |h_m (m_seq L₁ k) z₂ - h_m (r_seq L₁ k) (ZMod.cast z₂)| ≤
        C / (r_seq L₁ k : ℝ) ^ 3 :=
      h_tao (r_seq L₁ k) (m_seq L₁ k) (r_seq_pos hL k) (r_seq_le_m_seq L₁ k)
    have hrk_pos : (0 : ℝ) < (r_seq L₁ k : ℝ) := by exact_mod_cast r_seq_pos hL k
    have hLk_pos : (0 : ℝ) < (L_seq L₁ k : ℝ) := by positivity
    have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
    have hinv_r : (L_seq L₁ k : ℝ) / (r_seq L₁ k : ℝ) ^ 3 ≤ 25 ^ 3 / (L_seq L₁ k : ℝ) ^ 2 := by
      have h25r : (L_seq L₁ k : ℝ) ≤ 25 * (r_seq L₁ k : ℝ) := by exact_mod_cast L_seq_le_25_r_seq hL k
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcube : (L_seq L₁ k : ℝ) ^ 3 ≤ (25 * (r_seq L₁ k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h25r 3
      nlinarith
    have hinv_L : (1 : ℝ) / (L_seq L₁ k : ℝ) ^ 2 ≤
        ((1 : ℝ) / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by
      have hgeom := L_seq_geom hL k
      have hsq : ((L₁ : ℝ) * (26 / 25 : ℝ) ^ k) ^ 2 ≤ (L_seq L₁ k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgeom 2
      have hpos_lhs : (0 : ℝ) < ((L₁ : ℝ) * (26 / 25 : ℝ) ^ k) ^ 2 := by positivity
      calc (1 : ℝ) / (L_seq L₁ k : ℝ) ^ 2
          ≤ (1 : ℝ) / ((L₁ : ℝ) * (26 / 25 : ℝ) ^ k) ^ 2 :=
            one_div_le_one_div_of_le hpos_lhs hsq
        _ = ((1 : ℝ) / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
            have h1 : ((26 / 25 : ℝ) ^ 2) ^ k ≠ 0 := by positivity
            have h2 : (L₁ : ℝ) ^ 2 ≠ 0 := by positivity
            have hcancel : ((26 / 25 : ℝ) ^ 2) ^ k * ((25 / 26 : ℝ) ^ 2) ^ k = 1 := by
              rw [← mul_pow, ← mul_pow]; norm_num
            field_simp
            linarith [hcancel]
    calc -(h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
            h_res (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) (ZMod.cast x'))
        ≤ |h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
            h_res (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) (ZMod.cast x')| := neg_le_abs _
      _ ≤ (2 + ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) * (10 ^ 6 + 1 : ℝ)) *
            (((3 : ℝ) ^ m_seq L₁ k)⁻¹ *
              ∑ z₂ : ZMod (3 ^ m_seq L₁ k), |h_m (m_seq L₁ k) z₂ - h_m (r_seq L₁ k) (ZMod.cast z₂)|) := by
            rw [h1]; exact h2
      _ ≤ ((10 ^ 6 + 3 : ℝ) * (L_seq L₁ k : ℝ)) * (C / (r_seq L₁ k : ℝ) ^ 3) :=
            mul_le_mul hcoeff hosc (by positivity) (by positivity)
      _ = (10 ^ 6 + 3 : ℝ) * C * ((L_seq L₁ k : ℝ) / (r_seq L₁ k : ℝ) ^ 3) := by ring
      _ ≤ (10 ^ 6 + 3 : ℝ) * C * (25 ^ 3 / (L_seq L₁ k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_r (by positivity)
      _ = (10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C * (1 / (L_seq L₁ k : ℝ) ^ 2) := by ring
      _ ≤ (10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C * (((1 : ℝ) / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_left hinv_L (by positivity)
      _ = ((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by ring
  -- Term (II) bound
  have hII : h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
        h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG L₁ (k + 1)) x ≤
      ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ k := by
    have h1 := h_res_sub_concat_eq (L_seq L₁ k) (ell_seq L₁ k) (r_seq L₁ (k + 1))
      (goodG L₁ k) (inWindow (ell_seq L₁ k)) x'
    have h1' : h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
        h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG L₁ (k + 1)) x =
        ∑ z₂ : ZMod (3 ^ m_seq L₁ k), W_kernel (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' z₂ *
          h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂ := by
      change h_res (L_seq L₁ k) (ell_seq L₁ k + r_seq L₁ (k + 1)) (goodG L₁ k) x' -
          h_res (L_seq L₁ k + ell_seq L₁ k) (r_seq L₁ (k + 1)) (concatPred (goodG L₁ k) (inWindow (ell_seq L₁ k))) x = _
      rw [← hcast_back]
      exact h1
    have h2 := lemma_2_1_L1_to_Linf (by norm_num : (0 : ℝ) ≤ 10 ^ 6 + 1) hA h32 (goodG L₁ k) hG x'
      (fun z₂ => h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂)
    have habs_eq : ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
        |h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂| =
        ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
          h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂ :=
      Finset.sum_congr rfl (fun z₂ _ => abs_of_nonneg (h_res_nonneg _ _ _ _))
    have hL1_bad : ((3 : ℝ) ^ m_seq L₁ k)⁻¹ *
        ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
          |h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂| ≤
        6 * (24 / 25 : ℝ) ^ (ell_seq L₁ k / 5) := by
      rw [habs_eq]
      change ((3 : ℝ) ^ (ell_seq L₁ k + r_seq L₁ (k + 1)))⁻¹ *
        ∑ z₂ : ZMod (3 ^ (ell_seq L₁ k + r_seq L₁ (k + 1))),
          h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂ ≤ _
      rw [h_res_sum_eq]
      exact (tsum_ite_congr_dec (d₂ := fun _ => instDecidableNot) wordWeight).trans_le
        (prob_not_inWindow_le (ell_seq L₁ k))
    set n := L_seq L₁ k / 100
    have hn_eq : ell_seq L₁ k / 5 = n := by unfold ell_seq n; omega
    have hLk_le : (L_seq L₁ k : ℝ) ≤ 100 * ((n + 1 : ℕ) : ℝ) := by
      have : L_seq L₁ k ≤ 100 * (n + 1) := by dsimp only [n]; omega
      exact_mod_cast this
    have hn_ge : L₁ / 100 + k ≤ n := by
      have := L_seq_ge_add hL k; dsimp only [n]; omega
    have hbern := bernoulli_decay_bound n
    have hpow49 : (49 / 50 : ℝ) ^ n ≤ (49 / 50 : ℝ) ^ (L₁ / 100) * (49 / 50 : ℝ) ^ k := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hn_ge
    calc h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
          h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG L₁ (k + 1)) x
        ≤ |h_res (L_seq L₁ k) (m_seq L₁ k) (goodG L₁ k) x' -
            h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG L₁ (k + 1)) x| := le_abs_self _
      _ ≤ (2 + ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) * (10 ^ 6 + 1 : ℝ)) *
            (((3 : ℝ) ^ m_seq L₁ k)⁻¹ *
              ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
                |h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂|) := by
            rw [h1']; exact h2
      _ ≤ ((10 ^ 6 + 3 : ℝ) * (L_seq L₁ k : ℝ)) * (6 * (24 / 25 : ℝ) ^ n) := by
            rw [← hn_eq]; exact mul_le_mul hcoeff hL1_bad (by positivity) (by positivity)
      _ ≤ ((10 ^ 6 + 3 : ℝ) * (100 * ((n + 1 : ℕ) : ℝ))) * (6 * (24 / 25 : ℝ) ^ n) := by
            gcongr
      _ = (10 ^ 6 + 3 : ℝ) * 6 * 100 * (((n + 1 : ℕ) : ℝ) * (24 / 25 : ℝ) ^ n) := by ring
      _ ≤ (10 ^ 6 + 3 : ℝ) * 6 * 100 * (48 * (49 / 50 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
      _ ≤ (10 ^ 6 + 3 : ℝ) * 6 * 100 * (48 * ((49 / 50 : ℝ) ^ (L₁ / 100) * (49 / 50 : ℝ) ^ k)) := by
            gcongr
      _ = ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ k := by ring
  linarith

/-- Lemma 2.3 (Growing-Block Prefix Telescoping):
Assuming `TaoProp114`, there exist `p₀ ≥ 1` and a unit `z₀ : ZMod (3 ^ p₀)` such that
`h_m N x ≥ 1` for every `N ≥ p₀` and every `x : ZMod (3 ^ N)` lifting `z₀`. -/
theorem lemma_2_3_growing_block_telescoping (h_tao : TaoProp114) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∃ z₀ : ZMod (3 ^ p₀), ¬ 3 ∣ z₀.val ∧
      ∀ N : ℕ, p₀ ≤ N → ∀ x : ZMod (3 ^ N), (ZMod.cast x : ZMod (3 ^ p₀)) = z₀ → 1 ≤ h_m N x := by
  obtain ⟨C, hC, h_osc⟩ := h_tao
  -- Choose `L₁ ≥ 2000` so both infinite geometric error tails are ≤ 0.23
  set K1 : ℝ := 14 * ((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C)
  set K2 : ℝ := 50 * ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 < K2 := by positivity
  obtain ⟨M1, hM1⟩ := exists_nat_gt (K1 / (23 / 100 : ℝ))
  obtain ⟨M2, hM2⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 23 / 100) hK2)
    (by norm_num : (49 / 50 : ℝ) < 1)
  set L₁ : ℕ := max 2000 (max M1 (100 * M2))
  have hL : 2000 ≤ L₁ := le_max_left _ _
  have hL_M1 : M1 ≤ L₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_M2 : M2 ≤ L₁ / 100 := by
    have : 100 * M2 ≤ L₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have htail1 : K1 / (L₁ : ℝ) ^ 2 ≤ 23 / 100 := by
    have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
    have hL1_ge1 : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ L₁)
    have hL1_sq : (M1 : ℝ) ≤ (L₁ : ℝ) ^ 2 := by
      have : (M1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL_M1
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hK1_lt : K1 < (23 / 100 : ℝ) * (M1 : ℝ) := by
      rwa [div_lt_iff₀ (by norm_num : (0 : ℝ) < 23 / 100), mul_comm] at hM1
    nlinarith
  have htail2 : K2 * (49 / 50 : ℝ) ^ (L₁ / 100) ≤ 23 / 100 := by
    have hpow : (49 / 50 : ℝ) ^ (L₁ / 100) ≤ (49 / 50 : ℝ) ^ M2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hL_M2
    have hlt : K2 * (49 / 50 : ℝ) ^ M2 < 23 / 100 := by
      rwa [lt_div_iff₀' hK2] at hM2
    nlinarith [mul_le_mul_of_nonneg_left hpow hK2.le]
  -- Pick base cylinder `z₀` at `p₀ = L₁ + r_seq L₁ 0`
  obtain ⟨z₀, hz₀_unit, hz₀_ge⟩ := exists_base_cylinder hL
  let p₀ := L₁ + r_seq L₁ 0
  have hp₀ : 1 ≤ p₀ := by dsimp only [p₀]; omega
  refine ⟨p₀, hp₀, z₀, hz₀_unit, ?_⟩
  -- Prove telescoping bound for all `k`
  have htelesc : ∀ k : ℕ, ∀ x : ZMod (3 ^ (L_seq L₁ k + r_seq L₁ k)),
      (ZMod.cast x : ZMod (3 ^ p₀)) = z₀ →
      (147 / 100 : ℝ) -
        ∑ j ∈ Finset.range k,
          (((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ j +
           ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ j) ≤
      h_res (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      have hxeq : x = z₀ := by
        have hid : (ZMod.cast x : ZMod (3 ^ p₀)) = x := ZMod.cast_id _ x
        exact hid.symm.trans hx
      rw [hxeq]
      exact hz₀_ge
    | succ k ih =>
      intro x hx
      set x' : ZMod (3 ^ (L_seq L₁ k + m_seq L₁ k)) :=
        cast (by rw [L_seq_succ, m_seq, add_assoc]) x
      have hx'_cast : (ZMod.cast (ZMod.cast x' : ZMod (3 ^ (L_seq L₁ k + r_seq L₁ k))) : ZMod (3 ^ p₀)) = z₀ := by
        have hle1 : p₀ ≤ L_seq L₁ k + r_seq L₁ k := by
          have h1 := L_seq_ge_base (L₁ := L₁) k
          have h0 : r_seq L₁ 0 = L₁ / 20 := rfl
          have hk : r_seq L₁ k = L_seq L₁ k / 20 := rfl
          dsimp only [p₀]; omega
        have hle2 : L_seq L₁ k + r_seq L₁ k ≤ L_seq L₁ k + m_seq L₁ k :=
          Nat.add_le_add_left (r_seq_le_m_seq L₁ k) _
        have hle3 : p₀ ≤ L_seq L₁ (k + 1) + r_seq L₁ (k + 1) := by
          have : L_seq L₁ k + m_seq L₁ k = L_seq L₁ (k + 1) + r_seq L₁ (k + 1) := by
            rw [L_seq_succ, m_seq, add_assoc]
          omega
        rw [← proj3_eq_cast hle1, ← proj3_eq_cast hle2, ← RingHom.comp_apply,
          show (proj3 hle1).comp (proj3 hle2) = proj3 (hle1.trans hle2) from ZMod.castHom_comp _ _]
        have hproj_cast : proj3 (hle1.trans hle2) x' = proj3 hle3 x := by
          have hval : x'.val = x.val :=
            zmod_cast_val_eq (by rw [L_seq_succ, m_seq, add_assoc]) x
          rw [proj3_eq_cast, proj3_eq_cast, ZMod.cast_eq_val, ZMod.cast_eq_val, hval]
        rw [hproj_cast, proj3_eq_cast, hx]
      have hih := ih (ZMod.cast x') hx'_cast
      have hstep := telescoping_step_bound hC h_osc hL k x
      dsimp only at hstep
      rw [Finset.sum_range_succ]
      linarith
  -- Bound the geometric sum by `0.23 + 0.23 = 0.46`, giving `h_m (L_k + r_k) x ≥ 1`
  have hge1_seq : ∀ k : ℕ, ∀ x : ZMod (3 ^ (L_seq L₁ k + r_seq L₁ k)),
      (ZMod.cast x : ZMod (3 ^ p₀)) = z₀ → 1 ≤ h_m (L_seq L₁ k + r_seq L₁ k) x := by
    intro k x hx
    have hsum1 : ∑ j ∈ Finset.range k, ((25 / 26 : ℝ) ^ 2) ^ j ≤ 14 := by
      rw [geom_sum_eq (by norm_num : (25 / 26 : ℝ) ^ 2 ≠ 1)]
      have hpos : (0 : ℝ) ≤ ((25 / 26 : ℝ) ^ 2) ^ k := by positivity
      have heq : (((25 / 26 : ℝ) ^ 2) ^ k - 1) / ((25 / 26 : ℝ) ^ 2 - 1) =
          (676 / 51 : ℝ) * (1 - ((25 / 26 : ℝ) ^ 2) ^ k) := by ring
      rw [heq]; linarith
    have hsum2 : ∑ j ∈ Finset.range k, (49 / 50 : ℝ) ^ j ≤ 50 := by
      rw [geom_sum_eq (by norm_num : (49 / 50 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) ≤ (49 / 50 : ℝ) ^ k := by positivity
      have heq : ((49 / 50 : ℝ) ^ k - 1) / ((49 / 50 : ℝ) - 1) =
          50 * (1 - (49 / 50 : ℝ) ^ k) := by ring
      rw [heq]; linarith
    have hdrop : ∑ j ∈ Finset.range k,
        (((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ j +
         ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ j) ≤
        46 / 100 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) *
          ∑ j ∈ Finset.range k, ((25 / 26 : ℝ) ^ 2) ^ j ≤ 23 / 100 := by
        calc _ ≤ ((10 ^ 6 + 3 : ℝ) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * 14 :=
              mul_le_mul_of_nonneg_left hsum1 (by positivity)
          _ = K1 / (L₁ : ℝ) ^ 2 := by dsimp only [K1]; ring
          _ ≤ 23 / 100 := htail1
      have h2 : ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) *
          ∑ j ∈ Finset.range k, (49 / 50 : ℝ) ^ j ≤ 23 / 100 := by
        calc _ ≤ ((10 ^ 6 + 3 : ℝ) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * 50 :=
              mul_le_mul_of_nonneg_left hsum2 (by positivity)
          _ = K2 * (49 / 50 : ℝ) ^ (L₁ / 100) := by dsimp only [K2]; ring
          _ ≤ 23 / 100 := htail2
      linarith
    have htel := htelesc k x hx
    have hle := h_res_le_h_m (L_seq L₁ k) (r_seq L₁ k) (goodG L₁ k) x
    linarith
  -- Extend to every intermediate `N ≥ p₀` by the exact martingale law
  intro N hN x hx
  have hleN : N ≤ L_seq L₁ N + r_seq L₁ N := by
    have := L_seq_ge_add hL N; omega
  apply h_m_ge_of_lifts hleN
  intro w hw
  apply hge1_seq N w
  rw [← proj3_eq_cast (hN.trans hleN)]
  rw [show proj3 (hN.trans hleN) = (proj3 hN).comp (proj3 hleN) from (ZMod.castHom_comp _ _).symm,
    RingHom.comp_apply, proj3_eq_cast hleN, hw, proj3_eq_cast hN, hx]

/-! ## Section 4: Primitive Root Mod `3^{p₀+1}` & Uniform Ternary Unit-Atom Floor (`Theorem 2A`) -/

private theorem two_pow_two_mul_pow_three_mod (r : ℕ) :
    2 ^ (2 * 3 ^ r) % 3 ^ (r + 1) = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h2eq : 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * (2 ^ (2 * 3 ^ r) / 3 ^ (r + 1)) := by
      have hdm := Nat.mod_add_div (2 ^ (2 * 3 ^ r)) (3 ^ (r + 1))
      rw [ih] at hdm
      exact hdm.symm
    set q := 2 ^ (2 * 3 ^ r) / 3 ^ (r + 1)
    have hcube : 2 ^ (2 * 3 ^ (r + 1)) = (2 ^ (2 * 3 ^ r)) ^ 3 := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    rw [hcube, h2eq]
    have hexp : (1 + 3 ^ (r + 1) * q) ^ 3 =
        1 + 3 ^ (r + 2) * (q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by
      have h31 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ']
      have h32 : 3 ^ (r + 2) * 3 ^ (r + 1) = 3 * (3 ^ (r + 1)) ^ 2 := by rw [h31]; ring
      have h33 : 3 ^ (r + 2) * 3 ^ (2 * r + 1) = (3 ^ (r + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      calc (1 + 3 ^ (r + 1) * q) ^ 3
          = 1 + 3 * 3 ^ (r + 1) * q + 3 * (3 ^ (r + 1)) ^ 2 * q ^ 2 + (3 ^ (r + 1)) ^ 3 * q ^ 3 := by ring
        _ = 1 + 3 ^ (r + 2) * q + (3 ^ (r + 2) * 3 ^ (r + 1)) * q ^ 2 +
            (3 ^ (r + 2) * 3 ^ (2 * r + 1)) * q ^ 3 := by rw [← h32, ← h33, ← h31]
        _ = 1 + 3 ^ (r + 2) * (q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by ring
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]

/-- Primitive-root lifting lemma: for every `p₀ ≥ 1`, `z₀ : ZMod (3 ^ p₀)`, and `y` with `¬ 3 ∣ y`,
there exists `k ∈ [1, 2 * 3 ^ p₀]` with `2^k * y ≡ 1 + 3 * z₀.val [MOD 3^{p₀ + 1}]`. -/
theorem primitive_root_two_mod_pow_three {p₀ : ℕ} (z₀ : ZMod (3 ^ p₀)) {y : ℕ} (hy : ¬ 3 ∣ y) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * 3 ^ p₀ ∧
      (2 ^ k * y) % 3 ^ (p₀ + 1) = (1 + 3 * z₀.val) % 3 ^ (p₀ + 1) := by
  have hy_cop : Nat.gcd y 3 = 1 := by
    have : Nat.Coprime 3 y := (Nat.prime_three.coprime_iff_not_dvd).mpr hy
    exact this.symm
  have hz_cop : Nat.gcd (1 + 3 * z₀.val) 3 = 1 := by
    have hnot : ¬ 3 ∣ (1 + 3 * z₀.val) := by omega
    exact ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot).symm
  obtain ⟨a, ha, ha_eq⟩ := Collatz.Theory.two_generates_mod_pow_three (k := p₀ + 1) (by omega) hy_cop
  obtain ⟨b, hb, hb_eq⟩ := Collatz.Theory.two_generates_mod_pow_three (k := p₀ + 1) (by omega) hz_cop
  simp only [Nat.add_sub_cancel] at ha hb
  let k : ℕ := if a < b then b - a else 2 * 3 ^ p₀ + b - a
  refine ⟨k, ?_, ?_, ?_⟩
  · dsimp only [k]; split_ifs <;> omega
  · dsimp only [k]; split_ifs <;> omega
  · have hmul : (2 ^ k * y) % 3 ^ (p₀ + 1) = (2 ^ (k + a)) % 3 ^ (p₀ + 1) := by
      rw [Nat.mul_mod, ← ha_eq, ← Nat.mul_mod, ← pow_add]
    rw [hmul]
    by_cases hab : a < b
    · have hka : k + a = b := by dsimp only [k]; rw [ite_eq_left hab]; omega
      rw [hka, hb_eq]
    · have hka : k + a = 2 * 3 ^ p₀ + b := by dsimp only [k]; rw [ite_eq_right hab]; omega
      rw [hka, pow_add, Nat.mul_mod, two_pow_two_mul_pow_three_mod p₀, one_mul, Nat.mod_mod, hb_eq]

/-- **Theorem 2A (Uniform Ternary Unit-Atom Floor):**
Assuming Tao (2022) Proposition 1.14 (`TaoProp114`), there exists `β > 0` such that
`h_m m y ≥ β` for every `m ≥ 1` and every unit `y : ZMod (3 ^ m)` (`¬ 3 ∣ y.val`). -/
theorem theorem_2A_uniform_unit_atom_floor (h_tao : TaoProp114) :
    ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (3 ^ m), ¬ 3 ∣ y.val → β ≤ h_m m y := by
  obtain ⟨p₀, hp₀, z₀, _, hz₀_floor⟩ := lemma_2_3_growing_block_telescoping h_tao
  set β : ℝ := 3 * (2 : ℝ)⁻¹ ^ (2 * 3 ^ p₀)
  have hβ_pos : 0 < β := by positivity
  -- First prove for all `m ≥ p₀ + 1`
  have hlarge : ∀ m : ℕ, p₀ + 1 ≤ m → ∀ y : ZMod (3 ^ m), ¬ 3 ∣ y.val → β ≤ h_m m y := by
    intro m hm y hy
    obtain ⟨k, hk1, hk_le, hcong⟩ := primitive_root_two_mod_pow_three z₀ hy
    have hmod3 : (2 ^ k * y.val) % 3 = 1 := by
      have hdvd3 : 3 ∣ 3 ^ (p₀ + 1) := dvd_pow_self 3 (by omega)
      have h1 : (2 ^ k * y.val) % 3 = ((2 ^ k * y.val) % 3 ^ (p₀ + 1)) % 3 :=
        (Nat.mod_mod_of_dvd _ hdvd3).symm
      rw [h1, hcong, Nat.mod_mod_of_dvd _ hdvd3]
      omega
    have hker := h_m_positive_kernel_lower (by omega : 1 ≤ m) hk1 y hmod3
    set z : ZMod (3 ^ (m - 1)) := (((2 ^ k * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))
    have hz_cast : (ZMod.cast z : ZMod (3 ^ p₀)) = z₀ := by
      have hle : p₀ ≤ m - 1 := by omega
      rw [← proj3_eq_cast hle]
      dsimp only [z]
      rw [map_natCast]
      have h3eq : 3 * ((2 ^ k * y.val - 1) / 3) + 1 = 2 ^ k * y.val := by omega
      have hmod_p1 : 3 * ((2 ^ k * y.val - 1) / 3) ≡ 3 * z₀.val [MOD 3 ^ (p₀ + 1)] := by
        have h1 : (3 * ((2 ^ k * y.val - 1) / 3) + 1) % 3 ^ (p₀ + 1) =
            (3 * z₀.val + 1) % 3 ^ (p₀ + 1) := by
          rw [h3eq, add_comm (3 * z₀.val) 1]; exact hcong
        have h2 : 3 * ((2 ^ k * y.val - 1) / 3) + 1 ≡ 3 * z₀.val + 1 [MOD 3 ^ (p₀ + 1)] := h1
        exact Nat.ModEq.add_right_cancel' 1 h2
      have hmod_p0 : (2 ^ k * y.val - 1) / 3 ≡ z₀.val [MOD 3 ^ p₀] := by
        rw [Nat.ModEq] at hmod_p1 ⊢
        rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod_p1
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmod_p1
      rw [← ZMod.natCast_eq_natCast_iff] at hmod_p0
      rwa [ZMod.natCast_zmod_val] at hmod_p0
    have hfloor : 1 ≤ h_m (m - 1) z := hz₀_floor (m - 1) (by omega) z hz_cast
    have hpow_le : (2 : ℝ)⁻¹ ^ (2 * 3 ^ p₀) ≤ (2 : ℝ)⁻¹ ^ k :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk_le
    calc β = 3 * (2 : ℝ)⁻¹ ^ (2 * 3 ^ p₀) * 1 := by ring
      _ ≤ 3 * (2 : ℝ)⁻¹ ^ k * h_m (m - 1) z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hfloor (by norm_num) (by positivity)
      _ ≤ h_m m y := hker
  -- Extend to `1 ≤ m ≤ p₀` via exact martingale averaging from level `p₀ + 1`
  refine ⟨β, hβ_pos, ?_⟩
  intro m hm y hy
  by_cases hle : p₀ + 1 ≤ m
  · exact hlarge m hle y hy
  · have hm_le : m ≤ p₀ + 1 := by omega
    apply h_m_ge_of_lifts hm_le
    intro x hx
    apply hlarge (p₀ + 1) le_rfl x
    intro h3x
    have hdvd3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hval : x.val % 3 ^ m = y.val := by
      rw [← proj3_eq_cast hm_le, ← ZMod.natCast_zmod_val x, map_natCast] at hx
      have := congrArg ZMod.val hx
      rwa [ZMod.val_natCast] at this
    have h3y : 3 ∣ y.val := by
      rw [← hval]
      have : x.val % 3 ^ m % 3 = x.val % 3 := Nat.mod_mod_of_dvd _ hdvd3
      omega
    exact hy h3y

end Syracuse3Adic

#print axioms Syracuse3Adic.prob_not_inWindow_le
#print axioms Syracuse3Adic.lemma_2_3_growing_block_telescoping
#print axioms Syracuse3Adic.primitive_root_two_mod_pow_three
#print axioms Syracuse3Adic.theorem_2A_uniform_unit_atom_floor
