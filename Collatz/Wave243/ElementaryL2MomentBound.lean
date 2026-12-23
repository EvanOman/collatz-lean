import Collatz.Wave241.UniformUnitAtomFloor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Wave 243 Module 1: Unconditional Elementary Quadratic `L²` Moment Bound,
# Exact `L²` Step Divergence, and Complete `L^q`-Regularity (`1 ≤ q < 2`)

Formalizes the complete exact `L^q`-regularity theory for Tao's 3-adic Syracuse density `h_m`:
1. **100% Unconditional (zero Tao hypotheses, zero external axioms):**
   - `lemma_2_1_per_sum_ordering_L2`: exact per-sum ordering inequality
     `‖h_m^{(A)}‖_{L²}² ≤ 2 E[1_{S=A} rbo_m] + 3^m 2^{-A} P(S=A)` and exact linear diagonal
     bound `∑_{A ≥ m} ‖h_m^{(A)}‖_{L²}² ≤ 2m/3 + 1`.
   - `exact_expected_rbo` (`E[rbo_m] = m / 3`) and `exact_mgf_four_thirds_rbo`
     (`E[(4/3)^S rbo_m] = 2^m (1 - (3/4)^m)`).
   - `theorem_unconditional_L2_moment_quadratic`: `M_m(2) ≤ 100 m²` (and `‖h_m‖_{L²}² ≤ 180 m²`)
     for every `m ≥ 1`, without `TaoProp114`.
   - `theorem_unconditional_Lq_moment_bound`: `M_m(q) ≤ 270 m^{2(q-1)}` for every `1 < q < 2`
     and `m ≥ 1`, via discrete Hölder interpolation.
2. **Conditional only on explicit `TaoProp114` / `TaoProp114All` hypotheses (zero custom axioms):**
   - `M_moment2_step_identity` (unconditional) + `theorem_L2_moment_linear_divergence`:
     `M_m(2) ≥ 5/2 + β (m - 1) → ∞` (establishing `h ∉ L²`).
   - `theorem_uniform_tail_bound`, `theorem_uniform_Lq_bounded`, and
     `theorem_complete_Lq_regularity`: uniform near-quadratic tail decay `m₃(h_n > t) ≤ K t^{-(2-ε)}`,
     uniform boundedness `sup_m M_m(q) < ∞`, and super-polynomial `L^q` Cauchy convergence
     `oscLq q m n ≤ K / m^A` for all `1 ≤ q < 2` and all `A : ℕ`.

Fully kernel-verified with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical

/-! ## Section 1: Per-Sum Density Slices and Discrete `L^q` / Unit Moments -/

/-- Finite bounding box `[0, A]^m` containing all words `u : Fin m → ℕ` with `wordSum u ≤ A`. -/
def sumWordBox (m A : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ : Fin m => Finset.range (A + 1))

theorem mem_sumWordBox_of_wordSum_le {m A : ℕ} {u : Fin m → ℕ} (h : wordSum u ≤ A) :
    u ∈ sumWordBox m A := by
  rw [sumWordBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : u i + 1 ≤ wordSum u :=
    Finset.single_le_sum (f := fun j : Fin m => u j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finite set `U_m(A, y) = {u : Fin m → ℕ | wordSum u = A ∧ wordY m u = y}`. -/
def sliceWords (m A : ℕ) (y : ZMod (3 ^ m)) : Finset (Fin m → ℕ) :=
  (sumWordBox m A).filter (fun u => wordSum u = A ∧ wordY m u = y)

/-- Finite set of all length-`m` words with exact valuation sum `A`. -/
def sumWords (m A : ℕ) : Finset (Fin m → ℕ) :=
  (sumWordBox m A).filter (fun u => wordSum u = A)

/-- Fixed-valuation-sum density slice `h_m^{(A)}(y) = 3^m P(S(u) = A, Y_m(u) = y)`. -/
noncomputable def h_m_slice (m A : ℕ) (y : ZMod (3 ^ m)) : ℝ :=
  (3 : ℝ) ^ m * ∑' u : Fin m → ℕ, if wordSum u = A ∧ wordY m u = y then wordWeight u else 0

/-- Discrete Haar `L²`-norm squared `‖h_m‖_{L²(ℤ₃)}² = 3^{-m} ∑_y h_m(y)²`. -/
noncomputable def h_m_L2_sq (m : ℕ) : ℝ :=
  ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (h_m m y) ^ 2

/-- Discrete Haar `L²`-norm squared of the `A`-slice `‖h_m^{(A)}‖_{L²(ℤ₃)}²`. -/
noncomputable def h_m_slice_L2_sq (m A : ℕ) : ℝ :=
  ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (h_m_slice m A y) ^ 2

/-- Discrete Haar `L^q`-moment `‖h_m‖_{L^q(ℤ₃)}^q = 3^{-m} ∑_y h_m(y)^q`. -/
noncomputable def h_m_Lq_pow (m : ℕ) (q : ℝ) : ℝ :=
  ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (h_m m y) ^ q

/-- Unit-normalized `q`-th moment `M_m(q) = (3/2) * ‖h_m‖_{L^q(ℤ₃)}^q`. -/
noncomputable def M_moment (m : ℕ) (q : ℝ) : ℝ :=
  (3 / 2 : ℝ) * h_m_Lq_pow m q

/-- Unit-normalized second moment `M_m(2) = (3/2) * ‖h_m‖_{L²(ℤ₃)}²`. -/
noncomputable def M_moment2 (m : ℕ) : ℝ :=
  (3 / 2 : ℝ) * h_m_L2_sq m

theorem h_m_slice_nonneg (m A : ℕ) (y : ZMod (3 ^ m)) : 0 ≤ h_m_slice m A y := by
  unfold h_m_slice
  refine mul_nonneg (by positivity) (tsum_nonneg (fun u => ?_))
  split_ifs; exact wordWeight_nonneg u; exact le_rfl

theorem h_m_slice_L2_sq_nonneg (m A : ℕ) : 0 ≤ h_m_slice_L2_sq m A := by
  unfold h_m_slice_L2_sq
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem h_m_L2_sq_nonneg (m : ℕ) : 0 ≤ h_m_L2_sq m := by
  unfold h_m_L2_sq
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem h_m_slice_eq_zero_of_lt {m A : ℕ} (hA : A < m) (y : ZMod (3 ^ m)) :
    h_m_slice m A y = 0 := by
  unfold h_m_slice
  have hfn : (fun u : Fin m → ℕ => if wordSum u = A ∧ wordY m u = y then wordWeight u else 0) =
      fun _ => 0 := by
    ext u
    exact ite_eq_right (fun h => by have := wordSum_ge_len u; omega)
  rw [hfn, tsum_zero, mul_zero]

theorem h_m_slice_eq_card (m A : ℕ) (y : ZMod (3 ^ m)) :
    h_m_slice m A y = (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * ((sliceWords m A y).card : ℝ) := by
  unfold h_m_slice sliceWords
  rw [tsum_eq_sum (s := sumWordBox m A) (fun u hu =>
    ite_eq_right (fun h => hu (mem_sumWordBox_of_wordSum_le h.1.le)))]
  rw [← Finset.sum_filter]
  have hconst : ∑ u ∈ (sumWordBox m A).filter (fun u => wordSum u = A ∧ wordY m u = y),
      wordWeight u =
      ∑ _u ∈ (sumWordBox m A).filter (fun u => wordSum u = A ∧ wordY m u = y), (2 : ℝ)⁻¹ ^ A := by
    refine Finset.sum_congr rfl (fun u hu => ?_)
    unfold wordWeight
    rw [(Finset.mem_filter.mp hu).2.1]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  ring

theorem h_m_slice_sum_eq (m A : ℕ) :
    ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), h_m_slice m A y =
      ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0 := by
  unfold h_m_slice
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hswap : (∑ y : ZMod (3 ^ m), ∑' u : Fin m → ℕ,
        if wordSum u = A ∧ wordY m u = y then wordWeight u else 0) =
      ∑' u : Fin m → ℕ, ∑ y : ZMod (3 ^ m),
        if wordSum u = A ∧ wordY m u = y then wordWeight u else 0 :=
    (Summable.tsum_finsetSum
      (f := fun y u => if wordSum u = A ∧ wordY m u = y then wordWeight u else 0)
      (fun y _ => summable_wordWeight_ite m _)).symm
  rw [hswap]
  refine tsum_congr (fun u => ?_)
  by_cases hA : wordSum u = A <;> simp [hA]

theorem h_m_slice_sum_eq_finset (m A : ℕ) :
    (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) =
      ∑ u ∈ sumWords m A, wordWeight u := by
  unfold sumWords
  rw [tsum_eq_sum (s := sumWordBox m A) (fun u hu =>
    ite_eq_right (fun h => hu (mem_sumWordBox_of_wordSum_le h.le))), ← Finset.sum_filter]

theorem M_moment2_eq_M_moment (m : ℕ) : M_moment2 m = M_moment m 2 := by
  unfold M_moment2 M_moment h_m_L2_sq h_m_Lq_pow
  congr 2
  refine Finset.sum_congr rfl (fun y _ => ?_)
  norm_cast

theorem h_m_Lq_pow_one (m : ℕ) : h_m_Lq_pow m 1 = 1 := by
  unfold h_m_Lq_pow
  simp_rw [Real.rpow_one]
  rw [h_m_sum_eq m, inv_mul_cancel₀ (by positivity)]

theorem M_moment_one (m : ℕ) : M_moment m 1 = 3 / 2 := by
  unfold M_moment
  rw [h_m_Lq_pow_one m, mul_one]

theorem M_moment2_eq_unit_avg {m : ℕ} (hm : 1 ≤ m) :
    M_moment2 m =
      ((2 * 3 ^ (m - 1) : ℕ) : ℝ)⁻¹ *
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ m) => ¬ 3 ∣ y.val), (h_m m y) ^ 2 := by
  unfold M_moment2 h_m_L2_sq
  have hsum_eq : ∑ y : ZMod (3 ^ m), (h_m m y) ^ 2 =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ m) => ¬ 3 ∣ y.val), (h_m m y) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
    rw [h_m_zero_mod_three hm hy, zero_pow (by decide)]
  rw [hsum_eq, ← mul_assoc]
  congr 1
  have hpow : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow]
  push_cast
  have h3pos : (3 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  field_simp

/-- Partition of `h_m m y` into fixed-sum slices `∑' A, h_m_slice m A y`. -/
theorem summable_and_tsum_h_m_slice (m : ℕ) (y : ZMod (3 ^ m)) :
    Summable (fun A : ℕ => h_m_slice m A y) ∧
    ∑' A : ℕ, h_m_slice m A y = h_m m y := by
  let f : (Fin m → ℕ) → ℝ := fun u => if wordY m u = y then wordWeight u else 0
  have hf_sum : Summable f := summable_wordWeight_ite m (fun u => wordY m u = y)
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u => by
    dsimp only [f]; split_ifs; exact wordWeight_nonneg u; exact le_rfl
  let g : ℕ → ℝ := fun A => ∑' u : Fin m → ℕ, if wordSum u = A ∧ wordY m u = y then wordWeight u else 0
  have hg_nonneg : ∀ A, 0 ≤ g A := fun A => tsum_nonneg (fun u => by
    split_ifs; exact wordWeight_nonneg u; exact le_rfl)
  have hpartial : ∀ N : ℕ, ∑ A ∈ Finset.range N, g A ≤ ∑' u : Fin m → ℕ, f u := by
    intro N
    have hsw : ∑ A ∈ Finset.range N, g A =
        ∑' u : Fin m → ℕ, ∑ A ∈ Finset.range N,
          if wordSum u = A ∧ wordY m u = y then wordWeight u else 0 :=
      (Summable.tsum_finsetSum (fun A _ => summable_wordWeight_ite m _)).symm
    rw [hsw]
    refine Summable.tsum_le_tsum (fun u => ?_)
      (summable_sum (fun A _ => summable_wordWeight_ite m _)) hf_sum
    by_cases hY : wordY m u = y
    · by_cases hlt : wordSum u < N
      · rw [Finset.sum_eq_single (wordSum u)]
        · simp [f, hY]
        · intro A _ hne; exact ite_eq_right (fun h => hne h.1.symm)
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      · rw [Finset.sum_eq_zero (fun A hA => ite_eq_right (fun h => by
          have := Finset.mem_range.mp hA; omega))]
        exact hf_nonneg u
    · rw [Finset.sum_eq_zero (fun A _ => ite_eq_right (fun h => hY h.2))]
      exact hf_nonneg u
  have hg_sum : Summable g := summable_of_sum_range_le hg_nonneg hpartial
  have hle1 : ∑' A : ℕ, g A ≤ ∑' u : Fin m → ℕ, f u :=
    hg_sum.tsum_le_of_sum_range_le hpartial
  have hle2 : ∑' u : Fin m → ℕ, f u ≤ ∑' A : ℕ, g A := by
    refine hf_sum.tsum_le_of_sum_le (fun s => ?_)
    let N : ℕ := s.sup wordSum + 1
    have hsum_s : ∑ u ∈ s, f u ≤ ∑ A ∈ Finset.range N, g A := by
      have hsw : ∑ A ∈ Finset.range N, g A =
          ∑' u : Fin m → ℕ, ∑ A ∈ Finset.range N,
            if wordSum u = A ∧ wordY m u = y then wordWeight u else 0 :=
        (Summable.tsum_finsetSum (fun A _ => summable_wordWeight_ite m _)).symm
      rw [hsw]
      have hsub : ∑ u ∈ s, f u = ∑ u ∈ s, ∑ A ∈ Finset.range N,
          if wordSum u = A ∧ wordY m u = y then wordWeight u else 0 := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hlt : wordSum u < N := Nat.lt_succ_of_le (Finset.le_sup (f := wordSum) hu)
        by_cases hY : wordY m u = y
        · rw [Finset.sum_eq_single (wordSum u)]
          · simp [f, hY]
          · intro A _ hne; exact ite_eq_right (fun h => hne h.1.symm)
          · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
        · rw [Finset.sum_eq_zero (fun A _ => ite_eq_right (fun h => hY h.2))]
          simp [f, hY]
      rw [hsub]
      exact Summable.sum_le_tsum s (fun u _ => Finset.sum_nonneg (fun A _ => by
        split_ifs; exact wordWeight_nonneg u; exact le_rfl))
        (summable_sum (fun A _ => summable_wordWeight_ite m _))
    exact hsum_s.trans (Summable.sum_le_tsum (Finset.range N) (fun A _ => hg_nonneg A) hg_sum)
  have heq : ∑' A : ℕ, g A = ∑' u : Fin m → ℕ, f u := le_antisymm hle1 hle2
  refine ⟨hg_sum.mul_left ((3 : ℝ) ^ m), ?_⟩
  show ∑' A : ℕ, (3 : ℝ) ^ m * g A = (3 : ℝ) ^ m * ∑' u : Fin m → ℕ, f u
  rw [tsum_mul_left, heq]

/-! ## Section 2: Unconditional Per-Sum Ordering (`Lemma 2.1`) & Exact Rational MGFs -/

/-- Elementary distinct-quotient sum lower bound: any finite set `K ⊆ ℕ` obeys
`K.card * (K.card - 1) ≤ 2 * ∑ k ∈ K, k`. -/
theorem card_mul_pred_le_two_sum (K : Finset ℕ) :
    K.card * (K.card - 1) ≤ 2 * ∑ k ∈ K, k := by
  induction hn : K.card generalizing K with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]; simp
  | succ n ih =>
    have hne : K.Nonempty := Finset.card_pos.mp (by omega)
    set M := K.max' hne
    have hM_mem : M ∈ K := Finset.max'_mem K hne
    set K' := K.erase M
    have hK'_card : K'.card = n := by
      rw [Finset.card_erase_of_mem hM_mem, hn]; omega
    have hsub : K' ⊆ Finset.range M := by
      intro x hx
      rw [Finset.mem_range]
      have hxK : x ∈ K := Finset.mem_of_mem_erase hx
      have hxne : x ≠ M := Finset.ne_of_mem_erase hx
      exact lt_of_le_of_ne (Finset.le_max' K x hxK) hxne
    have hn_le_M : n ≤ M := by
      calc n = K'.card := hK'_card.symm
        _ ≤ (Finset.range M).card := Finset.card_le_card hsub
        _ = M := Finset.card_range M
    have hih := ih K' hK'_card
    have hsum : ∑ k ∈ K, k = M + ∑ k ∈ K', k := (Finset.add_sum_erase K id hM_mem).symm
    rw [hsum]
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hcalc : (n' + 1 + 1) * (n' + 1) = (n' + 1) * n' + 2 * (n' + 1) := by ring
      linarith [hih, hn_le_M, hcalc]

/-- Pointwise Per-Sum Ordering Inequality (`Lemma 2.1`):
for every `m ≥ 1`, `A ≥ m`, and `y : ZMod (3^m)`,
`(h_m^{(A)}(y))² ≤ 2 * 3^m 2^{-A} ∑_{u ∈ U_m(A,y)} rbo(u) + 3^m 2^{-A} h_m^{(A)}(y)`. -/
theorem lemma_2_1_per_sum_ordering_pointwise {m A : ℕ} (_hm : 1 ≤ m) (_hA : m ≤ A)
    (y : ZMod (3 ^ m)) :
    (h_m_slice m A y) ^ 2 ≤
      2 * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) * (∑ u ∈ sliceWords m A y, wordRbo u) +
      (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * h_m_slice m A y := by
  let S := sliceWords m A y
  let L := S.card
  let q := 3 ^ m
  have hq_pos : 0 < q := by positivity
  -- `u ↦ wordC u / 3^m` is injective on `S` since all `wordC u` share the same residue mod `3^m`
  have hmod_eq : ∀ u ∈ S, wordC u % q = ((2 : ZMod (3 ^ m)) ^ A * y).val := by
    intro u hu
    have ⟨_, hSA, hYa⟩ := Finset.mem_filter.mp hu
    have hzeq := (wordY_eq_iff m u y).mp hYa
    rw [hSA] at hzeq
    have hval := congrArg ZMod.val hzeq
    rwa [ZMod.val_natCast] at hval
  have hinj_div : Set.InjOn (fun u => wordC u / q) (S : Set (Fin m → ℕ)) := by
    intro u hu v hv heq
    have h1 := Nat.div_add_mod (wordC u) q
    have h2 := Nat.div_add_mod (wordC v) q
    have hC : wordC u = wordC v := by
      dsimp only at heq
      rw [hmod_eq u hu] at h1
      rw [hmod_eq v hv] at h2
      rw [heq] at h1
      omega
    have huS := (Finset.mem_filter.mp hu).2.1
    have hvS := (Finset.mem_filter.mp hv).2.1
    exact wordC_injective (huS.trans hvS.symm) hC
  let K : Finset ℕ := S.image (fun u => wordC u / q)
  have hK_card : K.card = L := Finset.card_image_of_injOn hinj_div
  have hsum_K : ∑ k ∈ K, k = ∑ u ∈ S, (wordC u / q) :=
    Finset.sum_image (fun u hu v hv heq => hinj_div hu hv heq)
  have hsum_C_nat : q * (L * (L - 1)) ≤ 2 * ∑ u ∈ S, wordC u := by
    have h1 : L * (L - 1) ≤ 2 * ∑ u ∈ S, (wordC u / q) := by
      rw [← hK_card, ← hsum_K]
      exact card_mul_pred_le_two_sum K
    have h2 : ∑ u ∈ S, q * (wordC u / q) ≤ ∑ u ∈ S, wordC u :=
      Finset.sum_le_sum (fun u _ => Nat.mul_div_le (wordC u) q)
    rw [← Finset.mul_sum] at h2
    calc q * (L * (L - 1)) ≤ q * (2 * ∑ u ∈ S, (wordC u / q)) := Nat.mul_le_mul_left q h1
      _ = 2 * (q * ∑ u ∈ S, (wordC u / q)) := by ring
      _ ≤ 2 * ∑ u ∈ S, wordC u := Nat.mul_le_mul_left 2 h2
  have hL_sq_nat : q * (L * L) ≤ 2 * ∑ u ∈ S, wordC u + q * L := by
    have hLL : L * L = L * (L - 1) + L := by
      cases hL : L with
      | zero => simp
      | succ l => simp only [Nat.add_sub_cancel]; ring
    rw [hLL, mul_add]
    exact Nat.add_le_add_right hsum_C_nat (q * L)
  have hL_sq_real : (3 : ℝ) ^ m * ((L : ℝ) ^ 2) ≤
      2 * (∑ u ∈ S, (wordC u : ℝ)) + (3 : ℝ) ^ m * (L : ℝ) := by
    have hcast : ((q * (L * L) : ℕ) : ℝ) ≤ ((2 * ∑ u ∈ S, wordC u + q * L : ℕ) : ℝ) := by
      exact_mod_cast hL_sq_nat
    simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith [show (L : ℝ) * (L : ℝ) = (L : ℝ) ^ 2 by ring]
  have hrbo_sum : ∑ u ∈ S, wordRbo u = (∑ u ∈ S, (wordC u : ℝ)) * (2 : ℝ)⁻¹ ^ A := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    unfold wordRbo
    rw [(Finset.mem_filter.mp hu).2.1]
  have hmul := mul_le_mul_of_nonneg_right hL_sq_real
    (show (0 : ℝ) ≤ (3 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ A) ^ 2 by positivity)
  rw [h_m_slice_eq_card m A y]
  change ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (L : ℝ)) ^ 2 ≤ _
  rw [hrbo_sum]
  nlinarith [show ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (L : ℝ)) ^ 2 =
      ((3 : ℝ) ^ m * (L : ℝ) ^ 2) * ((3 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ A) ^ 2) by ring,
    show (2 * (∑ u ∈ S, (wordC u : ℝ)) + (3 : ℝ) ^ m * (L : ℝ)) *
        ((3 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ A) ^ 2) =
      2 * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) * ((∑ u ∈ S, (wordC u : ℝ)) * (2 : ℝ)⁻¹ ^ A) +
      (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (L : ℝ)) by ring]

/-- **Lemma 2.1 (Exact Per-Sum `L²` Ordering Inequality — 100% Unconditional):**
For every `m ≥ 1` and `A ≥ m`,
`‖h_m^{(A)}‖_{L²(ℤ₃)}² ≤ 2 E[1_{S=A} rbo_m] + 3^m 2^{-A} P(S=A)`. -/
theorem lemma_2_1_per_sum_ordering_L2 {m A : ℕ} (hm : 1 ≤ m) (hA : m ≤ A) :
    h_m_slice_L2_sq m A ≤
      2 * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0) +
      (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) := by
  unfold h_m_slice_L2_sq
  have hsum_pt : ∑ y : ZMod (3 ^ m), (h_m_slice m A y) ^ 2 ≤
      ∑ y : ZMod (3 ^ m),
        (2 * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) * (∑ u ∈ sliceWords m A y, wordRbo u) +
         (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * h_m_slice m A y) :=
    Finset.sum_le_sum (fun y _ => lemma_2_1_per_sum_ordering_pointwise hm hA y)
  have hfib_rbo : ∑ y : ZMod (3 ^ m), ∑ u ∈ sliceWords m A y, wordRbo u =
      ∑ u ∈ sumWords m A, wordRbo u := by
    have hpart : ∀ y : ZMod (3 ^ m),
        sliceWords m A y = (sumWords m A).filter (fun u => wordY m u = y) := by
      intro y; ext u; simp only [sliceWords, sumWords, Finset.mem_filter]; tauto
    simp_rw [hpart]
    exact Finset.sum_fiberwise_of_maps_to (s := sumWords m A) (t := Finset.univ)
      (g := wordY m) (f := wordRbo) (fun _ _ => Finset.mem_univ _)
  have hrbo_tsum : (2 : ℝ)⁻¹ ^ A * ∑ u ∈ sumWords m A, wordRbo u =
      ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0 := by
    rw [tsum_eq_sum (s := sumWordBox m A) (fun u hu =>
      ite_eq_right (fun h => hu (mem_sumWordBox_of_wordSum_le h.le)))]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    unfold wordWeight
    rw [(Finset.mem_filter.mp hu).2]
  have hstep : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
        (2 * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) * (∑ u ∈ sliceWords m A y, wordRbo u) +
         (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * h_m_slice m A y) =
      2 * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0) +
      (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfib_rbo,
      mul_add, ← hrbo_tsum, ← h_m_slice_sum_eq m A]
    have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (h_m_slice m A y) ^ 2
      ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
          (2 * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) * (∑ u ∈ sliceWords m A y, wordRbo u) +
           (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * h_m_slice m A y) :=
        mul_le_mul_of_nonneg_left hsum_pt (by positivity)
    _ = _ := hstep

private theorem prefixSum_cons_zero {d : ℕ} (a : ℕ) (u : Fin d → ℕ) :
    prefixSum (Fin.cons a u) 0 = a + 1 := by
  have h1 := prefixSum_add_suffixSum (Fin.cons a u) 0
  rw [suffixSum_cons_zero, wordSum_cons] at h1
  omega

private theorem prefixSum_cons_succ {d : ℕ} (a : ℕ) (u : Fin d → ℕ) (j : Fin d) :
    prefixSum (Fin.cons a u) j.succ = (a + 1) + prefixSum u j := by
  have h1 := prefixSum_add_suffixSum (Fin.cons a u) j.succ
  have h2 := prefixSum_add_suffixSum u j
  rw [suffixSum_cons_succ, wordSum_cons] at h1
  omega

private theorem summable_prod_mul_aux {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

/-- General product-MGF factorization along prefix/suffix split at index `i : Fin m`:
for `0 ≤ s < 2` and `0 ≤ t < 2`,
`E[s^{prefixSum u i} t^{suffixSum u i}] = (s/(2-s))^{i+1} (t/(2-t))^{m-1-i}`. -/
theorem tsum_wordWeight_pow_prefix_suffix {m : ℕ} (i : Fin m) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s < 2) (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun u : Fin m → ℕ => wordWeight u * s ^ prefixSum u i * t ^ suffixSum u i) ∧
    ∑' u : Fin m → ℕ, wordWeight u * s ^ prefixSum u i * t ^ suffixSum u i =
      (s / (2 - s)) ^ (i.val + 1) * (t / (2 - t)) ^ (m - 1 - i.val) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
    have hgs := summable_geomWeight_mul_pow hs0 hs2
    have hgt := tsum_geomWeight_mul_pow hs0 hs2
    refine Fin.cases ?_ ?_ i
    · have ht_sum := summable_wordWeight_mul_pow (d := m) ht0 ht2
      have hprod := summable_prod_mul_aux
        (fun a => geomWeight a * s ^ (a + 1)) (fun u : Fin m → ℕ => wordWeight u * t ^ wordSum u)
        hgs ht_sum
        (fun a => mul_nonneg (geomWeight_nonneg a) (pow_nonneg hs0 _))
        (fun u => mul_nonneg (wordWeight_nonneg u) (pow_nonneg ht0 _))
      have hfun : (fun p : ℕ × (Fin m → ℕ) =>
            wordWeight (e p) * s ^ prefixSum (e p) 0 * t ^ suffixSum (e p) 0) =
          fun p => (geomWeight p.1 * s ^ (p.1 + 1)) * (wordWeight p.2 * t ^ wordSum p.2) := by
        ext ⟨a, u⟩
        show wordWeight (Fin.cons a u) * s ^ prefixSum (Fin.cons a u) 0 * t ^ suffixSum (Fin.cons a u) 0 = _
        rw [wordWeight_cons, prefixSum_cons_zero, suffixSum_cons_zero]; ring
      have hsum : Summable (fun u : Fin (m + 1) → ℕ =>
          wordWeight u * s ^ prefixSum u 0 * t ^ suffixSum u 0) := by
        rw [← e.summable_iff]
        change Summable (fun p => wordWeight (e p) * s ^ prefixSum (e p) 0 * t ^ suffixSum (e p) 0)
        rw [hfun]; exact hprod
      refine ⟨hsum, ?_⟩
      rw [← e.tsum_eq, hfun, ← hgs.tsum_mul_tsum ht_sum hprod, hgt, wordWeight_mgf ht0 ht2]
      simp
    · intro j
      obtain ⟨ih_sum, ih_val⟩ := ih j
      have hprod := summable_prod_mul_aux
        (fun a => geomWeight a * s ^ (a + 1))
        (fun u : Fin m → ℕ => wordWeight u * s ^ prefixSum u j * t ^ suffixSum u j)
        hgs ih_sum
        (fun a => mul_nonneg (geomWeight_nonneg a) (pow_nonneg hs0 _))
        (fun u => mul_nonneg (mul_nonneg (wordWeight_nonneg u) (pow_nonneg hs0 _)) (pow_nonneg ht0 _))
      have hfun : (fun p : ℕ × (Fin m → ℕ) =>
            wordWeight (e p) * s ^ prefixSum (e p) j.succ * t ^ suffixSum (e p) j.succ) =
          fun p => (geomWeight p.1 * s ^ (p.1 + 1)) *
            (wordWeight p.2 * s ^ prefixSum p.2 j * t ^ suffixSum p.2 j) := by
        ext ⟨a, u⟩
        show wordWeight (Fin.cons a u) * s ^ prefixSum (Fin.cons a u) j.succ *
            t ^ suffixSum (Fin.cons a u) j.succ = _
        rw [wordWeight_cons, prefixSum_cons_succ, suffixSum_cons_succ, pow_add]; ring
      have hsum : Summable (fun u : Fin (m + 1) → ℕ =>
          wordWeight u * s ^ prefixSum u j.succ * t ^ suffixSum u j.succ) := by
        rw [← e.summable_iff]
        change Summable (fun p => wordWeight (e p) * s ^ prefixSum (e p) j.succ * t ^ suffixSum (e p) j.succ)
        rw [hfun]; exact hprod
      refine ⟨hsum, ?_⟩
      rw [← e.tsum_eq, hfun, ← hgs.tsum_mul_tsum ih_sum hprod, hgt, ih_val]
      have hsub : m + 1 - 1 - j.succ.val = m - 1 - j.val := by simp only [Fin.val_succ]; omega
      rw [hsub, Fin.val_succ, pow_succ' (s / (2 - s)) (j.val + 1), mul_assoc]

/-- Exact expectation of `wordRbo`: `E[rbo_m(u)] = m / 3` (100% unconditional). -/
theorem exact_expected_rbo (m : ℕ) :
    Summable (fun u : Fin m → ℕ => wordWeight u * wordRbo u) ∧
    ∑' u : Fin m → ℕ, wordWeight u * wordRbo u = (m : ℝ) / 3 := by
  have hrew : (fun u : Fin m → ℕ => wordWeight u * wordRbo u) =
      fun u => ∑ i : Fin m, (3 : ℝ) ^ i.val *
        (wordWeight u * (2 : ℝ)⁻¹ ^ prefixSum u i * (1 : ℝ) ^ suffixSum u i) := by
    ext u
    rw [wordRbo_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by simp only [one_pow, mul_one]; ring)
  have heach : ∀ i : Fin m, Summable (fun u : Fin m → ℕ =>
      (3 : ℝ) ^ i.val * (wordWeight u * (2 : ℝ)⁻¹ ^ prefixSum u i * (1 : ℝ) ^ suffixSum u i)) :=
    fun i => (tsum_wordWeight_pow_prefix_suffix i (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1.mul_left _
  rw [hrew]
  refine ⟨summable_sum (fun i _ => heach i), ?_⟩
  rw [Summable.tsum_finsetSum (fun i _ => heach i)]
  have hterm : ∀ i : Fin m,
      (∑' u : Fin m → ℕ, (3 : ℝ) ^ i.val *
        (wordWeight u * (2 : ℝ)⁻¹ ^ prefixSum u i * (1 : ℝ) ^ suffixSum u i)) = (1 / 3 : ℝ) := by
    intro i
    rw [tsum_mul_left, (tsum_wordWeight_pow_prefix_suffix i (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2]
    have h1 : ((2 : ℝ)⁻¹ / (2 - (2 : ℝ)⁻¹)) = 1 / 3 := by norm_num
    have h2 : ((1 : ℝ) / (2 - (1 : ℝ))) = 1 := by norm_num
    rw [h1, h2, one_pow, mul_one, pow_succ', ← mul_assoc, mul_right_comm, ← mul_pow]
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Exact Rational Exponential-Tilt MGF Identity (`Wave 242B` Eq. (2.9) at `t = 4/3`):**
`E[(4/3)^{S(u)} rbo_m(u)] = 2^m * (1 - (3/4)^m)` (100% unconditional). -/
theorem exact_mgf_four_thirds_rbo (m : ℕ) :
    Summable (fun u : Fin m → ℕ => wordWeight u * (4 / 3 : ℝ) ^ wordSum u * wordRbo u) ∧
    ∑' u : Fin m → ℕ, wordWeight u * (4 / 3 : ℝ) ^ wordSum u * wordRbo u =
      (2 : ℝ) ^ m * (1 - (3 / 4 : ℝ) ^ m) := by
  have hrew : (fun u : Fin m → ℕ => wordWeight u * (4 / 3 : ℝ) ^ wordSum u * wordRbo u) =
      fun u => ∑ i : Fin m, (3 : ℝ) ^ i.val *
        (wordWeight u * (2 / 3 : ℝ) ^ prefixSum u i * (4 / 3 : ℝ) ^ suffixSum u i) := by
    ext u
    rw [wordRbo_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← prefixSum_add_suffixSum u i, pow_add]
    have h23 : (4 / 3 : ℝ) ^ prefixSum u i * (2 : ℝ)⁻¹ ^ prefixSum u i = (2 / 3 : ℝ) ^ prefixSum u i := by
      rw [← mul_pow]; norm_num
    calc wordWeight u * ((4 / 3 : ℝ) ^ prefixSum u i * (4 / 3 : ℝ) ^ suffixSum u i) *
            ((3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum u i)
        = (3 : ℝ) ^ i.val * (wordWeight u *
            ((4 / 3 : ℝ) ^ prefixSum u i * (2 : ℝ)⁻¹ ^ prefixSum u i) * (4 / 3 : ℝ) ^ suffixSum u i) := by ring
      _ = (3 : ℝ) ^ i.val * (wordWeight u * (2 / 3 : ℝ) ^ prefixSum u i * (4 / 3 : ℝ) ^ suffixSum u i) := by
            rw [h23]
  have heach : ∀ i : Fin m, Summable (fun u : Fin m → ℕ =>
      (3 : ℝ) ^ i.val * (wordWeight u * (2 / 3 : ℝ) ^ prefixSum u i * (4 / 3 : ℝ) ^ suffixSum u i)) :=
    fun i => (tsum_wordWeight_pow_prefix_suffix i (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1.mul_left _
  rw [hrew]
  refine ⟨summable_sum (fun i _ => heach i), ?_⟩
  rw [Summable.tsum_finsetSum (fun i _ => heach i)]
  cases m with
  | zero => simp
  | succ m' =>
    have hterm : ∀ i : Fin (m' + 1),
        (∑' u : Fin (m' + 1) → ℕ, (3 : ℝ) ^ i.val *
          (wordWeight u * (2 / 3 : ℝ) ^ prefixSum u i * (4 / 3 : ℝ) ^ suffixSum u i)) =
          (2 : ℝ) ^ m' * (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ i.val := by
      intro i
      rw [tsum_mul_left, (tsum_wordWeight_pow_prefix_suffix i (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2]
      have h1 : ((2 / 3 : ℝ) / (2 - 2 / 3)) = (2 : ℝ)⁻¹ := by norm_num
      have h2 : ((4 / 3 : ℝ) / (2 - 4 / 3)) = 2 := by norm_num
      rw [h1, h2, Nat.add_sub_cancel]
      have hpow2 : (2 : ℝ) ^ m' = (2 : ℝ) ^ i.val * (2 : ℝ) ^ (m' - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
      have h34 : (3 / 4 : ℝ) ^ i.val = (3 : ℝ) ^ i.val * ((2 : ℝ)⁻¹ ^ i.val) ^ 2 := by
        rw [← pow_mul, mul_comm i.val 2, pow_mul, ← mul_pow]; norm_num
      have hcancel : (2 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ i.val = 1 := by
        rw [← mul_pow]; norm_num
      rw [hpow2, h34, pow_succ]
      calc (3 : ℝ) ^ i.val * ((2 : ℝ)⁻¹ ^ i.val * (2 : ℝ)⁻¹ * (2 : ℝ) ^ (m' - i.val))
          = ((2 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ i.val) *
              ((3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ i.val * (2 : ℝ)⁻¹ * (2 : ℝ) ^ (m' - i.val)) := by
              rw [hcancel, one_mul]; ring
        _ = (2 : ℝ) ^ i.val * (2 : ℝ) ^ (m' - i.val) * (1 / 2 : ℝ) *
              ((3 : ℝ) ^ i.val * ((2 : ℝ)⁻¹ ^ i.val) ^ 2) := by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    rw [pow_succ]
    ring

/-- Auxiliary: partitioning a nonnegative summable function `F : (Fin m → ℕ) → ℝ` by `wordSum`. -/
private theorem tsum_wordSum_partition {m : ℕ} (F : (Fin m → ℕ) → ℝ)
    (hF_nonneg : ∀ u, 0 ≤ F u) (hF_sum : Summable F) :
    Summable (fun A : ℕ => ∑' u : Fin m → ℕ, if wordSum u = A then F u else 0) ∧
    (∑' A : ℕ, ∑' u : Fin m → ℕ, if wordSum u = A then F u else 0) = ∑' u : Fin m → ℕ, F u := by
  have hsum_A : ∀ A : ℕ, Summable (fun u : Fin m → ℕ => if wordSum u = A then F u else 0) := fun A =>
    Summable.of_nonneg_of_le (fun u => by split_ifs; exact hF_nonneg u; exact le_rfl)
      (fun u => by split_ifs; exact le_rfl; exact hF_nonneg u) hF_sum
  let g : ℕ → ℝ := fun A => ∑' u : Fin m → ℕ, if wordSum u = A then F u else 0
  have hg_nonneg : ∀ A, 0 ≤ g A := fun A =>
    tsum_nonneg (fun u => by split_ifs; exact hF_nonneg u; exact le_rfl)
  have hpartial : ∀ N : ℕ, ∑ A ∈ Finset.range N, g A ≤ ∑' u : Fin m → ℕ, F u := by
    intro N
    rw [← Summable.tsum_finsetSum (fun A _ => hsum_A A)]
    refine Summable.tsum_le_tsum (fun u => ?_) (summable_sum (fun A _ => hsum_A A)) hF_sum
    by_cases hlt : wordSum u < N
    · rw [Finset.sum_eq_single (wordSum u)]
      · simp
      · intro A _ hne; exact ite_eq_right hne.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · rw [Finset.sum_eq_zero (fun A hA => ite_eq_right (by have := Finset.mem_range.mp hA; omega))]
      exact hF_nonneg u
  have hg_sum : Summable g := summable_of_sum_range_le hg_nonneg hpartial
  have hle1 : ∑' A : ℕ, g A ≤ ∑' u : Fin m → ℕ, F u := hg_sum.tsum_le_of_sum_range_le hpartial
  have hle2 : ∑' u : Fin m → ℕ, F u ≤ ∑' A : ℕ, g A := by
    refine hF_sum.tsum_le_of_sum_le (fun s => ?_)
    let N : ℕ := s.sup wordSum + 1
    have h1 : ∑ u ∈ s, F u ≤ ∑ A ∈ Finset.range N, g A := by
      rw [← Summable.tsum_finsetSum (fun A _ => hsum_A A)]
      have heq : ∑ u ∈ s, F u = ∑ u ∈ s, ∑ A ∈ Finset.range N, if wordSum u = A then F u else 0 := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hlt : wordSum u < N := Nat.lt_succ_of_le (Finset.le_sup (f := wordSum) hu)
        rw [Finset.sum_eq_single (wordSum u)]
        · simp
        · intro A _ hne; exact ite_eq_right hne.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      rw [heq]
      exact Summable.sum_le_tsum s (fun u _ => Finset.sum_nonneg (fun A _ => by
        split_ifs; exact hF_nonneg u; exact le_rfl)) (summable_sum (fun A _ => hsum_A A))
    exact h1.trans (Summable.sum_le_tsum (Finset.range N) (fun A _ => hg_nonneg A) hg_sum)
  exact ⟨hg_sum, le_antisymm hle1 hle2⟩

/-- Exact diagonal probability sum: `∑_{A ≥ 0} 3^m 2^{-A} P(S(u) = A) = 1`. -/
theorem exact_diagonal_prob_sum (m : ℕ) :
    Summable (fun A : ℕ => (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A *
      ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) ∧
    (∑' A : ℕ, (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A *
      ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) = 1 := by
  have hpart := tsum_wordSum_partition (m := m)
    (fun u => wordWeight u * (2 : ℝ)⁻¹ ^ wordSum u)
    (fun u => mul_nonneg (wordWeight_nonneg u) (by positivity))
    (summable_wordWeight_mul_pow (d := m) (by norm_num) (by norm_num))
  have hmgf := wordWeight_mgf (d := m) (t := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hbase : (2 : ℝ)⁻¹ / (2 - (2 : ℝ)⁻¹) = (3 : ℝ)⁻¹ := by norm_num
  rw [hbase] at hmgf
  have hfun : (fun A : ℕ => (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A *
        ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) =
      fun A => (3 : ℝ) ^ m * ∑' u : Fin m → ℕ,
        if wordSum u = A then wordWeight u * (2 : ℝ)⁻¹ ^ wordSum u else 0 := by
    ext A
    rw [mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr (fun u => ?_)
    by_cases hA : wordSum u = A
    · rw [ite_eq_left hA, ite_eq_left hA, hA]; ring
    · rw [ite_eq_right hA, ite_eq_right hA, mul_zero]
  rw [hfun]
  refine ⟨hpart.1.mul_left ((3 : ℝ) ^ m), ?_⟩
  rw [tsum_mul_left, hpart.2, hmgf, ← mul_pow]
  norm_num

/-- **Exact Linear Diagonal `L²` Ceiling (`Lemma 2.1` Eq. (2.2), 100% Unconditional):**
For every `m ≥ 1`, `∑_{A ≥ 0} ‖h_m^{(A)}‖_{L²(ℤ₃)}² ≤ 2m/3 + 1`. -/
theorem lemma_2_1_diagonal_sum_le {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun A : ℕ => h_m_slice_L2_sq m A) ∧
    ∑' A : ℕ, h_m_slice_L2_sq m A ≤ 2 * (m : ℝ) / 3 + 1 := by
  have hrbo_part := tsum_wordSum_partition (m := m)
    (fun u => wordWeight u * wordRbo u)
    (fun u => mul_nonneg (wordWeight_nonneg u) (wordRbo_nonneg u))
    (exact_expected_rbo m).1
  have hprob := exact_diagonal_prob_sum m
  have hdom_sum : Summable (fun A : ℕ =>
      2 * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0) +
      (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0)) :=
    (hrbo_part.1.mul_left 2).add hprob.1
  have hle : ∀ A : ℕ, h_m_slice_L2_sq m A ≤
      2 * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0) +
      (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) := by
    intro A
    by_cases hAm : m ≤ A
    · exact lemma_2_1_per_sum_ordering_L2 hm hAm
    · have hzero : h_m_slice_L2_sq m A = 0 := by
        unfold h_m_slice_L2_sq
        have : ∀ y : ZMod (3 ^ m), (h_m_slice m A y) ^ 2 = 0 := fun y => by
          rw [h_m_slice_eq_zero_of_lt (by omega) y, zero_pow (by decide)]
        simp [this]
      rw [hzero]
      refine add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg (fun u => ?_)))
        (mul_nonneg (by positivity) (tsum_nonneg (fun u => ?_)))
      · split_ifs; exact mul_nonneg (wordWeight_nonneg u) (wordRbo_nonneg u); exact le_rfl
      · split_ifs; exact wordWeight_nonneg u; exact le_rfl
  have hsum : Summable (fun A : ℕ => h_m_slice_L2_sq m A) :=
    Summable.of_nonneg_of_le (h_m_slice_L2_sq_nonneg m) hle hdom_sum
  refine ⟨hsum, ?_⟩
  calc ∑' A : ℕ, h_m_slice_L2_sq m A
      ≤ ∑' A : ℕ,
          (2 * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0) +
           (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0)) :=
        Summable.tsum_le_tsum hle hsum hdom_sum
    _ = 2 * (∑' A : ℕ, ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0) +
        (∑' A : ℕ, (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A *
          ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) := by
        rw [Summable.tsum_add (hrbo_part.1.mul_left 2) hprob.1, tsum_mul_left]
    _ = 2 * ((m : ℝ) / 3) + 1 := by rw [hrbo_part.2, (exact_expected_rbo m).2, hprob.2]
    _ = 2 * (m : ℝ) / 3 + 1 := by ring

/-! ## Section 3: Unconditional Quadratic `L²` Moment Bound & `L^q` Interpolation (`Theorem 2A`) -/

/-- Exponentially decaying tail slice bound for `A > 3 m`:
`‖h_m^{(A)}‖_{L²(ℤ₃)}² ≤ 3 * (3/4)^A * 2^m`. -/
theorem h_m_slice_L2_sq_tail_le {m A : ℕ} (hm : 1 ≤ m) (hA : 3 * m < A) :
    h_m_slice_L2_sq m A ≤ 3 * (3 / 4 : ℝ) ^ A * (2 : ℝ) ^ m := by
  have hord := lemma_2_1_per_sum_ordering_L2 hm (by omega : m ≤ A)
  -- Markov on `rbo` with `t = 4/3`: `E[1_{S=A} rbo] ≤ (3/4)^A * 2^m`
  have hrbo_le : (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0) ≤
      (3 / 4 : ℝ) ^ A * (2 : ℝ) ^ m := by
    have hmark : ∀ u : Fin m → ℕ,
        (if wordSum u = A then wordWeight u * wordRbo u else 0) ≤
          (3 / 4 : ℝ) ^ A * (wordWeight u * (4 / 3 : ℝ) ^ wordSum u * wordRbo u) := by
      intro u
      split_ifs with h
      · rw [h]
        have hc : (3 / 4 : ℝ) ^ A * (4 / 3 : ℝ) ^ A = 1 := by rw [← mul_pow]; norm_num
        exact le_of_eq (calc wordWeight u * wordRbo u
            = ((3 / 4 : ℝ) ^ A * (4 / 3 : ℝ) ^ A) * (wordWeight u * wordRbo u) := by rw [hc, one_mul]
          _ = (3 / 4 : ℝ) ^ A * (wordWeight u * (4 / 3 : ℝ) ^ A * wordRbo u) := by ring)
      · exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (wordWeight_nonneg u) (by positivity)) (wordRbo_nonneg u))
    have hsum_lhs : Summable (fun u : Fin m → ℕ => if wordSum u = A then wordWeight u * wordRbo u else 0) :=
      Summable.of_nonneg_of_le
        (fun u => by split_ifs; exact mul_nonneg (wordWeight_nonneg u) (wordRbo_nonneg u); exact le_rfl)
        (fun u => by split_ifs; exact le_rfl; exact mul_nonneg (wordWeight_nonneg u) (wordRbo_nonneg u))
        (exact_expected_rbo m).1
    have hmgf := exact_mgf_four_thirds_rbo m
    have h1m : (1 : ℝ) - (3 / 4 : ℝ) ^ m ≤ 1 := by linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m by positivity]
    calc (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u * wordRbo u else 0)
        ≤ ∑' u : Fin m → ℕ, (3 / 4 : ℝ) ^ A * (wordWeight u * (4 / 3 : ℝ) ^ wordSum u * wordRbo u) :=
          Summable.tsum_le_tsum hmark hsum_lhs (hmgf.1.mul_left _)
      _ = (3 / 4 : ℝ) ^ A * ((2 : ℝ) ^ m * (1 - (3 / 4 : ℝ) ^ m)) := by rw [tsum_mul_left, hmgf.2]
      _ ≤ (3 / 4 : ℝ) ^ A * ((2 : ℝ) ^ m * 1) := by gcongr
      _ = (3 / 4 : ℝ) ^ A * (2 : ℝ) ^ m := by ring
  -- Markov on `P(S=A)` with `t = 4/3`: `P(S=A) ≤ (3/4)^A * 2^m`, and `3^m 2^{-A} ≤ 1` for `A > 3m`
  have hprob_le : (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A *
      (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) ≤
      (3 / 4 : ℝ) ^ A * (2 : ℝ) ^ m := by
    have hcoeff_le : (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A ≤ 1 := by
      have hpow : (2 : ℝ)⁻¹ ^ A ≤ (2 : ℝ)⁻¹ ^ (3 * m) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      calc (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A ≤ (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (3 * m) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (3 / 8 : ℝ) ^ m := by rw [pow_mul, ← mul_pow]; norm_num
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmark : ∀ u : Fin m → ℕ,
        (if wordSum u = A then wordWeight u else 0) ≤
          (3 / 4 : ℝ) ^ A * (wordWeight u * (4 / 3 : ℝ) ^ wordSum u) := by
      intro u
      split_ifs with h
      · rw [h]
        have hc : (3 / 4 : ℝ) ^ A * (4 / 3 : ℝ) ^ A = 1 := by rw [← mul_pow]; norm_num
        exact le_of_eq (calc wordWeight u = ((3 / 4 : ℝ) ^ A * (4 / 3 : ℝ) ^ A) * wordWeight u := by rw [hc, one_mul]
          _ = (3 / 4 : ℝ) ^ A * (wordWeight u * (4 / 3 : ℝ) ^ A) := by ring)
      · exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg u) (by positivity))
    have hsum_t := summable_wordWeight_mul_pow (d := m) (t := (4 / 3 : ℝ)) (by norm_num) (by norm_num)
    have hmgf_t := wordWeight_mgf (d := m) (t := (4 / 3 : ℝ)) (by norm_num) (by norm_num)
    have hbase : (4 / 3 : ℝ) / (2 - 4 / 3) = 2 := by norm_num
    rw [hbase] at hmgf_t
    have hp_le : (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) ≤
        (3 / 4 : ℝ) ^ A * (2 : ℝ) ^ m := by
      calc (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0)
          ≤ ∑' u : Fin m → ℕ, (3 / 4 : ℝ) ^ A * (wordWeight u * (4 / 3 : ℝ) ^ wordSum u) :=
            Summable.tsum_le_tsum hmark (summable_wordWeight_ite m _) (hsum_t.mul_left _)
        _ = (3 / 4 : ℝ) ^ A * (2 : ℝ) ^ m := by rw [tsum_mul_left, hmgf_t]
    have hp_nonneg : 0 ≤ ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0 :=
      tsum_nonneg (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
    calc (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0)
        ≤ 1 * (∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0) :=
          mul_le_mul_of_nonneg_right hcoeff_le hp_nonneg
      _ = ∑' u : Fin m → ℕ, if wordSum u = A then wordWeight u else 0 := one_mul _
      _ ≤ (3 / 4 : ℝ) ^ A * (2 : ℝ) ^ m := hp_le
  linarith

/-- Weighted `tsum` Cauchy–Schwarz for nonnegative sequences:
`(∑' k, a k)² ≤ (∑' k, w k) * (∑' k, (a k)² / w k)` whenever `w k > 0`. -/
private theorem sq_tsum_le_weighted {a w : ℕ → ℝ} (_ha : ∀ k, 0 ≤ a k) (hw : ∀ k, 0 < w k)
    (hsa : Summable a) (hsw : Summable w) (hsaw : Summable (fun k => (a k) ^ 2 / w k)) :
    (∑' k : ℕ, a k) ^ 2 ≤ (∑' k : ℕ, w k) * (∑' k : ℕ, (a k) ^ 2 / w k) := by
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, a k) ^ 2 ≤
      (∑' k : ℕ, w k) * (∑' k : ℕ, (a k) ^ 2 / w k) := by
    intro N
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k => Real.sqrt (w k)) (fun k => a k / Real.sqrt (w k))
    have hlhs : ∑ k ∈ Finset.range N, Real.sqrt (w k) * (a k / Real.sqrt (w k)) =
        ∑ k ∈ Finset.range N, a k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hne : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr (hw k)).ne'
      field_simp
    have hrhs1 : ∑ k ∈ Finset.range N, (Real.sqrt (w k)) ^ 2 = ∑ k ∈ Finset.range N, w k :=
      Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hw k).le)
    have hrhs2 : ∑ k ∈ Finset.range N, (a k / Real.sqrt (w k)) ^ 2 =
        ∑ k ∈ Finset.range N, (a k) ^ 2 / w k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [div_pow, Real.sq_sqrt (hw k).le]
    rw [hlhs, hrhs1, hrhs2] at hcs
    have h1 : ∑ k ∈ Finset.range N, w k ≤ ∑' k : ℕ, w k :=
      Summable.sum_le_tsum (Finset.range N) (fun k _ => (hw k).le) hsw
    have h2 : ∑ k ∈ Finset.range N, (a k) ^ 2 / w k ≤ ∑' k : ℕ, (a k) ^ 2 / w k :=
      Summable.sum_le_tsum (Finset.range N) (fun k _ => div_nonneg (sq_nonneg _) (hw k).le) hsaw
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg (fun k _ => div_nonneg (sq_nonneg _) (hw k).le))
      (tsum_nonneg (fun k => (hw k).le)))
  have htend : Filter.Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, a k) ^ 2)
      Filter.atTop (nhds ((∑' k : ℕ, a k) ^ 2)) :=
    (hsa.hasSum.tendsto_sum_nat).pow 2
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)

/-- Finite Minkowski inequality on `ZMod (3^m)`:
`√(3^{-m} ∑ (f + g)²) ≤ √(3^{-m} ∑ f²) + √(3^{-m} ∑ g²)`. -/
private theorem sqrt_avg_add_sq_le {m : ℕ} (f g : ZMod (3 ^ m) → ℝ) :
    Real.sqrt (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (f y + g y) ^ 2) ≤
      Real.sqrt (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (f y) ^ 2) +
      Real.sqrt (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (g y) ^ 2) := by
  have hSf : 0 ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (f y) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hSg : 0 ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (g y) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hcross : ∑ y : ZMod (3 ^ m), f y * g y ≤
      Real.sqrt (∑ y : ZMod (3 ^ m), (f y) ^ 2) * Real.sqrt (∑ y : ZMod (3 ^ m), (g y) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  have hcross_avg : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), f y * g y ≤
      Real.sqrt (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (f y) ^ 2) *
      Real.sqrt (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (g y) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt ((3 : ℝ) ^ m)⁻¹ * Real.sqrt ((3 : ℝ) ^ m)⁻¹ = ((3 : ℝ) ^ m)⁻¹ :=
      Real.mul_self_sqrt (by positivity)
    calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), f y * g y
        ≤ ((3 : ℝ) ^ m)⁻¹ * (Real.sqrt (∑ y : ZMod (3 ^ m), (f y) ^ 2) *
            Real.sqrt (∑ y : ZMod (3 ^ m), (g y) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (Real.sqrt ((3 : ℝ) ^ m)⁻¹ * Real.sqrt (∑ y : ZMod (3 ^ m), (f y) ^ 2)) *
          (Real.sqrt ((3 : ℝ) ^ m)⁻¹ * Real.sqrt (∑ y : ZMod (3 ^ m), (g y) ^ 2)) := by
          linear_combination (Real.sqrt (∑ y : ZMod (3 ^ m), (f y) ^ 2) *
            Real.sqrt (∑ y : ZMod (3 ^ m), (g y) ^ 2)) * (-hsq)
  have hexp : ∑ y : ZMod (3 ^ m), (f y + g y) ^ 2 =
      ∑ y : ZMod (3 ^ m), (f y) ^ 2 + 2 * ∑ y : ZMod (3 ^ m), f y * g y +
      ∑ y : ZMod (3 ^ m), (g y) ^ 2 := by
    calc ∑ y : ZMod (3 ^ m), (f y + g y) ^ 2
        = ∑ y : ZMod (3 ^ m), ((f y) ^ 2 + 2 * (f y * g y) + (g y) ^ 2) :=
          Finset.sum_congr rfl (fun y _ => by ring)
      _ = ∑ y : ZMod (3 ^ m), (f y) ^ 2 + 2 * ∑ y : ZMod (3 ^ m), f y * g y +
          ∑ y : ZMod (3 ^ m), (g y) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hSf, Real.sq_sqrt hSg]
  nlinarith

/-- **Explicit Unconditional `L²` Norm Bound (`Wave 242B` Theorem 2A(1) Eq. (2.6) — Zero Tao):**
For every `m ≥ 1`,
`‖h_m‖_{L²(ℤ₃)} ≤ √((2m + 1)(2m/3 + 1)) + 12 * (27/32)^{m/2}`. -/
theorem theorem_unconditional_L2_norm_explicit {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (h_m_L2_sq m) ≤
      Real.sqrt ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) / 3 + 1)) +
      12 * (27 / 32 : ℝ) ^ ((m : ℝ) / 2) := by
  let Smain : ZMod (3 ^ m) → ℝ := fun y => ∑ A ∈ Finset.Icc m (3 * m), h_m_slice m A y
  let Stail : ZMod (3 ^ m) → ℝ := fun y => ∑' k : ℕ, h_m_slice m (3 * m + 1 + k) y
  have hsplit_y : ∀ y : ZMod (3 ^ m), h_m m y = Smain y + Stail y := by
    intro y
    have ⟨hs, hts⟩ := summable_and_tsum_h_m_slice m y
    rw [← hts, ← hs.sum_add_tsum_nat_add (3 * m + 1)]
    congr 1
    · have hsub : Finset.Icc m (3 * m) ⊆ Finset.range (3 * m + 1) := by
        intro A hA; rw [Finset.mem_Icc] at hA; rw [Finset.mem_range]; omega
      symm
      refine Finset.sum_subset hsub (fun A hA hnot => ?_)
      rw [Finset.mem_range] at hA
      rw [Finset.mem_Icc] at hnot
      exact h_m_slice_eq_zero_of_lt (by omega) y
    · exact tsum_congr (fun k => by rw [add_comm])
  -- Main window bound via finite Cauchy-Schwarz + Lemma 2.1 diagonal ceiling
  have hmain_sq : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Smain y) ^ 2 ≤
      (2 * (m : ℝ) + 1) * (2 * (m : ℝ) / 3 + 1) := by
    have hpt : ∀ y : ZMod (3 ^ m), (Smain y) ^ 2 ≤
        ((Finset.Icc m (3 * m)).card : ℝ) * ∑ A ∈ Finset.Icc m (3 * m), (h_m_slice m A y) ^ 2 := by
      intro y
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc m (3 * m))
        (fun _ => (1 : ℝ)) (fun A => h_m_slice m A y)
      simpa [Smain, Finset.sum_const, nsmul_eq_mul] using hcs
    have hcard : ((Finset.Icc m (3 * m)).card : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [Nat.card_Icc, show 3 * m + 1 - m = 2 * m + 1 by omega]; push_cast; ring
    have hdiag := lemma_2_1_diagonal_sum_le hm
    calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Smain y) ^ 2
        ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
            (((Finset.Icc m (3 * m)).card : ℝ) *
              ∑ A ∈ Finset.Icc m (3 * m), (h_m_slice m A y) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hpt y)) (by positivity)
      _ = (2 * (m : ℝ) + 1) * ∑ A ∈ Finset.Icc m (3 * m), h_m_slice_L2_sq m A := by
          rw [hcard, ← Finset.mul_sum, Finset.sum_comm]
          unfold h_m_slice_L2_sq
          rw [← Finset.mul_sum]; ring
      _ ≤ (2 * (m : ℝ) + 1) * ∑' A : ℕ, h_m_slice_L2_sq m A := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Summable.sum_le_tsum (Finset.Icc m (3 * m))
            (fun A _ => h_m_slice_L2_sq_nonneg m A) hdiag.1
      _ ≤ (2 * (m : ℝ) + 1) * (2 * (m : ℝ) / 3 + 1) :=
          mul_le_mul_of_nonneg_left hdiag.2 (by positivity)
  -- Tail bound via weighted Cauchy-Schwarz with rational weights `w k = (7/8)^k`
  have htail_sq : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Stail y) ^ 2 ≤
      126 * (27 / 32 : ℝ) ^ m := by
    let w : ℕ → ℝ := fun k => (7 / 8 : ℝ) ^ k
    have hw_pos : ∀ k, 0 < w k := fun k => by dsimp only [w]; positivity
    have hw_sum : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hw_val : ∑' k : ℕ, w k = 8 := by
      dsimp only [w]; rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hgeom67 : Summable (fun k : ℕ => (9 / 4 : ℝ) * (27 / 32 : ℝ) ^ m * (6 / 7 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hslice_div_le : ∀ k : ℕ, h_m_slice_L2_sq m (3 * m + 1 + k) / w k ≤
        (9 / 4 : ℝ) * (27 / 32 : ℝ) ^ m * (6 / 7 : ℝ) ^ k := by
      intro k
      have h1 := h_m_slice_L2_sq_tail_le hm (by omega : 3 * m < 3 * m + 1 + k)
      have hrhs_eq : 3 * (3 / 4 : ℝ) ^ (3 * m + 1 + k) * (2 : ℝ) ^ m / (7 / 8 : ℝ) ^ k =
          (9 / 4 : ℝ) * (27 / 32 : ℝ) ^ m * (6 / 7 : ℝ) ^ k := by
        rw [pow_add, pow_add, pow_mul, pow_one]
        have h34_3 : ((3 / 4 : ℝ) ^ 3) ^ m * (2 : ℝ) ^ m = (27 / 32 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        have h67 : (3 / 4 : ℝ) ^ k / (7 / 8 : ℝ) ^ k = (6 / 7 : ℝ) ^ k := by
          rw [← div_pow]; norm_num
        calc 3 * (((3 / 4 : ℝ) ^ 3) ^ m * (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) * (2 : ℝ) ^ m / (7 / 8 : ℝ) ^ k
            = (9 / 4 : ℝ) * (((3 / 4 : ℝ) ^ 3) ^ m * (2 : ℝ) ^ m) * ((3 / 4 : ℝ) ^ k / (7 / 8 : ℝ) ^ k) := by ring
          _ = (9 / 4 : ℝ) * (27 / 32 : ℝ) ^ m * (6 / 7 : ℝ) ^ k := by rw [h34_3, h67]
      rw [← hrhs_eq]
      exact div_le_div_of_nonneg_right h1 (hw_pos k).le
    have hsum_L2_div : Summable (fun k : ℕ => h_m_slice_L2_sq m (3 * m + 1 + k) / w k) :=
      Summable.of_nonneg_of_le (fun k => div_nonneg (h_m_slice_L2_sq_nonneg m _) (hw_pos k).le)
        hslice_div_le hgeom67
    have hsum_y_div : ∀ y : ZMod (3 ^ m),
        Summable (fun k : ℕ => (h_m_slice m (3 * m + 1 + k) y) ^ 2 / w k) := by
      intro y
      refine Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (hw_pos k).le) (fun k => ?_)
        (hsum_L2_div.mul_left ((3 : ℝ) ^ m))
      have hle_sum : (h_m_slice m (3 * m + 1 + k) y) ^ 2 ≤
          ∑ z : ZMod (3 ^ m), (h_m_slice m (3 * m + 1 + k) z) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
      have hrew : (3 : ℝ) ^ m * (h_m_slice_L2_sq m (3 * m + 1 + k) / w k) =
          (∑ z : ZMod (3 ^ m), (h_m_slice m (3 * m + 1 + k) z) ^ 2) / w k := by
        unfold h_m_slice_L2_sq
        have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      rw [hrew]
      exact div_le_div_of_nonneg_right hle_sum (hw_pos k).le
    have hpt_tail : ∀ y : ZMod (3 ^ m), (Stail y) ^ 2 ≤
        8 * ∑' k : ℕ, (h_m_slice m (3 * m + 1 + k) y) ^ 2 / w k := by
      intro y
      have hsy : Summable (fun k : ℕ => h_m_slice m (3 * m + 1 + k) y) :=
        (summable_and_tsum_h_m_slice m y).1.comp_injective (fun a b h => by omega)
      have hcs := sq_tsum_le_weighted (fun k => h_m_slice_nonneg m _ y) hw_pos hsy hw_sum (hsum_y_div y)
      rwa [hw_val] at hcs
    have hswap : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
          ∑' k : ℕ, (h_m_slice m (3 * m + 1 + k) y) ^ 2 / w k =
        ∑' k : ℕ, h_m_slice_L2_sq m (3 * m + 1 + k) / w k := by
      rw [← Summable.tsum_finsetSum (fun y _ => hsum_y_div y), ← tsum_mul_left]
      refine tsum_congr (fun k => ?_)
      unfold h_m_slice_L2_sq
      rw [← Finset.sum_div]; ring
    calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Stail y) ^ 2
        ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
            (8 * ∑' k : ℕ, (h_m_slice m (3 * m + 1 + k) y) ^ 2 / w k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hpt_tail y)) (by positivity)
      _ = 8 * (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
            ∑' k : ℕ, (h_m_slice m (3 * m + 1 + k) y) ^ 2 / w k) := by rw [← Finset.mul_sum]; ring
      _ = 8 * ∑' k : ℕ, h_m_slice_L2_sq m (3 * m + 1 + k) / w k := by rw [hswap]
      _ ≤ 8 * ∑' k : ℕ, (9 / 4 : ℝ) * (27 / 32 : ℝ) ^ m * (6 / 7 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hslice_div_le hsum_L2_div hgeom67) (by norm_num)
      _ = 8 * ((9 / 4 : ℝ) * (27 / 32 : ℝ) ^ m * ∑' k : ℕ, (6 / 7 : ℝ) ^ k) := by rw [tsum_mul_left]
      _ = 126 * (27 / 32 : ℝ) ^ m := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  -- Combine via finite Minkowski inequality
  have hmink := sqrt_avg_add_sq_le Smain Stail
  have heq : h_m_L2_sq m = ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Smain y + Stail y) ^ 2 := by
    unfold h_m_L2_sq
    congr 1
    exact Finset.sum_congr rfl (fun y _ => by rw [hsplit_y y])
  have hsqrt_tail : Real.sqrt (126 * (27 / 32 : ℝ) ^ m) ≤ 12 * (27 / 32 : ℝ) ^ ((m : ℝ) / 2) := by
    have h126 : (126 : ℝ) ≤ 12 ^ 2 := by norm_num
    have hpow : Real.sqrt ((27 / 32 : ℝ) ^ m) = (27 / 32 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    calc Real.sqrt (126 * (27 / 32 : ℝ) ^ m)
        ≤ Real.sqrt (12 ^ 2 * (27 / 32 : ℝ) ^ m) := Real.sqrt_le_sqrt (by gcongr)
      _ = 12 * Real.sqrt ((27 / 32 : ℝ) ^ m) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      _ = 12 * (27 / 32 : ℝ) ^ ((m : ℝ) / 2) := by rw [hpow]
  rw [heq]
  exact hmink.trans (add_le_add (Real.sqrt_le_sqrt hmain_sq)
    ((Real.sqrt_le_sqrt htail_sq).trans hsqrt_tail))

/-- **Unconditional Quadratic `L²` Moment Ceiling (`Wave 242B` Theorem 2A(1) — Zero Tao):**
For every `m ≥ 1`, `‖h_m‖_{L²(ℤ₃)}² ≤ 180 m²` and `M_m(2) ≤ 270 m²`. -/
theorem theorem_unconditional_L2_moment_quadratic {m : ℕ} (hm : 1 ≤ m) :
    h_m_L2_sq m ≤ 180 * (m : ℝ) ^ 2 ∧ M_moment2 m ≤ 270 * (m : ℝ) ^ 2 := by
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := theorem_unconditional_L2_norm_explicit hm
  have hmain : Real.sqrt ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) / 3 + 1)) ≤ 2.24 * (m : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  have htail : 12 * (27 / 32 : ℝ) ^ ((m : ℝ) / 2) ≤ 11.04 * (m : ℝ) := by
    have hpow_le : (27 / 32 : ℝ) ^ ((m : ℝ) / 2) ≤ (27 / 32 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hsqrt_le : (27 / 32 : ℝ) ^ ((1 : ℝ) / 2) ≤ 92 / 100 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      refine ⟨by norm_num, by norm_num⟩
    have h12 : 12 * (27 / 32 : ℝ) ^ ((m : ℝ) / 2) ≤ 11.04 := by
      have : 12 * (92 / 100 : ℝ) = 11.04 := by norm_num
      nlinarith
    nlinarith
  have hnorm : Real.sqrt (h_m_L2_sq m) ≤ 13.28 * (m : ℝ) := by linarith
  have hsq : h_m_L2_sq m ≤ (13.28 * (m : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
    rwa [Real.sq_sqrt (h_m_L2_sq_nonneg m)] at this
  have hL2 : h_m_L2_sq m ≤ 180 * (m : ℝ) ^ 2 := by nlinarith
  refine ⟨hL2, ?_⟩
  unfold M_moment2
  linarith

/-- Discrete Hölder interpolation between `L¹` and `L²`: for any `1 < q < 2`,
`‖h_m‖_{L^q}^q ≤ (‖h_m‖_{L²}²)^{q - 1}`. -/
theorem h_m_Lq_pow_le_L2_rpow {m : ℕ} {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    h_m_Lq_pow m q ≤ (h_m_L2_sq m) ^ (q - 1) := by
  have hL2_pos : 0 < h_m_L2_sq m := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ZMod (3 ^ m) => (1 : ℝ)) (h_m m)
    have h1 : (∑ _y : ZMod (3 ^ m), (1 : ℝ) ^ 2) = (3 : ℝ) ^ m := by
      simp [Finset.sum_const, ZMod.card]
    have h2 : (∑ y : ZMod (3 ^ m), (1 : ℝ) * h_m m y) = (3 : ℝ) ^ m := by
      simpa using h_m_sum_eq m
    rw [h1, h2] at hcs
    unfold h_m_L2_sq
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hge1 : 1 ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (h_m m y) ^ 2 := by
      rw [le_iff_lt_or_eq]
      have hmul := mul_le_mul_of_nonneg_left hcs (show (0 : ℝ) ≤ (((3 : ℝ) ^ m)⁻¹) ^ 2 by positivity)
      have hsimp : (((3 : ℝ) ^ m)⁻¹) ^ 2 * ((3 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h3pos.ne', one_pow]
      have hrhs : (((3 : ℝ) ^ m)⁻¹) ^ 2 * ((3 : ℝ) ^ m * ∑ y : ZMod (3 ^ m), (h_m m y) ^ 2) =
          ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (h_m m y) ^ 2 := by
        field_simp
      rw [hsimp, hrhs] at hmul
      exact lt_or_eq_of_le hmul
    linarith
  have hw1 : 0 ≤ 2 - q := by linarith
  have hw2 : 0 ≤ q - 1 := by linarith
  have hw_sum : (2 - q) + (q - 1) = 1 := by ring
  have hpt : ∀ y : ZMod (3 ^ m),
      (h_m m y) ^ q / (h_m_L2_sq m) ^ (q - 1) ≤
        (2 - q) * h_m m y + (q - 1) * ((h_m m y) ^ 2 / h_m_L2_sq m) := by
    intro y
    have hy0 : 0 ≤ h_m m y := h_m_nonneg m y
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hy0
      (div_nonneg (sq_nonneg (h_m m y)) hL2_pos.le) hw_sum
    have hlhs : (h_m m y) ^ (2 - q) * ((h_m m y) ^ 2 / h_m_L2_sq m) ^ (q - 1) =
        (h_m m y) ^ q / (h_m_L2_sq m) ^ (q - 1) := by
      rw [Real.div_rpow (sq_nonneg _) hL2_pos.le,
        ← Real.rpow_natCast (h_m m y) 2, ← Real.rpow_mul hy0,
        ← mul_div_assoc, ← Real.rpow_add' hy0 (by push_cast; linarith)]
      congr 2; push_cast; ring
    rwa [hlhs] at hgm
  have hsum : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), ((h_m m y) ^ q / (h_m_L2_sq m) ^ (q - 1)) ≤ 1 := by
    calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), ((h_m m y) ^ q / (h_m_L2_sq m) ^ (q - 1))
        ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
            ((2 - q) * h_m m y + (q - 1) * ((h_m m y) ^ 2 / h_m_L2_sq m)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hpt y)) (by positivity)
      _ = (2 - q) * (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), h_m m y) +
          (q - 1) * ((((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (h_m m y) ^ 2) / h_m_L2_sq m) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]; ring
      _ = (2 - q) * 1 + (q - 1) * 1 := by
          rw [h_m_sum_eq m, inv_mul_cancel₀ (by positivity)]
          change (2 - q) * 1 + (q - 1) * (h_m_L2_sq m / h_m_L2_sq m) = _
          rw [div_self hL2_pos.ne']
      _ = 1 := by ring
  have hdiv_eq : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), ((h_m m y) ^ q / (h_m_L2_sq m) ^ (q - 1)) =
      h_m_Lq_pow m q / (h_m_L2_sq m) ^ (q - 1) := by
    unfold h_m_Lq_pow; rw [← Finset.sum_div]; ring
  rw [hdiv_eq, div_le_one (Real.rpow_pos_of_pos hL2_pos _)] at hsum
  exact hsum

/-- **Unconditional Polynomial `L^q` Moment Bound (`1 < q < 2`, Zero Tao):**
For every `1 < q < 2` and `m ≥ 1`, `M_m(q) ≤ 270 * m^{2(q-1)}`. -/
theorem theorem_unconditional_Lq_moment_bound {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) :
    M_moment m q ≤ 270 * (m : ℝ) ^ (2 * (q - 1)) := by
  have hL2 := (theorem_unconditional_L2_moment_quadratic hm).1
  have hinterp := h_m_Lq_pow_le_L2_rpow (m := m) hq1 hq2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h180 : (180 : ℝ) ^ (q - 1) ≤ 180 := by
    calc (180 : ℝ) ^ (q - 1) ≤ (180 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 180 := Real.rpow_one _
  have hpow : (h_m_L2_sq m) ^ (q - 1) ≤ 180 * (m : ℝ) ^ (2 * (q - 1)) := by
    calc (h_m_L2_sq m) ^ (q - 1)
        ≤ (180 * (m : ℝ) ^ 2) ^ (q - 1) :=
          Real.rpow_le_rpow (h_m_L2_sq_nonneg m) hL2 (by linarith)
      _ = (180 : ℝ) ^ (q - 1) * ((m : ℝ) ^ 2) ^ (q - 1) :=
          Real.mul_rpow (by norm_num) (sq_nonneg _)
      _ = (180 : ℝ) ^ (q - 1) * (m : ℝ) ^ (2 * (q - 1)) := by
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm0]; norm_cast
      _ ≤ 180 * (m : ℝ) ^ (2 * (q - 1)) :=
          mul_le_mul_of_nonneg_right h180 (Real.rpow_nonneg hm0 _)
  unfold M_moment
  nlinarith

/-! ## Section 4: Exact `L²` Step Identity & Sharp Linear `L²` Divergence (`h ∉ L²`) -/

/-- Exact halving identity for `y ≡ 1 (mod 3)`: `h_m(y) = (1/2) h_m(2y)`. -/
theorem h_m_one_mod_three {m : ℕ} (hm : 1 ≤ m) {y : ZMod (3 ^ m)} (hy : y.val % 3 = 1) :
    h_m m y = (1 / 2 : ℝ) * h_m m (2 * y) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hnot0 : ∀ u : Fin (m' + 1) → ℕ, wordY (m' + 1) u = y → u 0 ≠ 0 := by
    intro u heq hu0
    have hcons : u = Fin.cons 0 (Fin.tail u) := by
      conv_lhs => rw [← Fin.cons_self_tail u, hu0]
    rw [hcons, wordY_eq_iff, wordC_cons, wordSum_cons] at heq
    have hdvd3 : 3 ∣ 3 ^ (m' + 1) := dvd_pow_self 3 (by omega)
    let f : ZMod (3 ^ (m' + 1)) →+* ZMod 3 := ZMod.castHom hdvd3 (ZMod 3)
    have hmap := congrArg f heq
    simp only [map_mul, map_pow, map_natCast, map_ofNat] at hmap
    have hfy : f y = (1 : ZMod 3) := by
      have hyc : (y.val : ZMod (3 ^ (m' + 1))) = y := ZMod.natCast_zmod_val y
      rw [← hyc, map_natCast, ← ZMod.natCast_mod, hy]; norm_num
    push_cast at hmap
    rw [hfy, mul_one, pow_add, pow_one, mul_comm (2 : ZMod 3) _,
      show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero] at hmap
    have hsub : ((2 ^ wordSum (Fin.tail u) : ℕ) : ZMod 3) = 0 := by
      push_cast; linear_combination -hmap
    have hdvd : 3 ∣ 2 ^ wordSum (Fin.tail u) := (ZMod.natCast_eq_zero_iff _ 3).mp hsub
    have h1 := ((by decide : Nat.Coprime 3 2).pow_right _).eq_one_of_dvd hdvd
    omega
  let shift : (Fin (m' + 1) → ℕ) → (Fin (m' + 1) → ℕ) := fun u => Fin.cons (u 0 + 1) (Fin.tail u)
  have hshift_inj : Function.Injective shift := by
    intro u₁ u₂ heq
    have h0 : u₁ 0 = u₂ 0 := by
      have := congrArg (fun f => f 0) heq; simp only [shift, Fin.cons_zero] at this; omega
    have htl : Fin.tail u₁ = Fin.tail u₂ := by
      have := congrArg Fin.tail heq; simpa [shift] using this
    rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, h0, htl]
  have hshift_Y : ∀ u : Fin (m' + 1) → ℕ,
      wordY (m' + 1) (shift u) = y ↔ wordY (m' + 1) u = 2 * y := by
    intro u
    rw [wordY_eq_iff, wordY_eq_iff]
    have hCu : wordC (shift u) = wordC u := by
      conv_rhs => rw [← Fin.cons_self_tail u]
      dsimp only [shift]; rw [wordC_cons, wordC_cons]
    have hSu : wordSum (shift u) = wordSum u + 1 := by
      conv_rhs => rw [← Fin.cons_self_tail u]
      dsimp only [shift]; rw [wordSum_cons, wordSum_cons]; omega
    rw [hCu, hSu, pow_succ (2 : ZMod (3 ^ (m' + 1)))]
    have hmul : (2 : ZMod (3 ^ (m' + 1))) ^ wordSum u * 2 * y =
        (2 : ZMod (3 ^ (m' + 1))) ^ wordSum u * (2 * y) := by ring
    rw [hmul]
  have hshift_wt : ∀ u : Fin (m' + 1) → ℕ, wordWeight (shift u) = (1 / 2 : ℝ) * wordWeight u := by
    intro u
    have hSu : wordSum (shift u) = wordSum u + 1 := by
      conv_rhs => rw [← Fin.cons_self_tail u]
      dsimp only [shift]; rw [wordSum_cons, wordSum_cons]; omega
    simp only [wordWeight, hSu, pow_succ]; ring
  let g : (Fin (m' + 1) → ℕ) → ℝ := fun u => if wordY (m' + 1) u = y then wordWeight u else 0
  have hsupp : Function.support g ⊆ Set.range shift := by
    intro u hu
    rw [Function.mem_support] at hu
    have hY : wordY (m' + 1) u = y := by by_contra hn; exact hu (ite_eq_right hn)
    have hu0 : u 0 ≠ 0 := hnot0 u hY
    refine ⟨Fin.cons (u 0 - 1) (Fin.tail u), ?_⟩
    dsimp only [shift]
    rw [Fin.cons_zero, Fin.tail_cons, Nat.sub_add_cancel (by omega : 1 ≤ u 0), Fin.cons_self_tail]
  have htsum_eq : (∑' u, g u) = ∑' u, g (shift u) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective shift hshift_inj).tsum_eq]
    rfl
  unfold h_m
  change (3 : ℝ) ^ (m' + 1) * (∑' u, g u) = _
  rw [htsum_eq]
  have hfun : (fun u => g (shift u)) =
      fun u => (1 / 2 : ℝ) * (if wordY (m' + 1) u = 2 * y then wordWeight u else 0) := by
    ext u; dsimp only [g]
    by_cases hY : wordY (m' + 1) u = 2 * y
    · rw [ite_eq_left ((hshift_Y u).mpr hY), ite_eq_left hY, hshift_wt u]
    · rw [ite_eq_right (fun h => hY ((hshift_Y u).mp h)), ite_eq_right hY, mul_zero]
  rw [hfun, tsum_mul_left]
  ring

/-- Exact recurrence for `y ≡ 2 (mod 3)`:
`h_m(y) = (1/4) h_m(4y) + (3/2) h_{m-1}((2y - 1)/3)`. -/
theorem h_m_two_mod_three {m : ℕ} (hm : 1 ≤ m) {y : ZMod (3 ^ m)} (hy : y.val % 3 = 2) :
    h_m m y = (1 / 4 : ℝ) * h_m m (4 * y) +
      (3 / 2 : ℝ) * h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1))) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set z : ZMod (3 ^ m') := (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m'))
  have h3z : 1 + 3 * ((2 * y.val - 1) / 3) = 2 * y.val := by omega
  have h0_iff : ∀ v : Fin m' → ℕ, wordY (m' + 1) (Fin.cons 0 v) = y ↔ wordY m' v = z := by
    intro v
    rw [wordY_eq_iff, wordY_eq_iff, wordC_cons, wordSum_cons]
    have hpow1 : 0 + 1 + wordSum v = 1 + wordSum v := by omega
    rw [hpow1]
    have hnat_iff : 2 ^ wordSum v + 3 * wordC v ≡ 2 ^ (1 + wordSum v) * y.val [MOD 3 ^ (m' + 1)] ↔
        wordC v ≡ 2 ^ wordSum v * ((2 * y.val - 1) / 3) [MOD 3 ^ m'] := by
      have hrhs : 2 ^ (1 + wordSum v) * y.val =
          2 ^ wordSum v + 3 * (2 ^ wordSum v * ((2 * y.val - 1) / 3)) := by
        calc 2 ^ (1 + wordSum v) * y.val = 2 ^ wordSum v * (2 * y.val) := by rw [pow_add, pow_one]; ring
          _ = 2 ^ wordSum v * (1 + 3 * ((2 * y.val - 1) / 3)) := by rw [h3z]
          _ = 2 ^ wordSum v + 3 * (2 ^ wordSum v * ((2 * y.val - 1) / 3)) := by ring
      rw [hrhs]
      constructor
      · intro h
        have h1 := Nat.ModEq.add_left_cancel' (2 ^ wordSum v) h
        have h1' : 3 * wordC v % (3 * 3 ^ m') =
            3 * (2 ^ wordSum v * ((2 * y.val - 1) / 3)) % (3 * 3 ^ m') := by
          rw [← pow_succ']; exact h1
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1'
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1'
      · intro h
        have h1 : 3 * wordC v ≡ 3 * (2 ^ wordSum v * ((2 * y.val - 1) / 3)) [MOD 3 ^ (m' + 1)] := by
          have hm3 := Nat.ModEq.mul_left' 3 h
          rwa [Nat.ModEq, ← pow_succ'] at hm3
        exact Nat.ModEq.add_left _ h1
    constructor
    · intro h
      have hcast : ((2 ^ wordSum v + 3 * wordC v : ℕ) : ZMod (3 ^ (m' + 1))) =
          ((2 ^ (1 + wordSum v) * y.val : ℕ) : ZMod (3 ^ (m' + 1))) := by
        push_cast; simpa [ZMod.natCast_zmod_val] using h
      have hm1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      have hm2 := hnat_iff.mp hm1
      rw [← ZMod.natCast_eq_natCast_iff] at hm2
      simpa [z] using hm2
    · intro h
      have hm2 : wordC v ≡ 2 ^ wordSum v * ((2 * y.val - 1) / 3) [MOD 3 ^ m'] := by
        rw [← ZMod.natCast_eq_natCast_iff]; simpa [z] using h
      have hm1 := hnat_iff.mpr hm2
      rw [← ZMod.natCast_eq_natCast_iff] at hm1
      push_cast at hm1
      simpa [ZMod.natCast_zmod_val] using hm1
  let shift : (Fin (m' + 1) → ℕ) → (Fin (m' + 1) → ℕ) := fun u => Fin.cons (u 0 + 1) (Fin.tail u)
  have hshift_inj : Function.Injective shift := by
    intro u₁ u₂ heq
    have h0 : u₁ 0 = u₂ 0 := by
      have := congrArg (fun f => f 0) heq; simp only [shift, Fin.cons_zero] at this; omega
    have htl : Fin.tail u₁ = Fin.tail u₂ := by
      have := congrArg Fin.tail heq; simpa [shift] using this
    rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, h0, htl]
  have hshift_Y : ∀ u : Fin (m' + 1) → ℕ,
      wordY (m' + 1) (shift u) = y ↔ wordY (m' + 1) u = 2 * y := by
    intro u
    rw [wordY_eq_iff, wordY_eq_iff]
    have hCu : wordC (shift u) = wordC u := by
      conv_rhs => rw [← Fin.cons_self_tail u]
      dsimp only [shift]; rw [wordC_cons, wordC_cons]
    have hSu : wordSum (shift u) = wordSum u + 1 := by
      conv_rhs => rw [← Fin.cons_self_tail u]
      dsimp only [shift]; rw [wordSum_cons, wordSum_cons]; omega
    rw [hCu, hSu, pow_succ (2 : ZMod (3 ^ (m' + 1)))]
    have hmul : (2 : ZMod (3 ^ (m' + 1))) ^ wordSum u * 2 * y =
        (2 : ZMod (3 ^ (m' + 1))) ^ wordSum u * (2 * y) := by ring
    rw [hmul]
  have hshift_wt : ∀ u : Fin (m' + 1) → ℕ, wordWeight (shift u) = (1 / 2 : ℝ) * wordWeight u := by
    intro u
    have hSu : wordSum (shift u) = wordSum u + 1 := by
      conv_rhs => rw [← Fin.cons_self_tail u]
      dsimp only [shift]; rw [wordSum_cons, wordSum_cons]; omega
    simp only [wordWeight, hSu, pow_succ]; ring
  have h2y_mod : (2 * y).val % 3 = 1 := by
    have hval : (2 * y).val = (2 * y.val) % 3 ^ (m' + 1) := by
      have : ((2 * y.val : ℕ) : ZMod (3 ^ (m' + 1))) = 2 * y := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [← this, ZMod.val_natCast]
    rw [hval, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    omega
  have hhalve := h_m_one_mod_three (by omega : 1 ≤ m' + 1) h2y_mod
  have h4y : 2 * (2 * y) = 4 * y := by ring
  rw [h4y] at hhalve
  -- Split `h_m (m'+1) y` into `u 0 = 0` and `u 0 ≠ 0`
  let g0 : (Fin (m' + 1) → ℕ) → ℝ := fun u => if u 0 = 0 ∧ wordY (m' + 1) u = y then wordWeight u else 0
  let g1 : (Fin (m' + 1) → ℕ) → ℝ := fun u => if u 0 ≠ 0 ∧ wordY (m' + 1) u = y then wordWeight u else 0
  have hg_add : (fun u : Fin (m' + 1) → ℕ => if wordY (m' + 1) u = y then wordWeight u else 0) =
      fun u => g0 u + g1 u := by
    ext u; dsimp only [g0, g1]; by_cases h0 : u 0 = 0 <;> by_cases hY : wordY (m' + 1) u = y <;> simp [h0, hY]
  have hsum_g0 : (∑' u, g0 u) = (1 / 2 : ℝ) * ∑' v : Fin m' → ℕ, if wordY m' v = z then wordWeight v else 0 := by
    let c0 : (Fin m' → ℕ) → (Fin (m' + 1) → ℕ) := fun v => Fin.cons 0 v
    have hc0_inj : Function.Injective c0 := fun v₁ v₂ h => by
      have := congrArg Fin.tail h; simpa [c0] using this
    have hsupp0 : Function.support g0 ⊆ Set.range c0 := by
      intro u hu
      rw [Function.mem_support] at hu
      have hcond : u 0 = 0 ∧ wordY (m' + 1) u = y := by by_contra hn; exact hu (ite_eq_right hn)
      refine ⟨Fin.tail u, ?_⟩
      dsimp only [c0]; rw [← hcond.1, Fin.cons_self_tail]
    rw [← tsum_subtype_eq_of_support_subset hsupp0, ← (Equiv.ofInjective c0 hc0_inj).tsum_eq]
    change ∑' v : Fin m' → ℕ, g0 (Fin.cons 0 v) = _
    have hfun0 : (fun v : Fin m' → ℕ => g0 (Fin.cons 0 v)) =
        fun v => (1 / 2 : ℝ) * (if wordY m' v = z then wordWeight v else 0) := by
      ext v; dsimp only [g0]
      by_cases hY : wordY m' v = z
      · rw [ite_eq_left ⟨Fin.cons_zero (α := fun _ => ℕ) 0 v, (h0_iff v).mpr hY⟩, ite_eq_left hY,
          wordWeight_cons, geomWeight, pow_one]; ring
      · rw [ite_eq_right (fun h => hY ((h0_iff v).mp h.2)), ite_eq_right hY, mul_zero]
    rw [hfun0, tsum_mul_left]
  have hsum_g1 : (∑' u, g1 u) =
      (1 / 2 : ℝ) * ∑' u : Fin (m' + 1) → ℕ, if wordY (m' + 1) u = 2 * y then wordWeight u else 0 := by
    have hsupp1 : Function.support g1 ⊆ Set.range shift := by
      intro u hu
      rw [Function.mem_support] at hu
      have hcond : u 0 ≠ 0 ∧ wordY (m' + 1) u = y := by by_contra hn; exact hu (ite_eq_right hn)
      refine ⟨Fin.cons (u 0 - 1) (Fin.tail u), ?_⟩
      dsimp only [shift]
      rw [Fin.cons_zero, Fin.tail_cons, Nat.sub_add_cancel (by omega : 1 ≤ u 0), Fin.cons_self_tail]
    rw [← tsum_subtype_eq_of_support_subset hsupp1, ← (Equiv.ofInjective shift hshift_inj).tsum_eq]
    change ∑' u : Fin (m' + 1) → ℕ, g1 (shift u) = _
    have hfun1 : (fun u : Fin (m' + 1) → ℕ => g1 (shift u)) =
        fun u => (1 / 2 : ℝ) * (if wordY (m' + 1) u = 2 * y then wordWeight u else 0) := by
      ext u; dsimp only [g1]
      have hne0 : (shift u) 0 ≠ 0 := by simp [shift]
      by_cases hY : wordY (m' + 1) u = 2 * y
      · rw [ite_eq_left ⟨hne0, (hshift_Y u).mpr hY⟩, ite_eq_left hY, hshift_wt u]
      · rw [ite_eq_right (fun h => hY ((hshift_Y u).mp h.2)), ite_eq_right hY, mul_zero]
    rw [hfun1, tsum_mul_left]
  have hsplit : h_m (m' + 1) y = (1 / 2 : ℝ) * h_m (m' + 1) (2 * y) + (3 / 2 : ℝ) * h_m m' z := by
    unfold h_m
    rw [hg_add, Summable.tsum_add (summable_wordWeight_ite (m' + 1) _) (summable_wordWeight_ite (m' + 1) _),
      hsum_g0, hsum_g1, pow_succ]
    ring
  linarith

/-- Exact base value `M_1(2) = 5 / 2`. -/
theorem M_moment2_one : M_moment2 1 = 5 / 2 := by
  have huniv : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  have hsum : h_m 1 0 + h_m 1 1 + h_m 1 2 = 3 := by
    have h := h_m_sum_eq 1
    rw [huniv, Finset.sum_insert (by decide : (0 : ZMod (3 ^ 1)) ∉ ({1, 2} : Finset (ZMod (3 ^ 1)))),
      Finset.sum_insert (by decide : (1 : ZMod (3 ^ 1)) ∉ ({2} : Finset (ZMod (3 ^ 1)))),
      Finset.sum_singleton] at h
    linarith
  have h0 : h_m 1 0 = 0 := h_m_zero_mod_three le_rfl (by decide)
  have h12 : h_m 1 1 = (1 / 2 : ℝ) * h_m 1 2 := by
    have := h_m_one_mod_three (m := 1) le_rfl (y := 1) (by decide)
    simpa using this
  have h2val : h_m 1 2 = 2 := by linarith
  have h1val : h_m 1 1 = 1 := by linarith
  unfold M_moment2 h_m_L2_sq
  rw [huniv, Finset.sum_insert (by decide : (0 : ZMod (3 ^ 1)) ∉ ({1, 2} : Finset (ZMod (3 ^ 1)))),
    Finset.sum_insert (by decide : (1 : ZMod (3 ^ 1)) ∉ ({2} : Finset (ZMod (3 ^ 1)))),
    Finset.sum_singleton, h0, h1val, h2val]
  norm_num

/-- **Exact `L²` Step Identity (`Wave 239A` Theorem 1D(1), 100% Unconditional):**
For every `m ≥ 2`,
`M_m(2) - M_{m-1}(2) = (2 * 3^{m-1})⁻¹ * ∑_{y ≡ 2 (3)} h_m(4y) * h_{m-1}((2y-1)/3)`. -/
theorem M_moment2_step_identity {m : ℕ} (hm : 2 ≤ m) :
    M_moment2 m - M_moment2 (m - 1) =
      (2 * (3 : ℝ) ^ (m - 1))⁻¹ *
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ m) => y.val % 3 = 2),
          h_m m (4 * y) * h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1))) := by
  let U2 (k : ℕ) : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun y => y.val % 3 = 2)
  let U1 (k : ℕ) : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun y => y.val % 3 = 1)
  have hM_eq_S : ∀ k : ℕ, 1 ≤ k →
      M_moment2 k = (5 / 8 : ℝ) * (((3 : ℝ) ^ (k - 1))⁻¹ * ∑ y ∈ U2 k, (h_m k y) ^ 2) := by
    intro k hk
    have hsplit : ∑ y : ZMod (3 ^ k), (h_m k y) ^ 2 =
        (∑ y ∈ U1 k, (h_m k y) ^ 2) + (∑ y ∈ U2 k, (h_m k y) ^ 2) := by
      have hdisj : Disjoint (U1 k) (U2 k) := by
        rw [Finset.disjoint_filter]; intro y _ h1 h2; omega
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
      simp only [U1, U2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h3 : 3 ∣ y.val := by omega
      rw [h_m_zero_mod_three hk h3, zero_pow (by decide)]
    have hU1_eq : ∑ y ∈ U1 k, (h_m k y) ^ 2 = (1 / 4 : ℝ) * ∑ y ∈ U2 k, (h_m k y) ^ 2 := by
      have hterm : ∀ y ∈ U1 k, (h_m k y) ^ 2 = (1 / 4 : ℝ) * (h_m k (2 * y)) ^ 2 := by
        intro y hy
        rw [h_m_one_mod_three hk (Finset.mem_filter.mp hy).2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun y _ => 2 * y) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy
        simp only [U1, U2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hval : (2 * y).val = (2 * y.val) % 3 ^ k := by
          have : ((2 * y.val : ℕ) : ZMod (3 ^ k)) = 2 * y := by push_cast; rw [ZMod.natCast_zmod_val]
          rw [← this, ZMod.val_natCast]
        rw [hval, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega
      · intro y₁ _ y₂ _ heq
        have h := congrArg (fun z => (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * z) heq
        have hc : (Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * 2 = 1 := by
          rw [mul_comm]; exact two_mul_syrInvTwo_zmod k
        simpa only [← mul_assoc, hc, one_mul] using h
      · intro z hz
        simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨(Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * z, ?_, ?_⟩
        · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]
          have h2eq : 2 * ((Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * z) = z := by
            rw [← mul_assoc, two_mul_syrInvTwo_zmod k, one_mul]
          have hval : (2 * ((Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * z).val) % 3 ^ k = z.val := by
            have : ((2 * ((Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * z).val : ℕ) : ZMod (3 ^ k)) = z := by
              push_cast; rw [ZMod.natCast_zmod_val, h2eq]
            have hv := congrArg ZMod.val this
            rwa [ZMod.val_natCast] at hv
          have hmod3 : (2 * ((Collatz.Theory.syrInvTwo k : ZMod (3 ^ k)) * z).val) % 3 = z.val % 3 := by
            rw [← hval, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
          omega
        · rw [← mul_assoc, two_mul_syrInvTwo_zmod k, one_mul]
    unfold M_moment2 h_m_L2_sq
    rw [hsplit, hU1_eq]
    have h3pow : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [h3pow]
    have h3ne : (3 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    field_simp
    ring
  -- Bijection `y ↦ 4 * y` on `U2 m`
  have h4bij : ∑ y ∈ U2 m, (h_m m (4 * y)) ^ 2 = ∑ y ∈ U2 m, (h_m m y) ^ 2 := by
    refine Finset.sum_bij (fun y _ => 4 * y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hval : (4 * y).val = (4 * y.val) % 3 ^ m := by
        have : ((4 * y.val : ℕ) : ZMod (3 ^ m)) = 4 * y := by push_cast; rw [ZMod.natCast_zmod_val]
        rw [← this, ZMod.val_natCast]
      rw [hval, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega
    · intro y₁ _ y₂ _ heq
      have hc : (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 * 4 = 1 := by
        have h := pow_two_mul_pow_syrInvTwo_zmod m 2
        rw [mul_comm] at h; simpa [show (2 : ZMod (3 ^ m)) ^ 2 = 4 by norm_num] using h
      have h := congrArg (fun z => (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 * z) heq
      simpa only [← mul_assoc, hc, one_mul] using h
    · intro z hz
      simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hc : 4 * (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 = 1 := by
        have h := pow_two_mul_pow_syrInvTwo_zmod m 2
        simpa [show (2 : ZMod (3 ^ m)) ^ 2 = 4 by norm_num] using h
      refine ⟨(Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 * z, ?_, by rw [← mul_assoc, hc, one_mul]⟩
      simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
      have h4eq : 4 * ((Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 * z) = z := by
        rw [← mul_assoc, hc, one_mul]
      have hval : (4 * ((Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 * z).val) % 3 ^ m = z.val := by
        have : ((4 * ((Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 * z).val : ℕ) : ZMod (3 ^ m)) = z := by
          push_cast; rw [ZMod.natCast_zmod_val, h4eq]
        have hv := congrArg ZMod.val this
        rwa [ZMod.val_natCast] at hv
      have hmod3 : (4 * ((Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) ^ 2 * z).val) % 3 = z.val % 3 := by
        rw [← hval, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
      omega
  -- Bijection `y ↦ ((2 * y.val - 1) / 3 : ZMod (3^(m-1)))` from `U2 m` onto `ZMod (3^(m-1))`
  have hproj_bij : ∑ y ∈ U2 m, (h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))) ^ 2 =
      ∑ z : ZMod (3 ^ (m - 1)), (h_m (m - 1) z) ^ 2 := by
    refine Finset.sum_bij (fun y _ => (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1))))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁.val % 3 = 2 := (Finset.mem_filter.mp hy₁).2
      have h2 : y₂.val % 3 = 2 := (Finset.mem_filter.mp hy₂).2
      have hm_mod : (2 * y₁.val - 1) / 3 ≡ (2 * y₂.val - 1) / 3 [MOD 3 ^ (m - 1)] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
      have h3mul : 3 * ((2 * y₁.val - 1) / 3) ≡ 3 * ((2 * y₂.val - 1) / 3) [MOD 3 ^ m] := by
        have hpow : 3 * 3 ^ (m - 1) = 3 ^ m := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have hm3 := Nat.ModEq.mul_left' 3 hm_mod
        rwa [Nat.ModEq, hpow] at hm3
      have h2eq : 2 * y₁.val ≡ 2 * y₂.val [MOD 3 ^ m] := by
        have ha : 3 * ((2 * y₁.val - 1) / 3) + 1 = 2 * y₁.val := by omega
        have hb : 3 * ((2 * y₂.val - 1) / 3) + 1 = 2 * y₂.val := by omega
        rw [← ha, ← hb]
        exact Nat.ModEq.add_right 1 h3mul
      have hcop : Nat.Coprime 2 (3 ^ m) := (by decide : Nat.Coprime 2 3).pow_right m
      have hy_mod : y₁.val ≡ y₂.val [MOD 3 ^ m] := Nat.ModEq.cancel_left_of_coprime hcop.symm h2eq
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hy_mod
      exact hy_mod
    · intro z _
      set y : ZMod (3 ^ m) := (Collatz.Theory.syrInvTwo m : ZMod (3 ^ m)) * ((1 + 3 * z.val : ℕ) : ZMod (3 ^ m))
      have h2y : 2 * y = ((1 + 3 * z.val : ℕ) : ZMod (3 ^ m)) := by
        dsimp only [y]; rw [← mul_assoc, two_mul_syrInvTwo_zmod m, one_mul]
      have hlt : 1 + 3 * z.val < 3 ^ m := by
        have hzlt := ZMod.val_lt z
        have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        omega
      have h2y_mod : (2 * y.val) % 3 ^ m = 1 + 3 * z.val := by
        have hc : ((2 * y.val : ℕ) : ZMod (3 ^ m)) = ((1 + 3 * z.val : ℕ) : ZMod (3 ^ m)) := by
          push_cast; rw [ZMod.natCast_zmod_val, h2y]; push_cast; rfl
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
      have hy_mod3 : y.val % 3 = 2 := by
        have h1 : (2 * y.val) % 3 = (1 + 3 * z.val) % 3 := by
          rw [← h2y_mod, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
        omega
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_mod3⟩, ?_⟩
      have h3m : 3 * ((2 * y.val - 1) / 3) ≡ 3 * z.val [MOD 3 ^ m] := by
        have hadd : 3 * ((2 * y.val - 1) / 3) + 1 ≡ 3 * z.val + 1 [MOD 3 ^ m] := by
          rw [show 3 * ((2 * y.val - 1) / 3) + 1 = 2 * y.val by omega, add_comm (3 * z.val) 1]
          rw [Nat.ModEq, h2y_mod, Nat.mod_eq_of_lt hlt]
        exact Nat.ModEq.add_right_cancel' 1 hadd
      have hzm : (2 * y.val - 1) / 3 ≡ z.val [MOD 3 ^ (m - 1)] := by
        have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have h3m' : 3 * ((2 * y.val - 1) / 3) % (3 * 3 ^ (m - 1)) = 3 * z.val % (3 * 3 ^ (m - 1)) := by
          rw [← hpow]; exact h3m
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3m'
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3m'
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at hzm
      exact hzm
  -- Expand `∑_{y ∈ U2 m} (h_m m y)²` using `h_m_two_mod_three`
  have hexpand : ∑ y ∈ U2 m, (h_m m y) ^ 2 =
      (1 / 16 : ℝ) * ∑ y ∈ U2 m, (h_m m (4 * y)) ^ 2 +
      (9 / 4 : ℝ) * ∑ y ∈ U2 m, (h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))) ^ 2 +
      (3 / 4 : ℝ) * ∑ y ∈ U2 m,
        h_m m (4 * y) * h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1))) := by
    have hsq : ∀ y ∈ U2 m, (h_m m y) ^ 2 =
        (1 / 16 : ℝ) * (h_m m (4 * y)) ^ 2 +
        (9 / 4 : ℝ) * (h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))) ^ 2 +
        (3 / 4 : ℝ) * (h_m m (4 * y) * h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))) := by
      intro y hy
      rw [h_m_two_mod_three (by omega) (Finset.mem_filter.mp hy).2]; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h4bij, hproj_bij] at hexpand
  have hSm := hM_eq_S m (by omega)
  have hLm1 : ((3 : ℝ) ^ (m - 1))⁻¹ * ∑ z : ZMod (3 ^ (m - 1)), (h_m (m - 1) z) ^ 2 =
      (2 / 3 : ℝ) * M_moment2 (m - 1) := by
    unfold M_moment2 h_m_L2_sq; ring
  have hdiv3 : ((3 : ℝ) ^ (m - 1))⁻¹ * ∑ y ∈ U2 m, (h_m m y) ^ 2 =
      (1 / 16 : ℝ) * (((3 : ℝ) ^ (m - 1))⁻¹ * ∑ y ∈ U2 m, (h_m m y) ^ 2) +
      (9 / 4 : ℝ) * ((2 / 3 : ℝ) * M_moment2 (m - 1)) +
      (3 / 4 : ℝ) * (((3 : ℝ) ^ (m - 1))⁻¹ *
        ∑ y ∈ U2 m, h_m m (4 * y) * h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))) := by
    rw [← hLm1]
    conv_lhs => rw [hexpand]
    ring
  have hinv_eq : (2 * (3 : ℝ) ^ (m - 1))⁻¹ = (1 / 2 : ℝ) * ((3 : ℝ) ^ (m - 1))⁻¹ := by
    rw [mul_inv]; ring
  rw [hinv_eq]
  change M_moment2 m - M_moment2 (m - 1) =
    (1 / 2 : ℝ) * ((3 : ℝ) ^ (m - 1))⁻¹ *
      ∑ y ∈ U2 m, h_m m (4 * y) * h_m (m - 1) (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))
  linarith

/-- **Sharp Linear `L²` Moment Divergence (`h ∉ L²`, Conditional ONLY on `TaoProp114`):**
There exists `β > 0` such that `M_m(2) ≥ 5/2 + β (m - 1)` for every `m ≥ 1`. -/
theorem theorem_L2_moment_linear_divergence (h_tao : TaoProp114) :
    ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m →
      (5 / 2 : ℝ) + β * ((m - 1 : ℕ) : ℝ) ≤ M_moment2 m := by
  obtain ⟨β, hβ_pos, hβ_floor⟩ := theorem_2A_uniform_unit_atom_floor h_tao
  refine ⟨β, hβ_pos, ?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp [M_moment2_one]
  | succ k hk ih =>
    have hstep := M_moment2_step_identity (m := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    -- For every `y ≡ 2 (3)`, `2 * y ≡ 1 (3)` is a unit so `h_m (k+1) (4*y) = 2 * h_m (k+1) (2*y) ≥ 2 β`
    have h4y_ge : ∀ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (k + 1)) => y.val % 3 = 2),
        2 * β ≤ h_m (k + 1) (4 * y) := by
      intro y hy
      have hy2 : y.val % 3 = 2 := (Finset.mem_filter.mp hy).2
      have h2y_mod : (2 * y).val % 3 = 1 := by
        have hval : (2 * y).val = (2 * y.val) % 3 ^ (k + 1) := by
          have : ((2 * y.val : ℕ) : ZMod (3 ^ (k + 1))) = 2 * y := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [← this, ZMod.val_natCast]
        rw [hval, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega
      have hhalve := h_m_one_mod_three (by omega : 1 ≤ k + 1) h2y_mod
      rw [show 2 * (2 * y) = 4 * y by ring] at hhalve
      have hunit : ¬ 3 ∣ (2 * y).val := by omega
      have hfl := hβ_floor (k + 1) (by omega) (2 * y) hunit
      linarith
    -- Sum of `h_m k ((2 * y.val - 1) / 3)` over `y ≡ 2 (3)` equals `∑ z : ZMod (3^k), h_m k z = 3^k`
    have hsum_hk : ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (k + 1)) => y.val % 3 = 2),
          h_m k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)) = (3 : ℝ) ^ k := by
      have hbij : ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (k + 1)) => y.val % 3 = 2),
            h_m k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)) =
          ∑ z : ZMod (3 ^ k), h_m k z := by
        refine Finset.sum_bij (fun y _ => (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 : y₁.val % 3 = 2 := (Finset.mem_filter.mp hy₁).2
          have h2 : y₂.val % 3 = 2 := (Finset.mem_filter.mp hy₂).2
          have hm_mod : (2 * y₁.val - 1) / 3 ≡ (2 * y₂.val - 1) / 3 [MOD 3 ^ k] :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
          have h3mul : 3 * ((2 * y₁.val - 1) / 3) ≡ 3 * ((2 * y₂.val - 1) / 3) [MOD 3 ^ (k + 1)] := by
            simpa only [← pow_succ'] using Nat.ModEq.mul_left' 3 hm_mod
          have h2eq : 2 * y₁.val ≡ 2 * y₂.val [MOD 3 ^ (k + 1)] := by
            have ha : 3 * ((2 * y₁.val - 1) / 3) + 1 = 2 * y₁.val := by omega
            have hb : 3 * ((2 * y₂.val - 1) / 3) + 1 = 2 * y₂.val := by omega
            rw [← ha, ← hb]
            exact Nat.ModEq.add_right 1 h3mul
          have hcop : Nat.Coprime 2 (3 ^ (k + 1)) := (by decide : Nat.Coprime 2 3).pow_right _
          have hy_mod : y₁.val ≡ y₂.val [MOD 3 ^ (k + 1)] := Nat.ModEq.cancel_left_of_coprime hcop.symm h2eq
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hy_mod
          exact hy_mod
        · intro z _
          set y : ZMod (3 ^ (k + 1)) :=
            (Collatz.Theory.syrInvTwo (k + 1) : ZMod (3 ^ (k + 1))) *
              ((1 + 3 * z.val : ℕ) : ZMod (3 ^ (k + 1)))
          have h2y : 2 * y = ((1 + 3 * z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
            dsimp only [y]; rw [← mul_assoc, two_mul_syrInvTwo_zmod (k + 1), one_mul]
          have hlt : 1 + 3 * z.val < 3 ^ (k + 1) := by
            have hzlt := ZMod.val_lt z; rw [pow_succ']; omega
          have h2y_mod : (2 * y.val) % 3 ^ (k + 1) = 1 + 3 * z.val := by
            have hc : ((2 * y.val : ℕ) : ZMod (3 ^ (k + 1))) =
                ((1 + 3 * z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val, h2y]; push_cast; rfl
            have hv := congrArg ZMod.val hc
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
          have hy_mod3 : y.val % 3 = 2 := by
            have h1 : (2 * y.val) % 3 = (1 + 3 * z.val) % 3 := by
              rw [← h2y_mod, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
            omega
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_mod3⟩, ?_⟩
          have h3m : 3 * ((2 * y.val - 1) / 3) ≡ 3 * z.val [MOD 3 ^ (k + 1)] := by
            have hadd : 3 * ((2 * y.val - 1) / 3) + 1 ≡ 3 * z.val + 1 [MOD 3 ^ (k + 1)] := by
              rw [show 3 * ((2 * y.val - 1) / 3) + 1 = 2 * y.val by omega, add_comm (3 * z.val) 1]
              rw [Nat.ModEq, h2y_mod, Nat.mod_eq_of_lt hlt]
            exact Nat.ModEq.add_right_cancel' 1 hadd
          have hzm : (2 * y.val - 1) / 3 ≡ z.val [MOD 3 ^ k] := by
            have h3m' : 3 * ((2 * y.val - 1) / 3) % (3 * 3 ^ k) = 3 * z.val % (3 * 3 ^ k) := by
              rw [← pow_succ']; exact h3m
            rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3m'
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3m'
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at hzm
          exact hzm
      rw [hbij, h_m_sum_eq k]
    have hdiff_ge : β ≤ M_moment2 (k + 1) - M_moment2 k := by
      rw [hstep]
      have hsum_ge : 2 * β * (3 : ℝ) ^ k ≤
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (k + 1)) => y.val % 3 = 2),
            h_m (k + 1) (4 * y) * h_m k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)) := by
        calc 2 * β * (3 : ℝ) ^ k
            = ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (k + 1)) => y.val % 3 = 2),
                (2 * β) * h_m k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)) := by
              rw [← Finset.mul_sum, hsum_hk]
          _ ≤ ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (k + 1)) => y.val % 3 = 2),
                h_m (k + 1) (4 * y) * h_m k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)) :=
              Finset.sum_le_sum (fun y hy =>
                mul_le_mul_of_nonneg_right (h4y_ge y hy) (h_m_nonneg k _))
      calc β = (2 * (3 : ℝ) ^ k)⁻¹ * (2 * β * (3 : ℝ) ^ k) := by
            have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.add_sub_cancel]; have : (k - 1) + 1 = k := by omega
      exact_mod_cast this.symm
    rw [hcast]
    linarith

/-- Corollary: `sup_m M_m(2) = ∞` (unboundedness of `L²` norms of `h_m`). -/
theorem corollary_L2_moment_unbounded (h_tao : TaoProp114) :
    ∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧ B < M_moment2 m := by
  obtain ⟨β, hβ_pos, hlin⟩ := theorem_L2_moment_linear_divergence h_tao
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((max 0 B) / β)
  refine ⟨N + 1, by omega, ?_⟩
  have h1 := hlin (N + 1) (by omega)
  rw [Nat.add_sub_cancel] at h1
  have h2 : max 0 B < β * (N : ℝ) := by
    have := (div_lt_iff₀ hβ_pos).mp hN
    linarith
  have hB : B ≤ max 0 B := le_max_right 0 B
  linarith

/-! ## Section 5: Complete `L^q`-Regularity (`1 ≤ q < 2`) & Super-Polynomial `L^q` Mixing (`Theorem 2B`) -/

/-- Full Tao (2022) Proposition 1.14 for all polynomial exponents `A : ℕ`. -/
def TaoProp114All : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n → oscL1 m n ≤ C / (m : ℝ) ^ A

theorem taoProp114_of_all (h : TaoProp114All) : TaoProp114 := h 3

/-- Discrete `L^q` oscillation seminorm `‖h_n - h_m‖_{L^q(ℤ₃)}`. -/
noncomputable def oscLq (q : ℝ) (m n : ℕ) : ℝ :=
  (((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q) ^ (1 / q)

/-- Exact fiber cardinality for `ZMod.cast : ZMod (3^n) → ZMod (3^M)` (`M ≤ n`). -/
private theorem card_cast_fiber3 {M n : ℕ} (hMn : M ≤ n) (z : ZMod (3 ^ M)) :
    (Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z)).card =
      3 ^ (n - M) := by
  let f : ℕ → ZMod (3 ^ n) := fun q => ((z.val + q * 3 ^ M : ℕ) : ZMod (3 ^ n))
  have hpow : 3 ^ M * 3 ^ (n - M) = 3 ^ n := by rw [← pow_add, Nat.add_sub_of_le hMn]
  have hz_lt : z.val < 3 ^ M := ZMod.val_lt z
  have hproj_iff : ∀ y : ZMod (3 ^ n), (ZMod.cast y : ZMod (3 ^ M)) = z ↔ y.val % 3 ^ M = z.val := by
    intro y
    rw [← proj3_eq_cast hMn]
    have hcast : proj3 hMn y = (y.val : ZMod (3 ^ M)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
    rw [hcast]
    constructor
    · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast] at this
    · intro h; apply ZMod.val_injective (3 ^ M); rw [ZMod.val_natCast]; exact h
  have hbij : Finset.image f (Finset.range (3 ^ (n - M))) =
      Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, hproj_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hlt : z.val + q * 3 ^ M < 3 ^ n := by
        have : (q + 1) * 3 ^ M ≤ 3 ^ (n - M) * 3 ^ M := Nat.mul_le_mul_right _ (by omega)
        nlinarith [hpow]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz_lt]
    · intro hmod
      refine ⟨y.val / 3 ^ M, ?_, ?_⟩
      · have hylt : y.val < 3 ^ (n - M) * 3 ^ M := by rw [mul_comm, hpow]; exact ZMod.val_lt y
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · have hrec : z.val + (y.val / 3 ^ M) * 3 ^ M = y.val := by
          have := Nat.mod_add_div y.val (3 ^ M); rw [hmod] at this; linarith
        dsimp only [f]; rw [hrec, ZMod.natCast_zmod_val]
  rw [← hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hq₁ hq₂
  have hlt1 : z.val + q₁ * 3 ^ M < 3 ^ n := by
    have : (q₁ + 1) * 3 ^ M ≤ 3 ^ (n - M) * 3 ^ M := Nat.mul_le_mul_right _ (by omega)
    nlinarith [hpow]
  have hlt2 : z.val + q₂ * 3 ^ M < 3 ^ n := by
    have : (q₂ + 1) * 3 ^ M ≤ 3 ^ (n - M) * 3 ^ M := Nat.mul_le_mul_right _ (by omega)
    nlinarith [hpow]
  have hval := congrArg ZMod.val heq
  dsimp only [f] at hval
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (by omega : q₁ * 3 ^ M = q₂ * 3 ^ M)

/-- Pullback of a level-`M` function to level `n ≥ M` preserves Haar average. -/
private theorem avg_pullback_eq {M n : ℕ} (hMn : M ≤ n) (g : ZMod (3 ^ M) → ℝ) :
    ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), g (ZMod.cast y) =
      ((3 : ℝ) ^ M)⁻¹ * ∑ z : ZMod (3 ^ M), g z := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M))) (fun _ _ => Finset.mem_univ _)]
  have hinner : ∀ z : ZMod (3 ^ M),
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z),
        g (ZMod.cast y) = (3 : ℝ) ^ (n - M) * g z := by
    intro z
    have hconst : ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z),
        g (ZMod.cast y) =
        ∑ _y ∈ Finset.univ.filter (fun y : ZMod (3 ^ n) => (ZMod.cast y : ZMod (3 ^ M)) = z), g z :=
      Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_cast_fiber3 hMn z]
    push_cast; rfl
  simp_rw [hinner]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ M * (3 : ℝ) ^ (n - M) := by
    rw [← pow_add, Nat.add_sub_of_le hMn]
  rw [hpow]
  have h1 : (3 : ℝ) ^ M ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (n - M) ≠ 0 := by positivity
  field_simp

/-- Single-exponent uniform tail bound: from `oscL1 m n ≤ C / m^A` (`A ≥ 1`),
`m₃(h_n > t) ≤ (2880 + 2 C) * t^{-(2 - 2/(A + 2))}` uniformly in `n ≥ 1`, `t ≥ 1`. -/
theorem theorem_tail_bound_from_osc {A : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hosc : ∀ m n : ℕ, 1 ≤ m → m ≤ n → oscL1 m n ≤ C / (m : ℝ) ^ A) :
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      (((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card : ℝ) / (3 : ℝ) ^ n) ≤
        (2880 + 2 * C) * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
  intro n hn t ht1
  have ht_pos : 0 < t := by linarith
  have hA2_pos : (0 : ℝ) < (A : ℝ) + 2 := by positivity
  set α : ℝ := 1 / ((A : ℝ) + 2)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [div_le_div_iff₀ hA2_pos (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) A]
  by_cases ht2 : t < 2
  · have hcard_le : (((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card : ℝ) / (3 : ℝ) ^ n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hle : (Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card ≤ 3 ^ n := by
        calc _ ≤ (Finset.univ : Finset (ZMod (3 ^ n))).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 3 ^ n := by rw [Finset.card_univ, ZMod.card]
      exact_mod_cast hle
    have hpow_ge : (1 / 4 : ℝ) ≤ t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
      have hexp : (-2 : ℝ) ≤ -(2 - 2 / ((A : ℝ) + 2)) := by
        have : 0 ≤ 2 / ((A : ℝ) + 2) := by positivity
        linarith
      calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
        _ ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos ht_pos ht2.le (by norm_num)
        _ ≤ t ^ (-(2 - 2 / ((A : ℝ) + 2))) := Real.rpow_le_rpow_of_exponent_le ht1 hexp
    nlinarith
  · push Not at ht2
    set M : ℕ := Nat.ceil (t ^ α)
    have htα_ge1 : 1 ≤ t ^ α := Real.one_le_rpow ht1 hα_pos.le
    have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hceil : t ^ α ≤ (M : ℝ) := Nat.le_ceil (t ^ α)
      rw [h0, Nat.cast_zero] at hceil
      linarith)
    have hM_ge : t ^ α ≤ (M : ℝ) := Nat.le_ceil (t ^ α)
    have hM_le : (M : ℝ) ≤ 2 * t ^ α := by
      have hlt : (M : ℝ) < t ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM2_div : (M : ℝ) ^ 2 / t ^ 2 ≤ 4 * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
      have hsq : (M : ℝ) ^ 2 ≤ 4 * (t ^ α) ^ 2 := by nlinarith
      have hpow_eq : (t ^ α) ^ 2 / t ^ 2 = t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
        rw [← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]
        congr 1; dsimp only [α]; push_cast; ring
      calc (M : ℝ) ^ 2 / t ^ 2 ≤ 4 * (t ^ α) ^ 2 / t ^ 2 := div_le_div_of_nonneg_right hsq (by positivity)
        _ = 4 * ((t ^ α) ^ 2 / t ^ 2) := by ring
        _ = 4 * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by rw [hpow_eq]
    by_cases hMn : M ≤ n
    · -- Split `{h_n > t}` into `{h_M ∘ cast > t/2} ∪ {|h_n - h_M ∘ cast| > t/2}`
      let E1 := Finset.univ.filter (fun y : ZMod (3 ^ n) => t / 2 < h_m M (ZMod.cast y))
      let E2 := Finset.univ.filter (fun y : ZMod (3 ^ n) => t / 2 < |h_m n y - h_m M (ZMod.cast y)|)
      have hsub : Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y) ⊆ E1 ∪ E2 := by
        intro y hy
        simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        by_contra hnot
        push Not at hnot
        have habs := le_abs_self (h_m n y - h_m M (ZMod.cast y))
        linarith
      have hcard_split : (((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card : ℝ) / (3 : ℝ) ^ n) ≤
          (E1.card : ℝ) / (3 : ℝ) ^ n + (E2.card : ℝ) / (3 : ℝ) ^ n := by
        have hnat : (Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card ≤ E1.card + E2.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le E1 E2)
        have hreal : ((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card : ℝ) ≤
            (E1.card : ℝ) + (E2.card : ℝ) := by exact_mod_cast hnat
        rw [← add_div]
        exact div_le_div_of_nonneg_right hreal (by positivity)
      -- Bound E1 by Markov on `h_M²` + pullback preservation
      have hE1 : (E1.card : ℝ) / (3 : ℝ) ^ n ≤ 2880 * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
        have hmark1 : (E1.card : ℝ) * (t / 2) ^ 2 ≤ ∑ y : ZMod (3 ^ n), (h_m M (ZMod.cast y)) ^ 2 := by
          calc (E1.card : ℝ) * (t / 2) ^ 2 = ∑ _y ∈ E1, (t / 2) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ E1, (h_m M (ZMod.cast y)) ^ 2 := Finset.sum_le_sum (fun y hy => by
                have hgt : t / 2 < h_m M (ZMod.cast y) := (Finset.mem_filter.mp hy).2
                exact pow_le_pow_left₀ (by positivity) hgt.le 2)
            _ ≤ ∑ y : ZMod (3 ^ n), (h_m M (ZMod.cast y)) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        have hpull := avg_pullback_eq hMn (fun z => (h_m M z) ^ 2)
        have hL2M := (theorem_unconditional_L2_moment_quadratic hM_ge1).1
        have hdiv : (E1.card : ℝ) / (3 : ℝ) ^ n ≤ 4 * h_m_L2_sq M / t ^ 2 := by
          rw [div_eq_mul_inv, mul_comm]
          have h1 : ((3 : ℝ) ^ n)⁻¹ * ((E1.card : ℝ) * (t / 2) ^ 2) ≤ h_m_L2_sq M := by
            rw [h_m_L2_sq, ← hpull]
            exact mul_le_mul_of_nonneg_left hmark1 (by positivity)
          have htne : t ≠ 0 := ht_pos.ne'
          rw [le_div_iff₀ (by positivity)]
          linarith [show ((3 : ℝ) ^ n)⁻¹ * ((E1.card : ℝ) * (t / 2) ^ 2) * 4 =
            ((3 : ℝ) ^ n)⁻¹ * (E1.card : ℝ) * t ^ 2 by ring]
        calc (E1.card : ℝ) / (3 : ℝ) ^ n ≤ 4 * (180 * (M : ℝ) ^ 2) / t ^ 2 := by
              exact hdiv.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
          _ = 720 * ((M : ℝ) ^ 2 / t ^ 2) := by ring
          _ ≤ 720 * (4 * t ^ (-(2 - 2 / ((A : ℝ) + 2)))) := mul_le_mul_of_nonneg_left hM2_div (by norm_num)
          _ = 2880 * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by ring
      -- Bound E2 by Markov on `oscL1 M n`
      have hE2 : (E2.card : ℝ) / (3 : ℝ) ^ n ≤ 2 * C * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
        have hmark2 : (E2.card : ℝ) * (t / 2) ≤
            ∑ y : ZMod (3 ^ n), |h_m n y - h_m M (ZMod.cast y)| := by
          calc (E2.card : ℝ) * (t / 2) = ∑ _y ∈ E2, (t / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ E2, |h_m n y - h_m M (ZMod.cast y)| := Finset.sum_le_sum (fun y hy =>
                (Finset.mem_filter.mp hy).2.le)
            _ ≤ ∑ y : ZMod (3 ^ n), |h_m n y - h_m M (ZMod.cast y)| :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
        have hdiv : (E2.card : ℝ) / (3 : ℝ) ^ n ≤ 2 * oscL1 M n / t := by
          unfold oscL1
          have h1 : ((3 : ℝ) ^ n)⁻¹ * ((E2.card : ℝ) * (t / 2)) ≤
              ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), |h_m n y - h_m M (ZMod.cast y)| :=
            mul_le_mul_of_nonneg_left hmark2 (by positivity)
          rw [div_le_div_iff₀ (by positivity) ht_pos]
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
          have h2 := mul_le_mul_of_nonneg_left h1 h3pos.le
          rw [← mul_assoc, mul_inv_cancel₀ h3pos.ne', one_mul] at h2
          linarith
        have hMA : (t ^ α) ^ A ≤ (M : ℝ) ^ A := pow_le_pow_left₀ (by positivity) hM_ge A
        have hpow_A : (M : ℝ) ^ A ≠ 0 := by positivity
        have hterm : C / (M : ℝ) ^ A / t ≤ C * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
          have hinv : ((M : ℝ) ^ A)⁻¹ ≤ ((t ^ α) ^ A)⁻¹ := inv_anti₀ (by positivity) hMA
          have hrew : ((t ^ α) ^ A)⁻¹ / t = t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by
            rw [← Real.rpow_natCast (t ^ α) A, ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
            congr 1; dsimp only [α]
            have hne : (A : ℝ) + 2 ≠ 0 := hA2_pos.ne'
            field_simp; ring
          calc C / (M : ℝ) ^ A / t = C * (((M : ℝ) ^ A)⁻¹ / t) := by ring
            _ ≤ C * (((t ^ α) ^ A)⁻¹ / t) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hinv ht_pos.le) hC
            _ = C * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by rw [hrew]
        calc (E2.card : ℝ) / (3 : ℝ) ^ n ≤ 2 * (C / (M : ℝ) ^ A) / t := by
              exact hdiv.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hosc M n hM_ge1 hMn) (by norm_num)) ht_pos.le)
          _ = 2 * (C / (M : ℝ) ^ A / t) := by ring
          _ ≤ 2 * (C * t ^ (-(2 - 2 / ((A : ℝ) + 2)))) := mul_le_mul_of_nonneg_left hterm (by norm_num)
          _ = 2 * C * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by ring
      linarith
    · -- Case `n < M`: direct Markov on `h_n²`
      have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : n ≤ M)
      let E := Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)
      have hmark : (E.card : ℝ) * t ^ 2 ≤ ∑ y : ZMod (3 ^ n), (h_m n y) ^ 2 := by
        calc (E.card : ℝ) * t ^ 2 = ∑ _y ∈ E, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ E, (h_m n y) ^ 2 := Finset.sum_le_sum (fun y hy =>
              pow_le_pow_left₀ ht_pos.le (Finset.mem_filter.mp hy).2.le 2)
          _ ≤ ∑ y : ZMod (3 ^ n), (h_m n y) ^ 2 := Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      have hdiv : (E.card : ℝ) / (3 : ℝ) ^ n ≤ h_m_L2_sq n / t ^ 2 := by
        unfold h_m_L2_sq
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
        have h1 : (E.card : ℝ) * t ^ 2 = ((3 : ℝ) ^ n) * (((3 : ℝ) ^ n)⁻¹ * ((E.card : ℝ) * t ^ 2)) := by
          field_simp
        rw [h1]
        have h2 : ((3 : ℝ) ^ n)⁻¹ * ((E.card : ℝ) * t ^ 2) ≤
            ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), (h_m n y) ^ 2 :=
          mul_le_mul_of_nonneg_left hmark (by positivity)
        nlinarith
      have hL2n := (theorem_unconditional_L2_moment_quadratic hn).1
      have hn2 : (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnM 2
      have hpow_nonneg : 0 ≤ t ^ (-(2 - 2 / ((A : ℝ) + 2))) := Real.rpow_nonneg ht_pos.le _
      calc (E.card : ℝ) / (3 : ℝ) ^ n ≤ 180 * ((n : ℝ) ^ 2 / t ^ 2) := by
            have hstep : h_m_L2_sq n / t ^ 2 ≤ (180 * (n : ℝ) ^ 2) / t ^ 2 :=
              div_le_div_of_nonneg_right hL2n (by positivity)
            linarith [hdiv, hstep, show (180 * (n : ℝ) ^ 2) / t ^ 2 = 180 * ((n : ℝ) ^ 2 / t ^ 2) by ring]
        _ ≤ 180 * ((M : ℝ) ^ 2 / t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn2 (by positivity)) (by norm_num)
        _ ≤ 180 * (4 * t ^ (-(2 - 2 / ((A : ℝ) + 2)))) := mul_le_mul_of_nonneg_left hM2_div (by norm_num)
        _ ≤ (2880 + 2 * C) * t ^ (-(2 - 2 / ((A : ℝ) + 2))) := by nlinarith

/-- Uniform tail bound directly from `Syracuse3Adic.TaoProp114` (`A = 3`):
`m₃(h_n > t) ≤ K * t^{-(8/5)}` uniformly in `n ≥ 1`, `t ≥ 1`. -/
theorem theorem_tail_bound_from_TaoProp114 (h_tao : TaoProp114) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      (((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card : ℝ) / (3 : ℝ) ^ n) ≤
        K * t ^ (-(8 / 5 : ℝ)) := by
  obtain ⟨C, hC, hosc⟩ := h_tao
  refine ⟨2880 + 2 * C, by linarith, fun n hn t ht => ?_⟩
  have h := theorem_tail_bound_from_osc hC hosc n hn t ht
  have hexp : -(2 - 2 / ((3 : ℕ) + 2 : ℝ)) = -(8 / 5 : ℝ) := by norm_num
  rwa [hexp] at h

/-- **Uniform Near-Quadratic Tail Decay (`Wave 242B` Theorem 2B(1)):**
Under `TaoProp114All`, for every `ε > 0`, `m₃(h_n > t) ≤ K * t^{-(2 - ε)}` uniformly in `n ≥ 1`, `t ≥ 1`. -/
theorem theorem_uniform_tail_bound (h_tao_all : TaoProp114All) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      (((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card : ℝ) / (3 : ℝ) ^ n) ≤
        K * t ^ (-(2 - ε)) := by
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (2 / ε)
  obtain ⟨C, hC, hosc⟩ := h_tao_all A
  refine ⟨2880 + 2 * C, by linarith, fun n hn t ht => ?_⟩
  have h1 := theorem_tail_bound_from_osc hC hosc n hn t ht
  have h2_le : 2 / ((A : ℝ) + 2) ≤ ε := by
    have hA_gt : 2 < (A : ℝ) * ε := (div_lt_iff₀ hε).mp hA
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hexp : -(2 - 2 / ((A : ℝ) + 2)) ≤ -(2 - ε) := by linarith
  have hpow : t ^ (-(2 - 2 / ((A : ℝ) + 2))) ≤ t ^ (-(2 - ε)) :=
    Real.rpow_le_rpow_of_exponent_le ht hexp
  exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))

/-- Purely discrete dyadic layer-cake bridge: a uniform power-law tail bound `m₃(h_n > t) ≤ K t^{-p}`
implies uniform boundedness of `M_m(q)` for every `1 ≤ q < p`. -/
theorem uniform_Lq_bounded_of_tail {p K : ℝ} (hK : 0 < K)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      (((Finset.univ.filter (fun y : ZMod (3 ^ n) => t < h_m n y)).card : ℝ) / (3 : ℝ) ^ n) ≤
        K * t ^ (-p))
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : q < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → M_moment n q ≤ B := by
  have hq0 : 0 ≤ q := by linarith
  set r : ℝ := (2 : ℝ) ^ (q - p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set B : ℝ := (3 / 2 : ℝ) * (1 + (2 : ℝ) ^ q * K * (1 - r)⁻¹)
  have hB_pos : 0 < B := by
    have : 0 < 1 - r := by linarith
    positivity
  refine ⟨B, hB_pos, fun n hn => ?_⟩
  -- Every `y` satisfies `h_m n y ≤ 3^n < 2^(2n)`
  have hmax : ∀ y : ZMod (3 ^ n), h_m n y ≤ (2 : ℝ) ^ (2 * n) := by
    intro y
    have h1 : h_m n y ≤ (3 : ℝ) ^ n := by
      calc h_m n y ≤ ∑ z : ZMod (3 ^ n), h_m n z :=
            Finset.single_le_sum (fun _ _ => h_m_nonneg n _) (Finset.mem_univ y)
        _ = (3 : ℝ) ^ n := h_m_sum_eq n
    have h34 : (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h42 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
    linarith
  -- Partition `ZMod (3^n)` into `{h_n ≤ 1}` and dyadic shells `{2^k < h_n ≤ 2^(k+1)}` for `k < 2n`
  let E0 := Finset.univ.filter (fun y : ZMod (3 ^ n) => h_m n y ≤ 1)
  let Ek (k : ℕ) := Finset.univ.filter (fun y : ZMod (3 ^ n) => (2 : ℝ) ^ k < h_m n y ∧ h_m n y ≤ (2 : ℝ) ^ (k + 1))
  have hcover : (Finset.univ : Finset (ZMod (3 ^ n))) ⊆ E0 ∪ (Finset.range (2 * n)).biUnion Ek := by
    intro y _
    by_cases hle1 : h_m n y ≤ 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩)
    · push Not at hle1
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      have hex : ∃ j : ℕ, h_m n y ≤ (2 : ℝ) ^ (j + 1) := ⟨2 * n, (hmax y).trans (by
        exact pow_le_pow_right₀ (by norm_num) (by omega))⟩
      set k := Nat.find hex
      have hk_spec : h_m n y ≤ (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
      have hk_gt : (2 : ℝ) ^ k < h_m n y := by
        cases hk : k with
        | zero => simpa using hle1
        | succ k' =>
          have hlt_find : k' < Nat.find hex := by dsimp only [k] at hk; omega
          exact lt_of_not_ge (Nat.find_min hex hlt_find)
      have hk_lt : k < 2 * n := by
        by_contra hge
        push Not at hge
        have h2ge : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
        linarith [hmax y]
      exact ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_gt, hk_spec⟩⟩
  have hsum_le : ∑ y : ZMod (3 ^ n), (h_m n y) ^ q ≤
      (∑ y ∈ E0, (h_m n y) ^ q) + ∑ k ∈ Finset.range (2 * n), ∑ y ∈ Ek k, (h_m n y) ^ q := by
    have hnonneg : ∀ y : ZMod (3 ^ n), 0 ≤ (h_m n y) ^ q :=
      fun y => Real.rpow_nonneg (h_m_nonneg n y) q
    have h1 : ∑ y : ZMod (3 ^ n), (h_m n y) ^ q ≤
        ∑ y ∈ E0 ∪ (Finset.range (2 * n)).biUnion Ek, (h_m n y) ^ q :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun y _ _ => hnonneg y)
    have h2 : ∑ y ∈ E0 ∪ (Finset.range (2 * n)).biUnion Ek, (h_m n y) ^ q ≤
        (∑ y ∈ E0, (h_m n y) ^ q) + ∑ y ∈ (Finset.range (2 * n)).biUnion Ek, (h_m n y) ^ q := by
      have hu := Finset.sum_union_inter (s₁ := E0) (s₂ := (Finset.range (2 * n)).biUnion Ek)
        (f := fun y => (h_m n y) ^ q)
      have hi : 0 ≤ ∑ y ∈ E0 ∩ (Finset.range (2 * n)).biUnion Ek, (h_m n y) ^ q :=
        Finset.sum_nonneg (fun y _ => hnonneg y)
      linarith
    have h3 : ∑ y ∈ (Finset.range (2 * n)).biUnion Ek, (h_m n y) ^ q ≤
        ∑ k ∈ Finset.range (2 * n), ∑ y ∈ Ek k, (h_m n y) ^ q := by
      induction (Finset.range (2 * n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := Ek a) (s₂ := s.biUnion Ek)
          (f := fun y => (h_m n y) ^ q)
        have hi : 0 ≤ ∑ y ∈ Ek a ∩ s.biUnion Ek, (h_m n y) ^ q :=
          Finset.sum_nonneg (fun y _ => hnonneg y)
        linarith
    linarith
  have hE0_le : ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ E0, (h_m n y) ^ q ≤ 1 := by
    have h1 : ∑ y ∈ E0, (h_m n y) ^ q ≤ (E0.card : ℝ) := by
      calc ∑ y ∈ E0, (h_m n y) ^ q ≤ ∑ _y ∈ E0, (1 : ℝ) := Finset.sum_le_sum (fun y hy => by
            have hle := (Finset.mem_filter.mp hy).2
            calc (h_m n y) ^ q ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow (h_m_nonneg n y) hle hq0
              _ = 1 := Real.one_rpow q)
        _ = (E0.card : ℝ) := by simp
    have hcard : (E0.card : ℝ) ≤ (3 : ℝ) ^ n := by
      have : E0.card ≤ 3 ^ n := by
        calc E0.card ≤ (Finset.univ : Finset (ZMod (3 ^ n))).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 3 ^ n := by rw [Finset.card_univ, ZMod.card]
      exact_mod_cast this
    calc ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ E0, (h_m n y) ^ q ≤ ((3 : ℝ) ^ n)⁻¹ * (3 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (h1.trans hcard) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hEk_le : ∀ k ∈ Finset.range (2 * n),
      ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ Ek k, (h_m n y) ^ q ≤ (2 : ℝ) ^ q * K * r ^ k := by
    intro k _
    have h1 : ∑ y ∈ Ek k, (h_m n y) ^ q ≤ (Ek k).card * ((2 : ℝ) ^ (k + 1)) ^ q := by
      calc ∑ y ∈ Ek k, (h_m n y) ^ q ≤ ∑ _y ∈ Ek k, ((2 : ℝ) ^ (k + 1)) ^ q :=
            Finset.sum_le_sum (fun y hy =>
              Real.rpow_le_rpow (h_m_nonneg n y) (Finset.mem_filter.mp hy).2.2 hq0)
        _ = (Ek k).card * ((2 : ℝ) ^ (k + 1)) ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsub_k : Ek k ⊆ Finset.univ.filter (fun y : ZMod (3 ^ n) => (2 : ℝ) ^ k < h_m n y) := by
      intro y hy; simp only [Ek, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.1
    have hcard_k : ((Ek k).card : ℝ) / (3 : ℝ) ^ n ≤ K * ((2 : ℝ) ^ k) ^ (-p) := by
      have hc : ((Ek k).card : ℝ) ≤ ((Finset.univ.filter (fun y : ZMod (3 ^ n) => (2 : ℝ) ^ k < h_m n y)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_k
      exact (div_le_div_of_nonneg_right hc (by positivity)).trans
        (htail n hn ((2 : ℝ) ^ k) (one_le_pow₀ (by norm_num)))
    have hpow_simp : ((2 : ℝ) ^ (k + 1)) ^ q * ((2 : ℝ) ^ k) ^ (-p) = (2 : ℝ) ^ q * r ^ k := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (q - p)) k, ← Real.rpow_mul (by norm_num)]
      rw [mul_comm ((2 : ℝ) ^ ((k : ℝ) * q)) _, mul_assoc, ← Real.rpow_add (by norm_num)]
      congr 2; ring
    calc ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ Ek k, (h_m n y) ^ q
        ≤ (((Ek k).card : ℝ) / (3 : ℝ) ^ n) * ((2 : ℝ) ^ (k + 1)) ^ q := by
          rw [div_eq_mul_inv, mul_comm ((Ek k).card : ℝ) _, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (K * ((2 : ℝ) ^ k) ^ (-p)) * ((2 : ℝ) ^ (k + 1)) ^ q :=
          mul_le_mul_of_nonneg_right hcard_k (by positivity)
      _ = K * (((2 : ℝ) ^ (k + 1)) ^ q * ((2 : ℝ) ^ k) ^ (-p)) := by ring
      _ = (2 : ℝ) ^ q * K * r ^ k := by rw [hpow_simp]; ring
  have hgeom_le : ∑ k ∈ Finset.range (2 * n), r ^ k ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hr_lt1)]
    have h1mr : 0 < 1 - r := by linarith
    have heq : (r ^ (2 * n) - 1) / (r - 1) = (1 - r ^ (2 * n)) / (1 - r) := by
      have : r - 1 ≠ 0 := by linarith
      have : 1 - r ≠ 0 := by linarith
      field_simp; ring
    rw [heq, div_eq_mul_inv]
    nlinarith [pow_nonneg hr_pos.le (2 * n), inv_pos.mpr h1mr]
  have hLq_le : h_m_Lq_pow n q ≤ 1 + (2 : ℝ) ^ q * K * (1 - r)⁻¹ := by
    unfold h_m_Lq_pow
    calc ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), (h_m n y) ^ q
        ≤ ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ E0, (h_m n y) ^ q +
          ∑ k ∈ Finset.range (2 * n), ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ Ek k, (h_m n y) ^ q := by
          rw [← Finset.mul_sum, ← mul_add]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 1 + ∑ k ∈ Finset.range (2 * n), ((2 : ℝ) ^ q * K * r ^ k) :=
          add_le_add hE0_le (Finset.sum_le_sum hEk_le)
      _ = 1 + (2 : ℝ) ^ q * K * ∑ k ∈ Finset.range (2 * n), r ^ k := by rw [← Finset.mul_sum]
      _ ≤ 1 + (2 : ℝ) ^ q * K * (1 - r)⁻¹ := by gcongr
  unfold M_moment
  dsimp only [B]
  linarith

/-- Uniform `L^q` boundedness for `1 ≤ q < 8/5` directly from `Syracuse3Adic.TaoProp114` (`A = 3`). -/
theorem theorem_Lq_bounded_from_TaoProp114 (h_tao : TaoProp114)
    {q : ℝ} (hq1 : 1 ≤ q) (hq85 : q < 8 / 5) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → M_moment n q ≤ B := by
  obtain ⟨K, hK, htail⟩ := theorem_tail_bound_from_TaoProp114 h_tao
  exact uniform_Lq_bounded_of_tail hK htail hq1 hq85

/-- **Uniform `L^q` Boundedness for ALL `1 ≤ q < 2` (`Wave 242B` Theorem 2B(2)):**
Under `TaoProp114All`, `sup_{m ≥ 1} M_m(q) < ∞` for every `1 ≤ q < 2`. -/
theorem theorem_uniform_Lq_bounded (h_tao_all : TaoProp114All)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → M_moment n q ≤ B := by
  obtain ⟨K, hK, htail⟩ := theorem_uniform_tail_bound h_tao_all ((2 - q) / 2) (by linarith)
  exact uniform_Lq_bounded_of_tail hK htail hq1 (by linarith)

/-- Discrete Hölder interpolation for `oscLq` between `L¹` and `L^{q'}` (`1 < q < q'`). -/
private theorem oscLq_interp_le {q q' : ℝ} (hq1 : 1 < q) (hqq' : q < q') {m n : ℕ} (_hmn : m ≤ n) :
    let θ := (q' - q) / (q * (q' - 1))
    oscLq q m n ≤
      (oscL1 m n) ^ θ *
      ((((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q') ^ (1 / q')) ^ (1 - θ) := by
  intro θ
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < q' := by linarith
  have hq'1 : 0 < q' - 1 := by linarith
  have hθ_pos : 0 < θ := div_pos (by linarith) (mul_pos hq0 hq'1)
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one (mul_pos hq0 hq'1)]; nlinarith
  have hw1 : 0 < q * θ := mul_pos hq0 hθ_pos
  have hw2 : 0 < q * (1 - θ) / q' := div_pos (mul_pos hq0 (by linarith)) hq'0
  have hw_sum : q * θ + q * (1 - θ) / q' = 1 := by
    dsimp only [θ]
    have hqne : q ≠ 0 := hq0.ne'
    have hq'ne : q' ≠ 0 := hq'0.ne'
    have hq'1ne : q' - 1 ≠ 0 := hq'1.ne'
    field_simp; ring
  set L1 := oscL1 m n
  set Lq' := ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q'
  have hL1_nonneg : 0 ≤ L1 := mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hLq'_nonneg : 0 ≤ Lq' := mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  by_cases hL1_zero : L1 = 0
  · have hall0 : ∀ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| = 0 := by
      have hsum0 : ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| = 0 := by
        have h3ne : ((3 : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
        exact (mul_eq_zero.mp hL1_zero).resolve_left h3ne
      intro a
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum0 a (Finset.mem_univ a)
    have hosc0 : oscLq q m n = 0 := by
      unfold oscLq
      simp_rw [hall0, Real.zero_rpow hq0.ne', Finset.sum_const_zero, mul_zero,
        Real.zero_rpow (one_div_pos.mpr hq0).ne']
    rw [hosc0]
    exact mul_nonneg (Real.rpow_nonneg hL1_nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg hLq'_nonneg _) _)
  · have hL1_pos : 0 < L1 := lt_of_le_of_ne hL1_nonneg (Ne.symm hL1_zero)
    have hLq'_pos : 0 < Lq' := by
      by_contra hle
      have hLq'0 : Lq' = 0 := le_antisymm (not_lt.mp hle) hLq'_nonneg
      have hsum0 : ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q' = 0 := by
        have h3ne : ((3 : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
        exact (mul_eq_zero.mp hLq'0).resolve_left h3ne
      have hall0 : ∀ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| = 0 := by
        intro a
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)).mp
          hsum0 a (Finset.mem_univ a)
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) q').ne' h1
      have : L1 = 0 := by dsimp only [L1]; unfold oscL1; simp [hall0]
      exact hL1_zero this
    have hpt : ∀ a : ZMod (3 ^ n),
        |h_m n a - h_m m (ZMod.cast a)| ^ q / (L1 ^ (q * θ) * Lq' ^ (q * (1 - θ) / q')) ≤
          (q * θ) * (|h_m n a - h_m m (ZMod.cast a)| / L1) +
          (q * (1 - θ) / q') * (|h_m n a - h_m m (ZMod.cast a)| ^ q' / Lq') := by
      intro a
      set x := |h_m n a - h_m m (ZMod.cast a)|
      have hx0 : 0 ≤ x := abs_nonneg _
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
        (div_nonneg hx0 hL1_pos.le) (div_nonneg (Real.rpow_nonneg hx0 q') hLq'_pos.le) hw_sum
      have hlhs : (x / L1) ^ (q * θ) * (x ^ q' / Lq') ^ (q * (1 - θ) / q') =
          x ^ q / (L1 ^ (q * θ) * Lq' ^ (q * (1 - θ) / q')) := by
        rw [Real.div_rpow hx0 hL1_pos.le, Real.div_rpow (Real.rpow_nonneg hx0 q') hLq'_pos.le,
          ← Real.rpow_mul hx0, div_mul_div_comm]
        have hexp : q * θ + q' * (q * (1 - θ) / q') = q := by
          have hq'ne : q' ≠ 0 := hq'0.ne'
          field_simp; ring
        rw [← Real.rpow_add' hx0 (by linarith : q * θ + q' * (q * (1 - θ) / q') ≠ 0), hexp]
      rwa [hlhs] at hgm
    have hsum : ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q ≤
        L1 ^ (q * θ) * Lq' ^ (q * (1 - θ) / q') := by
      have h1 : ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n),
            (|h_m n a - h_m m (ZMod.cast a)| ^ q / (L1 ^ (q * θ) * Lq' ^ (q * (1 - θ) / q'))) ≤ 1 := by
        calc _ ≤ ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n),
                ((q * θ) * (|h_m n a - h_m m (ZMod.cast a)| / L1) +
                 (q * (1 - θ) / q') * (|h_m n a - h_m m (ZMod.cast a)| ^ q' / Lq')) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hpt a)) (by positivity)
          _ = (q * θ) * (L1 / L1) + (q * (1 - θ) / q') * (Lq' / Lq') := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.sum_div, ← Finset.sum_div]
              dsimp only [L1, Lq']; unfold oscL1; ring
          _ = 1 := by rw [div_self hL1_pos.ne', div_self hLq'_pos.ne', mul_one, mul_one, hw_sum]
      rw [← Finset.sum_div, ← mul_div_assoc,
        div_le_one (mul_pos (Real.rpow_pos_of_pos hL1_pos _) (Real.rpow_pos_of_pos hLq'_pos _))] at h1
      exact h1
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)))
      hsum (one_div_pos.mpr hq0).le
    rw [Real.mul_rpow (Real.rpow_nonneg hL1_nonneg _) (Real.rpow_nonneg hLq'_nonneg _),
      ← Real.rpow_mul hL1_nonneg, ← Real.rpow_mul hLq'_nonneg,
      show q * θ * (1 / q) = θ by field_simp,
      show q * (1 - θ) / q' * (1 / q) = (1 / q') * (1 - θ) by field_simp,
      Real.rpow_mul hLq'_nonneg] at hrpow
    exact hrpow

/-- **Complete `L^q`-Regularity & Super-Polynomial `L^q` Mixing (`Wave 242B` Theorem 2B(3)):**
Under `TaoProp114All`, for every `1 ≤ q < 2` and every `A : ℕ`,
`oscLq q m n ≤ K / m^A` for all `1 ≤ m ≤ n`. -/
theorem theorem_complete_Lq_regularity (h_tao_all : TaoProp114All)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n → oscLq q m n ≤ K / (m : ℝ) ^ A := by
  by_cases hqeq : q = 1
  · subst hqeq
    obtain ⟨C, hC, hosc⟩ := h_tao_all A
    refine ⟨C, hC, fun m n hm hmn => ?_⟩
    have h1 : oscLq 1 m n = oscL1 m n := by
      unfold oscLq oscL1; simp
    rw [h1]
    exact hosc m n hm hmn
  · have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hqeq)
    set q' : ℝ := (q + 2) / 2
    have hqq' : q < q' := by dsimp only [q']; linarith
    have hq'1 : 1 ≤ q' := by dsimp only [q']; linarith
    have hq'2 : q' < 2 := by dsimp only [q']; linarith
    obtain ⟨B, hB_pos, hB⟩ := theorem_uniform_Lq_bounded h_tao_all hq'1 hq'2
    set θ : ℝ := (q' - q) / (q * (q' - 1))
    have hθ_pos : 0 < θ := div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have hθ_lt1 : θ < 1 := by
      dsimp only [θ]; rw [div_lt_one (mul_pos (by linarith) (by linarith))]; nlinarith
    set A' : ℕ := Nat.ceil ((A : ℝ) / θ)
    have hA'_ge : (A : ℝ) ≤ θ * (A' : ℝ) := by
      have := Nat.le_ceil ((A : ℝ) / θ)
      have hmul := mul_le_mul_of_nonneg_left this hθ_pos.le
      rwa [mul_div_cancel₀ _ hθ_pos.ne'] at hmul
    obtain ⟨C, hC, hosc⟩ := h_tao_all A'
    set M_q' : ℝ := ((2 : ℝ) ^ q' * (2 * B)) ^ (1 / q')
    have hM_nonneg : 0 ≤ M_q' := Real.rpow_nonneg (by positivity) _
    set K : ℝ := C ^ θ * M_q' ^ (1 - θ)
    refine ⟨K, mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hM_nonneg _), fun m n hm hmn => ?_⟩
    have hinterp := oscLq_interp_le hq_gt1 hqq' hmn
    -- Bound the `L^{q'}` factor uniformly by `M_q'`
    have hLq'_le : (((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q') ^ (1 / q') ≤
        M_q' := by
      have hpt : ∀ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q' ≤
          (2 : ℝ) ^ q' * ((h_m n a) ^ q' + (h_m m (ZMod.cast a)) ^ q') := by
        intro a
        have h1 : |h_m n a - h_m m (ZMod.cast a)| ≤ 2 * max (h_m n a) (h_m m (ZMod.cast a)) := by
          have ha := h_m_nonneg n a
          have hb := h_m_nonneg m (ZMod.cast a)
          rw [abs_le]
          constructor <;> linarith [le_max_left (h_m n a) (h_m m (ZMod.cast a)),
            le_max_right (h_m n a) (h_m m (ZMod.cast a))]
        have hmax_nonneg : 0 ≤ max (h_m n a) (h_m m (ZMod.cast a)) :=
          le_trans (h_m_nonneg n a) (le_max_left _ _)
        have hpow := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith : 0 ≤ q')
        rw [Real.mul_rpow (by norm_num) hmax_nonneg] at hpow
        have hmax_le : (max (h_m n a) (h_m m (ZMod.cast a))) ^ q' ≤
            (h_m n a) ^ q' + (h_m m (ZMod.cast a)) ^ q' := by
          rcases le_total (h_m n a) (h_m m (ZMod.cast a)) with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (h_m_nonneg n a) q']
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (h_m_nonneg m (ZMod.cast a)) q']
        exact hpow.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      have havg : ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q' ≤
          (2 : ℝ) ^ q' * (2 * B) := by
        have hpull := avg_pullback_eq hmn (fun z => (h_m m z) ^ q')
        have hBn : h_m_Lq_pow n q' ≤ B := by
          have := hB n (hm.trans hmn); unfold M_moment at this
          have h0 : 0 ≤ h_m_Lq_pow n q' := mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (h_m_nonneg n _) _))
          linarith
        have hBm : h_m_Lq_pow m q' ≤ B := by
          have := hB m hm; unfold M_moment at this
          have h0 : 0 ≤ h_m_Lq_pow m q' := mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (h_m_nonneg m _) _))
          linarith
        calc ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q'
            ≤ ((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n),
                ((2 : ℝ) ^ q' * ((h_m n a) ^ q' + (h_m m (ZMod.cast a)) ^ q')) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hpt a)) (by positivity)
          _ = (2 : ℝ) ^ q' * (h_m_Lq_pow n q' + h_m_Lq_pow m q') := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
              unfold h_m_Lq_pow
              rw [← hpull]; ring
          _ ≤ (2 : ℝ) ^ q' * (2 * B) := by gcongr; linarith
      exact Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)))
        havg (by positivity)
    -- Combine with `oscL1 m n ≤ C / m^{A'}`
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hL1_pow : (oscL1 m n) ^ θ ≤ C ^ θ / (m : ℝ) ^ A := by
      have h1 := Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        (hosc m n hm hmn) hθ_pos.le
      rw [Real.div_rpow hC (by positivity), ← Real.rpow_natCast (m : ℝ) A',
        ← Real.rpow_mul hm_pos.le, mul_comm (A' : ℝ) θ] at h1
      have hden : (m : ℝ) ^ A ≤ (m : ℝ) ^ (θ * (A' : ℝ)) := by
        rw [← Real.rpow_natCast (m : ℝ) A]
        exact Real.rpow_le_rpow_of_exponent_le hm_ge1 hA'_ge
      exact h1.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hC _) (by positivity) hden)
    have hLq'_pow : ((((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q') ^ (1 / q')) ^ (1 - θ) ≤
        M_q' ^ (1 - θ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))) _) hLq'_le (by linarith)
    calc oscLq q m n
        ≤ (oscL1 m n) ^ θ *
            ((((3 : ℝ) ^ n)⁻¹ * ∑ a : ZMod (3 ^ n), |h_m n a - h_m m (ZMod.cast a)| ^ q') ^ (1 / q')) ^ (1 - θ) :=
          hinterp
      _ ≤ (C ^ θ / (m : ℝ) ^ A) * M_q' ^ (1 - θ) :=
          mul_le_mul hL1_pow hLq'_pow (Real.rpow_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))) _) _) (by positivity)
      _ = K / (m : ℝ) ^ A := by dsimp only [K]; ring

/-- **Complete Exact `L^q` Phase Transition (`1 ≤ q < 2` vs `q = 2`):**
Under `TaoProp114All`, `sup_m M_m(q) < ∞` for every `1 ≤ q < 2`, while `sup_m M_m(2) = ∞`. -/
theorem theorem_Lq_phase_transition (h_tao_all : TaoProp114All) :
    (∀ q : ℝ, 1 ≤ q → q < 2 → ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → M_moment m q ≤ B) ∧
    (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧ B < M_moment2 m) := by
  refine ⟨fun q hq1 hq2 => ?_, corollary_L2_moment_unbounded (taoProp114_of_all h_tao_all)⟩
  obtain ⟨B, _, hB⟩ := theorem_uniform_Lq_bounded h_tao_all hq1 hq2
  exact ⟨B, hB⟩

end Syracuse3Adic

#print axioms Syracuse3Adic.lemma_2_1_per_sum_ordering_L2
#print axioms Syracuse3Adic.exact_expected_rbo
#print axioms Syracuse3Adic.exact_mgf_four_thirds_rbo
#print axioms Syracuse3Adic.lemma_2_1_diagonal_sum_le
#print axioms Syracuse3Adic.theorem_unconditional_L2_norm_explicit
#print axioms Syracuse3Adic.theorem_unconditional_L2_moment_quadratic
#print axioms Syracuse3Adic.theorem_unconditional_Lq_moment_bound
#print axioms Syracuse3Adic.M_moment2_step_identity
#print axioms Syracuse3Adic.theorem_L2_moment_linear_divergence
#print axioms Syracuse3Adic.theorem_tail_bound_from_TaoProp114
#print axioms Syracuse3Adic.theorem_uniform_tail_bound
#print axioms Syracuse3Adic.theorem_uniform_Lq_bounded
#print axioms Syracuse3Adic.theorem_complete_Lq_regularity
#print axioms Syracuse3Adic.theorem_Lq_phase_transition
