import Collatz.Wave247.UltrametricSyracuseDimension
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wave 248 — Zero-Exception Exact Entropy Dimension for ALL Odd `q ≥ 3` & Universal No-Periodic-Branch-Glider Theorems

This standalone module (`AllOddQSyracuseDimension.lean`) extends Wave 247's prime-power
dimension theorem to **100% of all odd integers `q ≥ 3`** (prime, prime power, AND composite —
zero exceptions, zero Tao Proposition 1.14, zero custom axioms) via prime-coordinate projection
onto `ZMod ((p ^ r) ^ m)` and establishes the universal no-periodic-branch-glider theorem and
exact-`3x+1`-Lyapunov minimal subcritical glider `T_glid_12`.

## Main Kernel-Verified Theorems

1. **`shannonH_syrDist_ge_projSyrDist` & `theorem_proj_syracuse_entropy_dimension`:**
   For every odd `q ≥ 3` and every exact prime-power divisor `p ^ r ‖ q` (`q = u * p ^ r`,
   `Nat.Coprime u p`, `Nat.Prime p`, `Odd p`, `1 ≤ r`), the prime-projected Syracuse measure
   `projSyrDist q p r m` obeys the Shannon data-processing inequality and has exact entropy
   dimension `min 1 (Real.log 4 / Real.log (p ^ r))`.
2. **`theorem_exact_syracuse_entropy_dimension_all_odd` (Crown Jewel):**
   For **EVERY** odd natural number `q ≥ 3` (prime, prime power, and composite),
   `lim_{m → ∞} shannonH (syrDist q m) / (m * Real.log q) = min 1 (Real.log 4 / Real.log q)`.
3. **Headline Corollaries:**
   - `corollary_composite_15_entropy_dimension` (`q = 15 → Real.log 4 / Real.log 15`),
   - `corollary_all_odd_q_ge_5_coding_entropy_zero` (monotone `ΔH q m → Real.log 4`,
     coding conditional entropy `Real.log 4 - ΔH q m → 0` for every odd `q ≥ 5`),
   - `corollary_Lk_prime_projection_inequality` (`Z_m^{(q)}(k) ≤ Z_{rm}^{(p)}(k)` for `k > 1`)
     and `lemma_four_pow_sub_two_pow_pos` (`2 ^ k - 1 < 4 ^ (k - 1)` for `k > 1`).
4. **`theorem_periodic_branch_exit_bound` & `theorem_universal_no_periodic_branch_glider`:**
   Exact `2`-adic exit horizon `k * E ≤ padicValInt 2 (D * y 0 - C)` and universal cycle lock
   for every odd-numerator power-of-`2`-denominator RCWA periodic branch sequence.
5. **`theorem_exact_lyapunov_glider_P12_and_minimality`:**
   Explicit `T_glid_12 : ℤ → ℤ` with exact divisibility, exact `50/50` balance and Lyapunov
   product `(3 / 4) ^ 6`, exact divergent period-`2` glider `T_glid_12^[2 * n] 26 = 24 * 2 ^ n + 2`,
   and the `v_2`-valuation minimality proof that `P = 12` is minimal.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 400000

namespace Collatz.Wave248.AllOddQSyracuseDimension

open scoped BigOperators
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave247.UltrametricSyracuseDimension.ProbDist

/-! ## Section 1: Prime-Coordinate Projected Syracuse Measure, Data Processing, & `L^k` Projection -/

/-- Ring surjection `ZMod (q ^ m) →+* ZMod ((p ^ r) ^ m)` induced by `p ^ r ∣ q`. -/
def projQToPRHom {q p r : ℕ} (hdiv : p ^ r ∣ q) (m : ℕ) :
    ZMod (q ^ m) →+* ZMod ((p ^ r) ^ m) :=
  ZMod.castHom (pow_dvd_pow_of_dvd hdiv m) (ZMod ((p ^ r) ^ m))

/-- Prime-coordinate projected Syracuse measure on `ZMod ((p ^ r) ^ m)`. -/
noncomputable def projSyrDist (q p r m : ℕ) [NeZero q] [NeZero p] (hdiv : p ^ r ∣ q) :
    ProbDist (ZMod ((p ^ r) ^ m)) :=
  mapDist (projQToPRHom hdiv m) (syrDist q m)

/-- **Shannon Data-Processing Inequality:**
`shannonH (projSyrDist q p r m hdiv) ≤ shannonH (syrDist q m)`. -/
theorem shannonH_syrDist_ge_projSyrDist {q p r m : ℕ} [NeZero q] [NeZero p] (hdiv : p ^ r ∣ q) :
    shannonH (projSyrDist q p r m hdiv) ≤ shannonH (syrDist q m) :=
  shannonH_mapDist_le (projQToPRHom hdiv m) (syrDist q m)

/-- Explicit series PMF formula for `projSyrDist q p r m hdiv`. -/
lemma projSyrDist_apply {q p r m : ℕ} [NeZero q] [NeZero p]
    (hq_odd : Odd q) (hdiv : p ^ r ∣ q) (y : ZMod ((p ^ r) ^ m)) :
    projSyrDist q p r m hdiv y =
      ∑' u : Fin m → ℕ+, if wordResidue q ((p ^ r) ^ m) u = y then pnatWordWeight u else 0 := by
  have hpr_odd : Odd (p ^ r) := by
    obtain ⟨c, hc⟩ := hdiv
    rw [hc] at hq_odd
    exact hq_odd.of_dvd_nat ⟨c, by ring⟩
  unfold projSyrDist
  rw [mapDist_apply]
  have hterm : ∀ x : ZMod (q ^ m),
      (if projQToPRHom hdiv m x = y then syrDist q m x else 0) =
      ∑' u : Fin m → ℕ+, if projQToPRHom hdiv m x = y then
        (if wordResidue q (q ^ m) u = x then pnatWordWeight u else 0) else 0 := fun x => by
    by_cases h : projQToPRHom hdiv m x = y
    · simp only [h, ↓reduceIte, syrDist_apply]
    · simp [h]
  simp_rw [hterm]
  have hswap : (∑ x : ZMod (q ^ m), ∑' u : Fin m → ℕ+,
        if projQToPRHom hdiv m x = y then
          (if wordResidue q (q ^ m) u = x then pnatWordWeight u else 0)
        else 0) =
      ∑' u : Fin m → ℕ+, ∑ x : ZMod (q ^ m),
        if projQToPRHom hdiv m x = y then
          (if wordResidue q (q ^ m) u = x then pnatWordWeight u else 0)
        else 0 := by
    refine (Summable.tsum_finsetSum fun x _ => ?_).symm
    by_cases h : projQToPRHom hdiv m x = y
    · simp only [h, ↓reduceIte]; exact summable_pnatWordWeight_ite m _
    · simp only [h, ↓reduceIte]; exact summable_zero
  rw [hswap]
  refine tsum_congr fun u => ?_
  rw [Finset.sum_eq_single (wordResidue q (q ^ m) u)]
  · have hcast : projQToPRHom hdiv m (wordResidue q (q ^ m) u) = wordResidue q ((p ^ r) ^ m) u :=
      castHom_wordResidue (pow_dvd_pow_of_dvd hdiv m) hpr_odd.pow hq_odd.pow u
    rw [hcast]
    by_cases h : wordResidue q ((p ^ r) ^ m) u = y <;> simp [h]
  · intro x _ hne
    by_cases h : projQToPRHom hdiv m x = y
    · rw [ite_eq_left h, ite_eq_right (Ne.symm hne)]
    · rw [ite_eq_right h]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Projective consistency of `projSyrDist` along `m ≤ n`. -/
lemma projDist_projSyrDist {q p r m n : ℕ} [NeZero q] [NeZero p]
    (hq_odd : Odd q) (hdiv : p ^ r ∣ q) (hmn : m ≤ n) :
    projDist (p ^ r) hmn (projSyrDist q p r n hdiv) = projSyrDist q p r m hdiv := by
  unfold projDist projSyrDist
  rw [← mapDist_comp]
  have hcomp : (projHom (p ^ r) hmn ∘ projQToPRHom hdiv n) =
      (projQToPRHom hdiv m ∘ projHom q hmn) := by
    ext x
    change (projHom (p ^ r) hmn).comp (projQToPRHom hdiv n) x =
      (projQToPRHom hdiv m).comp (projHom q hmn) x
    unfold projHom projQToPRHom
    rw [ZMod.castHom_comp, ZMod.castHom_comp]
  rw [hcomp, mapDist_comp]
  change mapDist (projQToPRHom hdiv m) (projDist q hmn (syrDist q n)) = _
  rw [projDist_syrDist hq_odd hmn]

/-- Universal upper bound `shannonH (syrDist q m) ≤ m * Real.log 4` for every odd `q`. -/
lemma shannonH_syrDist_le_mul_log_four {q : ℕ} [NeZero q] (hq_odd : Odd q) :
    ∀ m : ℕ, shannonH (syrDist q m) ≤ (m : ℝ) * Real.log 4
  | 0 => by
    have : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
    rw [shannonH_subsingleton, Nat.cast_zero, zero_mul]
  | m + 1 => by
    have hstep := ΔH_le_log_four (q := q) hq_odd (Nat.succ_pos m)
    have ih := shannonH_syrDist_le_mul_log_four hq_odd m
    change shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) ≤ Real.log 4 at hstep
    push_cast
    linarith

/-- Universal upper bound on `shannonH (projSyrDist q p r m hdiv)`. -/
lemma shannonH_projSyrDist_le_mul_min {q p r : ℕ} [NeZero q] [NeZero p]
    (hq_odd : Odd q) (hdiv : p ^ r ∣ q) (m : ℕ) :
    shannonH (projSyrDist q p r m hdiv) ≤
      (m : ℝ) * min (Real.log ((p ^ r : ℕ) : ℝ)) (Real.log 4) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg m)]
  refine le_min ?_ ?_
  · have hc := shannonH_le_log_card (projSyrDist q p r m hdiv)
    rw [ZMod.card, Nat.cast_pow, Real.log_pow] at hc
    exact hc
  · exact le_trans (shannonH_syrDist_ge_projSyrDist hdiv) (shannonH_syrDist_le_mul_log_four hq_odd m)

/-- Superadditivity of `t ↦ t ^ k` on nonnegative reals for `1 ≤ k`. -/
lemma sum_rpow_le_rpow_sum {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) {k : ℝ} (hk : 1 ≤ k) :
    ∑ x ∈ s, (a x) ^ k ≤ (∑ x ∈ s, a x) ^ k := by
  set S := ∑ x ∈ s, a x
  have hS0 : 0 ≤ S := Finset.sum_nonneg ha
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · have hzero : ∀ x ∈ s, a x = 0 := fun x hx => by
      have hle : a x ≤ S := Finset.single_le_sum ha hx
      linarith [ha x hx]
    have hsum0 : ∑ x ∈ s, (a x) ^ k = 0 := Finset.sum_eq_zero fun x hx => by
      rw [hzero x hx, Real.zero_rpow hk0.ne']
    rw [hsum0, ← hS_eq, Real.zero_rpow hk0.ne']
  · have hterm : ∀ x ∈ s, (a x) ^ k ≤ (a x / S) * S ^ k := by
      intro x hx
      have hax : 0 ≤ a x := ha x hx
      by_cases hax0 : a x = 0
      · rw [hax0, Real.zero_rpow hk0.ne', zero_div, zero_mul]
      · have hax_pos : 0 < a x := lt_of_le_of_ne hax (Ne.symm hax0)
        have hdiv_le1 : a x / S ≤ 1 := (div_le_one hS_pos).mpr (Finset.single_le_sum ha hx)
        have hdiv_pos : 0 < a x / S := div_pos hax_pos hS_pos
        have hrpow_le : (a x / S) ^ k ≤ a x / S := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le1 hk
        have hmul := mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hS_pos.le k)
        rw [Real.div_rpow hax hS_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos k).ne'] at hmul
        exact hmul
    calc ∑ x ∈ s, (a x) ^ k
        ≤ ∑ x ∈ s, (a x / S) * S ^ k := Finset.sum_le_sum hterm
      _ = (∑ x ∈ s, a x / S) * S ^ k := (Finset.sum_mul _ _ _).symm
      _ = (S / S) * S ^ k := by rw [← Finset.sum_div]
      _ = S ^ k := by rw [div_self hS_pos.ne', one_mul]

/-- **Headline Corollary (`corollary_Lk_prime_projection_inequality`):**
For every odd `q ≥ 3`, `p ^ r ∣ q`, `m ≥ 1`, and real `k > 1`, the `L^k` partition function obeys
`Z_m^{(q)}(k) ≤ Z_{rm}^{(p)}(k)`. -/
theorem corollary_Lk_prime_projection_inequality {q p r m : ℕ} [NeZero q] [NeZero p]
    (_hq_odd : Odd q) (_hq3 : 3 ≤ q) (hdiv : p ^ r ∣ q) (_hm : 1 ≤ m)
    {k : ℝ} (hk : 1 < k) :
    ∑ x : ZMod (q ^ m), ((syrDist q m).pmf x) ^ k ≤
      ∑ y : ZMod ((p ^ r) ^ m), ((projSyrDist q p r m hdiv).pmf y) ^ k := by
  have hsplit : ∑ x : ZMod (q ^ m), ((syrDist q m).pmf x) ^ k =
      ∑ y : ZMod ((p ^ r) ^ m), ∑ x ∈ Finset.univ.filter (fun x => projQToPRHom hdiv m x = y),
        ((syrDist q m).pmf x) ^ k := by
    have h1 : ∀ y : ZMod ((p ^ r) ^ m),
        ∑ x ∈ Finset.univ.filter (fun x => projQToPRHom hdiv m x = y), ((syrDist q m).pmf x) ^ k =
        ∑ x : ZMod (q ^ m), if projQToPRHom hdiv m x = y then ((syrDist q m).pmf x) ^ k else 0 :=
      fun y => Finset.sum_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hsplit]
  refine Finset.sum_le_sum fun y _ => ?_
  have hle := sum_rpow_le_rpow_sum
    (Finset.univ.filter (fun x : ZMod (q ^ m) => projQToPRHom hdiv m x = y))
    (fun x => (syrDist q m).pmf x)
    (fun x _ => (syrDist q m).nonneg x) hk.le
  have hpmf : ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ m) => projQToPRHom hdiv m x = y),
      (syrDist q m).pmf x = (projSyrDist q p r m hdiv).pmf y := by
    rw [Finset.sum_filter]
    rfl
  rwa [hpmf] at hle

/-- **1-Line Algebraic Inequality (`lemma_four_pow_sub_two_pow_pos`):**
For every real `k > 1`, `2 ^ k - 1 < 4 ^ (k - 1)` (from `4^(k-1) - (2^k - 1) = (2^(k-1) - 1)^2 > 0`). -/
theorem lemma_four_pow_sub_two_pow_pos : ∀ k : ℝ, 1 < k → (2 : ℝ) ^ k - 1 < (4 : ℝ) ^ (k - 1) := by
  intro k hk
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ (k - 1) := by
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < k - 1)
  have hsq_pos : (0 : ℝ) < ((2 : ℝ) ^ (k - 1) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have h4eq : (4 : ℝ) ^ (k - 1) = ((2 : ℝ) ^ (k - 1)) ^ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
  have h2eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_rew : k = 1 + (k - 1) := by ring
    conv_lhs => rw [hk_rew, Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

/-! ## Section 2: Prime-Projected Fixed-Sum Fibers, Unit Scaling, & Typical-Set `p`-Adic `ESC` -/

private lemma summable_prod_mul {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

lemma isUnit_natCast_zmod_pow {u p M : ℕ} [NeZero p] (hcop : Nat.Coprime u p) :
    IsUnit (u : ZMod (p ^ M)) :=
  (ZMod.isUnit_iff_coprime u (p ^ M)).mpr (hcop.pow_right M)

lemma isUnit_u_pow_mul_invTwo_pow {u p M a b : ℕ} [NeZero p]
    (hp_odd : Odd p) (hcop : Nat.Coprime u p) :
    IsUnit ((u : ZMod (p ^ M)) ^ a * (invTwo (p ^ M)) ^ b) :=
  ((isUnit_natCast_zmod_pow (M := M) hcop).pow a).mul (isUnit_pow_invTwo hp_odd.pow b)

/-- Prime-projected fixed-sum fiber distribution on `ZMod (p ^ M)` for `n` blocks of length `L`. -/
noncomputable def projFiberDistMod (q p L n M : ℕ) [NeZero p] (hL : 1 ≤ L)
    (Svec : Fin n → ℕ) : ProbDist (ZMod (p ^ M)) :=
  if hS : ∀ j : Fin n, L ≤ Svec j then
    have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
    mapDist (fun U : FixedSumTuple L n Svec =>
      wordResidue q (p ^ M) (concatBlocks hL fun j => (U j).1)) unifDist
  else
    pointDist 0

lemma projDist_projFiberDistMod {q p L n M₁ M₂ : ℕ} [NeZero p] (hp : Odd p) (hL : 1 ≤ L)
    (hM : M₁ ≤ M₂) (Svec : Fin n → ℕ) :
    projDist p hM (projFiberDistMod q p L n M₂ hL Svec) = projFiberDistMod q p L n M₁ hL Svec := by
  unfold projFiberDistMod
  by_cases hS : ∀ j : Fin n, L ≤ Svec j
  · rw [dite_eq_left hS, dite_eq_left hS]
    have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
    unfold projDist
    rw [← mapDist_comp]
    congr 1; ext U
    exact castHom_wordResidue (Nat.pow_dvd_pow p hM) hp.pow hp.pow _
  · rw [dite_eq_right hS, dite_eq_right hS]
    ext y
    rw [projDist, mapDist_apply]
    rw [Finset.sum_eq_single (0 : ZMod (p ^ M₂))]
    · simp only [pointDist, map_zero, ↓reduceIte]
      by_cases hy : y = 0
      · simp [hy]
      · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy]
    · intro x _ hne; simp [pointDist, hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma projFiberDistMod_append_proj {q p r L a b M : ℕ} [NeZero p] (hp : Odd p)
    (hdiv : p ^ r ∣ q) (hL : 1 ≤ L) (hM : M ≤ a * (r * L))
    (S₁ : Fin a → ℕ) (S₂ : Fin b → ℕ)
    (hS₁ : ∀ j : Fin a, L ≤ S₁ j) (hS₂ : ∀ j : Fin b, L ≤ S₂ j) :
    projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂) = projFiberDistMod q p L a M hL S₁ := by
  have hS12 : ∀ j : Fin (a + b), L ≤ Fin.append S₁ S₂ j := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]; exact hS₁ i)
                 (fun i => by rw [Fin.append_right]; exact hS₂ i) j
  unfold projFiberDistMod
  rw [dite_eq_left hS12, dite_eq_left hS₁]
  have : Nonempty (FixedSumTuple L a S₁) := fixedSumTuple_nonempty hL S₁ hS₁
  have : Nonempty (FixedSumTuple L b S₂) := fixedSumTuple_nonempty hL S₂ hS₂
  have : Nonempty (FixedSumTuple L (a + b) (Fin.append S₁ S₂)) := fixedSumTuple_nonempty hL _ hS12
  let e : FixedSumTuple L a S₁ × FixedSumTuple L b S₂ ≃ FixedSumTuple L (a + b) (Fin.append S₁ S₂) :=
    { toFun := fun ⟨U₁, U₂⟩ j => Fin.addCases
        (fun i => ⟨(U₁ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_left]; exact mem_fixedSumBlock.mp (U₁ i).2)⟩)
        (fun i => ⟨(U₂ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_right]; exact mem_fixedSumBlock.mp (U₂ i).2)⟩) j
      invFun := fun U =>
        (fun i => ⟨(U (Fin.castAdd b i)).1, mem_fixedSumBlock.mpr
            ((mem_fixedSumBlock.mp (U (Fin.castAdd b i)).2).trans (Fin.append_left S₁ S₂ i))⟩,
         fun i => ⟨(U (Fin.natAdd a i)).1, mem_fixedSumBlock.mpr
            ((mem_fixedSumBlock.mp (U (Fin.natAdd a i)).2).trans (Fin.append_right S₁ S₂ i))⟩)
      left_inv := fun ⟨U₁, U₂⟩ => Prod.ext
        (by ext i; simp [Fin.addCases_left])
        (by ext i; simp [Fin.addCases_right])
      right_inv := fun U => by
        funext j
        refine Fin.addCases (fun i => by simp [Fin.addCases_left]) (fun i => by simp [Fin.addCases_right]) j }
  have hunif_e : mapDist e (prodDist (unifDist (α := FixedSumTuple L a S₁))
      (unifDist (α := FixedSumTuple L b S₂))) = unifDist := by
    ext U
    rw [mapDist_equiv_apply]
    change (Fintype.card (FixedSumTuple L a S₁) : ℝ)⁻¹ * (Fintype.card (FixedSumTuple L b S₂) : ℝ)⁻¹ =
      (Fintype.card (FixedSumTuple L (a + b) (Fin.append S₁ S₂)) : ℝ)⁻¹
    rw [← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
  dsimp only
  rw [← hunif_e, ← mapDist_comp]
  have hconst : ∀ p_pair : FixedSumTuple L a S₁ × FixedSumTuple L b S₂,
      wordResidue q (p ^ M) (concatBlocks hL fun j => (e p_pair j).1) =
        wordResidue q (p ^ M) (concatBlocks hL fun i => (p_pair.1 i).1) := by
    rintro ⟨U₁, U₂⟩
    have hfun : (fun j : Fin (a + b) => (e (U₁, U₂) j).1) =
        Fin.append (fun i => (U₁ i).1) (fun i => (U₂ i).1) := by
      ext j
      refine Fin.addCases
        (fun i => by simp [e, Fin.addCases_left, Fin.append_left])
        (fun i => by simp [e, Fin.addCases_right, Fin.append_right]) j
    rw [hfun, wordResidue_concatBlocks_append hp.pow hL]
    have hqpow : (q : ZMod (p ^ M)) ^ (a * L) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      have h1 : p ^ M ∣ p ^ (r * (a * L)) := Nat.pow_dvd_pow p (by linarith)
      have h2 : p ^ (r * (a * L)) ∣ q ^ (a * L) := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hdiv (a * L)
      exact dvd_trans h1 h2
    rw [hqpow, zero_mul, zero_mul, add_zero]
  have hcomp_fst : (fun p_pair : FixedSumTuple L a S₁ × FixedSumTuple L b S₂ =>
        wordResidue q (p ^ M) (concatBlocks hL fun j => (e p_pair j).1)) =
      (fun U₁ : FixedSumTuple L a S₁ => wordResidue q (p ^ M) (concatBlocks hL fun i => (U₁ i).1)) ∘
        Prod.fst := funext hconst
  rw [show ((fun U : FixedSumTuple L (a + b) (Fin.append S₁ S₂) =>
        wordResidue q (p ^ M) (concatBlocks hL fun j => (U j).1)) ∘ ⇑e) =
      (fun U₁ : FixedSumTuple L a S₁ => wordResidue q (p ^ M) (concatBlocks hL fun i => (U₁ i).1)) ∘
        Prod.fst from hcomp_fst, mapDist_comp]
  congr 1
  ext U₁
  rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single U₁]
  · simp only [prodDist, unifDist, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (FixedSumTuple L b S₂) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hne]
  · intro U₁' _ hne; refine Finset.sum_eq_zero fun U₂ _ => ite_eq_right hne
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Exact fixed-sum block disintegration of `projSyrDist q p r (n * L) hdiv`. -/
theorem projSyrDist_fixedSum_disintegration {q p r L n : ℕ} [NeZero q] [NeZero p]
    (hq_odd : Odd q) (hdiv : p ^ r ∣ q) (hL : 1 ≤ L) (y : ZMod (p ^ (r * n * L))) :
    HasSum (fun Svec : Fin n → ℕ => negBinWeight L n Svec * projFiberDistMod q p L n (r * n * L) hL Svec y)
      (mapDist (zmodPowMulEquiv p r n L) (projSyrDist q p r (n * L) hdiv) y) := by
  have hcast_res : ∀ u : Fin (n * L) → ℕ+,
      zmodPowMulEquiv p r n L (wordResidue q ((p ^ r) ^ (n * L)) u) =
        wordResidue q (p ^ (r * n * L)) u := fun u =>
    zmodRingEquivOfEq_wordResidue _ u
  have hmap_val : mapDist (zmodPowMulEquiv p r n L) (projSyrDist q p r (n * L) hdiv) y =
      ∑' u : Fin (n * L) → ℕ+, if wordResidue q (p ^ (r * n * L)) u = y then pnatWordWeight u else 0 := by
    change mapDist (zmodPowMulEquiv p r n L).toEquiv (projSyrDist q p r (n * L) hdiv) y = _
    rw [mapDist_equiv_apply, projSyrDist_apply hq_odd hdiv]
    refine tsum_congr fun u => ?_
    have hiff : wordResidue q ((p ^ r) ^ (n * L)) u = (zmodPowMulEquiv p r n L).toEquiv.symm y ↔
        wordResidue q (p ^ (r * n * L)) u = y := by
      rw [← hcast_res u]
      exact ⟨fun h => by rw [h]; exact (zmodPowMulEquiv p r n L).apply_symm_apply y,
             fun h => by rw [← h]; exact ((zmodPowMulEquiv p r n L).symm_apply_apply _).symm⟩
    by_cases h : wordResidue q (p ^ (r * n * L)) u = y
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  let F : (Fin (n * L) → ℕ+) → ℝ := fun u => if wordResidue q (p ^ (r * n * L)) u = y then 1 else 0
  have hF0 : ∀ u, 0 ≤ F u := fun u => by dsimp only [F]; split_ifs <;> norm_num
  have hF_sum : Summable (fun u : Fin (n * L) → ℕ+ => pnatWordWeight u * F u) := by
    have heq : (fun u : Fin (n * L) → ℕ+ => pnatWordWeight u * F u) =
        fun u => if wordResidue q (p ^ (r * n * L)) u = y then pnatWordWeight u else 0 := by
      ext u; dsimp only [F]; split_ifs <;> ring
    rw [heq]; exact summable_pnatWordWeight_ite (n * L) _
  have hdis := tsum_pnatWordWeight_disintegrate hL F hF0 hF_sum
  have hmatch : ∀ Svec : Fin n → ℕ,
      negBinWeight L n Svec * projFiberDistMod q p L n (r * n * L) hL Svec y =
      negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0 := by
    intro Svec
    by_cases hS : ∀ j : Fin n, L ≤ Svec j
    · rw [ite_eq_left hS]
      congr 1
      unfold projFiberDistMod
      rw [dite_eq_left hS, mapDist_apply]
      have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [unifDist, F]
      split_ifs <;> ring
    · rw [ite_eq_right hS, mul_zero]
      push Not at hS
      obtain ⟨j₀, hj₀⟩ := hS
      have hnb0 : negBinWeight L n Svec = 0 := by
        unfold negBinWeight
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      rw [hnb0, zero_mul]
  have hfun_eq : (fun Svec : Fin n → ℕ => negBinWeight L n Svec * projFiberDistMod q p L n (r * n * L) hL Svec y) =
      fun Svec => negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0 := funext hmatch
  rw [hfun_eq]
  have htsum_eq : ∑' Svec : Fin n → ℕ, (negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0) = mapDist (zmodPowMulEquiv p r n L) (projSyrDist q p r (n * L) hdiv) y := by
    rw [hdis.2, hmap_val]
    refine tsum_congr fun u => ?_
    dsimp only [F]; split_ifs <;> ring
  rw [← htsum_eq]
  exact hdis.1.hasSum

/-- Average fixed-sum block fiber entropy of the prime-projected Syracuse measure at base-`p`
digit precision `M`. -/
noncomputable def projAvgFiberH (q p L M : ℕ) [NeZero p] (hL : 1 ≤ L) : ℝ :=
  ∑' Svec : Fin M → ℕ, negBinWeight L M Svec * shannonH (projFiberDistMod q p L M M hL Svec)

/-- Average 1-block fiber entropy increment of the prime-projected Syracuse measure. -/
noncomputable def projAvgFiberInc (q p r L t : ℕ) [NeZero p] (hL : 1 ≤ L) : ℝ :=
  projAvgFiberH q p L ((t + 1) * (r * L)) hL - projAvgFiberH q p L (t * (r * L)) hL

theorem projAvgFiberH_eq_of_le {q p r L M n : ℕ} [NeZero p] (hp : Odd p)
    (hdiv : p ^ r ∣ q) (hr : 1 ≤ r) (hL : 1 ≤ L) (hM : M ≤ n * (r * L)) :
    projAvgFiberH q p L M hL =
      ∑' Svec : Fin n → ℕ, negBinWeight L n Svec * shannonH (projFiberDistMod q p L n M hL Svec) := by
  have h1 : ∀ a b : ℕ, M ≤ a * (r * L) →
      (∑' Svec : Fin (a + b) → ℕ, negBinWeight L (a + b) Svec * shannonH (projFiberDistMod q p L (a + b) M hL Svec)) =
      ∑' Svec : Fin a → ℕ, negBinWeight L a Svec * shannonH (projFiberDistMod q p L a M hL Svec) := by
    intro a b ha
    rw [← (natAppendEquiv a b).tsum_eq]
    have hfun : (fun q_pair : (Fin a → ℕ) × (Fin b → ℕ) =>
          negBinWeight L (a + b) (natAppendEquiv a b q_pair) *
            shannonH (projFiberDistMod q p L (a + b) M hL (natAppendEquiv a b q_pair))) =
        fun q_pair => (negBinWeight L a q_pair.1 * shannonH (projFiberDistMod q p L a M hL q_pair.1)) *
          negBinWeight L b q_pair.2 := by
      ext ⟨S₁, S₂⟩
      change negBinWeight L (a + b) (Fin.append S₁ S₂) *
          shannonH (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂)) = _
      rw [negBinWeight_append]
      by_cases hS₁ : ∀ j : Fin a, L ≤ S₁ j
      · by_cases hS₂ : ∀ j : Fin b, L ≤ S₂ j
        · rw [projFiberDistMod_append_proj hp hdiv hL ha S₁ S₂ hS₁ hS₂]; ring
        · push Not at hS₂; obtain ⟨j₀, hj₀⟩ := hS₂
          have h0 : negBinWeight L b S₂ = 0 := by
            unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            unfold negBin1; exact ite_eq_right (by omega)
          simp [h0]
      · push Not at hS₁; obtain ⟨j₀, hj₀⟩ := hS₁
        have h0 : negBinWeight L a S₁ = 0 := by
          unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        simp [h0]
    have hs1 : Summable (fun S₁ : Fin a → ℕ => negBinWeight L a S₁ * shannonH (projFiberDistMod q p L a M hL S₁)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ M)) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hprod := summable_prod_mul
      (fun S₁ : Fin a → ℕ => negBinWeight L a S₁ * shannonH (projFiberDistMod q p L a M hL S₁))
      (negBinWeight L b) hs1 (summable_negBinWeight hL b)
      (fun S₁ => mul_nonneg (negBinWeight_nonneg L a S₁) (shannonH_nonneg _))
      (negBinWeight_nonneg L b)
    rw [hfun, ← hs1.tsum_mul_tsum (summable_negBinWeight hL b) hprod, tsum_negBinWeight hL b, mul_one]
  have hM_le_M : M ≤ M * (r * L) := Nat.le_mul_of_pos_right M (Nat.mul_pos hr hL)
  have hle_eq : ∀ {a b : ℕ} (hab : a ≤ b), M ≤ a * (r * L) →
      (∑' Svec : Fin b → ℕ, negBinWeight L b Svec * shannonH (projFiberDistMod q p L b M hL Svec)) =
      ∑' Svec : Fin a → ℕ, negBinWeight L a Svec * shannonH (projFiberDistMod q p L a M hL Svec) := by
    intro a b hab ha
    obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
    exact h1 a k ha
  unfold projAvgFiberH
  calc ∑' Svec : Fin M → ℕ, negBinWeight L M Svec * shannonH (projFiberDistMod q p L M M hL Svec)
      = ∑' Svec : Fin (max M n) → ℕ, negBinWeight L (max M n) Svec * shannonH (projFiberDistMod q p L (max M n) M hL Svec) :=
        (hle_eq (le_max_left M n) hM_le_M).symm
    _ = ∑' Svec : Fin n → ℕ, negBinWeight L n Svec * shannonH (projFiberDistMod q p L n M hL Svec) :=
        hle_eq (le_max_right M n) hM

theorem projAvgFiberH_le_shannonH_projSyrDist {q p r L n : ℕ} [NeZero q] [NeZero p]
    (hq_odd : Odd q) (hp : Odd p) (hdiv : p ^ r ∣ q) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    projAvgFiberH q p L (n * (r * L)) hL ≤ shannonH (projSyrDist q p r (n * L) hdiv) := by
  have heq_mul : n * (r * L) = r * n * L := by ring
  rw [projAvgFiberH_eq_of_le hp hdiv hr hL le_rfl]
  have hconc := shannonH_concave_tsum (negBinWeight L n) (fun Svec => projFiberDistMod q p L n (r * n * L) hL Svec)
    (negBinWeight_nonneg L n)
    (by rw [← tsum_negBinWeight hL n]; exact (summable_negBinWeight hL n).hasSum)
    (mapDist (zmodPowMulEquiv p r n L) (projSyrDist q p r (n * L) hdiv))
    (fun y => projSyrDist_fixedSum_disintegration hq_odd hdiv hL y)
  have hcast : ∀ Svec : Fin n → ℕ,
      shannonH (projFiberDistMod q p L n (n * (r * L)) hL Svec) =
        shannonH (projFiberDistMod q p L n (r * n * L) hL Svec) := by
    intro Svec
    let e : ZMod (p ^ (n * (r * L))) ≃+* ZMod (p ^ (r * n * L)) :=
      zmodRingEquivOfEq (congrArg (p ^ ·) heq_mul)
    rw [← shannonH_mapDist_equiv e.toEquiv]
    congr 1
    unfold projFiberDistMod
    by_cases hS : ∀ j : Fin n, L ≤ Svec j
    · rw [dite_eq_left hS, dite_eq_left hS]; dsimp only
      rw [← mapDist_comp]
      congr 1; ext U
      exact zmodRingEquivOfEq_wordResidue (congrArg (p ^ ·) heq_mul) _
    · rw [dite_eq_right hS, dite_eq_right hS]
      ext y; rw [mapDist_equiv_apply]
      have h0 : e.symm y = 0 ↔ y = 0 := ⟨fun h => by rw [← e.apply_symm_apply y, h, map_zero],
        fun h => by rw [h, map_zero]⟩
      change (if e.symm y = 0 then (1 : ℝ) else 0) = if y = 0 then 1 else 0
      by_cases hy : y = 0
      · rw [ite_eq_left (h0.mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (mt h0.mp hy), ite_eq_right hy]
  simp_rw [hcast]
  calc ∑' Svec : Fin n → ℕ, negBinWeight L n Svec * shannonH (projFiberDistMod q p L n (r * n * L) hL Svec)
      ≤ shannonH (mapDist (zmodPowMulEquiv p r n L) (projSyrDist q p r (n * L) hdiv)) := hconc.2
    _ = shannonH (projSyrDist q p r (n * L) hdiv) := shannonH_mapDist_equiv (zmodPowMulEquiv p r n L).toEquiv _

lemma projAvgFiberH_zero (q p L : ℕ) [NeZero p] (hL : 1 ≤ L) :
    projAvgFiberH q p L 0 hL = 0 := by
  unfold projAvgFiberH
  rw [tsum_fintype]
  refine Finset.sum_eq_zero fun Svec _ => ?_
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  rw [shannonH_subsingleton, mul_zero]

lemma projAvgFiberH_sub_le {q p r L a b : ℕ} [NeZero p] (hp : Odd p)
    (hdiv : p ^ r ∣ q) (hr : 1 ≤ r) (hL : 1 ≤ L) (hab : a ≤ b) :
    projAvgFiberH q p L b hL - projAvgFiberH q p L a hL ≤ ((b - a : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hb_le : b ≤ b * (r * L) := Nat.le_mul_of_pos_right b (Nat.mul_pos hr hL)
  have ha_le : a ≤ b * (r * L) := le_trans hab hb_le
  rw [projAvgFiberH_eq_of_le hp hdiv hr hL hb_le, projAvgFiberH_eq_of_le hp hdiv hr hL ha_le]
  have hs_b := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin b → ℕ => shannonH (projFiberDistMod q p L b b hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ b)) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_a := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin b → ℕ => shannonH (projFiberDistMod q p L b a hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ a)) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  rw [← hs_b.tsum_sub hs_a]
  have hle : ∀ Svec : Fin b → ℕ,
      negBinWeight L b Svec * shannonH (projFiberDistMod q p L b b hL Svec) -
        negBinWeight L b Svec * shannonH (projFiberDistMod q p L b a hL Svec) ≤
      negBinWeight L b Svec * (((b - a : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    intro Svec
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (negBinWeight_nonneg L b Svec)
    have hproj : projDist p hab (projFiberDistMod q p L b b hL Svec) = projFiberDistMod q p L b a hL Svec :=
      projDist_projFiberDistMod hp hL hab Svec
    rw [← hproj]
    have h1 := shannonH_projDist_le_add (p := p) hab le_rfl (projFiberDistMod q p L b b hL Svec)
    rwa [projDist_id] at h1
  calc ∑' Svec : Fin b → ℕ,
        (negBinWeight L b Svec * shannonH (projFiberDistMod q p L b b hL Svec) -
         negBinWeight L b Svec * shannonH (projFiberDistMod q p L b a hL Svec))
      ≤ ∑' Svec : Fin b → ℕ, negBinWeight L b Svec * (((b - a : ℕ) : ℝ) * Real.log (p : ℝ)) :=
        (hs_b.sub hs_a).tsum_le_tsum hle ((summable_negBinWeight hL b).mul_right _)
    _ = ((b - a : ℕ) : ℝ) * Real.log (p : ℝ) := by
        rw [tsum_mul_right, tsum_negBinWeight hL b, one_mul]

/-- Exact monotonicity of average 1-block fiber increments for `q = u * p ^ r`, `Nat.Coprime u p`. -/
theorem projAvgFiberInc_mono {q u p r L t : ℕ} [NeZero p] (hq : q = u * p ^ r)
    (hp : Odd p) (hcop : Nat.Coprime u p) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    projAvgFiberInc q p r L t hL ≤ projAvgFiberInc q p r L (t + 1) hL := by
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  set w := r * L
  unfold projAvgFiberInc
  conv_rhs =>
    rw [projAvgFiberH_eq_of_le hp hdiv hr hL (show (t + 2) * w ≤ (t + 2) * w from le_rfl),
        projAvgFiberH_eq_of_le hp hdiv hr hL (show (t + 1) * w ≤ (t + 2) * w from Nat.mul_le_mul_right w (by omega))]
  conv_lhs =>
    rw [projAvgFiberH_eq_of_le hp hdiv hr hL (show (t + 1) * w ≤ (t + 1) * w from le_rfl),
        projAvgFiberH_eq_of_le hp hdiv hr hL (show t * w ≤ (t + 1) * w from Nat.mul_le_mul_right w (by omega))]
  have hs_t2 := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 2) → ℕ => shannonH (projFiberDistMod q p L (t + 2) ((t + 2) * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ ((t + 2) * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_t1' := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 2) → ℕ => shannonH (projFiberDistMod q p L (t + 2) ((t + 1) * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ ((t + 1) * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_t1 := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 1) → ℕ => shannonH (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ ((t + 1) * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_t0 := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 1) → ℕ => shannonH (projFiberDistMod q p L (t + 1) (t * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ (t * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  rw [← hs_t2.tsum_sub hs_t1', ← hs_t1.tsum_sub hs_t0, ← (natConsEquiv (t + 1)).tsum_eq]
  have hpt : ∀ (S₀ : ℕ) (Srest : Fin (t + 1) → ℕ), L ≤ S₀ → (∀ j, L ≤ Srest j) →
      shannonH (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL Srest) -
        shannonH (projFiberDistMod q p L (t + 1) (t * w) hL Srest) ≤
      shannonH (projFiberDistMod q p L (t + 2) ((t + 2) * w) hL (Fin.cons S₀ Srest)) -
        shannonH (projFiberDistMod q p L (t + 2) ((t + 1) * w) hL (Fin.cons S₀ Srest)) := by
    intro S₀ Srest hS₀ hSrest
    have hSall : ∀ j : Fin (t + 2), L ≤ (Fin.cons S₀ Srest : Fin (t + 2) → ℕ) j := fun j =>
      Fin.cases hS₀ (fun i => hSrest i) j
    have : Nonempty { u₀ : Fin L → ℕ+ // u₀ ∈ fixedSumBlock L S₀ } :=
      ⟨⟨(fixedSumBlock_nonempty hL hS₀).choose, (fixedSumBlock_nonempty hL hS₀).choose_spec⟩⟩
    have : Nonempty (FixedSumTuple L (t + 1) Srest) := fixedSumTuple_nonempty hL Srest hSrest
    have : Nonempty (FixedSumTuple L (t + 2) (Fin.cons S₀ Srest)) := fixedSumTuple_nonempty hL _ hSall
    let B0 := { u₀ : Fin L → ℕ+ // u₀ ∈ fixedSumBlock L S₀ }
    let T1 := FixedSumTuple L (t + 1) Srest
    let e : B0 × T1 ≃ FixedSumTuple L (t + 2) (Fin.cons S₀ Srest) :=
      { toFun := fun ⟨u₀, U⟩ j => Fin.cases ⟨u₀.1, by simp [u₀.2]⟩ (fun i => ⟨(U i).1, by simp [(U i).2]⟩) j
        invFun := fun W =>
          (⟨(W 0).1, by have := (W 0).2; simpa using this⟩,
           fun i => ⟨(W i.succ).1, by have := (W i.succ).2; simpa using this⟩)
        left_inv := fun ⟨u₀, U⟩ => Prod.ext (by ext i; rfl) (by ext j i; rfl)
        right_inv := fun W => by funext j; refine Fin.cases rfl (fun i => rfl) j }
    let σ_prod : ProbDist (B0 × T1) := prodDist unifDist unifDist
    let fZ : B0 × T1 → ZMod (p ^ ((t + 2) * w)) :=
      fun p_pair => wordResidue q (p ^ ((t + 2) * w)) (concatBlocks hL fun j => (e p_pair j).1)
    let hproj : ZMod (p ^ ((t + 2) * w)) → ZMod (p ^ ((t + 1) * w)) :=
      projHom p (Nat.mul_le_mul_right w (by omega))
    have hmap_Z : mapDist fZ σ_prod = projFiberDistMod q p L (t + 2) ((t + 2) * w) hL (Fin.cons S₀ Srest) := by
      unfold projFiberDistMod
      rw [dite_eq_left hSall]; dsimp only
      have hunif : mapDist e σ_prod = unifDist := by
        ext W; rw [mapDist_equiv_apply]
        change (Fintype.card B0 : ℝ)⁻¹ * (Fintype.card T1 : ℝ)⁻¹ =
          (Fintype.card (FixedSumTuple L (t + 2) (Fin.cons S₀ Srest)) : ℝ)⁻¹
        rw [← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
      rw [← hunif, ← mapDist_comp]; rfl
    have hmap_hZ : mapDist (hproj ∘ fZ) σ_prod = projFiberDistMod q p L (t + 2) ((t + 1) * w) hL (Fin.cons S₀ Srest) := by
      rw [mapDist_comp, hmap_Z]
      exact projDist_projFiberDistMod hp hL (Nat.mul_le_mul_right w (by omega)) _
    have hineq := shannonH_sub_ge_cond_pair σ_prod fZ hproj Prod.fst
    rw [hmap_Z, hmap_hZ] at hineq
    let Y_top : T1 → ZMod (p ^ ((t + 1) * w)) :=
      fun U => wordResidue q (p ^ ((t + 1) * w)) (concatBlocks hL fun j => (U j).1)
    let Y_bot : T1 → ZMod (p ^ (t * w)) :=
      fun U => wordResidue q (p ^ (t * w)) (concatBlocks hL fun j => (U j).1)
    have hcons_eq : ∀ (u₀ : B0) (U : T1) (m : ℕ),
        wordResidue q (p ^ ((m + 1) * w)) (concatBlocks hL fun j => (e (u₀, U) j).1) =
          wordResidue q (p ^ ((m + 1) * w)) u₀.1 +
          (p : ZMod (p ^ ((m + 1) * w))) ^ w *
            ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
            ((wordResidue q (p ^ (m * w)) (concatBlocks hL fun j => (U j).1)).val : ZMod (p ^ ((m + 1) * w))) := by
      intro u₀ U m
      let U0 : Fin 1 → Fin L → ℕ+ := fun _ => u₀.1
      have hfun_app : (fun j : Fin (t + 2) => (e (u₀, U) j).1) =
          (Fin.append U0 (fun j => (U j).1)) ∘ Fin.cast (by omega : t + 2 = 1 + (t + 1)) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · have h0 : Fin.cast (by omega : t + 2 = 1 + (t + 1)) (0 : Fin (t + 2)) = Fin.castAdd (t + 1) (0 : Fin 1) :=
            Fin.ext rfl
          simp only [Function.comp_apply, h0, Fin.append_left, U0]; rfl
        · have hcast : Fin.cast (by omega : t + 2 = 1 + (t + 1)) i.succ = Fin.natAdd 1 i :=
            Fin.ext (by simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]; omega)
          simp only [Function.comp_apply, hcast, Fin.append_right]; rfl
      have hconcat_cast : concatBlocks hL (fun j : Fin (t + 2) => (e (u₀, U) j).1) =
          (concatBlocks hL (Fin.append U0 (fun j => (U j).1))) ∘ Fin.cast (by ring : (t + 2) * L = (1 + (t + 1)) * L) := by
        funext k
        simp only [Function.comp_apply, concatBlocks]
        have h1 := congrFun hfun_app ⟨k.1 / L, Nat.div_lt_of_lt_mul (by linarith [k.2, mul_comm (t + 2) L])⟩
        simp only [Function.comp_apply] at h1
        rw [h1]
        exact congrArg (fun a => Fin.append U0 (fun j => (U j).1) a ⟨k.1 % L, Nat.mod_lt _ (by omega)⟩) (Fin.ext rfl)
      rw [hconcat_cast, wordResidue_cast q (p ^ ((m + 1) * w)) (by ring : (1 + (t + 1)) * L = (t + 2) * L),
          wordResidue_concatBlocks_append hp.pow hL]
      have hU0_concat : concatBlocks hL U0 = u₀.1 ∘ Fin.cast (one_mul L) := by
        funext k
        simp only [Function.comp_apply, concatBlocks, U0]
        exact congrArg u₀.1 (Fin.ext (by change k.1 % L = k.1; exact Nat.mod_eq_of_lt (by simpa using k.2)))
      have hU0_res : wordResidue q (p ^ ((m + 1) * w)) (concatBlocks hL U0) =
          wordResidue q (p ^ ((m + 1) * w)) u₀.1 := by
        rw [hU0_concat, wordResidue_cast q (p ^ ((m + 1) * w)) (one_mul L).symm]
      have hU0_sum : (∑ j : Fin 1, wordTotalSum (U0 j)) = S₀ := by
        simp [U0, mem_fixedSumBlock.mp u₀.2]
      have hpow_q : (q : ZMod (p ^ ((m + 1) * w))) ^ (1 * L) =
          (p : ZMod (p ^ ((m + 1) * w))) ^ w * (u : ZMod (p ^ ((m + 1) * w))) ^ L := by
        rw [one_mul, hq, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
        dsimp only [w]; ring
      rw [hU0_res, hU0_sum, hpow_q]
      congr 1
      set z := wordResidue q (p ^ ((m + 1) * w)) (concatBlocks hL fun j => (U j).1)
      have hproj_z : projHom p (Nat.mul_le_mul_right w (Nat.le_succ m)) z =
          wordResidue q (p ^ (m * w)) (concatBlocks hL fun j => (U j).1) :=
        castHom_wordResidue (Nat.pow_dvd_pow p (Nat.mul_le_mul_right w (Nat.le_succ m))) hp.pow hp.pow _
      have hval_z : (wordResidue q (p ^ (m * w)) (concatBlocks hL fun j => (U j).1)).val = z.val % p ^ (m * w) := by
        rw [← hproj_z]; exact projHom_val (Nat.mul_le_mul_right w (Nat.le_succ m)) z
      rw [hval_z]
      have hdiv_z : z.val = (z.val / p ^ (m * w)) * p ^ (m * w) + z.val % p ^ (m * w) :=
        (Nat.div_add_mod' z.val (p ^ (m * w))).symm
      have hz_eq : (z.val : ZMod (p ^ ((m + 1) * w))) = z := ZMod.natCast_zmod_val z
      have hpw_kill : (p : ZMod (p ^ ((m + 1) * w))) ^ w * (p : ZMod (p ^ ((m + 1) * w))) ^ (m * w) = 0 := by
        rw [← pow_add, show w + m * w = (m + 1) * w by ring, ← Nat.cast_pow, ZMod.natCast_self]
      conv_lhs => rw [← hz_eq, hdiv_z]
      push_cast
      calc (p : ZMod (p ^ ((m + 1) * w))) ^ w * (u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀ *
            (((z.val / p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) * (p : ZMod (p ^ ((m + 1) * w))) ^ (m * w) +
             ((z.val % p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))))
          = ((z.val / p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) *
              ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
              ((p : ZMod (p ^ ((m + 1) * w))) ^ w * (p : ZMod (p ^ ((m + 1) * w))) ^ (m * w)) +
            (p : ZMod (p ^ ((m + 1) * w))) ^ w *
              ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
              ((z.val % p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) := by ring
        _ = (p : ZMod (p ^ ((m + 1) * w))) ^ w *
              ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
              ((z.val % p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) := by rw [hpw_kill, mul_zero, zero_add]
    have hlift_inj : ∀ m : ℕ,
        Function.Injective (fun q_pair : ZMod (p ^ (m * w)) × B0 =>
          (wordResidue q (p ^ ((m + 1) * w)) q_pair.2.1 +
            (p : ZMod (p ^ ((m + 1) * w))) ^ w *
              ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
              (q_pair.1.val : ZMod (p ^ ((m + 1) * w))), q_pair.2)) := by
      intro m ⟨y₁, u₁⟩ ⟨y₂, u₂⟩ h
      have hu_eq : u₁ = u₂ := congrArg Prod.snd h
      subst hu_eq
      have hfst : wordResidue q (p ^ ((m + 1) * w)) u₁.1 +
          (p : ZMod (p ^ ((m + 1) * w))) ^ w *
            ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
            (y₁.val : ZMod (p ^ ((m + 1) * w))) =
          wordResidue q (p ^ ((m + 1) * w)) u₁.1 +
          (p : ZMod (p ^ ((m + 1) * w))) ^ w *
            ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
            (y₂.val : ZMod (p ^ ((m + 1) * w))) := congrArg Prod.fst h
      have h1 := add_left_cancel hfst
      obtain ⟨u_unit, hu_unit⟩ := isUnit_u_pow_mul_invTwo_pow (M := (m + 1) * w) (a := L) (b := S₀) hp hcop
      have h2 := congrArg (fun z : ZMod (p ^ ((m + 1) * w)) => ((u_unit⁻¹ : (ZMod (p ^ ((m + 1) * w)))ˣ) : ZMod (p ^ ((m + 1) * w))) * z) h1
      have h3 : (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y₁.val : ZMod (p ^ ((m + 1) * w))) =
          (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y₂.val : ZMod (p ^ ((m + 1) * w))) := by
        have hrew : ∀ y : ZMod (p ^ (m * w)),
            ((u_unit⁻¹ : (ZMod (p ^ ((m + 1) * w)))ˣ) : ZMod (p ^ ((m + 1) * w))) *
              ((p : ZMod (p ^ ((m + 1) * w))) ^ w *
                ((u : ZMod (p ^ ((m + 1) * w))) ^ L * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
                (y.val : ZMod (p ^ ((m + 1) * w)))) =
            (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y.val : ZMod (p ^ ((m + 1) * w))) := fun y => by
          rw [← hu_unit]
          calc ((u_unit⁻¹ : (ZMod (p ^ ((m + 1) * w)))ˣ) : ZMod (p ^ ((m + 1) * w))) *
                ((p : ZMod (p ^ ((m + 1) * w))) ^ w * (u_unit : ZMod (p ^ ((m + 1) * w))) * (y.val : ZMod (p ^ ((m + 1) * w))))
              = (((u_unit⁻¹ : (ZMod (p ^ ((m + 1) * w)))ˣ) : ZMod (p ^ ((m + 1) * w))) * (u_unit : ZMod (p ^ ((m + 1) * w)))) *
                ((p : ZMod (p ^ ((m + 1) * w))) ^ w * (y.val : ZMod (p ^ ((m + 1) * w)))) := by ring
            _ = (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y.val : ZMod (p ^ ((m + 1) * w))) := by
                rw [Units.inv_mul, one_mul]
        rwa [hrew y₁, hrew y₂] at h2
      have h4 : ((p ^ w * y₁.val : ℕ) : ZMod (p ^ ((m + 1) * w))) =
          ((p ^ w * y₂.val : ℕ) : ZMod (p ^ ((m + 1) * w))) := by push_cast; exact h3
      have hp_pos : 0 < p := hp.pos
      have hpow_eq : p ^ ((m + 1) * w) = p ^ w * p ^ (m * w) := by rw [← pow_add]; congr 1; ring
      have hlt1 : p ^ w * y₁.val < p ^ ((m + 1) * w) := by
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₁) (pow_pos hp_pos w)
      have hlt2 : p ^ w * y₂.val < p ^ ((m + 1) * w) := by
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₂) (pow_pos hp_pos w)
      have hval := congrArg ZMod.val h4
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      exact Prod.ext (ZMod.val_injective (p ^ (m * w)) (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos w) hval)) rfl
    have hH_top : shannonH (mapDist (fun q_pair : B0 × T1 => (fZ q_pair, q_pair.1)) σ_prod) =
        shannonH (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL Srest) + shannonH (unifDist (α := B0)) := by
      let φ : ZMod (p ^ ((t + 1) * w)) × B0 → ZMod (p ^ ((t + 2) * w)) × B0 :=
        fun q_pair => (wordResidue q (p ^ ((t + 2) * w)) q_pair.2.1 +
          (p : ZMod (p ^ ((t + 2) * w))) ^ w *
            ((u : ZMod (p ^ ((t + 2) * w))) ^ L * (invTwo (p ^ ((t + 2) * w))) ^ S₀) *
            (q_pair.1.val : ZMod (p ^ ((t + 2) * w))), q_pair.2)
      have hcomp : (fun q_pair : B0 × T1 => (fZ q_pair, q_pair.1)) = φ ∘ (fun q_pair : B0 × T1 => (Y_top q_pair.2, q_pair.1)) := by
        funext ⟨u₀, U⟩; exact Prod.ext (hcons_eq u₀ U (t + 1)) rfl
      rw [hcomp, mapDist_comp, shannonH_mapDist_injective (hlift_inj (t + 1))]
      have hprod_eq : mapDist (fun q_pair : B0 × T1 => (Y_top q_pair.2, q_pair.1)) σ_prod =
          prodDist (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL Srest) (unifDist (α := B0)) := by
        ext ⟨y, u₀⟩
        rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single u₀]
        · unfold projFiberDistMod
          rw [dite_eq_left hSrest]
          simp only [prodDist, mapDist_apply, Prod.mk.injEq, and_true, σ_prod, Y_top]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ => by
            by_cases h : wordResidue q (p ^ ((t + 1) * w)) (concatBlocks hL fun j => (U j).1) = y <;>
            simp [h, mul_comm]
        · intro u₀' _ hne
          refine Finset.sum_eq_zero fun U _ => ite_eq_right fun heq => hne (congrArg Prod.snd heq)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hprod_eq, shannonH_prodDist]
    have hH_bot : shannonH (mapDist (fun q_pair : B0 × T1 => (hproj (fZ q_pair), q_pair.1)) σ_prod) =
        shannonH (projFiberDistMod q p L (t + 1) (t * w) hL Srest) + shannonH (unifDist (α := B0)) := by
      let φ : ZMod (p ^ (t * w)) × B0 → ZMod (p ^ ((t + 1) * w)) × B0 :=
        fun q_pair => (wordResidue q (p ^ ((t + 1) * w)) q_pair.2.1 +
          (p : ZMod (p ^ ((t + 1) * w))) ^ w *
            ((u : ZMod (p ^ ((t + 1) * w))) ^ L * (invTwo (p ^ ((t + 1) * w))) ^ S₀) *
            (q_pair.1.val : ZMod (p ^ ((t + 1) * w))), q_pair.2)
      have hcomp : (fun q_pair : B0 × T1 => (hproj (fZ q_pair), q_pair.1)) = φ ∘ (fun q_pair : B0 × T1 => (Y_bot q_pair.2, q_pair.1)) := by
        funext ⟨u₀, U⟩
        have hf : hproj (fZ (u₀, U)) =
            wordResidue q (p ^ ((t + 1) * w)) (concatBlocks hL fun j => (e (u₀, U) j).1) :=
          castHom_wordResidue (Nat.pow_dvd_pow p (Nat.mul_le_mul_right w (by omega))) hp.pow hp.pow _
        exact Prod.ext (hf.trans (hcons_eq u₀ U t)) rfl
      rw [hcomp, mapDist_comp, shannonH_mapDist_injective (hlift_inj t)]
      have hprod_eq : mapDist (fun q_pair : B0 × T1 => (Y_bot q_pair.2, q_pair.1)) σ_prod =
          prodDist (projFiberDistMod q p L (t + 1) (t * w) hL Srest) (unifDist (α := B0)) := by
        ext ⟨y, u₀⟩
        rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single u₀]
        · unfold projFiberDistMod
          rw [dite_eq_left hSrest]
          simp only [prodDist, mapDist_apply, Prod.mk.injEq, and_true, σ_prod, Y_bot]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ => by
            by_cases h : wordResidue q (p ^ (t * w)) (concatBlocks hL fun j => (U j).1) = y <;>
            simp [h, mul_comm]
        · intro u₀' _ hne
          refine Finset.sum_eq_zero fun U _ => ite_eq_right fun heq => hne (congrArg Prod.snd heq)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hprod_eq, shannonH_prodDist]
    linarith
  have hle_prod : ∀ q_pair : ℕ × (Fin (t + 1) → ℕ),
      negBin1 L q_pair.1 * (negBinWeight L (t + 1) q_pair.2 * shannonH (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL q_pair.2) -
        negBinWeight L (t + 1) q_pair.2 * shannonH (projFiberDistMod q p L (t + 1) (t * w) hL q_pair.2)) ≤
      negBinWeight L (t + 2) (natConsEquiv (t + 1) q_pair) * shannonH (projFiberDistMod q p L (t + 2) ((t + 2) * w) hL (natConsEquiv (t + 1) q_pair)) -
        negBinWeight L (t + 2) (natConsEquiv (t + 1) q_pair) * shannonH (projFiberDistMod q p L (t + 2) ((t + 1) * w) hL (natConsEquiv (t + 1) q_pair)) := by
    rintro ⟨S₀, Srest⟩
    have hcons_id : natConsEquiv (t + 1) (S₀, Srest) = Fin.cons S₀ Srest := rfl
    rw [hcons_id, negBinWeight_cons]
    by_cases hS₀ : L ≤ S₀
    · by_cases hSrest : ∀ j : Fin (t + 1), L ≤ Srest j
      · have h1 := hpt S₀ Srest hS₀ hSrest
        have hnb : 0 ≤ negBin1 L S₀ * negBinWeight L (t + 1) Srest :=
          mul_nonneg (negBin1_nonneg L S₀) (negBinWeight_nonneg L (t + 1) Srest)
        have hmul := mul_le_mul_of_nonneg_left h1 hnb
        linarith
      · push Not at hSrest; obtain ⟨j₀, hj₀⟩ := hSrest
        have h0 : negBinWeight L (t + 1) Srest = 0 := by
          unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        simp [h0]
    · have h0 : negBin1 L S₀ = 0 := by unfold negBin1; exact ite_eq_right hS₀
      simp [h0]
  let g_rest : (Fin (t + 1) → ℕ) → ℝ := fun Srest =>
    negBinWeight L (t + 1) Srest * shannonH (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL Srest) -
      negBinWeight L (t + 1) Srest * shannonH (projFiberDistMod q p L (t + 1) (t * w) hL Srest)
  have hnonneg : ∀ Srest : Fin (t + 1) → ℕ, 0 ≤ g_rest Srest := by
    intro Srest; dsimp only [g_rest]; rw [← mul_sub]
    refine mul_nonneg (negBinWeight_nonneg L (t + 1) Srest) ?_
    have hproj := projDist_projFiberDistMod (q := q) hp hL (Nat.mul_le_mul_right w (Nat.le_succ t)) Srest
    have hle : shannonH (projDist p (Nat.mul_le_mul_right w (Nat.le_succ t))
        (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL Srest)) ≤
        shannonH (projFiberDistMod q p L (t + 1) ((t + 1) * w) hL Srest) :=
      shannonH_mapDist_le _ _
    rw [hproj] at hle
    linarith
  have hs_g : Summable g_rest := hs_t1.sub hs_t0
  have hs_lhs : Summable (fun q_pair : ℕ × (Fin (t + 1) → ℕ) => negBin1 L q_pair.1 * g_rest q_pair.2) :=
    summable_prod_mul (negBin1 L) g_rest (summable_negBin1 hL) hs_g (negBin1_nonneg L) hnonneg
  have hs_rhs : Summable (fun q_pair : ℕ × (Fin (t + 1) → ℕ) =>
      negBinWeight L (t + 2) (natConsEquiv (t + 1) q_pair) *
        shannonH (projFiberDistMod q p L (t + 2) ((t + 2) * w) hL (natConsEquiv (t + 1) q_pair)) -
      negBinWeight L (t + 2) (natConsEquiv (t + 1) q_pair) *
        shannonH (projFiberDistMod q p L (t + 2) ((t + 1) * w) hL (natConsEquiv (t + 1) q_pair))) := by
    change Summable ((fun Svec : Fin (t + 2) → ℕ =>
      negBinWeight L (t + 2) Svec * shannonH (projFiberDistMod q p L (t + 2) ((t + 2) * w) hL Svec) -
      negBinWeight L (t + 2) Svec * shannonH (projFiberDistMod q p L (t + 2) ((t + 1) * w) hL Svec)) ∘
        ⇑(natConsEquiv (t + 1)))
    exact (natConsEquiv (t + 1)).summable_iff.mpr (hs_t2.sub hs_t1')
  have hprod_val : ∑' q_pair : ℕ × (Fin (t + 1) → ℕ), negBin1 L q_pair.1 * g_rest q_pair.2 =
      ∑' Srest : Fin (t + 1) → ℕ, g_rest Srest := by
    rw [← (summable_negBin1 hL).tsum_mul_tsum hs_g hs_lhs, tsum_negBin1 hL, one_mul]
  change ∑' Srest : Fin (t + 1) → ℕ, g_rest Srest ≤ _
  rw [← hprod_val]
  exact hs_lhs.tsum_le_tsum hle_prod hs_rhs

/-- Asymptotic block fiber entropy rate of the prime-projected Syracuse measure. -/
noncomputable def projFiberEntropyRate (q p r L : ℕ) [NeZero p] (hL : 1 ≤ L) : ℝ :=
  (⨆ t : ℕ, projAvgFiberInc q p r L t hL) / (((r * L : ℕ) : ℝ) * Real.log (p : ℝ))

theorem projFiberEntropyRate_props {q u p r L : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Nat.Prime p) (hp_odd : Odd p)
    (hcop : Nat.Coprime u p) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    let w := r * L
    let h_L := projFiberEntropyRate q p r L hL
    (0 ≤ h_L ∧ h_L ≤ 1) ∧
    (∀ t : ℕ, projAvgFiberInc q p r L t hL ≤ h_L * ((w : ℝ) * Real.log (p : ℝ))) ∧
    Filter.Tendsto (fun n : ℕ => projAvgFiberH q p L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ))))
      Filter.atTop (nhds h_L) ∧
    (∀ j : ℕ, projAvgFiberH q p L (j + 2 * w) hL - projAvgFiberH q p L j hL ≤
      (1 + h_L) * ((w : ℝ) * Real.log (p : ℝ))) := by
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  set w := r * L
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hwlog_pos : 0 < (w : ℝ) * Real.log (p : ℝ) := mul_pos (Nat.cast_pos.mpr hw_pos) hlogp_pos
  have hH0 : projAvgFiberH q p L (0 * w) hL = 0 := by rw [zero_mul]; exact projAvgFiberH_zero q p L hL
  have hmono : Monotone fun t : ℕ => projAvgFiberH q p L ((t + 1) * w) hL - projAvgFiberH q p L (t * w) hL :=
    monotone_nat_of_le_succ fun t => projAvgFiberInc_mono hq hp_odd hcop hr hL
  have hbdd : ∀ t : ℕ, projAvgFiberH q p L ((t + 1) * w) hL - projAvgFiberH q p L (t * w) hL ≤
      (w : ℝ) * Real.log (p : ℝ) := fun t => by
    have h1 := projAvgFiberH_sub_le hp_odd hdiv hr hL (Nat.mul_le_mul_right w (Nat.le_succ t))
    have hsub : (t + 1) * w - t * w = w := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    rwa [hsub] at h1
  have hces := monotone_diff_cesaro (H := fun t => projAvgFiberH q p L (t * w) hL) hH0 hmono hbdd
  set L_sup := ⨆ t : ℕ, projAvgFiberInc q p r L t hL
  set h_L := projFiberEntropyRate q p r L hL
  have hL_eq : L_sup = h_L * ((w : ℝ) * Real.log (p : ℝ)) := by
    dsimp only [h_L, projFiberEntropyRate]
    exact (div_mul_cancel₀ L_sup hwlog_pos.ne').symm
  have hinc_nn : 0 ≤ projAvgFiberInc q p r L 0 hL := by
    unfold projAvgFiberInc
    rw [zero_mul, projAvgFiberH_zero, sub_zero]
    exact tsum_nonneg fun Svec => mul_nonneg (negBinWeight_nonneg _ _ _) (shannonH_nonneg _)
  have h0_le : 0 ≤ h_L := div_nonneg (le_trans hinc_nn (hces.1 0)) hwlog_pos.le
  have h_le1 : h_L ≤ 1 := (div_le_one hwlog_pos).mpr (ciSup_le hbdd)
  have hinc_le : ∀ t : ℕ, projAvgFiberInc q p r L t hL ≤ h_L * ((w : ℝ) * Real.log (p : ℝ)) := fun t => by
    rw [← hL_eq]; exact hces.1 t
  have htend : Filter.Tendsto (fun n : ℕ => projAvgFiberH q p L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ))))
      Filter.atTop (nhds h_L) := by
    have hdiv_t := hces.2.2.div_const ((w : ℝ) * Real.log (p : ℝ))
    have hfun : (fun n : ℕ => projAvgFiberH q p L (n * w) hL / (n : ℝ) / ((w : ℝ) * Real.log (p : ℝ))) =
        fun n => projAvgFiberH q p L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ))) := by
      ext n; rw [div_div]
    rwa [hfun] at hdiv_t
  have h16 : ∀ j : ℕ, projAvgFiberH q p L (j + 2 * w) hL - projAvgFiberH q p L j hL ≤
      (1 + h_L) * ((w : ℝ) * Real.log (p : ℝ)) := by
    intro j
    set t := j / w
    have ht_le : t * w ≤ j := Nat.div_mul_le_self j w
    have hj_lt : j < (t + 1) * w := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hw_pos
    have h1 : projAvgFiberH q p L ((t + 1) * w) hL - projAvgFiberH q p L j hL ≤
        (((t + 1) * w - j : ℕ) : ℝ) * Real.log (p : ℝ) :=
      projAvgFiberH_sub_le hp_odd hdiv hr hL hj_lt.le
    have h2 : projAvgFiberH q p L ((t + 2) * w) hL - projAvgFiberH q p L ((t + 1) * w) hL ≤
        h_L * ((w : ℝ) * Real.log (p : ℝ)) := hinc_le (t + 1)
    have ht2_le : (t + 2) * w ≤ j + 2 * w := by rw [add_mul]; omega
    have h3 : projAvgFiberH q p L (j + 2 * w) hL - projAvgFiberH q p L ((t + 2) * w) hL ≤
        ((j + 2 * w - (t + 2) * w : ℕ) : ℝ) * Real.log (p : ℝ) :=
      projAvgFiberH_sub_le hp_odd hdiv hr hL ht2_le
    have hsum_nat : ((t + 1) * w - j) + (j + 2 * w - (t + 2) * w) = w := by
      have ha : (t + 1) * w = t * w + w := by ring
      have hb : (t + 2) * w = t * w + 2 * w := by ring
      omega
    have hsum_real : (((t + 1) * w - j : ℕ) : ℝ) + ((j + 2 * w - (t + 2) * w : ℕ) : ℝ) = (w : ℝ) := by
      exact_mod_cast hsum_nat
    linarith [show (((t + 1) * w - j : ℕ) : ℝ) * Real.log (p : ℝ) +
        ((j + 2 * w - (t + 2) * w : ℕ) : ℝ) * Real.log (p : ℝ) = (w : ℝ) * Real.log (p : ℝ) by
      rw [← add_mul, hsum_real]]
  exact ⟨⟨h0_le, h_le1⟩, hinc_le, htend, h16⟩

/-- Exact zero-error block-convolution excess identity for prime-projected fixed-sum fibers
(unit scalar `u ^ (n * L) * 2 ^ (-T_n) ∈ (ZMod (p ^ M))ˣ`). -/
theorem proj_block_convolution_excess_pointwise {q u p r L n k : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Odd p) (hcop : Nat.Coprime u p) (hL : 1 ≤ L)
    (S_pre : Fin n → ℕ) (S_suf : Fin k → ℕ)
    (hpre : ∀ j : Fin n, L ≤ S_pre j) (hsuf : ∀ j : Fin k, L ≤ S_suf j) :
    let w := r * L
    let M := k * w
    let T_n := ∑ j : Fin n, S_pre j
    let ν := projFiberDistMod q p L n ((n + k) * w) hL S_pre
    let σ := mapDist (fun z : ZMod (p ^ M) => (u : ZMod (p ^ M)) ^ (n * L) * (invTwo (p ^ M)) ^ T_n * z)
      (projFiberDistMod q p L k M hL S_suf)
    shannonH (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) -
      shannonH (projFiberDistMod q p L n (n * w) hL S_pre) -
      shannonH (projFiberDistMod q p L k M hL S_suf) =
    ∑ x : ZMod (p ^ (n * w)), projFiberDistMod q p L n (n * w) hL S_pre x *
      (shannonH (convDist σ (blockCondDist (Nat.le_of_eq (add_mul n k w).symm) ν x)) - shannonH σ) := by
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  dsimp only
  set w := r * L
  set M := k * w
  set T_n := ∑ j : Fin n, S_pre j
  set ν := projFiberDistMod q p L n ((n + k) * w) hL S_pre
  set σ := mapDist (fun z : ZMod (p ^ M) => (u : ZMod (p ^ M)) ^ (n * L) * (invTwo (p ^ M)) ^ T_n * z)
    (projFiberDistMod q p L k M hL S_suf)
  have hadd_w : n * w + M = (n + k) * w := by dsimp only [M]; ring
  have hS12 : ∀ j : Fin (n + k), L ≤ Fin.append S_pre S_suf j := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]; exact hpre i)
                 (fun i => by rw [Fin.append_right]; exact hsuf i) j
  have : Nonempty (FixedSumTuple L n S_pre) := fixedSumTuple_nonempty hL S_pre hpre
  have : Nonempty (FixedSumTuple L k S_suf) := fixedSumTuple_nonempty hL S_suf hsuf
  have : Nonempty (FixedSumTuple L (n + k) (Fin.append S_pre S_suf)) := fixedSumTuple_nonempty hL _ hS12
  have hHσ : shannonH σ = shannonH (projFiberDistMod q p L k M hL S_suf) := by
    obtain ⟨u_unit, hu_unit⟩ := isUnit_u_pow_mul_invTwo_pow (M := M) (a := n * L) (b := T_n) hp hcop
    have hfun : (fun z : ZMod (p ^ M) => (u : ZMod (p ^ M)) ^ (n * L) * (invTwo (p ^ M)) ^ T_n * z) =
        fun z => (u_unit : ZMod (p ^ M)) * z := by ext z; rw [hu_unit]
    dsimp only [σ]; rw [hfun]
    exact shannonH_mapDist_equiv (Units.mulLeft u_unit) _
  have hproj_Z : projDist p (by omega : n * w ≤ (n + k) * w)
      (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) =
      projFiberDistMod q p L n (n * w) hL S_pre := by
    rw [projDist_projFiberDistMod hp hL, projFiberDistMod_append_proj hp hdiv hL le_rfl S_pre S_suf hpre hsuf]
  have hproj_ν : projDist p (by omega : n * w ≤ (n + k) * w) ν = projFiberDistMod q p L n (n * w) hL S_pre :=
    projDist_projFiberDistMod hp hL _ _
  have hchain := shannonH_projDist_sub (p := p) (M := (n + k) * w) (j := n * w) (d := M) (by omega)
    (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf))
  have hH_top_eq : shannonH (projDist p (by omega : n * w + M ≤ (n + k) * w)
      (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf))) =
      shannonH (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) := by
    have hbij : Function.Bijective (projHom p (by omega : n * w + M ≤ (n + k) * w)) := by
      have heq_f : (projHom p (by omega : n * w + M ≤ (n + k) * w) : ZMod (p ^ ((n + k) * w)) → ZMod (p ^ (n * w + M))) =
          zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm) := by
        ext x
        have h1 : projHom p (by omega : n * w + M ≤ (n + k) * w) x = (x.val : ZMod (p ^ (n * w + M))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ x.val
        have h2 : zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm) x = (x.val : ZMod (p ^ (n * w + M))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ x.val
        rw [h1, h2]
      rw [heq_f]; exact (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm)).bijective
    exact shannonH_mapDist_bijective hbij _
  rw [hH_top_eq, hproj_Z] at hchain
  have hsub_σ : (∑ x : ZMod (p ^ (n * w)), projFiberDistMod q p L n (n * w) hL S_pre x *
        (shannonH (convDist σ (blockCondDist (by omega : n * w + M ≤ (n + k) * w) ν x)) - shannonH σ)) =
      (∑ x : ZMod (p ^ (n * w)), projFiberDistMod q p L n (n * w) hL S_pre x *
        shannonH (convDist σ (blockCondDist (by omega : n * w + M ≤ (n + k) * w) ν x))) -
      shannonH σ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (projFiberDistMod q p L n (n * w) hL S_pre).sum_eq_one, one_mul]
  rw [hsub_σ, ← hHσ]
  suffices hcond_eq : ∀ x : ZMod (p ^ (n * w)),
      projFiberDistMod q p L n (n * w) hL S_pre x *
        shannonH (blockCondDist (by omega : n * w + M ≤ (n + k) * w)
          (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x) =
      projFiberDistMod q p L n (n * w) hL S_pre x *
        shannonH (convDist σ (blockCondDist (by omega : n * w + M ≤ (n + k) * w) ν x)) by
    linarith [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hcond_eq x]
  intro x
  by_cases hx : projFiberDistMod q p L n (n * w) hL S_pre x = 0
  · simp [hx]
  · have hx_pos : 0 < projFiberDistMod q p L n (n * w) hL S_pre x :=
      lt_of_le_of_ne ((projFiberDistMod q p L n (n * w) hL S_pre).nonneg x) (Ne.symm hx)
    congr 1; congr 1
    let addShift : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M) → ZMod (p ^ ((n + k) * w)) :=
      fun q_pair => q_pair.1 + (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (q_pair.2.val : ZMod (p ^ ((n + k) * w)))
    have hZ_eq : projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf) =
        mapDist addShift (prodDist ν σ) := by
      let e : FixedSumTuple L n S_pre × FixedSumTuple L k S_suf ≃
          FixedSumTuple L (n + k) (Fin.append S_pre S_suf) :=
        { toFun := fun ⟨U₁, U₂⟩ j => Fin.addCases
            (fun i => ⟨(U₁ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_left]; exact mem_fixedSumBlock.mp (U₁ i).2)⟩)
            (fun i => ⟨(U₂ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_right]; exact mem_fixedSumBlock.mp (U₂ i).2)⟩) j
          invFun := fun U =>
            (fun i => ⟨(U (Fin.castAdd k i)).1, mem_fixedSumBlock.mpr
                ((mem_fixedSumBlock.mp (U (Fin.castAdd k i)).2).trans (Fin.append_left S_pre S_suf i))⟩,
             fun i => ⟨(U (Fin.natAdd n i)).1, mem_fixedSumBlock.mpr
                ((mem_fixedSumBlock.mp (U (Fin.natAdd n i)).2).trans (Fin.append_right S_pre S_suf i))⟩)
          left_inv := fun ⟨U₁, U₂⟩ => Prod.ext
            (by ext i; simp [Fin.addCases_left]) (by ext i; simp [Fin.addCases_right])
          right_inv := fun U => by
            funext j; refine Fin.addCases (fun i => by simp [Fin.addCases_left])
              (fun i => by simp [Fin.addCases_right]) j }
      have hprod_dist : prodDist ν σ =
          mapDist (fun p_pair : FixedSumTuple L n S_pre × FixedSumTuple L k S_suf =>
            (wordResidue q (p ^ ((n + k) * w)) (concatBlocks hL fun i => (p_pair.1 i).1),
             (u : ZMod (p ^ M)) ^ (n * L) * (invTwo (p ^ M)) ^ T_n *
               wordResidue q (p ^ M) (concatBlocks hL fun i => (p_pair.2 i).1)))
            (prodDist unifDist unifDist) := by
        ext ⟨a, b⟩
        rw [mapDist_apply, Fintype.sum_prod_type]
        dsimp only [prodDist, ν, σ, projFiberDistMod]
        rw [dite_eq_left hpre, dite_eq_left hsuf, ← mapDist_comp, mapDist_apply, mapDist_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun U₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U₂ _ => by
          by_cases h1 : wordResidue q (p ^ ((n + k) * w)) (concatBlocks hL fun i => (U₁ i).1) = a <;>
          by_cases h2 : (u : ZMod (p ^ M)) ^ (n * L) * (invTwo (p ^ M)) ^ T_n *
            wordResidue q (p ^ M) (concatBlocks hL fun i => (U₂ i).1) = b <;>
          simp [h1, h2]
      rw [hprod_dist, ← mapDist_comp]
      have hunif_e : mapDist e (prodDist (unifDist (α := FixedSumTuple L n S_pre))
          (unifDist (α := FixedSumTuple L k S_suf))) = unifDist := by
        ext U; rw [mapDist_equiv_apply]
        change (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ * (Fintype.card (FixedSumTuple L k S_suf) : ℝ)⁻¹ =
          (Fintype.card (FixedSumTuple L (n + k) (Fin.append S_pre S_suf)) : ℝ)⁻¹
        rw [← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
      unfold projFiberDistMod
      rw [dite_eq_left hS12]; dsimp only
      rw [← hunif_e, ← mapDist_comp]
      congr 1; ext ⟨U₁, U₂⟩
      simp only [Function.comp_apply, addShift]
      have hfun : (fun j : Fin (n + k) => (e (U₁, U₂) j).1) =
          Fin.append (fun i => (U₁ i).1) (fun i => (U₂ i).1) := by
        ext j
        refine Fin.addCases
          (fun i => by simp [e, Fin.addCases_left, Fin.append_left])
          (fun i => by simp [e, Fin.addCases_right, Fin.append_right]) j
      rw [hfun, wordResidue_concatBlocks_append hp.pow hL]
      have hTn : (∑ i : Fin n, wordTotalSum (U₁ i).1) = T_n :=
        Finset.sum_congr rfl fun i _ => mem_fixedSumBlock.mp (U₁ i).2
      have hqpow : (q : ZMod (p ^ ((n + k) * w))) ^ (n * L) =
          (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (u : ZMod (p ^ ((n + k) * w))) ^ (n * L) := by
        have hexp : r * (n * L) = n * w := by dsimp only [w]; ring
        rw [hq, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, hexp]; ring
      rw [hTn, hqpow, mul_assoc, mul_assoc]
      congr 1
      set y := (u : ZMod (p ^ ((n + k) * w))) ^ (n * L) * ((invTwo (p ^ ((n + k) * w))) ^ T_n *
        wordResidue q (p ^ ((n + k) * w)) (concatBlocks hL fun i => (U₂ i).1))
      have hproj_y : projHom p (by omega : M ≤ (n + k) * w) y =
          (u : ZMod (p ^ M)) ^ (n * L) * (invTwo (p ^ M)) ^ T_n *
            wordResidue q (p ^ M) (concatBlocks hL fun i => (U₂ i).1) := by
        dsimp only [y, projHom]
        rw [map_mul, map_pow, map_natCast, map_mul, map_pow,
            castHom_invTwo (Nat.pow_dvd_pow p (by omega)) hp.pow hp.pow,
            castHom_wordResidue (Nat.pow_dvd_pow p (by omega)) hp.pow hp.pow, mul_assoc]
      rw [← hproj_y, projHom_val (by omega : M ≤ (n + k) * w) y]
      have hdiv_y : y.val = (y.val / p ^ M) * p ^ M + y.val % p ^ M := (Nat.div_add_mod' y.val (p ^ M)).symm
      have hy_eq : (y.val : ZMod (p ^ ((n + k) * w))) = y := ZMod.natCast_zmod_val y
      have hkill : (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (p : ZMod (p ^ ((n + k) * w))) ^ M = 0 := by
        rw [← pow_add, hadd_w, ← Nat.cast_pow, ZMod.natCast_self]
      conv_lhs => rw [← hy_eq, hdiv_y]
      push_cast
      calc (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) *
            (((y.val / p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) * (p : ZMod (p ^ ((n + k) * w))) ^ M +
             ((y.val % p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))))
          = ((y.val / p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) *
              ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (p : ZMod (p ^ ((n + k) * w))) ^ M) +
            (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * ((y.val % p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) := by ring
        _ = (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * ((y.val % p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) := by
            rw [hkill, mul_zero, zero_add]
    have hproj_add : ∀ (a : ZMod (p ^ ((n + k) * w))) (b : ZMod (p ^ M)),
        projHom p (by omega : n * w ≤ (n + k) * w) (addShift (a, b)) =
          projHom p (by omega : n * w ≤ (n + k) * w) a := by
      intro a b; dsimp only [addShift]; rw [map_add, map_mul, map_pow, map_natCast]
      have h0 : (p : ZMod (p ^ (n * w))) ^ (n * w) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul, add_zero]
    have hdb_add : ∀ (a : ZMod (p ^ ((n + k) * w))) (b : ZMod (p ^ M)),
        digitBlock p ((n + k) * w) (n * w) M (addShift (a, b)) =
          digitBlock p ((n + k) * w) (n * w) M a + b := by
      intro a b
      have h1 := digitBlock_add (p := p) (M := (n + k) * w) (j := n * w) (d := M) (by omega)
        a ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w))))
      have hproj_b : projHom p (by omega : n * w ≤ (n + k) * w)
          ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) = 0 := by
        rw [map_mul, map_pow, map_natCast]
        have h0 : (p : ZMod (p ^ (n * w))) ^ (n * w) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [h0, zero_mul]
      have hcarry0 : blockCarry p (n * w) (projHom p (by omega : n * w ≤ (n + k) * w) a) 0 = 0 := by
        unfold blockCarry; rw [ZMod.val_zero, add_zero]; exact Nat.div_eq_of_lt (ZMod.val_lt _)
      have hdb_b : digitBlock p ((n + k) * w) (n * w) M
          ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) = b := by
        have hnat : ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) =
            ((p ^ (n * w) * b.val : ℕ) : ZMod (p ^ ((n + k) * w))) := by push_cast; rfl
        rw [hnat, digitBlock_natCast_eq (by omega : n * w + M ≤ (n + k) * w),
            Nat.mul_div_cancel_left b.val (pow_pos hp.pos (n * w)), ZMod.natCast_zmod_val]
      change digitBlock p ((n + k) * w) (n * w) M
        (a + (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) = _
      rw [h1, hproj_b, hcarry0, Nat.cast_zero, add_zero, hdb_b]
    ext z
    rw [convDist_comm, convDist_apply]
    unfold blockCondDist
    rw [mapDist_apply]
    have hx_posZ : 0 < mapDist (projHom p (by omega : n * w ≤ (n + k) * w))
        (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x := by
      change 0 < projDist p (by omega) _ x; rwa [hproj_Z]
    have hx_posν : 0 < mapDist (projHom p (by omega : n * w ≤ (n + k) * w)) ν x := by
      change 0 < projDist p (by omega) ν x; rwa [hproj_ν]
    have hZ_pmf : ∀ w_el : ZMod (p ^ ((n + k) * w)),
        condDist (projHom p (by omega : n * w ≤ (n + k) * w))
          (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x w_el =
        if projHom p (by omega : n * w ≤ (n + k) * w) w_el = x then
          (∑ q_pair : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M),
            if addShift q_pair = w_el then ν q_pair.1 * σ q_pair.2 else 0) /
              projFiberDistMod q p L n (n * w) hL S_pre x
        else 0 := by
      intro w_el
      rw [condDist_apply_of_pos _ _ hx_posZ w_el]
      have hdenom : mapDist (projHom p (by omega : n * w ≤ (n + k) * w))
          (projFiberDistMod q p L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x =
          projFiberDistMod q p L n (n * w) hL S_pre x := congrArg (fun μ => μ x) hproj_Z
      rw [hdenom, hZ_eq, mapDist_apply]; rfl
    simp_rw [hZ_pmf]
    trans ∑ q_pair : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M),
      if digitBlock p ((n + k) * w) (n * w) M (addShift q_pair) = z ∧
         projHom p (by omega : n * w ≤ (n + k) * w) (addShift q_pair) = x then
        (ν q_pair.1 * σ q_pair.2) / projFiberDistMod q p L n (n * w) hL S_pre x
      else 0
    · trans ∑ w_el : ZMod (p ^ ((n + k) * w)), ∑ q_pair : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M),
        if digitBlock p ((n + k) * w) (n * w) M w_el = z then
          (if projHom p (by omega : n * w ≤ (n + k) * w) w_el = x then
            (if addShift q_pair = w_el then (ν q_pair.1 * σ q_pair.2) / projFiberDistMod q p L n (n * w) hL S_pre x else 0)
          else 0)
        else 0
      · refine Finset.sum_congr rfl fun w_el _ => ?_
        by_cases h1 : digitBlock p ((n + k) * w) (n * w) M w_el = z
        · by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) w_el = x
          · simp only [h1, h2, ↓reduceIte, Finset.sum_div]
            refine Finset.sum_congr rfl fun q_pair _ => by split_ifs <;> simp
          · simp [h1, h2]
        · simp [h1]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q_pair _ => ?_
        rw [Finset.sum_eq_single (addShift q_pair)]
        · by_cases h1 : digitBlock p ((n + k) * w) (n * w) M (addShift q_pair) = z <;>
          by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) (addShift q_pair) = x <;>
          simp [h1, h2]
        · intro w_el _ hne
          have hne' : addShift q_pair ≠ w_el := Ne.symm hne
          by_cases h1 : digitBlock p ((n + k) * w) (n * w) M w_el = z
          · by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) w_el = x
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hne']
            · rw [ite_eq_left h1, ite_eq_right h2]
          · rw [ite_eq_right h1]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mapDist_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hproj_add a b, hdb_add a b, condDist_apply_of_pos _ _ hx_posν a]
      have hdenom : mapDist (projHom p (by omega : n * w ≤ (n + k) * w)) ν x =
          projFiberDistMod q p L n (n * w) hL S_pre x := congrArg (fun μ => μ x) hproj_ν
      rw [hdenom]
      have hiff : digitBlock p ((n + k) * w) (n * w) M a + b = z ↔
          digitBlock p ((n + k) * w) (n * w) M a = z - b :=
        ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h, sub_add_cancel]⟩
      by_cases h1 : digitBlock p ((n + k) * w) (n * w) M a = z - b
      · by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) a = x
        · rw [ite_eq_left ⟨hiff.mpr h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
        · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2, zero_mul]
      · rw [ite_eq_right (fun h => h1 (hiff.mp h.1)), ite_eq_right h1, zero_mul]

/-- **Typical-Set `p`-Adic `ESC` for Prime-Projected Syracuse Fibers:**
For `q = u * p ^ r` (`Odd q`, `Nat.Prime p`, `Odd p`, `1 ≤ r`, `1 ≤ u`), whenever
`k ≥ log_{p^r}(4 * u) * n` and `∑ S_pre ≤ 3 * (n * L)`, every atom of
`projFiberDistMod q p L n ((n + k) * (r * L)) S_pre` is distinct modulo `p ^ ((n + k) * (r * L))`! -/
theorem proj_typical_set_ESC_nu_entropy {q u p r L n k : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hk : Real.logb ((p ^ r : ℕ) : ℝ) ((4 * u : ℕ) : ℝ) * (n : ℝ) ≤ (k : ℝ))
    (S_pre : Fin n → ℕ) (hpre : ∀ j : Fin n, L ≤ S_pre j)
    (hT : ∑ j : Fin n, S_pre j ≤ 3 * (n * L)) :
    shannonH (projFiberDistMod q p L n ((n + k) * (r * L)) hL S_pre) =
      ∑ j : Fin n, Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) := by
  have : Nonempty (FixedSumTuple L n S_pre) := fixedSumTuple_nonempty hL S_pre hpre
  have hp3 : 3 ≤ p := by have h2 := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have hpr3 : 3 ≤ p ^ r :=
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have : u = 0 := by omega
    rw [this, zero_mul] at hq
    rw [hq] at hq_odd
    exact absurd hq_odd (by decide)
  have hq3 : 3 ≤ q := by rw [hq]; exact le_trans hpr3 (Nat.le_mul_of_pos_left _ hu1)
  have hq_mod2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  unfold projFiberDistMod
  rw [dite_eq_left hpre]
  have hinj : Function.Injective (fun U : FixedSumTuple L n S_pre =>
      wordResidue q (p ^ ((n + k) * (r * L))) (concatBlocks hL fun j => (U j).1)) := by
    intro U V hEq
    by_contra hne
    set uw := concatBlocks hL fun j => (U j).1
    set vw := concatBlocks hL fun j => (V j).1
    have huv : uw ≠ vw := by
      intro heq
      apply hne
      have h1 : (fun j : Fin n => (U j).1) = fun j : Fin n => (V j).1 :=
        (blockEquiv n L hL).injective heq
      funext j; exact Subtype.ext (congrFun h1 j)
    have hESC := syracuse_IFS_exact_qadic_ESC hq3 hq_mod2 (Nat.mul_pos hn hL) huv
    set M := wordDiffInt q uw vw
    set Smax := max (wordTotalSum uw) (wordTotalSum vw)
    have hM_pos : 0 < M.natAbs := hESC.2.1
    have hM_ub : M.natAbs < q ^ (n * L) * 2 ^ (Smax - n * L) := by
      have h1 : 1 ≤ q - 2 := by omega
      have h2 : M.natAbs ≤ (q - 2) * M.natAbs := Nat.le_mul_of_pos_left M.natAbs h1
      exact lt_of_le_of_lt h2 hESC.2.2.2.1
    have hdvdZ : ((p ^ ((n + k) * (r * L)) : ℕ) : ℤ) ∣ M :=
      (wordResidue_eq_iff_dvd_wordDiffInt hp_odd.pow uw vw).mp hEq
    have hdvdN : p ^ ((n + k) * (r * L)) ∣ M.natAbs := Int.ofNat_dvd_left.mp hdvdZ
    have hle_M : p ^ ((n + k) * (r * L)) ≤ M.natAbs := Nat.le_of_dvd hM_pos hdvdN
    have hSu : wordTotalSum uw = ∑ j : Fin n, S_pre j := by
      dsimp only [uw]; rw [wordTotalSum_concatBlocks hL]
      exact Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (U j).2
    have hSv : wordTotalSum vw = ∑ j : Fin n, S_pre j := by
      dsimp only [vw]; rw [wordTotalSum_concatBlocks hL]
      exact Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (V j).2
    have hSmax_le : Smax - n * L ≤ 2 * (n * L) := by
      dsimp only [Smax]; rw [hSu, hSv, max_self]; omega
    have hq_exp : q ^ (n * L) * 2 ^ (Smax - n * L) ≤
        p ^ (n * (r * L)) * (4 * u) ^ (n * L) := by
      have h2pow : 2 ^ (2 * (n * L)) = 4 ^ (n * L) := by rw [pow_mul]; norm_num
      have hexp : r * (n * L) = n * (r * L) := by ring
      calc q ^ (n * L) * 2 ^ (Smax - n * L)
          ≤ q ^ (n * L) * 2 ^ (2 * (n * L)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hSmax_le)
        _ = (u * p ^ r) ^ (n * L) * 4 ^ (n * L) := by rw [hq, h2pow]
        _ = p ^ (n * (r * L)) * (4 * u) ^ (n * L) := by
            rw [mul_pow, ← pow_mul, hexp, mul_pow]; ring
    have hlt_all : p ^ (n * (r * L)) * p ^ (k * (r * L)) < p ^ (n * (r * L)) * (4 * u) ^ (n * L) := by
      have hadd_p : p ^ ((n + k) * (r * L)) = p ^ (n * (r * L)) * p ^ (k * (r * L)) := by
        rw [← pow_add]; congr 1; ring
      rw [← hadd_p]
      exact lt_of_le_of_lt hle_M (lt_of_lt_of_le hM_ub hq_exp)
    have hlt_k : p ^ (k * (r * L)) < (4 * u) ^ (n * L) :=
      Nat.lt_of_mul_lt_mul_left hlt_all
    have hlt_powL : ((p ^ r) ^ k) ^ L < ((4 * u) ^ n) ^ L := by
      have h1 : p ^ (k * (r * L)) = ((p ^ r) ^ k) ^ L := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      have h2 : (4 * u) ^ (n * L) = ((4 * u) ^ n) ^ L := by rw [← pow_mul]
      rwa [h1, h2] at hlt_k
    have hlt_kn : (p ^ r) ^ k < (4 * u) ^ n := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge L) hlt_powL
    have hltR : (((p ^ r : ℕ) : ℝ) ^ k) < (((4 * u : ℕ) : ℝ) ^ n) := by exact_mod_cast hlt_kn
    have hpr_gt1 : (1 : ℝ) < ((p ^ r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p ^ r)
    have hlog := Real.logb_lt_logb hpr_gt1 (by positivity) hltR
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hpr_gt1, mul_one] at hlog
    linarith
  rw [shannonH_mapDist_injective hinj, shannonH_unifDist, card_fixedSumTuple hL S_pre hpre,
      Nat.cast_prod, Real.log_prod]
  intro j _
  have hSj : L ≤ S_pre j := hpre j
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

theorem proj_esc_avg_tail_entropy_lower_bound {q u p r L n k : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hk : Real.logb ((p ^ r : ℕ) : ℝ) ((4 * u : ℕ) : ℝ) * (n : ℝ) ≤ (k : ℝ)) :
    let w := r * L
    Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre *
      (shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre) -
       shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) ∧
    (n : ℝ) * avgLogChoose L - 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) - projAvgFiberH q p L (n * w) hL ≤
      ∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
        (shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre) -
         shannonH (projFiberDistMod q p L n (n * w) hL S_pre)) := by
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  dsimp only
  set w := r * L
  have hs_top : Summable (fun S_pre : Fin n → ℕ =>
      negBinWeight L n S_pre * shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre)) :=
    summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ ((n + k) * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_bot : Summable (fun S_pre : Fin n → ℕ =>
      negBinWeight L n S_pre * shannonH (projFiberDistMod q p L n (n * w) hL S_pre)) :=
    summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ (n * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_diff : Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre *
      (shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre) -
       shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) := by
    simpa only [mul_sub] using hs_top.sub hs_bot
  refine ⟨hs_diff, ?_⟩
  have htsum_diff : (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
        (shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre) -
         shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) =
      (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre * shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre)) -
      projAvgFiberH q p L (n * w) hL := by
    simp_rw [mul_sub]
    rw [hs_top.tsum_sub hs_bot, projAvgFiberH_eq_of_le hp_odd hdiv hr hL le_rfl]
  rw [htsum_diff]
  have hlog := tsum_negBinWeight_sum_log_choose hL n
  have htail := tsum_negBinWeight_tail_sum_le (n := n) hL
  have hpt : ∀ S_pre : Fin n → ℕ,
      negBinWeight L n S_pre * (∑ j : Fin n, if L ≤ S_pre j then Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) else 0) -
        (if 3 * (n * L) < ∑ j : Fin n, S_pre j then
          negBinWeight L n S_pre * ((∑ j : Fin n, S_pre j : ℕ) : ℝ) else 0) * Real.log 2 ≤
      negBinWeight L n S_pre * shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre) := by
    intro S_pre
    by_cases hpre : ∀ j : Fin n, L ≤ S_pre j
    · by_cases hT : ∑ j : Fin n, S_pre j ≤ 3 * (n * L)
      · have hnot : ¬ (3 * (n * L) < ∑ j : Fin n, S_pre j) := by omega
        rw [ite_eq_right hnot, zero_mul, sub_zero]
        have hESC := proj_typical_set_ESC_nu_entropy hq hq_odd hp hp_odd hr hL hn hk S_pre hpre hT
        have hsum_eq : (∑ j : Fin n, if L ≤ S_pre j then Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) else 0) =
            ∑ j : Fin n, Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun j _ => ite_eq_left (hpre j)
        rw [hsum_eq, ← hESC]
      · have hgt : 3 * (n * L) < ∑ j : Fin n, S_pre j := by omega
        rw [ite_eq_left hgt]
        have hsum_le : (∑ j : Fin n, if L ≤ S_pre j then Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) else 0) ≤
            ((∑ j : Fin n, S_pre j : ℕ) : ℝ) * Real.log 2 := by
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [ite_eq_left (hpre j)]
          have hch : (S_pre j - 1).choose (L - 1) ≤ 2 ^ S_pre j := by
            have h1 : (S_pre j - 1).choose (L - 1) ≤ ∑ i ∈ Finset.range ((S_pre j - 1) + 1), (S_pre j - 1).choose i :=
              Finset.single_le_sum (f := fun i => (S_pre j - 1).choose i) (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (by have := hpre j; omega))
            rw [Nat.sum_range_choose] at h1
            exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by have := hpre j; omega))
          have hchR : (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ S_pre j := by exact_mod_cast hch
          calc Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ)
              ≤ Real.log ((2 : ℝ) ^ S_pre j) := Real.log_le_log (by exact_mod_cast Nat.choose_pos (by have := hpre j; omega)) hchR
            _ = (S_pre j : ℝ) * Real.log 2 := Real.log_pow 2 (S_pre j)
        have hmul := mul_le_mul_of_nonneg_left hsum_le (negBinWeight_nonneg L n S_pre)
        have hnn : 0 ≤ negBinWeight L n S_pre * shannonH (projFiberDistMod q p L n ((n + k) * w) hL S_pre) :=
          mul_nonneg (negBinWeight_nonneg L n S_pre) (shannonH_nonneg _)
        linarith
    · push Not at hpre; obtain ⟨j₀, hj₀⟩ := hpre
      have h0 : negBinWeight L n S_pre = 0 := by
        unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      simp [h0]
  have hs_lhs := hlog.1.sub (htail.1.mul_right (Real.log 2))
  have htsum_le := hs_lhs.tsum_le_tsum hpt hs_top
  rw [hlog.1.tsum_sub (htail.1.mul_right (Real.log 2)), hlog.2, tsum_mul_right] at htsum_le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have := mul_le_mul_of_nonneg_right htail.2 hlog2
  linarith

private theorem projFiberEntropyRate_step_lb {q u p r L n k_n : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Nat.Prime p) (hp_odd : Odd p)
    (hcop : Nat.Coprime u p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hk2 : 2 ≤ k_n)
    {ε κ : ℝ} (hε0 : 0 < ε) (hε_le_h : ε ≤ (1 - projFiberEntropyRate q p r L hL) / 4)
    (hκ_pos : 0 < κ)
    (hκ : ∀ α β : ProbDist (ZMod (p ^ (2 * (r * L)))),
      shannonH α ≤ (1 - ε) * ((2 * (r * L) : ℕ) : ℝ) * Real.log (p : ℝ) →
      ε * Real.log (p : ℝ) ≤ shannonH (projDist p (by have := Nat.mul_pos hr hL; omega : 1 ≤ 2 * (r * L)) β) →
      κ ≤ shannonH (convDist α β) - shannonH α) :
    let w := r * L
    let M := k_n * w
    let h_L := projFiberEntropyRate q p r L hL
    let E_τ := ∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
      (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
       shannonH (projFiberDistMod q p L n (n * w) hL S_pre))
    (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        (E_τ / ((M : ℝ) * Real.log (p : ℝ)) - ((2 * w : ℕ) : ℝ) / (M : ℝ) - ε) ≤
      (projAvgFiberH q p L ((n + k_n) * w) hL - projAvgFiberH q p L (n * w) hL - projAvgFiberH q p L M hL) / (M : ℝ) := by
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  dsimp only
  set w := r * L
  set M := k_n * w
  set h_L := projFiberEntropyRate q p r L hL
  have hp3 : 3 ≤ p := by have h2 := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hd_le_M : 2 * w ≤ M := Nat.mul_le_mul_right w hk2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdw_pos : (0 : ℝ) < ((2 * w : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdw_log_pos : (0 : ℝ) < ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) := mul_pos hdw_pos hlogp_pos
  have hadd_M_eq : n * w + M = (n + k_n) * w := by dsimp only [M]; ring
  have hadd_M : n * w + M ≤ (n + k_n) * w := hadd_M_eq.le
  have h16 := (projFiberEntropyRate_props hq hp hp_odd hcop hr hL).2.2.2
  have h1_sub_h : 0 ≤ (1 - h_L) / 4 := by linarith
  let I_σ : (j : Fin (M - 2 * w + 1)) → (Fin k_n → ℕ) → ZMod (p ^ j.1) → ℝ := fun j S_suf a =>
    if shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) (projFiberDistMod q p L k_n M hL S_suf) a) ≤
      (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) then 1 else 0
  let p_suf : (j : Fin (M - 2 * w + 1)) → (Fin k_n → ℕ) → ℝ := fun j S_suf =>
    ∑ a : ZMod (p ^ j.1),
      projDist p (by omega : j.1 ≤ M) (projFiberDistMod q p L k_n M hL S_suf) a * I_σ j S_suf a
  let P : Fin (M - 2 * w + 1) → ℝ := fun j =>
    ∑' S_suf : Fin k_n → ℕ, negBinWeight L k_n S_suf * p_suf j S_suf
  let I_τ : (j : Fin (M - 2 * w + 1)) → (Fin n → ℕ) → ZMod (p ^ (n * w)) → ZMod (p ^ j.1) → ℝ :=
    fun j S_pre x b =>
      if ε * Real.log (p : ℝ) ≤
        shannonH (projDist p (by omega : 1 ≤ 2 * w)
          (blockCondDist (by omega : j.1 + 2 * w ≤ M)
            (blockCondDist hadd_M (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) x) b))
      then 1 else 0
  let q_pre : (j : Fin (M - 2 * w + 1)) → (Fin n → ℕ) → ℝ := fun j S_pre =>
    ∑ x : ZMod (p ^ (n * w)), projFiberDistMod q p L n (n * w) hL S_pre x *
      ∑ b : ZMod (p ^ j.1),
        projDist p (by omega : j.1 ≤ M)
          (blockCondDist hadd_M (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) x) b * I_τ j S_pre x b
  let Q : Fin (M - 2 * w + 1) → ℝ := fun j =>
    ∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre * q_pre j S_pre
  have hp_suf_bounds : ∀ j S_suf, 0 ≤ p_suf j S_suf ∧ p_suf j S_suf ≤ 1 := fun j S_suf => by
    constructor
    · refine Finset.sum_nonneg fun a _ => mul_nonneg ((projDist _ _ _).nonneg a) (by dsimp only [I_σ]; split_ifs <;> norm_num)
    · calc p_suf j S_suf
          ≤ ∑ a : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) (projFiberDistMod q p L k_n M hL S_suf) a * 1 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by dsimp only [I_σ]; split_ifs <;> norm_num) ((projDist _ _ _).nonneg a)
        _ = 1 := by simp [(projDist _ _ _).sum_eq_one]
  have hq_pre_bounds : ∀ j S_pre, 0 ≤ q_pre j S_pre ∧ q_pre j S_pre ≤ 1 := fun j S_pre => by
    have hinner : ∀ x, 0 ≤ (∑ b : ZMod (p ^ j.1),
          projDist p (by omega : j.1 ≤ M)
            (blockCondDist hadd_M (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) x) b * I_τ j S_pre x b) ∧
        (∑ b : ZMod (p ^ j.1),
          projDist p (by omega : j.1 ≤ M)
            (blockCondDist hadd_M (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) x) b * I_τ j S_pre x b) ≤ 1 := fun x => by
      constructor
      · refine Finset.sum_nonneg fun b _ => mul_nonneg ((projDist _ _ _).nonneg b) (by dsimp only [I_τ]; split_ifs <;> norm_num)
      · calc _ ≤ ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) _ b * 1 :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by dsimp only [I_τ]; split_ifs <;> norm_num) ((projDist _ _ _).nonneg b)
          _ = 1 := by simp [(projDist _ _ _).sum_eq_one]
    constructor
    · refine Finset.sum_nonneg fun x _ => mul_nonneg ((projFiberDistMod _ _ _ _ _ _ _).nonneg x) (hinner x).1
    · calc q_pre j S_pre
          ≤ ∑ x : ZMod (p ^ (n * w)), projFiberDistMod q p L n (n * w) hL S_pre x * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x).2 ((projFiberDistMod _ _ _ _ _ _ _).nonneg x)
        _ = 1 := by simp [(projFiberDistMod _ _ _ _ _ _ _).sum_eq_one]
  have hs_P : ∀ j, Summable (fun S_suf : Fin k_n → ℕ => negBinWeight L k_n S_suf * p_suf j S_suf) := fun j =>
    summable_negBinWeight_mul_bounded hL _ 1 (fun S => (hp_suf_bounds j S).1) (fun S => (hp_suf_bounds j S).2)
  have hs_Q : ∀ j, Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre * q_pre j S_pre) := fun j =>
    summable_negBinWeight_mul_bounded hL _ 1 (fun S => (hq_pre_bounds j S).1) (fun S => (hq_pre_bounds j S).2)
  have hQ_nn : ∀ j, 0 ≤ Q j := fun j => tsum_nonneg fun S_pre => mul_nonneg (negBinWeight_nonneg L n S_pre) (hq_pre_bounds j S_pre).1
  have hstepA : (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), P j * Q j ≤
      projAvgFiberH q p L ((n + k_n) * w) hL - projAvgFiberH q p L (n * w) hL - projAvgFiberH q p L M hL := by
    have hs_nk := summable_negBinWeight_mul_bounded hL
      (fun Svec : Fin (n + k_n) → ℕ => shannonH (projFiberDistMod q p L (n + k_n) ((n + k_n) * w) hL Svec))
      (Real.log (Fintype.card (ZMod (p ^ ((n + k_n) * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_n := summable_negBinWeight_mul_bounded hL
      (fun S_pre : Fin n → ℕ => shannonH (projFiberDistMod q p L n (n * w) hL S_pre))
      (Real.log (Fintype.card (ZMod (p ^ (n * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_k := summable_negBinWeight_mul_bounded hL
      (fun S_suf : Fin k_n → ℕ => shannonH (projFiberDistMod q p L k_n M hL S_suf))
      (Real.log (Fintype.card (ZMod (p ^ M)) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    let lhs_pt : (Fin n → ℕ) × (Fin k_n → ℕ) → ℝ := fun q_pair =>
      (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1),
        (negBinWeight L n q_pair.1 * q_pre j q_pair.1) * (negBinWeight L k_n q_pair.2 * p_suf j q_pair.2)
    let rhs_pt : (Fin n → ℕ) × (Fin k_n → ℕ) → ℝ := fun q_pair =>
      negBinWeight L n q_pair.1 * negBinWeight L k_n q_pair.2 *
        (shannonH (projFiberDistMod q p L (n + k_n) ((n + k_n) * w) hL (Fin.append q_pair.1 q_pair.2)) -
         shannonH (projFiberDistMod q p L n (n * w) hL q_pair.1) -
         shannonH (projFiberDistMod q p L k_n M hL q_pair.2))
    have hs_pair_j : ∀ j : Fin (M - 2 * w + 1),
        Summable (fun q_pair : (Fin n → ℕ) × (Fin k_n → ℕ) =>
          (negBinWeight L n q_pair.1 * q_pre j q_pair.1) * (negBinWeight L k_n q_pair.2 * p_suf j q_pair.2)) := fun j =>
      summable_prod_mul
        (fun S_pre => negBinWeight L n S_pre * q_pre j S_pre)
        (fun S_suf => negBinWeight L k_n S_suf * p_suf j S_suf)
        (hs_Q j) (hs_P j)
        (fun S => mul_nonneg (negBinWeight_nonneg L n S) (hq_pre_bounds j S).1)
        (fun S => mul_nonneg (negBinWeight_nonneg L k_n S) (hp_suf_bounds j S).1)
    have hs_lhs : Summable lhs_pt :=
      (summable_sum fun j _ => hs_pair_j j).mul_left (κ / ((2 * w : ℕ) : ℝ))
    have htsum_lhs : ∑' q_pair, lhs_pt q_pair = (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), P j * Q j := by
      dsimp only [lhs_pt]
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => hs_pair_j j)]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hs_Q j).tsum_mul_tsum (hs_P j) (hs_pair_j j), mul_comm]
    have hs_rhs1 : Summable (fun q_pair : (Fin n → ℕ) × (Fin k_n → ℕ) =>
        negBinWeight L n q_pair.1 * negBinWeight L k_n q_pair.2 *
          shannonH (projFiberDistMod q p L (n + k_n) ((n + k_n) * w) hL (Fin.append q_pair.1 q_pair.2))) := by
      have hfun : (fun q_pair : (Fin n → ℕ) × (Fin k_n → ℕ) =>
            negBinWeight L n q_pair.1 * negBinWeight L k_n q_pair.2 *
              shannonH (projFiberDistMod q p L (n + k_n) ((n + k_n) * w) hL (Fin.append q_pair.1 q_pair.2))) =
          (fun Svec : Fin (n + k_n) → ℕ =>
            negBinWeight L (n + k_n) Svec * shannonH (projFiberDistMod q p L (n + k_n) ((n + k_n) * w) hL Svec)) ∘
            ⇑(natAppendEquiv n k_n) := by
        ext ⟨S_pre, S_suf⟩
        simp only [Function.comp_apply, natAppendEquiv, Equiv.coe_fn_mk, negBinWeight_append]
      rw [hfun]; exact (natAppendEquiv n k_n).summable_iff.mpr hs_nk
    have hs_rhs2 : Summable (fun q_pair : (Fin n → ℕ) × (Fin k_n → ℕ) =>
        (negBinWeight L n q_pair.1 * shannonH (projFiberDistMod q p L n (n * w) hL q_pair.1)) * negBinWeight L k_n q_pair.2) :=
      summable_prod_mul
        (fun S_pre => negBinWeight L n S_pre * shannonH (projFiberDistMod q p L n (n * w) hL S_pre))
        (negBinWeight L k_n) hs_n (summable_negBinWeight hL k_n)
        (fun S => mul_nonneg (negBinWeight_nonneg L n S) (shannonH_nonneg _)) (negBinWeight_nonneg L k_n)
    have hs_rhs3 : Summable (fun q_pair : (Fin n → ℕ) × (Fin k_n → ℕ) =>
        negBinWeight L n q_pair.1 * (negBinWeight L k_n q_pair.2 * shannonH (projFiberDistMod q p L k_n M hL q_pair.2))) :=
      summable_prod_mul
        (negBinWeight L n)
        (fun S_suf => negBinWeight L k_n S_suf * shannonH (projFiberDistMod q p L k_n M hL S_suf))
        (summable_negBinWeight hL n) hs_k
        (negBinWeight_nonneg L n) (fun S => mul_nonneg (negBinWeight_nonneg L k_n S) (shannonH_nonneg _))
    have hrhs_rew : rhs_pt = fun q_pair =>
        (negBinWeight L n q_pair.1 * negBinWeight L k_n q_pair.2 *
          shannonH (projFiberDistMod q p L (n + k_n) ((n + k_n) * w) hL (Fin.append q_pair.1 q_pair.2))) -
        ((negBinWeight L n q_pair.1 * shannonH (projFiberDistMod q p L n (n * w) hL q_pair.1)) * negBinWeight L k_n q_pair.2) -
        (negBinWeight L n q_pair.1 * (negBinWeight L k_n q_pair.2 * shannonH (projFiberDistMod q p L k_n M hL q_pair.2))) := by
      ext q_pair; dsimp only [rhs_pt]; ring
    have hs_rhs : Summable rhs_pt := by rw [hrhs_rew]; exact (hs_rhs1.sub hs_rhs2).sub hs_rhs3
    have htsum_rhs : ∑' q_pair, rhs_pt q_pair =
        projAvgFiberH q p L ((n + k_n) * w) hL - projAvgFiberH q p L (n * w) hL - projAvgFiberH q p L M hL := by
      rw [hrhs_rew, (hs_rhs1.sub hs_rhs2).tsum_sub hs_rhs3, hs_rhs1.tsum_sub hs_rhs2]
      have h1 : (∑' q_pair : (Fin n → ℕ) × (Fin k_n → ℕ),
            negBinWeight L n q_pair.1 * negBinWeight L k_n q_pair.2 *
              shannonH (projFiberDistMod q p L (n + k_n) ((n + k_n) * w) hL (Fin.append q_pair.1 q_pair.2))) =
          projAvgFiberH q p L ((n + k_n) * w) hL := by
        rw [projAvgFiberH_eq_of_le (n := n + k_n) hp_odd hdiv hr hL le_rfl, ← (natAppendEquiv n k_n).tsum_eq]
        refine tsum_congr fun ⟨S_pre, S_suf⟩ => ?_
        simp only [natAppendEquiv, Equiv.coe_fn_mk, negBinWeight_append]; rfl
      have h2 : (∑' q_pair : (Fin n → ℕ) × (Fin k_n → ℕ),
            (negBinWeight L n q_pair.1 * shannonH (projFiberDistMod q p L n (n * w) hL q_pair.1)) * negBinWeight L k_n q_pair.2) =
          projAvgFiberH q p L (n * w) hL := by
        rw [← hs_n.tsum_mul_tsum (summable_negBinWeight hL k_n) hs_rhs2,
            tsum_negBinWeight hL k_n, mul_one, projAvgFiberH_eq_of_le (n := n) hp_odd hdiv hr hL le_rfl]
      have h3 : (∑' q_pair : (Fin n → ℕ) × (Fin k_n → ℕ),
            negBinWeight L n q_pair.1 * (negBinWeight L k_n q_pair.2 * shannonH (projFiberDistMod q p L k_n M hL q_pair.2))) =
          projAvgFiberH q p L M hL := by
        rw [← (summable_negBinWeight hL n).tsum_mul_tsum hs_k hs_rhs3,
            tsum_negBinWeight hL n, one_mul, projAvgFiberH_eq_of_le (n := k_n) hp_odd hdiv hr hL le_rfl]
      rw [h1, h2, h3]
    have hpt_le : ∀ q_pair : (Fin n → ℕ) × (Fin k_n → ℕ), lhs_pt q_pair ≤ rhs_pt q_pair := by
      rintro ⟨S_pre, S_suf⟩
      by_cases hpre : ∀ j : Fin n, L ≤ S_pre j
      · by_cases hsuf : ∀ j : Fin k_n, L ≤ S_suf j
        · dsimp only [lhs_pt, rhs_pt]
          have h17 := proj_block_convolution_excess_pointwise (q := q) (u := u) (p := p) (r := r) (L := L)
            (n := n) (k := k_n) hq hp_odd hcop hL S_pre S_suf hpre hsuf
          dsimp only at h17
          rw [h17]
          set T_n := ∑ j : Fin n, S_pre j
          set ν := projFiberDistMod q p L n ((n + k_n) * w) hL S_pre
          set ν_0 := projFiberDistMod q p L n (n * w) hL S_pre
          set σ_0 := projFiberDistMod q p L k_n M hL S_suf
          set σ := mapDist (fun z : ZMod (p ^ M) => (u : ZMod (p ^ M)) ^ (n * L) * (invTwo (p ^ M)) ^ T_n * z) σ_0
          obtain ⟨u_unit, hu_unit⟩ := isUnit_u_pow_mul_invTwo_pow (M := M) (a := n * L) (b := T_n) hp_odd hcop
          have hσ_u : σ = mapDist (fun z : ZMod (p ^ M) => (u_unit : ZMod (p ^ M)) * z) σ_0 := by
            dsimp only [σ]; congr 1; ext z; rw [hu_unit]
          have hlhs_fac : (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1),
                (negBinWeight L n S_pre * q_pre j S_pre) * (negBinWeight L k_n S_suf * p_suf j S_suf) =
              negBinWeight L n S_pre * negBinWeight L k_n S_suf *
                ((κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), p_suf j S_suf * q_pre j S_pre) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hlhs_fac]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (negBinWeight_nonneg L n S_pre) (negBinWeight_nonneg L k_n S_suf))
          have hswap_x : (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), p_suf j S_suf * q_pre j S_pre =
              ∑ x : ZMod (p ^ (n * w)), ν_0 x *
                ((κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1),
                  p_suf j S_suf *
                    ∑ b : ZMod (p ^ j.1),
                      projDist p (by omega : j.1 ≤ M) (blockCondDist hadd_M ν x) b * I_τ j S_pre x b) := by
            dsimp only [q_pre, ν_0, ν]
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hswap_x]
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (ν_0.nonneg x)
          set τ_x := blockCondDist hadd_M ν x
          have h11 := (lemma_1_1_zero_carry_multiscale_entropy hp hp3 (by omega : 1 ≤ 2 * w) hd_le_M σ τ_x).1
          refine le_trans ?_ h11
          have hrew_κ : (κ / ((2 * w : ℕ) : ℝ)) * (∑ j : Fin (M - 2 * w + 1),
                p_suf j S_suf * ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b) =
              (1 / ((2 * w : ℕ) : ℝ)) * (κ * ∑ j : Fin (M - 2 * w + 1),
                p_suf j S_suf * ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b) := by ring
          rw [hrew_κ]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hdw_pos.le)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          let f_ind : ℝ → ℝ := fun t => if t ≤ (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) then 1 else 0
          have hp_eq : p_suf j S_suf = ∑ a : ZMod (p ^ j.1),
              projDist p (by omega : j.1 ≤ M) σ a * f_ind (shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)) := by
            rw [hσ_u, sum_blockCondDist_unit_scale (by omega : j.1 + 2 * w ≤ M) u_unit σ_0 f_ind]
          rw [hp_eq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          have hprob_nn : 0 ≤ projDist p (by omega : j.1 ≤ M) σ a * projDist p (by omega : j.1 ≤ M) τ_x b :=
            mul_nonneg ((projDist _ _ _).nonneg a) ((projDist _ _ _).nonneg b)
          have hrew_ab : κ * (projDist p (by omega : j.1 ≤ M) σ a * f_ind (shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)) *
              (projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b)) =
              projDist p (by omega : j.1 ≤ M) σ a * projDist p (by omega : j.1 ≤ M) τ_x b *
                (κ * f_ind (shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)) * I_τ j S_pre x b) := by ring
          rw [hrew_ab]
          refine mul_le_mul_of_nonneg_left ?_ hprob_nn
          dsimp only [f_ind, I_τ, τ_x]
          by_cases hA : shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a) ≤
              (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)
          · by_cases hB : ε * Real.log (p : ℝ) ≤
              shannonH (projDist p (by omega : 1 ≤ 2 * w)
                (blockCondDist (by omega : j.1 + 2 * w ≤ M) (blockCondDist hadd_M ν x) b))
            · rw [ite_eq_left hA, ite_eq_left hB, mul_one, mul_one]; exact hκ _ _ hA hB
            · rw [ite_eq_left hA, ite_eq_right hB, mul_zero]
              linarith [shannonH_le_convDist (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)
                (blockCondDist (by omega : j.1 + 2 * w ≤ M) (blockCondDist hadd_M ν x) b)]
          · rw [ite_eq_right hA, mul_zero, zero_mul]
            linarith [shannonH_le_convDist (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)
              (blockCondDist (by omega : j.1 + 2 * w ≤ M) (blockCondDist hadd_M ν x) b)]
        · push Not at hsuf; obtain ⟨j₀, hj₀⟩ := hsuf
          have h0 : negBinWeight L k_n S_suf = 0 := by
            unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            unfold negBin1; exact ite_eq_right (by omega)
          simp [lhs_pt, rhs_pt, h0]
      · push Not at hpre; obtain ⟨j₀, hj₀⟩ := hpre
        have h0 : negBinWeight L n S_pre = 0 := by
          unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        simp [lhs_pt, rhs_pt, h0]
    rw [← htsum_lhs, ← htsum_rhs]
    exact hs_lhs.tsum_le_tsum hpt_le hs_rhs
  have hstepB : ∀ j : Fin (M - 2 * w + 1), (1 - h_L) / 4 ≤ P j := by
    intro j
    have hp_markov : ∀ S_suf : Fin k_n → ℕ,
        1 - ε - (shannonH (projFiberDistMod q p L k_n (j.1 + 2 * w) hL S_suf) -
                 shannonH (projFiberDistMod q p L k_n j.1 hL S_suf)) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
          p_suf j S_suf := by
      intro S_suf
      set μ := projFiberDistMod q p L k_n M hL S_suf
      have hsub := shannonH_projDist_sub (p := p) (M := M) (j := j.1) (d := 2 * w) (by omega) μ
      rw [projDist_projFiberDistMod (q := q) hp_odd hL, projDist_projFiberDistMod (q := q) hp_odd hL] at hsub
      rw [hsub, Finset.sum_div]
      have h1_sum : (1 - ε : ℝ) = ∑ a : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) μ a * (1 - ε) := by
        rw [← Finset.sum_mul, (projDist p (by omega : j.1 ≤ M) μ).sum_eq_one, one_mul]
      rw [h1_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_div_assoc, ← projDist_projFiberDistMod (q := q) hp_odd hL (by omega : j.1 ≤ M) S_suf, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ ((projDist p (by omega : j.1 ≤ M) μ).nonneg a)
      dsimp only [I_σ]
      by_cases hA : shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) μ a) ≤
          (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)
      · rw [ite_eq_left hA]
        have hnn : 0 ≤ shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) μ a) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) :=
          div_nonneg (shannonH_nonneg _) hdw_log_pos.le
        linarith
      · rw [ite_eq_right hA]; push Not at hA
        have hgt : 1 - ε < shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) μ a) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          rw [lt_div_iff₀ hdw_log_pos]; linarith
        linarith
    have hs_top_j := summable_negBinWeight_mul_bounded hL
      (fun S_suf : Fin k_n → ℕ => shannonH (projFiberDistMod q p L k_n (j.1 + 2 * w) hL S_suf))
      (Real.log (Fintype.card (ZMod (p ^ (j.1 + 2 * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_bot_j := summable_negBinWeight_mul_bounded hL
      (fun S_suf : Fin k_n → ℕ => shannonH (projFiberDistMod q p L k_n j.1 hL S_suf))
      (Real.log (Fintype.card (ZMod (p ^ j.1)) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_lb : Summable (fun S_suf : Fin k_n → ℕ =>
        negBinWeight L k_n S_suf * (1 - ε) -
          (negBinWeight L k_n S_suf * shannonH (projFiberDistMod q p L k_n (j.1 + 2 * w) hL S_suf) -
           negBinWeight L k_n S_suf * shannonH (projFiberDistMod q p L k_n j.1 hL S_suf)) /
          (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ))) :=
      ((summable_negBinWeight hL k_n).mul_right (1 - ε)).sub ((hs_top_j.sub hs_bot_j).div_const _)
    have htsum_ge := hs_lb.tsum_le_tsum (fun S_suf => by
      have hm := mul_le_mul_of_nonneg_left (hp_markov S_suf) (negBinWeight_nonneg L k_n S_suf)
      have heq : negBinWeight L k_n S_suf * (1 - ε -
            (shannonH (projFiberDistMod q p L k_n (j.1 + 2 * w) hL S_suf) -
             shannonH (projFiberDistMod q p L k_n j.1 hL S_suf)) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ))) =
          negBinWeight L k_n S_suf * (1 - ε) -
            (negBinWeight L k_n S_suf * shannonH (projFiberDistMod q p L k_n (j.1 + 2 * w) hL S_suf) -
             negBinWeight L k_n S_suf * shannonH (projFiberDistMod q p L k_n j.1 hL S_suf)) /
            (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) := by ring
      linarith) (hs_P j)
    rw [((summable_negBinWeight hL k_n).mul_right (1 - ε)).tsum_sub ((hs_top_j.sub hs_bot_j).div_const _),
        tsum_mul_right, tsum_negBinWeight hL k_n, one_mul, tsum_div_const, hs_top_j.tsum_sub hs_bot_j,
        ← projAvgFiberH_eq_of_le (n := k_n) hp_odd hdiv hr hL (by omega : j.1 + 2 * w ≤ k_n * w),
        ← projAvgFiberH_eq_of_le (n := k_n) hp_odd hdiv hr hL (by omega : j.1 ≤ k_n * w)] at htsum_ge
    have h16j := h16 j.1
    have hdiv_le : (projAvgFiberH q p L (j.1 + 2 * w) hL - projAvgFiberH q p L j.1 hL) /
        (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) ≤ (1 + h_L) / 2 := by
      rw [div_le_iff₀ hdw_log_pos]
      have h2w : ((2 * w : ℕ) : ℝ) = 2 * (w : ℝ) := by push_cast; ring
      rw [h2w]; linarith
    linarith
  have hstepC :
      (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
        (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
         shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) / Real.log (p : ℝ) -
        ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε ≤
      ∑ j : Fin (M - 2 * w + 1), Q j := by
    have hq_sum_lb : ∀ S_pre : Fin n → ℕ,
        (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
         shannonH (projFiberDistMod q p L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε ≤
        ∑ j : Fin (M - 2 * w + 1), q_pre j S_pre := by
      intro S_pre
      set ν := projFiberDistMod q p L n ((n + k_n) * w) hL S_pre
      set ν_0 := projFiberDistMod q p L n (n * w) hL S_pre
      have hproj_ν : projDist p (by omega : n * w ≤ (n + k_n) * w) ν = ν_0 :=
        projDist_projFiberDistMod (q := q) hp_odd hL _ _
      have hchain_ν := shannonH_projDist_sub (p := p) (M := (n + k_n) * w) (j := n * w) (d := M) hadd_M ν
      have htop_ν : shannonH (projDist p hadd_M ν) = shannonH ν := by
        have hbij : Function.Bijective (projHom p hadd_M) := by
          have heq_f : (projHom p hadd_M : ZMod (p ^ ((n + k_n) * w)) → ZMod (p ^ (n * w + M))) =
              zmodRingEquivOfEq (congrArg (p ^ ·) hadd_M_eq.symm) := by
            ext y
            have h1 : projHom p hadd_M y = (y.val : ZMod (p ^ (n * w + M))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
            have h2 : zmodRingEquivOfEq (congrArg (p ^ ·) hadd_M_eq.symm) y = (y.val : ZMod (p ^ (n * w + M))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
            rw [h1, h2]
          rw [heq_f]; exact (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_M_eq.symm)).bijective
        exact shannonH_mapDist_bijective hbij ν
      rw [htop_ν, hproj_ν] at hchain_ν
      dsimp only [q_pre]
      rw [Finset.sum_comm, hchain_ν, Finset.sum_div]
      have hconst_sum : ((2 * w : ℕ) : ℝ) + (M : ℝ) * ε =
          ∑ x : ZMod (p ^ (n * w)), ν_0 x * (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε) := by
        rw [← Finset.sum_mul, ν_0.sum_eq_one, one_mul]
      have hlhs_rew : (∑ x : ZMod (p ^ (n * w)), ν_0 x * shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ)) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε =
          ∑ x : ZMod (p ^ (n * w)), ν_0 x *
            (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) := by
        have h1 : (∑ x : ZMod (p ^ (n * w)), ν_0 x * shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ)) -
            (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε) =
            ∑ x : ZMod (p ^ (n * w)), ν_0 x *
              (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε)) := by
          conv_lhs => rw [hconst_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        have h2 : (∑ x : ZMod (p ^ (n * w)), ν_0 x *
              (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε))) =
            ∑ x : ZMod (p ^ (n * w)), ν_0 x *
              (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) :=
          Finset.sum_congr rfl fun x _ => by ring
        linarith
      rw [hlhs_rew]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (ν_0.nonneg x)
      set τ_x := blockCondDist hadd_M ν x
      have hj_lb : ∀ j : Fin (M - 2 * w + 1),
          (shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x)) / Real.log (p : ℝ) - ε ≤
            ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b := by
        intro j
        rw [shannonH_projDist_sub (by omega : j.1 + 1 ≤ M) τ_x, Finset.sum_div]
        have hε_sum : ε = ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * ε := by
          rw [← Finset.sum_mul, (projDist p (by omega : j.1 ≤ M) τ_x).sum_eq_one, one_mul]
        rw [hε_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [mul_div_assoc, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ ((projDist p (by omega : j.1 ≤ M) τ_x).nonneg b)
        dsimp only [I_τ]
        rw [projDist_blockCondDist (by omega : j.1 + 2 * w ≤ M) (by omega : 1 ≤ 2 * w)]
        by_cases hB : ε * Real.log (p : ℝ) ≤ shannonH (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b)
        · rw [ite_eq_left hB]
          have hcard : shannonH (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b) ≤ Real.log (p : ℝ) := by
            simpa [ZMod.card] using shannonH_le_log_card (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b)
          linarith [(div_le_one hlogp_pos).mpr hcard]
        · rw [ite_eq_right hB]; push Not at hB
          linarith [(div_lt_iff₀ hlogp_pos).mpr hB]
      have htele : ∑ j : Fin (M - 2 * w + 1),
            (shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x)) =
          shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) := by
        let f : ℕ → ℝ := fun m => if h : m ≤ M then shannonH (projDist p h τ_x) else 0
        have hterm : ∀ j : Fin (M - 2 * w + 1),
            shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x) =
              f (j.1 + 1) - f j.1 := fun j => by
          dsimp only [f]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        simp_rw [hterm]
        rw [Fin.sum_univ_eq_sum_range (fun m => f (m + 1) - f m) (M - 2 * w + 1),
            Finset.sum_range_sub f (M - 2 * w + 1)]
        have hf0 : f 0 = 0 := by
          dsimp only [f]; rw [dite_eq_left (Nat.zero_le M)]
          have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
          exact shannonH_subsingleton _
        rw [hf0, sub_zero]; dsimp only [f]; rw [dite_eq_left (by omega : M - 2 * w + 1 ≤ M)]
      have htop_loss : shannonH τ_x - shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) ≤
          ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) := by
        have h1 := shannonH_projDist_le_add (p := p) (M := M) (a := M - 2 * w + 1) (b := M) (by omega) le_rfl τ_x
        rw [projDist_id] at h1
        have hsub_le : ((M - (M - 2 * w + 1) : ℕ) : ℝ) ≤ ((2 * w : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M - (M - 2 * w + 1) ≤ 2 * w)
        linarith [mul_le_mul_of_nonneg_right hsub_le hlogp_pos.le]
      have hcount_le : ((M - 2 * w + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : M - 2 * w + 1 ≤ M)
      calc shannonH τ_x / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε
          ≤ shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) / Real.log (p : ℝ) -
              ((M - 2 * w + 1 : ℕ) : ℝ) * ε := by
            have hdiv_loss : shannonH τ_x / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) ≤
                shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) / Real.log (p : ℝ) := by
              have hdiv1 := (div_le_iff₀ hlogp_pos).mpr (by linarith [htop_loss] :
                shannonH τ_x - shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) ≤ ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ))
              rw [sub_div] at hdiv1; linarith
            nlinarith [hcount_le, hε0]
        _ = ∑ j : Fin (M - 2 * w + 1),
              ((shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x)) / Real.log (p : ℝ) - ε) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, htele, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin (M - 2 * w + 1), ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b :=
            Finset.sum_le_sum fun j _ => hj_lb j
    have hs_top_pre := summable_negBinWeight_mul_bounded hL
      (fun S_pre : Fin n → ℕ => shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre))
      (Real.log (Fintype.card (ZMod (p ^ ((n + k_n) * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_bot_pre := summable_negBinWeight_mul_bounded hL
      (fun S_pre : Fin n → ℕ => shannonH (projFiberDistMod q p L n (n * w) hL S_pre))
      (Real.log (Fintype.card (ZMod (p ^ (n * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hESC_s : Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre *
        (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
         shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) := by
      simpa only [mul_sub] using hs_top_pre.sub hs_bot_pre
    have hs_lhs_Q : Summable (fun S_pre : Fin n → ℕ =>
        negBinWeight L n S_pre *
          (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
           shannonH (projFiberDistMod q p L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
        negBinWeight L n S_pre * (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε)) :=
      (hESC_s.div_const (Real.log (p : ℝ))).sub ((summable_negBinWeight hL n).mul_right _)
    have hs_rhs_Q : Summable (fun S_pre : Fin n → ℕ => ∑ j : Fin (M - 2 * w + 1), negBinWeight L n S_pre * q_pre j S_pre) :=
      summable_sum fun j _ => hs_Q j
    have htsum_Q := hs_lhs_Q.tsum_le_tsum (fun S_pre => by
      have hm := mul_le_mul_of_nonneg_left (hq_sum_lb S_pre) (negBinWeight_nonneg L n S_pre)
      rw [Finset.mul_sum] at hm
      have heq : negBinWeight L n S_pre *
            ((shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
              shannonH (projFiberDistMod q p L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
              ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) =
          negBinWeight L n S_pre *
            (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
             shannonH (projFiberDistMod q p L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
          negBinWeight L n S_pre * (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε) := by ring
      linarith) hs_rhs_Q
    rw [Summable.tsum_finsetSum (fun j _ => hs_Q j),
        (hESC_s.div_const (Real.log (p : ℝ))).tsum_sub ((summable_negBinWeight hL n).mul_right _),
        tsum_div_const, tsum_mul_right, tsum_negBinWeight hL n, one_mul] at htsum_Q
    linarith
  have hPQ_ge : ((1 - h_L) / 4) * ∑ j : Fin (M - 2 * w + 1), Q j ≤ ∑ j : Fin (M - 2 * w + 1), P j * Q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hstepB j) (hQ_nn j)
  have hcomb1 : (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        ((∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
            (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
             shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) / Real.log (p : ℝ) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) ≤
      projAvgFiberH q p L ((n + k_n) * w) hL - projAvgFiberH q p L (n * w) hL - projAvgFiberH q p L M hL := by
    have hcoef : 0 ≤ (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) :=
      mul_nonneg (div_nonneg hκ_pos.le hdw_pos.le) h1_sub_h
    calc (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * _
        ≤ (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * ∑ j : Fin (M - 2 * w + 1), Q j :=
          mul_le_mul_of_nonneg_left hstepC hcoef
      _ = (κ / ((2 * w : ℕ) : ℝ)) * (((1 - h_L) / 4) * ∑ j : Fin (M - 2 * w + 1), Q j) := by ring
      _ ≤ (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), P j * Q j :=
          mul_le_mul_of_nonneg_left hPQ_ge (div_nonneg hκ_pos.le hdw_pos.le)
      _ ≤ projAvgFiberH q p L ((n + k_n) * w) hL - projAvgFiberH q p L (n * w) hL - projAvgFiberH q p L M hL := hstepA
  have hdivM := div_le_div_of_nonneg_right hcomb1 hM_pos.le
  have hlhs_div : (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        ((∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
            (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
             shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) / Real.log (p : ℝ) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) / (M : ℝ) =
      (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        ((∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
            (shannonH (projFiberDistMod q p L n ((n + k_n) * w) hL S_pre) -
             shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) / ((M : ℝ) * Real.log (p : ℝ)) -
          ((2 * w : ℕ) : ℝ) / (M : ℝ) - ε) := by
    field_simp [hM_pos.ne', hlogp_pos.ne']
  linarith

/-- Unconditional fixed-`L` fiber entropy rate lower bound for any exact prime-power projection
`q = u * p ^ r`, `Nat.Coprime u p`. -/
theorem projFiberEntropyRate_ge_min {q u p r L : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hcop : Nat.Coprime u p)
    (hr : 1 ≤ r) (hL : 1 ≤ L) :
    min 1 (avgLogChoose L / (((r * L : ℕ) : ℝ) * Real.log (p : ℝ))) ≤
      projFiberEntropyRate q p r L hL := by
  set w := r * L
  set h_L := projFiberEntropyRate q p r L hL
  set R_bar := avgLogChoose L
  have hp3 : 3 ≤ p := by have h2 := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have : u = 0 := by omega
    rw [this, zero_mul] at hq
    rw [hq] at hq_odd
    exact absurd hq_odd (by decide)
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hprops := projFiberEntropyRate_props hq hp hp_odd hcop hr hL
  have htend_f : Filter.Tendsto
      (fun m : ℕ => projAvgFiberH q p L (m * w) hL / ((m : ℝ) * ((w : ℝ) * Real.log (p : ℝ))))
      Filter.atTop (nhds h_L) := hprops.2.2.1
  by_contra hlt
  push Not at hlt
  have hh_lt1 : h_L < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hh_ltR : h_L < R_bar / ((w : ℝ) * Real.log (p : ℝ)) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hpr_gt1 : (1 : ℝ) < ((p ^ r : ℕ) : ℝ) := by
    have h3 : 3 ≤ p ^ r := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hr)
    exact_mod_cast (by omega : 1 < p ^ r)
  set α_q : ℝ := Real.logb ((p ^ r : ℕ) : ℝ) ((4 * u : ℕ) : ℝ)
  have hα_pos : 0 < α_q := by
    dsimp only [α_q]
    exact Real.logb_pos hpr_gt1 (by exact_mod_cast (by omega : 1 < 4 * u))
  set δ_0 : ℝ := (R_bar / ((w : ℝ) * Real.log (p : ℝ)) - h_L) / α_q
  have hδ_pos : 0 < δ_0 := div_pos (by linarith) hα_pos
  set ε : ℝ := min ((1 - h_L) / 4) (δ_0 / 4)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hprops.1.1])
  have hε_le_h : ε ≤ (1 - h_L) / 4 := min_le_left _ _
  have hε_le_δ : ε ≤ δ_0 / 4 := min_le_right _ _
  obtain ⟨κ, hκ_pos, hκ⟩ := lemma_1_2_uniform_convolution_entropy_growth
    (p := p) (d := 2 * w) hp hp3 (by omega : 1 ≤ 2 * w) hε0 hε1
  let k : ℕ → ℕ := fun n => Nat.ceil (α_q * (n : ℝ)) + 2
  have hk_ge2 : ∀ n : ℕ, 2 ≤ k n := fun n => Nat.le_add_left 2 _
  have hk_ge_α : ∀ n : ℕ, α_q * (n : ℝ) ≤ (k n : ℝ) := fun n => by
    dsimp only [k]; push_cast; linarith [Nat.le_ceil (α_q * (n : ℝ))]
  have hk_le_α : ∀ n : ℕ, (k n : ℝ) ≤ α_q * (n : ℝ) + 3 := fun n => by
    dsimp only [k]; push_cast
    have hnn : 0 ≤ α_q * (n : ℝ) := mul_nonneg hα_pos.le (Nat.cast_nonneg n)
    linarith [Nat.ceil_lt_add_one hnn]
  have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b : ℝ) / α_q)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (b : ℝ) ≤ (k n : ℝ) := by
      have h2 : (b : ℝ) / α_q < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith [(div_lt_iff₀ hα_pos).mp h2, hk_ge_α n]
    exact Nat.cast_le.mp h1
  have hnk_atTop : Filter.Tendsto (fun n => n + k n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => by omega⟩
  have htend_k_div_n : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds α_q) := by
    have h0 : Filter.Tendsto (fun n : ℕ => α_q + 3 / (n : ℝ)) Filter.atTop (nhds (α_q + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hn_pos]; exact hk_ge_α n⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']; exact hk_le_α n⟩)
  have htend_n_div_k : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (k n : ℝ)) Filter.atTop (nhds (α_q⁻¹)) := by
    have hinv := htend_k_div_n.inv₀ hα_pos.ne'
    have hfun : (fun n : ℕ => ((k n : ℝ) / (n : ℝ))⁻¹) = fun n : ℕ => (n : ℝ) / (k n : ℝ) := by
      ext n; rw [inv_div]
    rwa [hfun] at hinv
  let rhsSeq : ℕ → ℝ := fun n =>
    (projAvgFiberH q p L ((n + k n) * w) hL - projAvgFiberH q p L (n * w) hL - projAvgFiberH q p L (k n * w) hL) /
      ((k n * w : ℕ) : ℝ)
  have htend_rhs : Filter.Tendsto rhsSeq Filter.atTop (nhds 0) := by
    let f : ℕ → ℝ := fun m => projAvgFiberH q p L (m * w) hL / ((m : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))
    have hf_nk : Filter.Tendsto (fun n => f (n + k n)) Filter.atTop (nhds h_L) := htend_f.comp hnk_atTop
    have hf_k : Filter.Tendsto (fun n => f (k n)) Filter.atTop (nhds h_L) := htend_f.comp hk_atTop
    have htend_expr : Filter.Tendsto
        (fun n : ℕ => (((n : ℝ) / (k n : ℝ) + 1) * f (n + k n) - ((n : ℝ) / (k n : ℝ)) * f n - f (k n)) * Real.log (p : ℝ))
        Filter.atTop (nhds (((α_q⁻¹ + 1) * h_L - α_q⁻¹ * h_L - h_L) * Real.log (p : ℝ))) :=
      (((htend_n_div_k.add tendsto_const_nhds).mul hf_nk).sub (htend_n_div_k.mul htend_f)).sub hf_k
        |>.mul_const (Real.log (p : ℝ))
    have hzero_lim : ((α_q⁻¹ + 1) * h_L - α_q⁻¹ * h_L - h_L) * Real.log (p : ℝ) = 0 := by ring
    rw [hzero_lim] at htend_expr
    refine htend_expr.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_ge2 n; omega)
    have hnk_ne : ((n + k n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
    dsimp only [rhsSeq, f]; push_cast
    field_simp [hn_ne, hk_ne, hnk_ne, hw_ne, hlogp_pos.ne']
  let lbSeq : ℕ → ℝ := fun n =>
    (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
      (((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          projAvgFiberH q p L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))) -
        20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) -
        ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ) - ε)
  have htend_lb : Filter.Tendsto lbSeq Filter.atTop
      (nhds ((κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * (δ_0 - ε))) := by
    have ht1 : Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          projAvgFiberH q p L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))))
        Filter.atTop (nhds (α_q⁻¹ * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) - h_L))) :=
      htend_n_div_k.mul (tendsto_const_nhds.sub htend_f)
    have hδ_eq : α_q⁻¹ * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) - h_L) = δ_0 := by dsimp only [δ_0]; ring
    rw [hδ_eq] at ht1
    have hkw : Filter.Tendsto (fun n : ℕ => ((k n * w : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun n : ℕ => k n * w) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b; obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hk_atTop) b
        exact ⟨N, fun n hn => le_trans (hN n hn) (Nat.le_mul_of_pos_right _ hw_pos)⟩
      exact tendsto_natCast_atTop_atTop.comp h1
    have ht2 : Filter.Tendsto
        (fun n : ℕ => 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)))
        Filter.atTop (nhds 0) := by
      have hpow0 : Filter.Tendsto (fun n : ℕ => (63 / 64 : ℝ) ^ (n * L)) Filter.atTop (nhds 0) := by
        have hbase : Filter.Tendsto (fun m : ℕ => (63 / 64 : ℝ) ^ m) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        refine hbase.comp ?_
        rw [Filter.tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => le_trans hn (Nat.le_mul_of_pos_right n hL)⟩
      have hnum : Filter.Tendsto (fun n : ℕ => 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L)) Filter.atTop (nhds 0) := by
        simpa using hpow0.const_mul (20 * Real.log 2)
      exact hnum.div_atTop (hkw.atTop_mul_const hlogp_pos)
    have ht3 : Filter.Tendsto (fun n : ℕ => ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hkw
    have hall := (((ht1.sub ht2).sub ht3).sub (tendsto_const_nhds (x := ε))).const_mul ((κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4))
    simpa only [sub_zero] using hall
  have hle_ev : ∀ᶠ n in Filter.atTop, lbSeq n ≤ rhsSeq n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have h1 := projFiberEntropyRate_step_lb (n := n) hq hp hp_odd hcop hr hL (hk_ge2 n) hε0 hε_le_h hκ_pos hκ
    dsimp only at h1
    have hESC := (proj_esc_avg_tail_entropy_lower_bound hq hq_odd hp hp_odd hr hL hn (hk_ge_α n)).2
    have hM_pos : (0 : ℝ) < ((k n * w : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by have := hk_ge2 n; omega) hw_pos)
    have hMlog_pos : (0 : ℝ) < ((k n * w : ℕ) : ℝ) * Real.log (p : ℝ) := mul_pos hM_pos hlogp_pos
    have hdiv_ESC : ((n : ℝ) * R_bar - 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) - projAvgFiberH q p L (n * w) hL) /
        (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
          (shannonH (projFiberDistMod q p L n ((n + k n) * w) hL S_pre) -
           shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) :=
      div_le_div_of_nonneg_right hESC hMlog_pos.le
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_ge2 n; omega)
    have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
    have hrew_ESC : ((n : ℝ) * R_bar - 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) - projAvgFiberH q p L (n * w) hL) /
        (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) =
        ((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          projAvgFiberH q p L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))) -
        20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      push_cast; field_simp [hn_ne, hk_ne, hw_ne, hlogp_pos.ne']; ring
    have hcoef_nn : 0 ≤ (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) :=
      mul_nonneg (div_nonneg hκ_pos.le (Nat.cast_nonneg _)) (by linarith)
    have hstep := mul_le_mul_of_nonneg_left (by linarith [hdiv_ESC, hrew_ESC] :
      ((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          projAvgFiberH q p L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))) -
        20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) -
        ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ) - ε ≤
      (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
          (shannonH (projFiberDistMod q p L n ((n + k n) * w) hL S_pre) -
           shannonH (projFiberDistMod q p L n (n * w) hL S_pre))) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) -
        ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ) - ε) hcoef_nn
    exact le_trans hstep h1
  have hlim_le := le_of_tendsto_of_tendsto htend_lb htend_rhs hle_ev
  have hlim_pos : 0 < (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * (δ_0 - ε) :=
    mul_pos (mul_pos (div_pos hκ_pos (Nat.cast_pos.mpr (by omega))) (by linarith)) (by linarith)
  linarith

/-! ## Section 3: Prime-Projected Exact Dimension, All-Odd-`q` Crown Jewel, & Corollaries -/

/-- **Prime-Projected Exact Entropy Dimension (`theorem_proj_syracuse_entropy_dimension`):**
For EVERY odd `q ≥ 3` and EVERY exact prime-power divisor `p ^ r ‖ q` (`q = u * p ^ r`,
`Nat.Coprime u p`, `Nat.Prime p`, `Odd p`, `1 ≤ r`):
`lim_{m → ∞} shannonH (projSyrDist q p r m hdiv) / (m * Real.log (p ^ r)) = min 1 (Real.log 4 / Real.log (p ^ r))`. -/
theorem theorem_proj_syracuse_entropy_dimension {q u p r : ℕ} [NeZero q] [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hcop : Nat.Coprime u p) (hr : 1 ≤ r)
    (hdiv : p ^ r ∣ q) :
    Filter.Tendsto
      (fun m : ℕ => shannonH (projSyrDist q p r m hdiv) / ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)))
      Filter.atTop
      (nhds (min 1 (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ)))) := by
  have hpr_gt1 : 1 < p ^ r :=
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hlogpr_pos : 0 < Real.log ((p ^ r : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hpr_gt1)
  have hlogpr_eq : Real.log ((p ^ r : ℕ) : ℝ) = (r : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  set D := min (1 : ℝ) (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ))
  -- Upper bound for every `m ≥ 1`
  have hupper : ∀ m : ℕ, 1 ≤ m →
      shannonH (projSyrDist q p r m hdiv) / ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)) ≤ D := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hden_pos : 0 < (m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ) := mul_pos hm_pos hlogpr_pos
    rw [div_le_iff₀ hden_pos]
    have hle := shannonH_projSyrDist_le_mul_min hq_odd hdiv m
    have hrew : D * ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)) =
        (m : ℝ) * min (Real.log ((p ^ r : ℕ) : ℝ)) (Real.log 4) := by
      dsimp only [D]
      rw [mul_comm, mul_assoc, mul_min_of_nonneg _ _ hlogpr_pos.le, mul_one,
          mul_div_cancel₀ _ hlogpr_pos.ne']
    linarith
  -- Convergence of the `L → ∞` lower bound to `D`
  have htend_L : Filter.Tendsto
      (fun L : ℕ => min 1 (((L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2) /
        ((L : ℝ) * Real.log ((p ^ r : ℕ) : ℝ))))
      Filter.atTop (nhds D) := by
    have ht_inner : Filter.Tendsto
        (fun L : ℕ => (Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) / (L : ℝ) - 20 * Real.log 2 / (L : ℝ)) /
          Real.log ((p ^ r : ℕ) : ℝ))
        Filter.atTop (nhds (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ))) := by
      have h20 : Filter.Tendsto (fun L : ℕ => 20 * Real.log 2 / (L : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub := ((tendsto_const_nhds (x := Real.log 4)).sub tendsto_log_three_mul_add_two_div).sub h20
      simpa only [sub_zero] using hsub.div_const (Real.log ((p ^ r : ℕ) : ℝ))
    have ht_eq : Filter.Tendsto
        (fun L : ℕ => ((L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2) /
          ((L : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)))
        Filter.atTop (nhds (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ))) := by
      refine ht_inner.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hL_ne, hlogpr_pos.ne']
    exact tendsto_const_nhds.min ht_eq
  -- Epsilon-N proof via block multiples `n = m / L`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L0, hL0⟩ := (Metric.tendsto_atTop.mp htend_L) (ε / 2) (by linarith)
  set L := max L0 1
  have hL : 1 ≤ L := le_max_right L0 1
  have hL_ge : D - ε / 2 < projFiberEntropyRate q p r L hL := by
    have h1 := hL0 L (le_max_left L0 1)
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : min 1 (((L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2) /
        ((L : ℝ) * Real.log ((p ^ r : ℕ) : ℝ))) ≤ projFiberEntropyRate q p r L hL := by
      refine le_trans ?_ (projFiberEntropyRate_ge_min hq hq_odd hp hp_odd hcop hr hL)
      have hdenom : (((r * L : ℕ) : ℝ) * Real.log (p : ℝ)) = (L : ℝ) * Real.log ((p ^ r : ℕ) : ℝ) := by
        rw [Nat.cast_mul, hlogpr_eq]; ring
      rw [hdenom]
      exact min_le_min_left 1 (div_le_div_of_nonneg_right (avgLogChoose_ge hL)
        (mul_pos (Nat.cast_pos.mpr hL) hlogpr_pos).le)
    linarith
  set h_L := projFiberEntropyRate q p r L hL
  have hprops := projFiberEntropyRate_props hq hp hp_odd hcop hr hL
  -- Lower sequence `m ↦ ((m / L * L : ℝ) / m) * (projAvgFiberH ((m / L) * (r * L)) / ((m / L) * (r * L * log p)))`
  have hdiv_atTop : Filter.Tendsto (fun m : ℕ => m / L) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * L, fun m hm => ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hm
  have hratio_tend : Filter.Tendsto (fun m : ℕ => (((m / L) * L : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) := by
    have hlo : Filter.Tendsto (fun m : ℕ => 1 - (L : ℝ) / (m : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [le_div_iff₀ hm_pos, sub_mul, one_mul, div_mul_cancel₀ _ hm_pos.ne']
      have hlt : m < (m / L + 1) * L := by
        have := Nat.lt_div_mul_add (a := m) (by omega : 0 < L); linarith
      have hltR : (m : ℝ) < ((m / L + 1) * L : ℕ) := by exact_mod_cast hlt
      push_cast at hltR ⊢; linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [div_le_one hm_pos]
      exact_mod_cast Nat.div_mul_le_self m L
  have hfib_tend : Filter.Tendsto
      (fun m : ℕ => projAvgFiberH q p L ((m / L) * (r * L)) hL / (((m / L : ℕ) : ℝ) * (((r * L : ℕ) : ℝ) * Real.log (p : ℝ))))
      Filter.atTop (nhds h_L) := hprops.2.2.1.comp hdiv_atTop
  have hprod_tend : Filter.Tendsto
      (fun m : ℕ => ((((m / L) * L : ℕ) : ℝ) / (m : ℝ)) *
        (projAvgFiberH q p L ((m / L) * (r * L)) hL / (((m / L : ℕ) : ℝ) * (((r * L : ℕ) : ℝ) * Real.log (p : ℝ)))))
      Filter.atTop (nhds h_L) := by
    simpa [one_mul] using hratio_tend.mul hfib_tend
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hprod_tend) (ε / 2) (by linarith)
  refine ⟨max M0 L, fun m hm => ?_⟩
  have hmM0 : M0 ≤ m := le_trans (le_max_left M0 L) hm
  have hmL : L ≤ m := le_trans (le_max_right M0 L) hm
  have hm1 : 1 ≤ m := le_trans hL hmL
  have hn_pos : 1 ≤ m / L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by simpa using hmL)
  have hprod_close := hM0 m hmM0
  rw [Real.dist_eq, abs_lt] at hprod_close
  have hproj_le : shannonH (projSyrDist q p r ((m / L) * L) hdiv) ≤ shannonH (projSyrDist q p r m hdiv) := by
    have hpd := projDist_projSyrDist (q := q) (p := p) (r := r) hq_odd hdiv (Nat.div_mul_le_self m L)
    rw [← hpd]
    exact shannonH_mapDist_le _ _
  have hfib_le : projAvgFiberH q p L ((m / L) * (r * L)) hL ≤ shannonH (projSyrDist q p r m hdiv) :=
    le_trans (projAvgFiberH_le_shannonH_projSyrDist hq_odd hp_odd hdiv hr hL) hproj_le
  have hlower_eq : ((((m / L) * L : ℕ) : ℝ) / (m : ℝ)) *
        (projAvgFiberH q p L ((m / L) * (r * L)) hL / (((m / L : ℕ) : ℝ) * (((r * L : ℕ) : ℝ) * Real.log (p : ℝ)))) =
      projAvgFiberH q p L ((m / L) * (r * L)) hL / ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)) := by
    have hn_ne : ((m / L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_mul, hlogpr_eq]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    field_simp [hn_ne, hL_ne, hm_ne, hr_ne, hlogp_ne]
  have hlb_le : projAvgFiberH q p L ((m / L) * (r * L)) hL / ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)) ≤
      shannonH (projSyrDist q p r m hdiv) / ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hfib_le (mul_pos (Nat.cast_pos.mpr hm1) hlogpr_pos).le
  have hup := hupper m hm1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **CROWN JEWEL (`theorem_exact_syracuse_entropy_dimension_all_odd`):**
For **EVERY** odd natural number `q ≥ 3` (prime, prime power, **AND composite** — zero exceptions,
zero Tao Prop. 1.14, zero custom axioms!):
`lim_{m → ∞} shannonH (syrDist q m) / (m * Real.log q) = min 1 (Real.log 4 / Real.log q)`. -/
theorem theorem_exact_syracuse_entropy_dimension_all_odd {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    Filter.Tendsto
      (fun m : ℕ => shannonH (syrDist q m) / ((m : ℝ) * Real.log (q : ℝ)))
      Filter.atTop
      (nhds (min 1 (Real.log 4 / Real.log (q : ℝ)))) := by
  have hq_ne0 : q ≠ 0 := by omega
  have hq_ne1 : q ≠ 1 := by omega
  have hpf_ne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set p := q.primeFactors.max' hpf_ne
  have hp_mem : p ∈ q.primeFactors := Finset.max'_mem q.primeFactors hpf_ne
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hq_odd.of_dvd_nat hp_dvd
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  set r := multiplicity p q
  have hr : 1 ≤ r := one_le_multiplicity_of_dvd hq_ne0 hp_dvd
  have hdiv : p ^ r ∣ q := pow_multiplicity_dvd p q
  set u := q / p ^ r
  have hq_eq : q = u * p ^ r := (Nat.div_mul_cancel hdiv).symm
  have hcop : Nat.Coprime u p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpu => ?_
    obtain ⟨c, hc⟩ := hpu
    have hdvd1 : p ^ (r + 1) ∣ q := ⟨c, by rw [hq_eq, hc, pow_succ]; ring⟩
    have hle : r + 1 ≤ r := (multiplicity_dvd_iff_le hq_ne0).mp hdvd1
    omega
  by_cases hu1 : u = 1
  · -- Case 1: `q = p ^ r` is a prime power — invoke Wave 247 directly!
    have hq_pr : p ^ r = q := by rw [hq_eq, hu1, one_mul]
    have : NeZero (p ^ r) := inferInstance
    have h := theorem_exact_syracuse_entropy_dimension (p := p) (r := r) hp hp_odd hr
    have htrans : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
        Filter.Tendsto (fun m : ℕ => shannonH (syrDist a m) / ((m : ℝ) * Real.log (a : ℝ)))
          Filter.atTop (nhds (min 1 (Real.log 4 / Real.log (a : ℝ)))) →
        Filter.Tendsto (fun m : ℕ => shannonH (syrDist b m) / ((m : ℝ) * Real.log (b : ℝ)))
          Filter.atTop (nhds (min 1 (Real.log 4 / Real.log (b : ℝ)))) := by
      rintro a _ _ _ rfl ht; exact ht
    exact htrans hq_pr h
  · -- Case 2: `q` is composite (`u > 1`) — `p = p_max(q) ≥ 5 > 4`, sandwich via `projSyrDist`!
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (pow_pos hp.pos r)
    have hu_gt1 : 1 < u := by omega
    set p₁ := u.minFac
    have hp₁ : Nat.Prime p₁ := Nat.minFac_prime (by omega)
    have hp₁_dvd_u : p₁ ∣ u := Nat.minFac_dvd u
    have hp₁_dvd_q : p₁ ∣ q := dvd_trans hp₁_dvd_u ⟨p ^ r, hq_eq⟩
    have hp₁_mem : p₁ ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁, hp₁_dvd_q, hq_ne0⟩
    have hp₁_le : p₁ ≤ p := Finset.le_max' q.primeFactors p₁ hp₁_mem
    have hp₁_ne : p₁ ≠ p := by
      intro heq
      rw [heq] at hp₁_dvd_u
      have hdvd_gcd : p ∣ Nat.gcd u p := Nat.dvd_gcd hp₁_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at hdvd_gcd
      exact absurd (Nat.le_of_dvd one_pos hdvd_gcd) (by have := hp.two_le; omega)
    have hp₁_odd : Odd p₁ := hq_odd.of_dvd_nat hp₁_dvd_q
    have hp₁_ge3 : 3 ≤ p₁ := by have h2 := hp₁.two_le; obtain ⟨t, ht⟩ := hp₁_odd; omega
    have hp_ge5 : 5 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; omega
    have hpr_ge5 : 5 ≤ p ^ r :=
      calc 5 ≤ p := hp_ge5
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
    have hq_ge5 : 5 ≤ q := le_trans hpr_ge5 (Nat.le_of_dvd (by omega) hdiv)
    have hlogpr_pos : 0 < Real.log ((p ^ r : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p ^ r))
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hmin_pr : min (1 : ℝ) (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ)) =
        Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ) :=
      min_eq_right ((div_le_one hlogpr_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ p ^ r))))
    have hmin_q : min (1 : ℝ) (Real.log 4 / Real.log (q : ℝ)) = Real.log 4 / Real.log (q : ℝ) :=
      min_eq_right ((div_le_one hlogq_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ q))))
    rw [hmin_q]
    have hproj_tend := theorem_proj_syracuse_entropy_dimension hq_eq hq_odd hp hp_odd hcop hr hdiv
    rw [hmin_pr] at hproj_tend
    have hscaled : Filter.Tendsto
        (fun m : ℕ => (Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ)) *
          (shannonH (projSyrDist q p r m hdiv) / ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ))))
        Filter.atTop (nhds ((Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ)) *
          (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ)))) :=
      hproj_tend.const_mul (Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ))
    have hlim_eq : (Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ)) *
        (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ)) = Real.log 4 / Real.log (q : ℝ) := by
      field_simp [hlogpr_pos.ne', hlogq_pos.ne']
    rw [hlim_eq] at hscaled
    have hlo_tend : Filter.Tendsto
        (fun m : ℕ => shannonH (projSyrDist q p r m hdiv) / ((m : ℝ) * Real.log (q : ℝ)))
        Filter.atTop (nhds (Real.log 4 / Real.log (q : ℝ))) := by
      refine hscaled.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne, hlogpr_pos.ne', hlogq_pos.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨1, fun m hm =>
        div_le_div_of_nonneg_right (shannonH_syrDist_ge_projSyrDist hdiv)
          (mul_pos (Nat.cast_pos.mpr hm) hlogq_pos).le⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1 := shannonH_syrDist_le_mul_log_four hq_odd m
    have h2 : shannonH (syrDist q m) / ((m : ℝ) * Real.log (q : ℝ)) ≤
        ((m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log (q : ℝ)) :=
      div_le_div_of_nonneg_right h1 (mul_pos hm_pos hlogq_pos).le
    rwa [mul_div_mul_left _ _ hm_pos.ne'] at h2

/-- **Headline Corollary 1 (`corollary_composite_15_entropy_dimension`):**
At the minimal composite odd modulus `q = 15 = 3 * 5`,
`lim_{m → ∞} shannonH (syrDist 15 m) / (m * Real.log 15) = Real.log 4 / Real.log 15`. -/
theorem corollary_composite_15_entropy_dimension :
    Filter.Tendsto
      (fun m : ℕ => shannonH (syrDist 15 m) / ((m : ℝ) * Real.log 15))
      Filter.atTop
      (nhds (Real.log 4 / Real.log 15)) := by
  have h := theorem_exact_syracuse_entropy_dimension_all_odd (q := 15) ⟨7, by decide⟩ (by decide)
  have hmin : min (1 : ℝ) (Real.log 4 / Real.log ((15 : ℕ) : ℝ)) = Real.log 4 / Real.log 15 := by
    have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
    rw [Nat.cast_ofNat]
    exact min_eq_right ((div_le_one hlog15).mpr (Real.log_le_log (by norm_num) (by norm_num)))
  rw [hmin] at h
  simpa only [Nat.cast_ofNat] using h

/-- **Headline Corollary 2 (`corollary_all_odd_q_ge_5_coding_entropy_zero`):**
For EVERY odd natural number `q ≥ 5` (prime, prime power, AND composite!):
1. `ΔH q m` is monotonically non-decreasing for `m ≥ 1`,
2. `Tendsto (ΔH q) atTop (nhds (Real.log 4))`,
3. `Tendsto (fun m => Real.log 4 - ΔH q m) atTop (nhds 0)` (zero asymptotic coding entropy). -/
theorem corollary_all_odd_q_ge_5_coding_entropy_zero {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    (∀ m : ℕ, 1 ≤ m → ΔH q m ≤ ΔH q (m + 1)) ∧
    Filter.Tendsto (fun m : ℕ => ΔH q m) Filter.atTop (nhds (Real.log 4)) ∧
    Filter.Tendsto (fun m : ℕ => Real.log 4 - ΔH q m) Filter.atTop (nhds 0) := by
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hH0 : shannonH (syrDist q 0) = 0 := by
    have : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
    exact shannonH_subsingleton _
  have hmono_all : ∀ m : ℕ, 1 ≤ m → ΔH q m ≤ ΔH q (m + 1) := fun m hm => ΔH_mono hq_odd hm
  have hmono : Monotone fun m : ℕ => shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) :=
    monotone_nat_of_le_succ fun m => ΔH_mono hq_odd (Nat.succ_pos m)
  have hbdd : ∀ m : ℕ, shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) ≤ Real.log 4 :=
    fun m => ΔH_le_log_four hq_odd (Nat.succ_pos m)
  have hces := monotone_diff_cesaro (H := fun m => shannonH (syrDist q m)) hH0 hmono hbdd
  set L_inf := ⨆ m : ℕ, (shannonH (syrDist q (m + 1)) - shannonH (syrDist q m))
  have hdim := theorem_exact_syracuse_entropy_dimension_all_odd hq_odd (by omega)
  have hmin : min (1 : ℝ) (Real.log 4 / Real.log (q : ℝ)) = Real.log 4 / Real.log (q : ℝ) :=
    min_eq_right ((div_le_one hlogq_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ q))))
  rw [hmin] at hdim
  have hces_div : Filter.Tendsto
      (fun m : ℕ => shannonH (syrDist q m) / ((m : ℝ) * Real.log (q : ℝ)))
      Filter.atTop (nhds (L_inf / Real.log (q : ℝ))) := by
    have h1 : Filter.Tendsto (fun m : ℕ => shannonH (syrDist q m) / (m : ℝ) / Real.log (q : ℝ))
        Filter.atTop (nhds (L_inf / Real.log (q : ℝ))) := hces.2.2.div_const (Real.log (q : ℝ))
    have hfun : (fun m : ℕ => shannonH (syrDist q m) / (m : ℝ) / Real.log (q : ℝ)) =
        fun m => shannonH (syrDist q m) / ((m : ℝ) * Real.log (q : ℝ)) := by ext m; rw [div_div]
    rwa [hfun] at h1
  have hL_eq : L_inf = Real.log 4 := by
    have heq := tendsto_nhds_unique hces_div hdim
    exact (div_left_inj₀ hlogq_pos.ne').mp heq
  have htend_succ : Filter.Tendsto (fun m : ℕ => ΔH q (m + 1)) Filter.atTop (nhds (Real.log 4)) := by
    have h1 : Filter.Tendsto (fun m : ℕ => shannonH (syrDist q (m + 1)) - shannonH (syrDist q m))
        Filter.atTop (nhds L_inf) := hces.2.1
    rwa [hL_eq] at h1
  have htend_Δ : Filter.Tendsto (fun m : ℕ => ΔH q m) Filter.atTop (nhds (Real.log 4)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp htend_succ
  have htend_zero : Filter.Tendsto (fun m : ℕ => Real.log 4 - ΔH q m) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := Real.log 4)).sub htend_Δ
  exact ⟨hmono_all, htend_Δ, htend_zero⟩

/-! ## Section 4: Universal No-Periodic-Branch-Glider Theorem & Exact `2`-Adic Exit Horizon -/

/-- Exact affine iteration identity: if `y (j + 1) * 2 ^ E = A * y j + C` for all `j < k`, then
`2 ^ (k * E) * ((2 ^ E - A) * y k - C) = A ^ k * ((2 ^ E - A) * y 0 - C)`. -/
lemma periodic_branch_iter_identity (A C : ℤ) (E : ℕ) (y : ℕ → ℤ) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → y (j + 1) * (2 : ℤ) ^ E = A * y j + C) →
      (2 : ℤ) ^ (k * E) * (((2 : ℤ) ^ E - A) * y k - C) =
        A ^ k * (((2 : ℤ) ^ E - A) * y 0 - C)
  | 0, _ => by simp
  | k + 1, hstep => by
    have ih := periodic_branch_iter_identity A C E y k (fun j hj => hstep j (by omega))
    have hk := hstep k (Nat.lt_succ_self k)
    have hstep_id : (2 : ℤ) ^ E * (((2 : ℤ) ^ E - A) * y (k + 1) - C) =
        A * (((2 : ℤ) ^ E - A) * y k - C) := by
      have h1 : (2 : ℤ) ^ E * (((2 : ℤ) ^ E - A) * y (k + 1) - C) =
          ((2 : ℤ) ^ E - A) * (y (k + 1) * (2 : ℤ) ^ E) - (2 : ℤ) ^ E * C := by ring
      rw [h1, hk]
      ring
    have hexp : (k + 1) * E = k * E + E := by ring
    rw [hexp, pow_add, mul_assoc, hstep_id, mul_left_comm, ih, pow_succ']
    ring

/-- **Quantitative Finite-Horizon `2`-Adic Exit Bound (`theorem_periodic_branch_exit_bound`):**
For ANY integers `A C : ℤ`, `E : ℕ` with `Odd A`, `1 ≤ E`, and any sequence `y : ℕ → ℤ`
following the affine branch `y (j + 1) * 2 ^ E = A * y j + C` for `k` periods:
1. `(2 : ℤ) ^ (k * E) ∣ ((2 : ℤ) ^ E - A) * y 0 - C`, and
2. if `((2 : ℤ) ^ E - A) * y 0 - C ≠ 0`, then `k * E ≤ padicValInt 2 (((2 : ℤ) ^ E - A) * y 0 - C)`. -/
theorem theorem_periodic_branch_exit_bound {A C : ℤ} {E k : ℕ}
    (hA : Odd A) (_hE : 1 ≤ E) {y : ℕ → ℤ}
    (hstep : ∀ j : ℕ, j < k → y (j + 1) * (2 : ℤ) ^ E = A * y j + C) :
    let D : ℤ := (2 : ℤ) ^ E - A
    (2 : ℤ) ^ (k * E) ∣ D * y 0 - C ∧
    (D * y 0 - C ≠ 0 → k * E ≤ padicValInt 2 (D * y 0 - C)) := by
  dsimp only
  set D : ℤ := (2 : ℤ) ^ E - A
  have hid := periodic_branch_iter_identity A C E y k hstep
  have hdvd_mul : (2 : ℤ) ^ (k * E) ∣ A ^ k * (D * y 0 - C) := ⟨D * y k - C, hid.symm⟩
  have hcop : IsCoprime ((2 : ℤ) ^ (k * E)) (A ^ k) := by
    have h2A : IsCoprime (2 : ℤ) A := by
      obtain ⟨m, hm⟩ := hA
      exact ⟨-m, 1, by rw [hm]; ring⟩
    exact (h2A.pow_left).pow_right
  have hdvd : (2 : ℤ) ^ (k * E) ∣ D * y 0 - C := hcop.dvd_of_dvd_mul_left hdvd_mul
  refine ⟨hdvd, fun hnez => ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnat_dvd : 2 ^ (k * E) ∣ (D * y 0 - C).natAbs := by
    have h1 : ((2 ^ (k * E) : ℕ) : ℤ) ∣ D * y 0 - C := by simpa using hdvd
    exact Int.ofNat_dvd_left.mp h1
  have hnat_ne : (D * y 0 - C).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnez
  have hle : k * E ≤ multiplicity 2 (D * y 0 - C).natAbs :=
    (multiplicity_dvd_iff_le hnat_ne).mp hnat_dvd
  exact hle

/-- **Universal No-Periodic-Branch-Glider Theorem (`theorem_universal_no_periodic_branch_glider`):**
For ANY integers `A C : ℤ` and `E : ℕ` with `Odd A` and `1 ≤ E`: if `y : ℕ → ℤ` satisfies
`y (k + 1) * 2 ^ E = A * y k + C` for all `k : ℕ`, then `((2 : ℤ) ^ E - A) * y 0 = C` AND
`∀ k : ℕ, y k = y 0` (every infinite periodic-branch orbit is a finite cycle — NEVER diverges!). -/
theorem theorem_universal_no_periodic_branch_glider {A C : ℤ} {E : ℕ}
    (hA : Odd A) (hE : 1 ≤ E) {y : ℕ → ℤ}
    (hstep : ∀ k : ℕ, y (k + 1) * (2 : ℤ) ^ E = A * y k + C) :
    ((2 : ℤ) ^ E - A) * y 0 = C ∧ ∀ k : ℕ, y k = y 0 := by
  set D : ℤ := (2 : ℤ) ^ E - A
  have hfix : D * y 0 = C := by
    by_contra hne
    have hnez : D * y 0 - C ≠ 0 := sub_ne_zero.mpr hne
    set k := padicValInt 2 (D * y 0 - C) + 1
    have hbd : k * E ≤ padicValInt 2 (D * y 0 - C) :=
      (theorem_periodic_branch_exit_bound (k := k) hA hE (fun j _ => hstep j)).2 hnez
    have hle : k ≤ k * E := Nat.le_mul_of_pos_right k hE
    omega
  refine ⟨hfix, fun k => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := hstep k
    rw [ih] at h1
    have h2 : A * y 0 + C = y 0 * (2 : ℤ) ^ E := by dsimp only [D] at hfix; linarith
    rw [h2] at h1
    have h2E : (2 : ℤ) ^ E ≠ 0 := by positivity
    exact mul_right_cancel₀ h2E h1

/-! ## Section 5: Minimal Exact-`3x+1`-Lyapunov Subcritical Glider `T_glid_12` & `v_2` Minimality -/

/-- Branch numerator `a_r` of `T_glid_12` on `Fin 12`. -/
def glid12Num : Fin 12 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 3

/-- Branch offset `b_r` of `T_glid_12` on `Fin 12`. -/
def glid12Off : Fin 12 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => -6
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 0
  | ⟨11, _⟩ => 1

/-- Branch denominator `m_r` of `T_glid_12` on `Fin 12`. -/
def glid12Den : Fin 12 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 2
  | ⟨11, _⟩ => 2

/-- Minimal exact-`3x+1`-Lyapunov (`∏ a_r / m_r = (3/4)^6`) subcritical glider RCWA map `T_glid_12 : ℤ → ℤ`. -/
def T_glid_12 (x : ℤ) : ℤ :=
  match x % 12 with
  | 0 => x / 4
  | 1 => (x + 1) / 2
  | 2 => (3 * x) / 2
  | 3 => (4 * x - 6) / 3
  | 4 => (3 * x) / 4
  | 5 => (3 * x + 1) / 2
  | 6 => (x + 2) / 2
  | 7 => (3 * x + 1) / 2
  | 8 => (3 * x + 4) / 4
  | 9 => (3 * x + 1) / 2
  | 10 => x / 2
  | _ => (3 * x + 1) / 2

private lemma T_glid_12_exact_div_of_mod (x : ℤ) :
    ∀ (r : Fin 12), x % 12 = (r.1 : ℤ) →
    ((glid12Den r : ℤ) ∣ (glid12Num r : ℤ) * x + glid12Off r) ∧
    T_glid_12 x * (glid12Den r : ℤ) = (glid12Num r : ℤ) * x + glid12Off r
  | ⟨0, _⟩, h => by
    have h' : x % 12 = 0 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨1, _⟩, h => by
    have h' : x % 12 = 1 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨2, _⟩, h => by
    have h' : x % 12 = 2 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨3, _⟩, h => by
    have h' : x % 12 = 3 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨4, _⟩, h => by
    have h' : x % 12 = 4 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨5, _⟩, h => by
    have h' : x % 12 = 5 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨6, _⟩, h => by
    have h' : x % 12 = 6 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨7, _⟩, h => by
    have h' : x % 12 = 7 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨8, _⟩, h => by
    have h' : x % 12 = 8 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨9, _⟩, h => by
    have h' : x % 12 = 9 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨10, _⟩, h => by
    have h' : x % 12 = 10 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩
  | ⟨11, _⟩, h => by
    have h' : x % 12 = 11 := by simpa using h
    simp only [T_glid_12, h', glid12Num, glid12Off, glid12Den]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero]; omega, by omega⟩

/-- (a) Exact integer divisibility of every branch of `T_glid_12` on all `x : ℤ`. -/
theorem T_glid_12_exact_div (x : ℤ) :
    let r : Fin 12 := ⟨(x % 12).toNat, by omega⟩
    ((glid12Den r : ℤ) ∣ (glid12Num r : ℤ) * x + glid12Off r) ∧
    T_glid_12 x * (glid12Den r : ℤ) = (glid12Num r : ℤ) * x + glid12Off r :=
  T_glid_12_exact_div_of_mod x ⟨(x % 12).toNat, by omega⟩ (by dsimp only; omega)

/-- (b) Exact `50/50` contracting/expanding balance, reduced denominators, and exact Lyapunov product `(3/4)^6`. -/
theorem T_glid_12_balance_and_lyapunov :
    (Finset.univ.filter (fun r : Fin 12 => glid12Num r < glid12Den r)).card = 6 ∧
    (Finset.univ.filter (fun r : Fin 12 => glid12Den r < glid12Num r)).card = 6 ∧
    (∀ r : Fin 12, 2 ≤ glid12Den r ∧ glid12Den r ∣ 12 ∧ Nat.Coprime (glid12Num r) (glid12Den r)) ∧
    (∏ r : Fin 12, ((glid12Num r : ℚ) / (glid12Den r : ℚ))) = (3 / 4 : ℚ) ^ 6 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [Fin.prod_univ_succ, glid12Num, glid12Den]

/-- (c) Exact closed-form period-`2` exponential divergent glider on `T_glid_12`. -/
theorem T_glid_12_glider_step (n : ℕ) :
    T_glid_12 (24 * (2 : ℤ) ^ n + 2) = 36 * (2 : ℤ) ^ n + 3 ∧
    T_glid_12 (36 * (2 : ℤ) ^ n + 3) = 24 * (2 : ℤ) ^ (n + 1) + 2 := by
  have h2m : (24 * (2 : ℤ) ^ n + 2) % 12 = 2 := by omega
  have h3m : (36 * (2 : ℤ) ^ n + 3) % 12 = 3 := by omega
  constructor
  · simp only [T_glid_12, h2m]
    omega
  · simp only [T_glid_12, h3m, pow_succ]
    omega

theorem T_glid_12_glider_iter (n : ℕ) :
    T_glid_12^[2 * n] 26 = 24 * (2 : ℤ) ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hexp : 2 * (n + 1) = 2 + 2 * n := by ring
    rw [hexp, Function.iterate_add_apply, ih]
    change T_glid_12 (T_glid_12 (24 * (2 : ℤ) ^ n + 2)) = 24 * (2 : ℤ) ^ (n + 1) + 2
    rw [(T_glid_12_glider_step n).1, (T_glid_12_glider_step n).2]

theorem T_glid_12_glider_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ => T_glid_12^[2 * n] 26) Filter.atTop Filter.atTop := by
  simp_rw [T_glid_12_glider_iter]
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b.toNat, fun n hn => ?_⟩
  have hpow : (n : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hbn : b ≤ (n : ℤ) := by omega
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
  linarith

/-- (d) 2-line `v_2`-valuation minimality theorem: `P = 12` is minimal among even `P ≥ 2`
admitting reduced divisors `2 ≤ m_r ∣ P` with `gcd(m_r) = 1` and `∑ v_2(m_r) ≥ P`. -/
theorem v2_valuation_minimality_P12 {P : ℕ} (hP_even : Even P) (hP2 : 2 ≤ P)
    (m : Fin P → ℕ) (hm : ∀ r : Fin P, 2 ≤ m r ∧ m r ∣ P)
    (hcop : ∀ d : ℕ, (∀ r : Fin P, d ∣ m r) → d = 1)
    (hsum : P ≤ ∑ r : Fin P, multiplicity 2 (m r)) :
    12 ≤ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot_all_even : ¬ ∀ r : Fin P, 2 ∣ m r := fun hall => by
    have := hcop 2 hall; omega
  push Not at hnot_all_even
  obtain ⟨r₀, hr₀⟩ := hnot_all_even
  have hv0 : multiplicity 2 (m r₀) = 0 := multiplicity_eq_zero_of_not_dvd hr₀
  have hv_le : ∀ r : Fin P, multiplicity 2 (m r) ≤ multiplicity 2 P := fun r =>
    (multiplicity_dvd_iff_le (by omega : P ≠ 0)).mp (dvd_trans (pow_multiplicity_dvd 2 (m r)) (hm r).2)
  have hsum_le : ∑ r : Fin P, multiplicity 2 (m r) ≤ (P - 1) * multiplicity 2 P := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin P => multiplicity 2 (m r)) (Finset.mem_univ r₀)
    rw [hv0, zero_add] at hsplit
    rw [← hsplit]
    calc ∑ r ∈ Finset.univ.erase r₀, multiplicity 2 (m r)
        ≤ ∑ _r ∈ Finset.univ.erase r₀, multiplicity 2 P := Finset.sum_le_sum fun r _ => hv_le r
      _ = (Finset.univ.erase r₀).card * multiplicity 2 P := by simp
      _ = (P - 1) * multiplicity 2 P := by rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
  have hP_le : P ≤ (P - 1) * multiplicity 2 P := le_trans hsum hsum_le
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := hP_even
  have hP_cases : P = 2 ∨ P = 4 ∨ P = 6 ∨ P = 8 ∨ P = 10 := by omega
  rcases hP_cases with rfl | rfl | rfl | rfl | rfl
  · have := hm r₀; have hle := Nat.le_of_dvd (by decide) this.2; omega
  · have := hm r₀; have hle := Nat.le_of_dvd (by decide) this.2
    have hd : m r₀ = 2 ∨ m r₀ = 3 ∨ m r₀ = 4 := by omega
    rcases hd with h | h | h <;> (rw [h] at this hr₀; omega)
  · have hv6 : multiplicity 2 6 = 1 := by
      have h1 : 2 ^ 1 ∣ 6 := by decide
      have h2 : ¬ 2 ^ 2 ∣ 6 := by decide
      have hge := (multiplicity_dvd_iff_le (by decide : 6 ≠ 0)).mp h1
      have hlt2 : ¬ 2 ≤ multiplicity 2 6 := fun h => h2 ((multiplicity_dvd_iff_le (by decide : 6 ≠ 0)).mpr h)
      omega
    omega
  · have := hm r₀; have hle := Nat.le_of_dvd (by decide) this.2
    have hd : m r₀ = 2 ∨ m r₀ = 3 ∨ m r₀ = 4 ∨ m r₀ = 5 ∨ m r₀ = 6 ∨ m r₀ = 7 ∨ m r₀ = 8 := by omega
    rcases hd with h | h | h | h | h | h | h <;> (rw [h] at this hr₀; omega)
  · have hv10 : multiplicity 2 10 = 1 := by
      have h1 : 2 ^ 1 ∣ 10 := by decide
      have h2 : ¬ 2 ^ 2 ∣ 10 := by decide
      have hge := (multiplicity_dvd_iff_le (by decide : 10 ≠ 0)).mp h1
      have hlt2 : ¬ 2 ≤ multiplicity 2 10 := fun h => h2 ((multiplicity_dvd_iff_le (by decide : 10 ≠ 0)).mpr h)
      omega
    omega

/-- **Headline Bundled Theorem (`theorem_exact_lyapunov_glider_P12_and_minimality`):**
Bundles (a) exact divisibility of `T_glid_12` on `ℤ`, (b) exact `50/50` balance and exact `3x+1`
Lyapunov product `(3/4)^6`, (c) exact divergent period-`2` exponential glider
`T_glid_12^[2 * n] 26 = 24 * 2 ^ n + 2 → +∞`, and (d) `v_2`-valuation minimality `12 ≤ P`. -/
theorem theorem_exact_lyapunov_glider_P12_and_minimality :
    (∀ x : ℤ,
      let r : Fin 12 := ⟨(x % 12).toNat, by omega⟩
      ((glid12Den r : ℤ) ∣ (glid12Num r : ℤ) * x + glid12Off r) ∧
      T_glid_12 x * (glid12Den r : ℤ) = (glid12Num r : ℤ) * x + glid12Off r) ∧
    ((Finset.univ.filter (fun r : Fin 12 => glid12Num r < glid12Den r)).card = 6 ∧
     (Finset.univ.filter (fun r : Fin 12 => glid12Den r < glid12Num r)).card = 6 ∧
     (∏ r : Fin 12, ((glid12Num r : ℚ) / (glid12Den r : ℚ))) = (3 / 4 : ℚ) ^ 6) ∧
    ((∀ n : ℕ, T_glid_12^[2 * n] 26 = 24 * (2 : ℤ) ^ n + 2) ∧
     Filter.Tendsto (fun n : ℕ => T_glid_12^[2 * n] 26) Filter.atTop Filter.atTop) ∧
    (∀ (P : ℕ), Even P → 2 ≤ P → ∀ (m : Fin P → ℕ),
      (∀ r : Fin P, 2 ≤ m r ∧ m r ∣ P) →
      (∀ d : ℕ, (∀ r : Fin P, d ∣ m r) → d = 1) →
      P ≤ ∑ r : Fin P, multiplicity 2 (m r) → 12 ≤ P) :=
  ⟨T_glid_12_exact_div,
   ⟨T_glid_12_balance_and_lyapunov.1, T_glid_12_balance_and_lyapunov.2.1,
    T_glid_12_balance_and_lyapunov.2.2.2⟩,
   ⟨T_glid_12_glider_iter, T_glid_12_glider_tendsto_atTop⟩,
   fun _ hPe hP2 m hm hcop hsum => v2_valuation_minimality_P12 hPe hP2 m hm hcop hsum⟩

end Collatz.Wave248.AllOddQSyracuseDimension

-- Axiom audit on ALL headline public theorems (strictly within `[propext, Classical.choice, Quot.sound]`)
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.shannonH_syrDist_ge_projSyrDist
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.theorem_proj_syracuse_entropy_dimension
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.theorem_exact_syracuse_entropy_dimension_all_odd
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.corollary_composite_15_entropy_dimension
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.corollary_all_odd_q_ge_5_coding_entropy_zero
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.corollary_Lk_prime_projection_inequality
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.lemma_four_pow_sub_two_pow_pos
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.theorem_periodic_branch_exit_bound
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.theorem_universal_no_periodic_branch_glider
#print axioms Collatz.Wave248.AllOddQSyracuseDimension.theorem_exact_lyapunov_glider_P12_and_minimality
